import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (lf 548871) (lf 12684992653) (lf 16443482325) (lf 3539287)) (node (lf 3422740499) (lf 1396146674501730326) (lf 53332555800657) (lf 9664380944)) (node (lf 120409073901723) (lf 1441187618644951072) (lf 139104127639725) (lf 12483584058)) (node (lf 434217) (lf 15772246155) (lf 3277077) (lf 12885729344))) (node (node (lf 4764917767) (lf 11812593830) (lf 66526963769417) (lf 3228003)) (node (lf 117108257235091) (lf 106115288703129) (lf 1053967672365564066) (lf 13087473688)) (node (lf 10738720922) (lf 1728707) (lf 1666395641519816786) (lf 983075)) (node (lf 11745435815) (lf 15906480269) (lf 3260709) (lf 1597554))) (node (node (lf 352267) (lf 11879702673) (lf 120960977617098) (lf 3391859)) (node (lf 83573018345606) (lf 103366643761306) (lf 1859751) (lf 548892)) (node (lf 53328528777241) (lf 47833655336967) (lf 134705476960436) (lf 11677925422)) (node (lf 15637881001) (lf 14027399313) (lf 3391803) (lf 14630666330))) (node (node (lf 3154370577) (lf 98968060313746) (lf 68725718556701) (lf 3391869)) (node (lf 1269787) (lf 68723570745373) (lf 130307900334283) (lf 10603749406)) (node (lf 123708011454617) (lf 15638012103) (lf 139104597278908) (lf 12482797626)) (node (lf 8633859947400709554314) (lf 981901281160872082) (lf 3342661) (lf 15704457322)))) (node (node (node (lf 1335431) (lf 1433647) (lf 1540279456911474758) (lf 3490139)) (node (lf 12013707411) (lf 66524279136309) (lf 1585320401323032608) (lf 128652524994576)) (node (lf 981871590588432522) (lf 869298094524989600) (lf 876591) (lf 1335363)) (node (lf 1482915) (lf 6241755211) (lf 3522841) (lf 12885884992))) (node (node (lf 13355901063) (lf 35737416622121) (lf 123159866671304) (lf 3211625)) (node (lf 30238650343447) (lf 1531963) (lf 958565) (lf 15369175064)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 2007157) (lf 11677384750)) (node (lf 3288670247) (lf 13960298694) (lf 3309863) (lf 16913031292))) (node (node (lf 10403029131) (lf 106114751733905) (lf 1810525) (lf 3309941)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 1908841) (lf 15033171996)) (node (lf 35736342700049) (lf 13490512007) (lf 1693419988130136120) (lf 548918)) (node (lf 58827831894059) (lf 123709085556881) (lf 3350935) (lf 128657893703776))) (node (node (lf 44533509398541) (lf 12416622771) (lf 123709890977997) (lf 3539325)) (node (lf 50029859676187) (lf 139100906021045) (lf 129758144512202) (lf 123155906297886)) (node (lf 1008911880453079184) (lf 14027399305) (lf 3187075) (lf 123157785346106)) (node (lf 4094009387) (lf 5973385299) (lf 3342663) (lf 16912449656)))) (node (node (node (lf 1597579) (lf 401455) (lf 1777753) (lf 3375457)) (node (lf 12013756563) (lf 66524279136297) (lf 123709622460577) (lf 10200776728)) (node (lf 51129237069845) (lf 106115221553312) (lf 15906513073) (lf 14631067738)) (node (lf 1482925) (lf 7315628109) (lf 3359007) (lf 14630469699))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 1794139) (lf 3309933)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 2007269) (lf 138548666662936)) (node (lf 18144022437905) (lf 1679561) (lf 68727329415221) (lf 13087653934)) (node (lf 7046897705) (lf 1712209) (lf 3277107) (lf 1876054))) (node (node (lf 13624500363) (lf 7084346957107568115856) (lf 53332555816989) (lf 3408249)) (node (lf 101715094462601) (lf 33539064438813) (lf 1908905) (lf 983068)) (node (lf 88521357598865) (lf 5973352521) (lf 1711436585663037532) (lf 15033172022)) (node (lf 129204361732267) (lf 15101206673) (lf 3506497) (lf 15704342629))) (node (node (lf 936845489248239752) (lf 12685090997) (lf 139103322218709) (lf 86871082516496)) (node (lf 32437673615379) (lf 864795044787683500) (lf 129207784521898) (lf 10604134430)) (node (lf 352291) (lf 58829979623499) (lf 3293443) (lf 12483182650)) (node (lf 7315365933) (lf 7852499029) (lf 3342667) (lf 7315365933)))) (node (node (node (lf 188423) (lf 97318524510375) (lf 53332287348761) (lf 3490145)) (node (lf 1220629) (lf 66524816023593) (lf 123709555343520) (lf 10200989720)) (node (lf 1302559) (lf 680003) (lf 15839396016) (lf 15704342563)) (node (lf 1368103) (lf 14832771277) (lf 3522847) (lf 1876163))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 1558295504352788506) (lf 3285391)) (node (lf 47832447049751) (lf 103916399583387) (lf 1908935) (lf 11677319196)) (node (lf 53328528793617) (lf 1876173) (lf 112434676557187076642734132) (lf 11677769774)) (node (lf 12416589993) (lf 1712333) (lf 3506487) (lf 16912449622))) (node (node (lf 112711552868493) (lf 92484965266054652776169490) (lf 53332555767837) (lf 3539321)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 7315742763) (lf 95668115193886)) (node (lf 123705863954577) (lf 7047028745) (lf 139104664527069) (lf 933942)) (node (lf 129204361715851) (lf 50033618214931) (lf 3195205) (lf 983141))) (node (node (lf 1204243) (lf 9002857885867424759956) (lf 1135030266232520908) (lf 9664118800)) (node (lf 102815008776339) (lf 35738222010417) (lf 13429720636300764741676) (lf 11678277678)) (node (lf 1400995) (lf 15772262603) (lf 3514795) (lf 13087801408)) (node (lf 15906218155) (lf 16443416787) (lf 3359063) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906349229) (lf 14832803989) (lf 3359067)) (node (lf 5570256915) (lf 1396146124410372118) (lf 1585320401323098192) (lf 119856431841296)) (node (lf 120409073868947) (lf 11806208974138999439392) (lf 16980484301) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 3326229) (lf 15369502784))) (node (node (lf 11208302727) (lf 11745444006) (lf 66526963769369) (lf 3309923)) (node (lf 117110136283283) (lf 106115288604825) (lf 827491) (lf 10201251864)) (node (lf 10738720918) (lf 1859779) (lf 1666395641519816754) (lf 1335416)) (node (lf 11745419399) (lf 8707854109071898132620) (lf 3309861) (lf 983107))) (node (node (lf 2885902347) (lf 106114751766673) (lf 120960977617050) (lf 3424627)) (node (lf 86871553228934) (lf 102816283967642) (lf 15235342503) (lf 1597468)) (node (lf 35736342732817) (lf 1468213065706651654) (lf 66528305946681) (lf 138550143057966)) (node (lf 1400875) (lf 1843409) (lf 3440955) (lf 14630715482))) (node (node (lf 3154370571) (lf 1482805) (lf 68725718491165) (lf 3416479)) (node (lf 17044376608787) (lf 106115557187765) (lf 130307900334251) (lf 13087522846)) (node (lf 123708011454609) (lf 13490512009) (lf 139104060407996) (lf 13087752250)) (node (lf 8633913990596238000266) (lf 116562394103954) (lf 3162439) (lf 138554169589866)))) (node (node (node (lf 1597575) (lf 26941189349415) (lf 1540279456911474710) (lf 3539291)) (node (lf 10403111059) (lf 35737953558569) (lf 1585320401054597152) (lf 9664610320)) (node (lf 981886983751221386) (lf 106115490054320) (lf 24562712622) (lf 1597603)) (node (lf 1417385) (lf 7315497035) (lf 3391773) (lf 138551351017536))) (node (node (lf 13356032135) (lf 35737416622097) (lf 123159866671256) (lf 3309929)) (node (lf 47830836387863) (lf 33539064422427) (lf 1876195) (lf 128653061865496)) (node (lf 18144022470673) (lf 1646787) (lf 68727597867123) (lf 102266258800686)) (node (lf 7046766631) (lf 1704138) (lf 3244331) (lf 14630469718))) (node (node (lf 13624254603) (lf 12953460905) (lf 53332555817045) (lf 3342709)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 66527500509225) (lf 1875996)) (node (lf 53328528744465) (lf 1630343) (lf 1693419987324829752) (lf 1597494)) (node (lf 58827831861259) (lf 15101206729) (lf 3375425) (lf 15033319520))) (node (node (lf 114910844690577) (lf 12685058227) (lf 139103322218715) (lf 3383707)) (node (lf 32437539397651) (lf 139100906021037) (lf 129758144512170) (lf 10604027934)) (node (lf 1008911880453030032) (lf 15638143177) (lf 3227907) (lf 12483076154)) (node (lf 3020251149) (lf 6241820755) (lf 3457353) (lf 3020251149)))) (node (node (node (lf 1335443) (lf 3154468903) (lf 53332287348821) (lf 3408225)) (node (lf 14161240211) (lf 66524279136281) (lf 123709823844560) (lf 86871619387416)) (node (lf 51131384569877) (lf 1597507) (lf 15638077617) (lf 15033172003)) (node (lf 1876141) (lf 14027432139) (lf 3408159) (lf 14631329882))) (node (node (lf 40133852274697) (lf 97318524526737) (lf 1558296054712647754) (lf 3342701)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 1908963) (lf 10603446300)) (node (lf 35736342749209) (lf 1745097) (lf 68727597867093) (lf 11677646894)) (node (lf 11879653543) (lf 53331750395921) (lf 3359031) (lf 15704342614))) (node (node (lf 15944059559947) (lf 1466419) (lf 51133398229021) (lf 3424633)) (node (lf 119307280507017) (lf 68723570860077) (lf 1925227) (lf 16912449564)) (node (lf 106113677910169) (lf 7047094345) (lf 1711436585663037500) (lf 827446)) (node (lf 129205167038635) (lf 1728595) (lf 3522881) (lf 15705350250))) (node (node (lf 936845490254913676) (lf 16443187381) (lf 139103322218701) (lf 9663963152)) (node (lf 32437673615371) (lf 1135011022429913260) (lf 1941613) (lf 10604183582)) (node (lf 417827) (lf 58829979607051) (lf 3326211) (lf 12483231802)) (node (lf 11879686315) (lf 6241820693) (lf 3162451) (lf 11879686315)))) (node (node (node (lf 319495) (lf 96768768688294) (lf 66526426882121) (lf 3514795)) (node (lf 10182981059645284720658) (lf 66524816023577) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 1288047087694594070) (lf 811075) (lf 15570960560) (lf 15704809578)) (node (lf 30239724216359) (lf 15906513101) (lf 3178789) (lf 15704342595))) (node (node (lf 900812294115631238) (lf 11879702697) (lf 121510733439179) (lf 3342703)) (node (lf 47832446984199) (lf 102816351084699) (lf 1908903) (lf 442396)) (node (lf 53330676293663) (lf 1876181) (lf 139104664330421) (lf 15369355310)) (node (lf 11879653513) (lf 14027432081) (lf 3522871) (lf 123159932829786))) (node (node (lf 112161729912970) (lf 92487031319405306755432466) (lf 68725987057741) (lf 3187075)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 7181459531) (lf 10603642910)) (node (lf 123708011454623) (lf 99135754527527676485877768) (lf 139104127525053) (lf 983094)) (node (lf 129205167022219) (lf 102157552558725185994768402) (lf 3227973) (lf 1876088))) (node (node (lf 1543675923) (lf 31339772796951) (lf 1135028616763703500) (lf 102264245534736)) (node (lf 120407194820755) (lf 1441187618913452080) (lf 16980484331) (lf 442403)) (node (lf 1466531) (lf 129207314784459) (lf 3547567) (lf 12885606464)) (node (lf 12685025453) (lf 14832836821) (lf 3408215) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 9003002018649834406036) (lf 3391835)) (node (lf 5570453523) (lf 1515577) (lf 12986944727638820388896) (lf 123154966773776)) (node (lf 120409073868939) (lf 106115557171361) (lf 16980484269) (lf 12886237248)) (node (lf 1384611) (lf 8634058123378647646346) (lf 3424537) (lf 128655746220096))) (node (node (lf 13355786375) (lf 1450033) (lf 123709622493337) (lf 3342691)) (node (lf 117110136316053) (lf 105565532881064) (lf 860261) (lf 119856968712216)) (node (lf 10671571094) (lf 598083) (lf 1666395641519685682) (lf 16912449571)) (node (lf 783718705347707014) (lf 14027415751) (lf 3326245) (lf 1597560))) (node (node (lf 5033385995) (lf 12953460909) (lf 120960977551514) (lf 3506547)) (node (lf 1253401) (lf 1548349) (lf 1630375) (lf 704540)) (node (lf 53328528777233) (lf 1646791) (lf 1693419988130267224) (lf 12482723894)) (node (lf 32438747504683) (lf 15101206673) (lf 3506491) (lf 138553095848026))) (node (node (lf 3154370567) (lf 4094107701) (lf 105181121517887267174711324) (lf 3441021)) (node (lf 17044376608779) (lf 106115557187757) (lf 130307900137643) (lf 10603905054)) (node (lf 864779649745617040) (lf 14564335817) (lf 1139544861982818492) (lf 12482953274)) (node (lf 8633913991695749628042) (lf 119860928987282) (lf 3211591) (lf 983154)))) (node (node (node (lf 1204363) (lf 3288719403) (lf 1540279456911376406) (lf 3244381)) (node (lf 12013723795) (lf 35737953558553) (lf 12986944727638820388896) (lf 9664659472)) (node (lf 33537319477275) (lf 106115490054304) (lf 15906709713) (lf 704547)) (node (lf 1482921) (lf 6241787981) (lf 3490077) (lf 704579))) (node (node (lf 891803995751907463) (lf 35737416605713) (lf 119311240331416) (lf 3342697)) (node (lf 47832447000599) (lf 32439015923739) (lf 1908965) (lf 10201481240)) (node (lf 35736342749213) (lf 1679555) (lf 66528306159701) (lf 105564793733166)) (node (lf 3825606697) (lf 1704134) (lf 3309867) (lf 15033172054))) (node (node (lf 11476885643) (lf 11879653521) (lf 53332555817037) (lf 3252619)) (node (lf 84628054252200188107194376) (lf 68723839311931) (lf 1621353596925313064) (lf 15704342556)) (node (lf 53330676293657) (lf 5436416071) (lf 2072701) (lf 704566)) (node (lf 90068884478223274941366282) (lf 123709085524113) (lf 3408193) (lf 15033368672))) (node (node (lf 792721505079361672) (lf 12148170901) (lf 139103053766869) (lf 83572547584016)) (node (lf 32437539397643) (lf 139101174472885) (lf 1062978719843958954) (lf 15369224222)) (node (lf 1335331) (lf 14564270217) (lf 3260675) (lf 15369453626)) (node (lf 7315234859) (lf 7852433491) (lf 3162443) (lf 7315234859)))) (node (node (node (lf 1597587) (lf 385067) (lf 53332287348809) (lf 3440993)) (node (lf 14161436819) (lf 66524816023605) (lf 123709823844512) (lf 10939990040)) (node (lf 85837127663781805736280084) (lf 581699) (lf 15839592656) (lf 15033720928)) (node (lf 1876149) (lf 14832738507) (lf 3440927) (lf 15033172035))) (node (node (lf 84122371432583) (lf 11879702701) (lf 1558296054712647706) (lf 3211631)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 15638225095) (lf 286748)) (node (lf 53328528793625) (lf 1876169) (lf 68727597867061) (lf 119858445107246)) (node (lf 12416524455) (lf 53331750363153) (lf 3408183) (lf 933974))) (node (node (lf 24740957921293) (lf 63225878470707) (lf 68725718605853) (lf 3449251)) (node (lf 119309428072601) (lf 68723570860061) (lf 7315742819) (lf 10603487262)) (node (lf 123705863954585) (lf 5436416009) (lf 1711436585662906428) (lf 1876022)) (node (lf 102816082649227) (lf 63227757764691) (lf 3547567) (lf 933989))) (node (node (lf 936845490254913672) (lf 12685058197) (lf 1008927827197329612) (lf 10939924496)) (node (lf 50029859659787) (lf 1135012671898681516) (lf 68726792478797) (lf 138549069316126)) (node (lf 811043) (lf 12175328511995280900106) (lf 3350935) (lf 138550948364346)) (node (lf 12684992683) (lf 14564368595) (lf 3277139) (lf 12684992683)))) (node (node (node (lf 581639) (lf 96768768688294) (lf 66526426882073) (lf 3539297)) (node (lf 10182981059645553156114) (lf 66524279021593) (lf 1859683) (lf 105563317338136)) (node (lf 87971601793174) (lf 1630403) (lf 129757943038128) (lf 933923)) (node (lf 30239724199943) (lf 14027432077) (lf 3195173) (lf 15705071722))) (node (node (lf 900812294652502150) (lf 106114751783057) (lf 121510733373595) (lf 3482023)) (node (lf 87421443301523) (lf 103366643826858) (lf 15637995687) (lf 12482723868)) (node (lf 18143888220177) (lf 1026937276964864194) (lf 138554908639444) (lf 128654538260526)) (node (lf 15637815465) (lf 15101206729) (lf 3211577) (lf 15369715802))) (node (node (lf 2080514059) (lf 102816485367955) (lf 53332555702301) (lf 3219847)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 7181459499) (lf 102265185058846)) (node (lf 106113677861009) (lf 14027399367) (lf 139104597410012) (lf 16912449590)) (node (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 3260741) (lf 16913309820))) (node (node (lf 1812111379) (lf 1396146674501828646) (lf 1135030266232471756) (lf 105562780467216)) (node (lf 102815008776331) (lf 1441187618913452064) (lf 15906726093) (lf 1335350)) (node (lf 1859747) (lf 15772377291) (lf 3383707) (lf 119859653066816)) (node (lf 11879686285) (lf 16443449557) (lf 3424599) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 48934106587159) (lf 3440987)) (node (lf 10403094675) (lf 35737953558581) (lf 1585320401323098144) (lf 15369109520)) (node (lf 837756402512576650) (lf 106115557105825) (lf 9298226494919463764140) (lf 1597475)) (node (lf 1417379) (lf 5436448843) (lf 3490073) (lf 12885835840))) (node (node (lf 11208417415) (lf 35737416622125) (lf 123709622395033) (lf 3178857)) (node (lf 1237015) (lf 101716906541208) (lf 893029) (lf 123155503644696)) (node (lf 1318945) (lf 630857) (lf 1666395090623021106) (lf 16912769148)) (node (lf 1384489) (lf 13960298694) (lf 3162407) (lf 16912449603))) (node (node (lf 5033517067) (lf 11879686289) (lf 120410617757850) (lf 3539315)) (node (lf 48932092846103) (lf 35738222026805) (lf 127558517047462) (lf 14630469660)) (node (lf 53330676293661) (lf 13490512007) (lf 1693419988130267192) (lf 12885426230)) (node (lf 58827831877675) (lf 1712273) (lf 3522875) (lf 15369764960))) (node (node (lf 1215997189231296518) (lf 7852204085) (lf 123709890978005) (lf 3506557)) (node (lf 32437673631771) (lf 139101174472891) (lf 129207851638955) (lf 119857371365406)) (node (lf 1008894837821472912) (lf 15638077641) (lf 3162371) (lf 119859250413626)) (node (lf 3288703019) (lf 1744981) (lf 3260743) (lf 16912449650)))) (node (node (node (lf 1335435) (lf 3288719399) (lf 1540278906820018198) (lf 3318163)) (node (lf 14161207443) (lf 66524816023607) (lf 123709890896033) (lf 138548129792016)) (node (lf 51129505521691) (lf 106115489988768) (lf 15906709681) (lf 1335382)) (node (lf 1876137) (lf 7315529805) (lf 3522845) (lf 1597526))) (node (node (lf 40133315338247) (lf 35737416572945) (lf 123159866572952) (lf 3244397)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 1941733) (lf 10201530392)) (node (lf 53328528793629) (lf 1745091) (lf 68727329415253) (lf 11677491246)) (node (lf 7046832169) (lf 1654982) (lf 3326251) (lf 827478))) (node (node (lf 13624369291) (lf 12953460881) (lf 68725987057755) (lf 3375481)) (node (lf 119307817394327) (lf 68723570860085) (lf 1908937) (lf 933916)) (node (lf 53330676293649) (lf 7047028807) (lf 68727329235005) (lf 14630469686)) (node (lf 102816082665643) (lf 14027399313) (lf 3440961) (lf 138553498501216))) (node (node (lf 936836693155217544) (lf 16443154611) (lf 139103053766861) (lf 9663905808)) (node (lf 50031738724379) (lf 139101174472877) (lf 129758144315562) (lf 128653464518686)) (node (lf 319523) (lf 1663051) (lf 3285391) (lf 128655343566906)) (node (lf 7315267629) (lf 6241853525) (lf 3293515) (lf 7315267629)))) (node (node (node (lf 873787397950750854) (lf 385063) (lf 66526963769431) (lf 3473761)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 123709823778976) (lf 95667712540696)) (node (lf 85837127663781805736280076) (lf 614467) (lf 15839592624) (lf 1876131)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3490079) (lf 15033983072))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 1558296054712582170) (lf 3244399)) (node (lf 47830836371463) (lf 103916399648939) (lf 15638225063) (lf 1335324)) (node (lf 35736342749201) (lf 1745101) (lf 112434676543674628493180980) (lf 123156980039726)) (node (lf 15637749927) (lf 15101206733) (lf 3424567) (lf 983126))) (node (node (lf 42333143965709) (lf 63225610002451) (lf 68725987057749) (lf 3506553)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 7315742795) (lf 10940039198)) (node (lf 106113677910161) (lf 7047159881) (lf 1711436585126035516) (lf 15704342582)) (node (lf 129205167055019) (lf 63228026216531) (lf 3178821) (lf 1876082))) (node (node (lf 7674638256168252833928) (lf 16443220149) (lf 1135030266232520916) (lf 95667175669776)) (node (lf 50031738740763) (lf 1581121) (lf 68726792233005) (lf 11677319203)) (node (lf 1368227) (lf 14698520779) (lf 3449251) (lf 12885450816)) (node (lf 11611234445) (lf 14832804051) (lf 3342675) (lf 11611234445)))) (node (node (node (lf 2617434119) (lf 11812593834) (lf 66526963769429) (lf 3162467)) (node (lf 99516071190675) (lf 94298575369917379513745432) (lf 13060772240729089523746) (lf 10201096216)) (node (lf 87971601793174) (lf 1663171) (lf 64329148424243) (lf 1335410)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 3227941) (lf 933955))) (node (node (lf 2885787659) (lf 12953460911) (lf 120410684874907) (lf 3359091)) (node (lf 87421443301511) (lf 103366643826842) (lf 1859783) (lf 12885426204)) (node (lf 35736342732825) (lf 1630279) (lf 138554908639412) (lf 11677876270)) (node (lf 12416524425) (lf 1712329) (lf 3359035) (lf 128657491050586))) (node (node (lf 2080514055) (lf 102266662445218) (lf 68725987057693) (lf 3375485)) (node (lf 7969822190145161560200) (lf 68723570810909) (lf 7181262891) (lf 105563719991326)) (node (lf 123705863905425) (lf 14564270279) (lf 139104597409980) (lf 105565599039546)) (node (lf 8633913991695816810658) (lf 120410819158163) (lf 3293509) (lf 15704408170))) (node (node (lf 1812127763) (lf 1396146674501828630) (lf 1843297) (lf 13087408144)) (node (lf 120407194820747) (lf 1441187618913386528) (lf 15906726061) (lf 12482723875)) (node (lf 368681) (lf 14698504331) (lf 3244303) (lf 123158187999296)) (node (lf 15906250925) (lf 14564368533) (lf 3490135) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa3f5c3650679 0x16423f6c3af06ba 0x1fbe2e585918cd6 0xeaa3f8c0f70235) (w 0x15ec2e947f38776 0x1fd632a86528ba7 0x1fe62a387f78b9e 0x3dc3b447fb8602)) (q (w 0x1ffe32a86148ffb 0x152424588018ca6 0x201609d848a9007 0x193a403c5910c21) (w 0x19ac30848098cd6 0x16fe33585be9017 0x203e159880d8c22 0x1102404c8090b65))) (q (q (w 0xc8c274481186fa 0xcfc1d74813863e 0xeb41c987ea902b 0xeec1e0833c902f) (w 0x16662bd85988783 0xeb240cc1d70445 0x2e43f8481b8762 0xeb240fc13b103b)) (q (w 0x208e2048821867e 0x2096091808b0241 0x48a413c0f9057d 0x205c1d74829817e) (w 0x20ae1bf83ae902f 0x20b609d81370d09 0x105c3d584510d89 0x20be093848b0912)))) (q (q (q (w 0x9f2418c1590245 0xb3417d4833851e 0x7d40fc855e906b 0x20e62df85ca906f) (w 0x56c091483b855e 0x1dfc235878a907b 0x13ec28a483f8efa 0x210e27d84e89083)) (q (w 0x1262422c2a1032d 0x18e42ee4847884e 0x198c30945dd8b02 0xf0c24c48498cc2) (w 0x1e3c38780169097 0x213e2be865e909b 0x1744428c61b0c31 0xc4242ac48910a7))) (q (q (w 0xf2c24c48578496 0x16de2bb85b68797 0x173242cc8070911 0x180a42dc6610cc6) (w 0x217630886038cd6 0x170242fc5790b89 0x21862c985c18cc6 0x5a42fc85f0c11)) (q (w 0x197a388c7930e22 0x215417f47938c06 0x1c9c3d4801690ab 0x1de438280168f53) (w 0x1c543cb80168e0b 0x1d8c38080168e2b 0xca42ee809a8e03 0x17761de833c8137))))) (q (q (q (q (w 0x1264431c47308e2 0x11a42ee4865892a 0x11cc1db84968bbb 0x21942138425067a) (w 0x11cc238833c90cf 0x158c0ff830e90d3 0xa8c422486b85de 0x11bc1bb8444908b)) (q (w 0x21be42982fe90db 0xcf2438c1530241 0x5408343b7876e 0x1c5c00b48738022) (w 0xc7c19084408e2f 0x21de33585b290eb 0x172a43cc7f70a91 0x21f6140887b90ee))) (q (q (w 0xa0443fc5790b71 0x12c42ae48818b2e 0x19542fe4883895e 0x1034443c595110b) (w 0x17e633585f89113 0x16dc2ca488b8c9e 0x223e04580c2911b 0x1bf63a586fd002d)) (q (w 0x22461778231061d 0x1dec3a6828f0f6d 0x2256237833c9127 0x1d443a684170eb5) (w 0x22662fc8610912f 0x165a330c6630cc1 0xa3c3e645798af2 0x4822cbc7510efe)))) (q (q (q (w 0x1c9c422489b81fa 0x227617282e70fba 0x168412d856f0b61 0x1ec438781968adf) (w 0x227e2eb83288e1f 0x22860bc817b0579 0x228e25784b10abd 0x65a422c8a1108a)) (q (w 0x2114393c7dd0e4e 0x1692450c2a10546 0x11122bac1830aea 0x23c22145a586fe) (w 0x229e05e811e914b 0xb9c15f48a981f2 0x22b608081249157 0xc2a457c0fd0249))) (q (q (w 0x17042da48b1847e 0x22d607d80169167 0x17ec45bc6630c09 0x1bd245dc4351173) (w 0x10d245ec6ed10c6 0x8fc3a148bf87ae 0xbbc122830e9183 0xc7c1ca833c9187)) (q (w 0x1102462c497074e 0xb2c36948c786fe 0xb2c3b848c9859a 0xb743a148cb8d9e) (w 0xb743f148cd8d72 0x1cc400b48cf8d9a 0x3a43dd46f98df2 0x75410f48d18d92)))))) (q (q (q (q (q (w 0xd941b5851a91a7 0x1ccc20b874091ab 0x236628487c891af 0x11543dd48db8e6e) (w 0xeb246ec6c90f9e 0x64415348df8696 0x8ac18048e18316 0x23961d2851491c7)) (q (w 0x170c321c6550c85 0x19ae335863e91cf 0x146c28b839b0a0d 0xa92474c18f0382) (w 0x942152c18b0322 0x216c17e48eb8372 0x1552477c55511db 0x198c2da48f190b6))) (q (q (w 0x213c31f48f38c82 0x1236400848c909f 0xcb4197847d10e9 0x23de13882f291eb) (w 0x194c2aa85770cc9 0x194e25785068aef 0x23e61348271057d 0x205247dc1cf043d)) (q (w 0x196c2b348fd86de 0x2406296854891ff 0x1bca481c4230a91 0x198c32049058a56) (w 0x241e335864e8c83 0x1eda484c2250a31 0x242e3da87b90a56 0x15f62be863f0a45)))) (q (q (q (w 0x24362e5863f84a6 0x1e12487c36d0075 0x1bd2488c7e1051e 0x159c0014905920a) (w 0x9543f245678ad2 0x15a614082830526 0x492489c0290759 0x1492452c0fb114a)) (q (w 0x22cc14149158a56 0x20242a54917855e 0x7cc0f149198502 0x239647284c69237) (w 0x2476111891b0441 0x88a23ec3f708f9 0x247648e817702f2 0x247e146828f0d5d))) (q (q (w 0x1d02490c8390565 0x1cb20e4c7730392 0x110a491c729051e 0xefc19e49258202) (w 0x15ee2bd85c6924f 0x240a2e3c52b0aa9 0x108c24689038526 0x24a60538124891b)) (q (w 0x13c2495c5bf0cbd 0x1a9a496c04d009e 0x1f342cb829302a6 0x24c61be83ae925f) (w 0x152a499c28f0601 0x13ec27549359002 0x6640e18222926f 0x158c20084749273))))) (q (q (q (q (w 0x24f60eb821e9277 0x158249dc93b0abd 0x157249fc529058a 0x23c092494189f6) (w 0x251614786de9287 0x251e3bc828f0f49 0x4824a4c2550a4d 0x11b444a494b809a)) (q (w 0x15024a6c441112b 0x21ec13f494f87fa 0x184342495185fa 0x2556294856092a7) (w 0x40c22149578892 0x22ce45982ae92b3 0x7fc10f45698ad2 0x7ec10f495b83f2))) (q (q (w 0x87a4afc1f512bb 0x13411149618366 0xac24b2c91d12c7 0x54c351496784aa) (w 0xeb24b4c8930526 0x8e4110496b877e 0x25b626785148473 0x158a4b7c4f30a29)) (q (w 0xc8422349718802 0x196c2f94973863e 0xf6c4bac5d70be7 0x14a42a449778652) (w 0x17b632d85ec92f3 0x22d63e187a51169 0x12642eec4670bb9 0xf0c249497b892a)))) (q (q (q (w 0x25fe173856092fb 0x1e224c0c1990501 0xd141d649838526 0x261e0138124930b) (w 0xcf24c4c43f0249 0xb5435f498b88d2 0x263e4a5821e931b 0x87a4c8c3fb0679)) (q (w 0xf0c28c4993809a 0x24262798908932b 0x15224c5c4671315 0x13c1d54997883a) (w 0x266e0ec82229333 0xeda4cec35f0759 0xf0c1d343b7877a 0x1a8434a8016877b))) (q (q (w 0xc44138830e8d2b 0xc47f85d68d43 0x61400b48ff8652 0xc340dc82a6830b) (w 0x3fc090499f861e 0x12641cc84949343 0x484045883c9347 0x125c1b28494907b)) (q (w 0x269e1fe855c934b 0x26a63d580ef0d89 0x121a4d5c1590241 0xcdc23c49ad90de) (w 0x554454447788ee 0x26be1be83a688f3 0x19e24d8c46b0ac1 0x26d639489b380c2))))))) (q (q (q (q (q (q (w 0x121a2b7c56f0305 0xe5422149b7900e 0x2ac08d49b9888e 0x26f633185929377) (w 0xa76018829d0195 0xbf24dfc2030ab9 0x21e417e49c185ba 0x141e1cf850690f3)) (q (w 0x145a4e1c101057d 0xd8c01e49c58496 0x122a012c1bf004a 0x272620689c79132) (w 0xcf2302c9bd0c09 0x146a4dec427084a 0x152c4e5c2250992 0x141a4e6c29b0602))) (q (q (w 0x273e28d851503fe 0x274613782770579 0x46a4e9c8070915 0x106444449d581ce) (w 0x88a4ebc9bb0156 0xdbc1d5496192c2 0x10d442e848693b3 0x6fe0df803a93b7)) (q (w 0xdd42b985c90be1 0x54409149dd8006 0x2786127831093bf 0x9fa43fc87f0bfd) (w 0x223413f49e384a6 0x121a4f2c11b111b 0x46a2fec5fd0ffe 0x222408d47ff93a6)))) (q (q (q (w 0x1ae24e9c0b91113 0x92418849e78282 0x4760a9811c93d3 0xca24f5c4510d71) (w 0x34403645e18bc2 0x16ce40585b293db 0x219a405c85b0aad 0xf0c1d5485b82c2)) (q (w 0x17fe30d85fe93df 0x27024f8c15f0931 0x4824f9c61d0ba6 0x17542dd49f5824e) (w 0x27de1e183ac8b77 0x27e619f83b1074d 0x48a4fdc2d50561 0x70418849fd82ae))) (q (q (w 0x155a4ffc24b0a36 0x186630c861b0cce 0x1caa500c85d0911 0x2e408d4a038582) (w 0x187c32d85d6940b 0x221420545d78652 0xca2504c615140f 0xe041d545db8bb6)) (q (w 0xa4c0b086969417 0x48a506c7291246 0x22642414a0f82a6 0x177c1944a11881a) (w 0x268e0ad89a28bbf 0xbf2509c8010a89 0x51c35c4a159246 0x25d64ba8328942f))))) (q (q (q (q (w 0x186c3044a1987ba 0x286e09086d88c13 0x9fa50ec105088d 0x28543964a1f8172) (w 0x27ce4f98486942b 0x1262510c2c50615 0x2042511c49707f6 0x13242a24a2588ce)) (q (w 0x28a61d8848a944f 0x14f20d2c1770349 0xc841f0453d8962 0x1506258854087c3) (w 0x982250c17d0941 0x5e40ee426182f6 0x77e0bc81de83bb 0x7820f1c17903c5))) (q (q (w 0xc841f141e182f2 0xf9619083e487c7 0x97a29fc4b10a7d 0x5e40f2425f82f6) (w 0xe1618f838483cb 0x246a4a7c4b1129d 0x5c40e6491b82f2 0x133625284cc839b)) (q (w 0xdd229bc4a90a6d 0x12a429c4375862e 0x96e0b9825a8a73 0x13e20b9c17304b1) (w 0xc641ee4259894e 0xf6e18c83da87bb 0xd0a0cfc16f033d 0x5d424f4343862a)))) (q (q (q (w 0x127e44e88a082eb 0x1eda27cc6e31179 0x1c8c45a489d92d2 0x22d618b89dc9143) (w 0xa2b8c5710005 0x15ac00145738ae6 0xe2b680028ad7 0x60a2b6c59b0305)) (q (w 0x167c0c1459b8b3a 0x167e2d081828b3b 0xca20c1c5a30305 0x17ac1ad43298bb2) (w 0x168631b850a86b7 0x142a2d1c6350a15 0x198c2c5450b8c76 0x161632a85848b17))) (q (q (w 0x161a1adc63d06b5 0x186c2c645878c36 0x16262ea85888b1b 0x187a2c7c5d50b1d) (w 0x196c2f145d58cb6 0x169e32d85a68bb3 0xca22cdc65d0b35 0x193431043298cba)) (q (w 0x15ae326856a8bc7 0x176a2cec64d0b39 0x18e42f345db8c9a 0xe31c80028bcf) (w 0x17ba2cfc6390b3d 0x183c2b845eb8c1e 0x177e30785de8ae3 0x16ba2c1c5c90b05)))))) (q (q (q (q (q (w 0x17242b945af8b92 0x5de0bb80168ae7 0x5a0c4c189002d 0x5b400b417d82fa) (w 0x5e60bc801682db 0x5a0bdc17b002d 0x1c2400b4187830e 0x17be36b80168b93)) (q (w 0x5a307c71f002d 0x1c8c00b461b8d6e 0x188638d80168c3f 0x65a00bc675002d) (w 0x3c0cb40098012 0x4e0098196801f 0x5d20cbc70b032d 0x1c5a0bac4a30636))) (q (q (w 0x12ac25046358f32 0x5f6191817c8943 0x17220b6c70702d9 0x1e640cb45c98626) (w 0x17be37185ee832f 0x186a307c7a10c1d 0x1e9430f461b8d86 0x18863ce86208c3f)) (q (w 0x211200bc67f002d 0x4d44eb463785ce 0x18ee19f83a68c73 0x5ea31ec0ef13f5) (w 0xbf2326c00f0012 0x1340f046558596 0xafc0fa81e08cb7 0x222c205465d8586)))) (q (q (q (w 0x283405c86638a92 0xddc1d546758e52 0x1ade0748a048cff 0x145428d81ff0ca5) (w 0xb6e16d85748daf 0x1c1e2ab8793086d 0x1892384c3950755 0x1fdc2a5470b8ae6)) (q (w 0x145411284c90602 0x2437c47178a32 0x91438dc00f0026 0xc3418782a30542) (w 0x1c085471f8e76 0x1e6607489ba8e47 0x49c0b086970d72 0x165420e8a06908b))) (q (q (w 0x25a61738562917b 0x15424ebc2851441 0x1e4c21a49dd89e6 0x10d445c840a93f7) (w 0x281e1eb841d0156 0x10d407080e91435 0x19d250dc65f0c06 0x58436c8697083a)) (q (w 0x23c44e0467582b6 0x19d439688cd1443 0x1ccc506812707ae 0x1cd435c84491446) (w 0x11c43a1852b08ce 0x198e05686628ceb 0x1c7c1428697083a 0x286c2aa4a2b861a))))) (q (q (q (q (w 0xf5c2958a2b058a 0x23340a18a209437 0x1ca450d872d1246 0x123c1e886770e66) (w 0x14ac39a86b90892 0x11c43a086750e86 0x1cc439d833d08ce 0x181421a44718e7e)) (q (w 0x1a5c07489bb0ceb 0x49c0ad81610db2 0x3bc4fd85549437 0x147c21a49fb85aa) (w 0xbf2510c5550c7a 0x9544f247ef8fde 0x22f605588bc9457 0x56c36c83d7108a))) (q (q (w 0x102a422c1610d2e 0xa4c3314a2d815a 0x15de2bb85488cc7 0x25f2517c5df0c55) (w 0xf0c5114a3188e2 0x28ce398873b067a 0x193c17e893f0a91 0x24fe30085f90ba6)) (q (w 0x28d612c85df0c61 0x28de2cd86290999 0x23c2385c70b02e9 0x1ca2478c9c108aa) (w 0x208a51cc52b0cc6 0xa6c51c8743127e 0x1a5c1eb88450e5a 0x104421284910e66)))) (q (q (q (w 0xcf451981271462 0x1d0423887310e76 0x205420444918e7e 0x208e21f83aa902b) (w 0x24fe13f851f0a91 0x372506c729141a 0x28342054a338076 0x16542db88850fea)) (q (w 0x56c36c80ab1376 0x172c4e64a0d824e 0x28e62ca85910fea 0x1b6407d88df0df1) (w 0x28343968a391376 0x13c1e18497024e 0x1104221869701c2 0x10441fa84250e66))) (q (q (w 0xcf424887351462 0x1d0423887310e76 0x11544fd44718e7e 0x3fc07d86f88923) (w 0x914172830e93f7 0x28c627f8516941b 0x288622a80ef1441 0x28e607484550869)) (q (w 0x150251dc2770ac5 0x132428a4a3d84ee 0x157451e8562947f 0x1c6e39d871a947b) (w 0x1332520c1471359 0xa8c38d4a438362 0x269a522c2ed0622 0x291e51e89a787f6)))))))) (q (q (q (q (q (q (q (w 0x25ba317c62f04b1 0x29262a285510992 0x1c6a525c24f061d 0x1452526c2a30542) (w 0x145a1b0c36106ba 0xc021b3c51906ce 0x99c29b4a4f844a 0x1c7a528c5450a96)) (q (w 0x1cb433b824f148a 0x1a5c0938147028a 0x290c2a44a4593ce 0xca43148a438a8a) (w 0xbb4124871a8c53 0x21ac186831114a7 0x51c0a2872d0cee 0x18342324a55824e))) (q (q (w 0x9ec39444658bb6 0x2141ed45db8a4a 0x13a2306c5230a42 0x1a5a52bc4fd06f6) (w 0x50452a872d149a 0xc9c5214a4d828e 0x176e2ed840a9487 0x29562aa8849090d)) (q (w 0x296617e8853090d 0xafa306c9750c19 0xb9c1604975887a 0x2976504848694b7) (w 0x98252fc2cb1481 0x298e1608a6184d6 0x216408d4a658586 0xd941b5884090b3)))) (q (q (q (w 0x111404983e294cf 0x29ae1db849694d3 0xb02536c0ab0819 0x1b5a537c2e503a6) (w 0x2922538c331099e 0x732524c6610fea 0x1ca2d5c59d0b56 0x18642444a738402)) (q (w 0x29d622f82d50c33 0x29340a3886b0e59 0x29de27e84e8949b 0x1fae1fd83990fd5) (w 0x110253cc4fd0a29 0xb3417e4a6994d2 0x29f616682fe94f7 0x29fe28082eb0ac5))) (q (q (w 0x982540c2e90ac1 0x2a0e15e82c10122 0x2a1609a80ab1391 0x942543c4c91081) (w 0xcdc2384a8983e6 0x217421b4a8b8666 0x29e61db8a78951b 0x46a547c8530915)) (q (w 0x21442454a918152 0x2a561cc833c9527 0x120c2a883b112dd 0x25be22786110cbe) (w 0x157a54bc3990a31 0xb941854a998a0a 0x18ee1b7863a9537 0x10ca510c2d51441))))) (q (q (q (q (w 0x17e430184090c76 0x2a761be83aa8c77 0x204254fc3970755 0x1fac19e8aa187ea) (w 0x2a8e1be83ab06ca 0xd0a552c37714d1 0x15cc45a85e9064e 0x10d4010804500fe)) (q (w 0xc9e20584090866 0xdd22f4c36f075d 0x20422f6c89f0bda 0x28b21fcc40107f2) (w 0xcdc5524a2d8832 0x1ae40a28676954f 0x102401083429553 0xf5c1934aab8816))) (q (q (w 0x25be513896e864f 0x29263098a490c29 0x13ec53389a70851 0x25be327896e955b) (w 0xe9a550c3fb1541 0xf4c40a4aaf868a 0xde453b48159022 0x2044411844494ef)) (q (w 0x2a7439a4ab186fa 0x20561be88149567 0x121a55ac8fd0865 0xbb438d48019002) (w 0xc341218a52956f 0xbbc55b4a538622 0x2ae61998474956f 0x294a4eec9dd0e85)))) (q (q (q (w 0x51435c4a5382ba 0x2af628f827e9577 0x16ec0568293145a 0x2afe30885f90c3a) (w 0x1452560c3d70c75 0xec4264884113ba 0x193c32f84830a8a 0x15d428549dd8c22)) (q (w 0x15442aa81f104ca 0x198426986f70e72 0x15242a281b10c26 0x2502561c6150fea) (w 0x1cd2562c89507f2 0xefc19e8ac5064e 0x2b0c3a188410772 0x18543fa85450992))) (q (q (w 0x1bdc397873b0e62 0x277430185f909a6 0x2b045594ac38e7e 0x277456184830762) (w 0x134c19349dd8e7e 0x2252559c6030bf2 0x2acc39a837d0fda 0x1cbc39d87310c22)) (q (w 0x1ae2559c73f0dee 0x14640fd8a45948a 0x2acc24384830762 0x1d0c27d89410abe) (w 0x1d044ee85290a56 0x1cdc46b87330e7e 0x9ec1a78a1093bb 0xf9c29186290e52)))))) (q (q (q (q (q (w 0x152419e84d509ea 0xee41df85510a8a 0x19ac33087f50762 0x184430986151492) (w 0x1cbc39c873b0e62 0x12e41d644f58a56 0x13cc559c5151493 0x273c5534ac38aa2)) (q (w 0x1fd42a284c90dae 0x14ac39d8ac30cca 0x25ba553c73f0e86 0x2a9c39a83d70c76) (w 0x14ac27a84830762 0x1cfc399873d0e86 0x39c0708a0289eb 0x1ae436c80b90236))) (q (q (w 0x78455b871f02a6 0x146c1bf85050496 0x27ea501c3ab0a2a 0x281436c81531052) (w 0xefc44a844301c2 0x2a9e39d87311406 0xf4c1eb87351576 0x1a5c52986770bb6)) (q (w 0x240c26482851246 0x18742cc85450a92 0x18543fa866b0bf2 0x152a2edc6110e52) (w 0x159c13d889f069e 0x136c1b883730a4e 0x102c21980210166 0x1582010c3d70812)))) (q (q (q (w 0x133c2688895156e 0x1b6213dc73b0e62 0x102c05380b9141e 0x248c13d8aa707a6) (w 0x280c396427b8e52 0xdc628d82250602 0xf4c33bc4dd0a4d 0x1cac12a8aa7055e)) (q (w 0xb1417e872d05ce 0xdc41df88950ac2 0x1cc413d854b0992 0x9ee39e87290e76) (w 0xc341b8c9ff156d 0x2912491c2851246 0x152c26485150a0a 0x2aa2491c1271246))) (q (q (w 0x1cd413d8923078e 0x14b455f86970042 0x1fd439485db0a52 0x15ec2fc86030cd6) (w 0x184430a85d30b32 0x1bdc39787390c3a 0xdc438f40218e7a 0x9ec50b872c84f7)) (q (w 0x49c4f383b10d2e 0x13d401084870906 0x1ccc3a0873f13ba 0x2642010c73711ae) (w 0xde43f9427b872a 0x13d61cb851486e3 0x249a37bc379074d 0x269c19e471f8772))))) (q (q (q (q (w 0x10a23f9c4fb14ce 0x482491c331066e 0x1b5a493c3af009e 0x13444e244f589ea) (w 0x279e1e383ac93bb 0x280e16282e71429 0xc9e2fc8603064d 0x5ca507c4870c22)) (q (w 0x177c32441738b62 0x285e20b848a942b 0x206e245833f1035 0xd2c1d74a45881a) (w 0x18442fc881494a7 0x2ac41d887370916 0x77240ac0210892 0x2a9e27484f109fe))) (q (q (w 0x1cdc010845f0d71 0x15141a986289553 0x18a6308864f0916 0x1d0a558c3df0885) (w 0x9544a84aa99552 0xe040ee4ab7859a 0x1cd255dc4e909d6 0x27ae010873713d6)) (q (w 0x28f2509ca130915 0x205251ec3370a06 0x1ccc4f5873711ae 0x280c158872a902b) (w 0x14a428f8561058a 0x1844245838d0c52 0x164c2c885c10b96 0xf5439b872f0e72)))) (q (q (q (w 0x110c070873f0e66 0x27ac010844907a6 0x176a1eac7411552 0x15ec15882c512aa) (w 0x9541d8848b0c3a 0x4041a5872b075a 0xf5450286d913f6 0x1ccc39b87410e52)) (q (w 0x110c070873f102a 0x27ac010844907a6 0x19dc15743d59552 0xb14501872b04aa) (w 0x19de29485610e52 0x28f419e83e70c52 0x1854245838d0e82 0x17e42e9857b0c82))) (q (q (w 0x102430085fb110a 0x1cec1d6833f068a 0x112439b872f0e72 0x1cc43998aa90042) (w 0xf5439f88150e7a 0x1d0433b85da8c53 0x18442e9857b0cd6 0x18a41d8848b0c3a)) (q (w 0x2aa401084490e6e 0x1cfc40a873d0e66 0xf5639b88d707aa 0x11022edc39b0679) (w 0x18a61bb886d1046 0x102a33bc4d50aa5 0xf5c20446d987ae 0x1ae40938a4c8e57))))))) (q (q (q (q (q (q (w 0xf5401084490e6e 0x267423840219552 0x1cde295887887ab 0x1ce621988b9081d) (w 0x125c384c70908f5 0x1cec0108a8b076e 0x24242ab473d8e62 0x172c32f88cd05fe)) (q (w 0xf5c50d863b0e5a 0x2a2c1db84110e66 0x1154398873b0042 0x49c35c87430e6a) (w 0x217c159463b8e7a 0x18ec38484928d73 0x1cc439d8a8b076e 0x26bc36b463b8042))) (q (q (w 0xedc238836b06be 0x19fc398873b1516 0x1cec0108a8b076e 0x2a7233fc63b0e62) (w 0x1cc439d8a8b076e 0x124c234847114e2 0x2a2c1db863b0cfe 0x1cfc398873b0042)) (q (w 0x19fe2348a688c77 0x6440fd85410ac9 0x10b4422815f04a2 0x146428a81bd0e66) (w 0x11c44348503092e 0x1cc439d8a8b076e 0x1cfc3a080210c76 0x8454583b7133a)))) (q (q (q (w 0x11c639a87310e76 0x124c384c98510d1 0x1cec54583b708e2 0x11c6010863b0e62) (w 0x11ac249862907a9 0x2a2c1db863b08e2 0x8601087310e76 0xf5619e839f0a29)) (q (w 0x2952238c46b12f9 0x10d2314c45f028a 0xdf4529463b81de 0x1cc622886ba8e5b) (w 0xf7239dc45f13e5 0x117c4d645f58bea 0xa6c3ad473d85ba 0x1d0e0eb82c28e83))) (q (q (w 0x88240ac04d02f1 0xb542ab4823847a 0x23360e1821e908b 0x202c53e48d78566) (w 0x24260ed82c29017 0x29624aac4190e99 0x15ca4f5c4230536 0x1552078c0f101e6)) (q (w 0x3ce16b82fd04ce 0x99e11382290ad9 0x60a4f9c45114bd 0x1b6a4fdc2270452) (w 0x122c40281270246 0x286e13582c29407 0x51c4374a4d8582 0x1aec3a28a030596))))) (q (q (q (q (w 0x225c37e81030116 0x87c11282230346 0xeb41d8875106fe 0x13ac28883ac90df) (w 0x1d7416e86ba9407 0x29605280dd134e 0x1d54009800f0df9 0x1d1452f86ba94ab)) (q (w 0x21bc22182c10892 0x102c1e983d70e9e 0xcf401d80a5014e 0xebc1dc83bf0d32) (w 0xbfc142829b058a 0x18442e985f90602 0xec4288848b0c3a 0x1d3411287550e96))) (q (q (w 0x1d1c1208679029e 0x8d452a8751047e 0x29610f82230366 0x205a437c52b0a41) (w 0xd7c19987550e96 0x297e22889da902f 0x86a534c00914a9 0x90410f4a8b8976)) (q (w 0x2afe0eb82c09553 0x1d34295832712dd 0x25043ae875b089e 0x1d6426986fb0e92) (w 0x1d443f58411064f 0x2a843a783fd0786 0xeb44b7c3b9067a 0x2b0e3a58755102e)))) (q (q (q (w 0x35a563c7f30eb9 0x295413882ed02d2 0x6840d180a70076 0x12841eb84c70816) (w 0x1414217874d0eb2 0x1fac4d385610a1a 0xff41ff85090e52 0x1d5440b83b9067a)) (q (w 0x18442fc81190e96 0xf1c33c81390916 0xec41e187510822 0x2b265618757075a) (w 0x88226fc4df0569 0x13542904acb8a26 0x1d6429583d70aa2 0x1d74227875b0e9a))) (q (q (w 0x184c33586611592 0x104409c848b0c22 0x19e41e187510762 0x2b0c3ab83ad078e) (w 0x2b2611f816a89ab 0x484092821f019e 0xebc1c2804f00a2 0x1ca421884d50db6)) (q (w 0xee41e183c70a12 0x33e1d68ac30eae 0x135607d80bd0249 0x145a565c4bb1595) (w 0x40c10c81e312b6 0x131c0d186fd014a 0x110c3ac84a11596 0xf0c28487290822)))))) (q (q (q (q (q (w 0xfd4067874f0eb6 0x1d5c40b83b9067a 0x1d541d687eb1586 0x33c3a7882b0e96) (w 0xcf41fa88c6814b 0xeac3f588170772 0xf82067c74b0eaa 0x1314111482b87ea)) (q (w 0x14442628220918f 0x1cac3ac4ac3934e 0x113c24186110bf2 0xcfc2088ac30eba) (w 0x1d3c3a683b1014a 0xee419e83c30ea2 0xeac3a58755102e 0x9ac2b040cf819e))) (q (q (w 0x14446380a49587 0x282c3ab40cf819e 0x25bc06787290a12 0x33c39485090eae) (w 0x33e40b87550e96 0x1d42241c44f0905 0xec4241896f8786 0x1452241c6110822)) (q (w 0x29dc1dc84fd096a 0x22644024acd814a 0xf5c51c86ba900b 0x1d3439585fb116e) (w 0x29419f87590822 0x2b3419e8aa10e9e 0x2b1c3a58755102e 0x2b1e3a58755159a)))) (q (q (q (w 0x1d1a417c82f0ea1 0x56c0938699139a 0x1d6c3a88497137a 0xff41fd83270906) (w 0x17e432786010ba6 0x2b1c36d874d0e56 0x205c19e8aa10e9e 0x29419f87590822)) (q (w 0x1d5456687f30eba 0x29b434c43278e96 0x1d543a589bd0e9a 0x120e052833f0822) (w 0x42a536c23f0441 0x19fc19e4aa183ae 0x120c44389ba8cff 0x49c07080fb0db6))) (q (q (w 0xfd434c84970886 0x1d2c19e89bd07f6 0x1bf43a688170eaa 0xf0c06780a50696) (w 0xcdc1bb867e8907 0x205c3aa874b0906 0x19fe25c86d68907 0x2b1e25e850f0439)) (q (w 0x5a401d827101ad 0x8ec11f824114aa 0x14140f18ac70a36 0x1a6433f89a70ac2) (w 0x3ec44786db0c72 0x1ca419f844301c2 0xd2c37e874d0a12 0x1d4406783270eae))))) (q (q (q (q (w 0xffc05283a50906 0xddc19e83f507fa 0x25643a58755102e 0x1d2c1bb833d07ea) (w 0xd2c37e88170eaa 0x11021ffc0cf014a 0xffc220c4450126 0x33c052834b0dfa)) (q (w 0xffc1fd842887ff 0x1d721ffc8170906 0x12e428a44298ac6 0xeaa241c0a5153e) (w 0xffc0678639870a 0x1aea067c483064e 0x17e4308848b028a 0x1d4433c87590e56))) (q (q (w 0x10441d883c3078e 0x1d3c052874d067e 0x882052c0cf07fe 0x112424340cf8482) (w 0xffe1c98384864f 0x120e243885d0865 0x19fe21c88b90811 0x205e07e80f90df9)) (q (w 0x10ae2158333085d 0x29a2217ca1514a1 0xf1424b485d8eaa 0x29461518310942b) (w 0xa841864a558492 0x2a7e01480c094d3 0x86a563c1570621 0x24415e4acd8342)))) (q (q (q (w 0x7ec28c4acf8582 0xa84151885c95a3 0x2b561a2833c95a7 0x87256bc1450d65) (w 0x110a56cc199044a 0xb743594adb912a 0x2b7e12a852295bb 0xbfa570c26f04c1)) (q (w 0x9ac17a4ae39242 0xc02573c1fb15cb 0x2340bd4ae990fa 0x11141fb8a9495d7) (w 0xffc1d64a95888e 0x75453243ff875e 0x5e40bb822295db 0xc7418f83ae95df))) (q (q (w 0x2ba61468ae895e3 0x23da579c3c70d05 0x50c17f4af589fe 0xd7454a4af78596) (w 0x149257cc3af0756 0x95413e4afb84aa 0x2a6e1228a9a95fb 0x2bfe2e5887704f9)) (q (w 0x11124a1c0fb1285 0x287650e83e307ee 0x2c06002800d0181 0x25aa1f1c3f707c5) (w 0x2e42054347868e 0x1b7c09c867c87ef 0x117c243496b8efe 0x2c1627f84ea9607))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c00780090c1d 0x8dc1188008960f 0x3c00487009613 0x40416147018eda) (w 0x229e07d88a69617 0x240bc81770435 0x276a586c197001e 0x4c38049db87ae)) (q (w 0x112422a84288e03 0x2c360098b0c8853 0x3c2f74b0f92be 0x1bb400986ed0012) (w 0x157c20085409623 0x1c1258ac5631627 0x7540048b178026 0x2c5a58cc783039e))) (q (q (w 0x2c5e3c18009001e 0x145c28d839b0ca5 0x2f407c81248737 0x124629584909637) (w 0x1c1258ec8010a91 0xb0258fc0f901fa 0x2542234b2192be 0x2c9613882bc9647)) (q (w 0xbac2808b1314fd 0x29fe1758a828a03 0x2c822a0c9710a81 0x6d41104971839e) (w 0x9a45924b138372 0x15062a0853e9643 0x2c9622784510da5 0x1da407e80f90e29)))) (q (q (q (w 0x2ca60aa8122964f 0x1a92595c4490925 0x1af2596c7c30846 0x145a597c76908a2) (w 0x4041604b3189f6 0x23e413082be9667 0x1b1c22f87c4966b 0x14ac3454b25964a)) (q (w 0x17f436c4b378d1e 0x169e2d386268bfb 0x1b403a839d00b5 0x2ce613682bc873b) (w 0x13c259dc1a30445 0x9c40c4b3d83ae 0x11ea5a0c123167f 0x237223dc3310666))) (q (q (w 0x11ec4d248dd964a 0x2d0e0d18220934b 0xcf257fcaff05f5 0x8825a2c3c9079a) (w 0x225423a4b47804e 0x2d26200839910d2 0x29c25a5c2e70615 0xede199832b076e)) (q (w 0x28ee27d8a3b1281 0x29c62af8b490ac5 0x87a10ec4b70439 0x196c47c4b4983ea) (w 0x2d3e27d855e969b 0x1b9a5a8c5090ddd 0x10743314b53889e 0xeaa5aac6930cc7))))) (q (q (q (q (w 0x107434d4b57878a 0x107434c4b598ee6 0x10743534b5b8eb6 0x10643e64b5d882e) (w 0x1a8a5afcb5d0d5e 0x5da5b0c7ad0846 0x1eda5b1c0fb01fe 0x1f2a5b2cb5f16c2)) (q (w 0x87a5b3c6ad0832 0x26f41e541d183a2 0x91458843cb8662 0x6dc1104b698496) (w 0xe143f641b7837a 0x4a45484b6b8662 0x2db657881769523 0xafc16081d515d5))) (q (q (w 0x17c62d785f096df 0x20b4338814f0dd1 0x90c124885c905b 0x2dce4da86da96e3) (w 0x21525bac53b0679 0x1bf242ac2cb028e 0x12825bbc0bd017e 0x12bc28344a18646)) (q (w 0x20b6416896a8a0f 0x2d824b5c15d14a9 0xc7c13d4a5596ba 0x1936009864c84f7) (w 0x1e625aec0bf13bd 0xd944ce47998252 0x14060c8850086cb 0x17b24cec4191509)))) (q (q (q (w 0x25cc54a45ed862e 0x1cf60a3873c950b 0x2bb2326c1970c99 0x5344f54a95801a) (w 0x15ac2bf806693d7 0x13c21e838480cf 0x15fe3b687008ad7 0x48a380c2dd11dd)) (q (w 0x3bc4ed4aed804e 0x143914b6188a2 0x2de61be8af88e47 0x78a5bdc8e10615) (w 0x2df6272805103f2 0x145a5bfc1e3043d 0x19fa5c0c4ad095e 0x19fe1d5833f06de))) (q (q (w 0xa7a5c1c1410d7d 0x125a14fc59b0b7a 0x257c187459b84f6 0x2d8e5b181208b7b) (w 0x2c3e18787c7161d 0x24725c2c2ed1621 0xb542e34b8786fa 0x2e2e1be87ec9713)) (q (w 0x2e36007801315dd 0x8c411b81971612 0x3c009861e9613 0x1eb25c7c7db0012) (w 0x2e463e587bb0db2 0x2e4e3da852b0f71 0x152a5cac23f1279 0x22c08448019002)))))) (q (q (q (q (q (w 0x28e43c98554972f 0xf1c1e181668f27 0xe861d0805a9473 0x2e6611084bd0759) (w 0x2e6e17282e31619 0xafa5cec08b057d 0x13ec4b44b9f8cb6 0x14142a08a989743)) (q (w 0x3a422a8a069533 0x1f5c29587dc9747 0x14ac58347dd8fb6 0x3c009861f0f52) (w 0x5f23d4c7dd0012 0x12ac004800f0026 0x5de00981768fbb 0x2e9636784550f81))) (q (q (w 0x1d645d3c52b0eb5 0xb0402781089753 0x2d6c3a64bab959e 0x40c59182be975b) (w 0x39407185729647 0x114029811681cb 0xb8c1248b10975f 0x2ec6186831105ca)) (q (w 0x19c2261c4c3075d 0x1b7c09381451762 0x107436c4bb1828e 0x2ed621e8baa9767) (w 0x171a5dbc84f0b8d 0x146a424c4871092 0x8dc5664bb98786 0x2ec415186929777)))) (q (q (q (w 0xb8c58886b30282 0xec430c4bb185ca 0x134428b851b09e6 0xb145d886198496) (w 0x117c17282e31622 0x1acc17386f50dd2 0x107405689189763 0x95413f49198526)) (q (w 0x2efe17482be977b 0x1aa400780130d29 0x1582354c6a90012 0x2431049bf937e) (w 0x2f063e98013001e 0x2f0e009800902f1 0x1be637c85090c41 0x2f025e2c0e70d8d))) (q (q (w 0x190c2ca4bc78a12 0x2f1607b8bc49793 0x157a5e5c2e70579 0x2e045864bcd85ce) (w 0x6640e1821a979f 0x1b6444c848497a3 0x1a8a242c0ad0832 0x1c6a5e9c0b90152)) (q (w 0x2438a471b978e 0x5a5e3c00f0026 0x19b25eac61b028a 0x2dfa5ebc1450282) (w 0x3dc3594b7f800a 0x3a435e4bd981de 0x1a64055874c97b7 0x4d43424bdd97a6))))) (q (q (q (q (w 0x3c00b41318262 0x2f1e3e38bc697bf 0x2dca583c013160d 0x18436e4be182b6) (w 0x1843784be38cf6 0x146a5f3c68b17cb 0x2e41404be9878e 0x2fb60738a9097d7)) (q (w 0x25825f7c157061d 0x2fc0924bf183ae 0xac402181cc97e7 0xff429e4bf5855e) (w 0x2bee1eb8afa87fb 0x2fde29e871f1081 0xcf453b84b50ded 0x1c7c5fb84fb12da))) (q (q (w 0x2f409146f78a7a 0x2fe611e830e97ef 0x1e4e16e84550f25 0x211a5fdc243061d) (w 0x1ae421b484782aa 0x1d345ee8a2a8d73 0x2ff610f80209457 0x4825ffc9610041)) (q (w 0x1843724c0182b6 0xec454e4c038d02 0xb5e16b82da980b 0xb6e22d84570bc1) (w 0x7c5fa817f033d 0x21dc5de825515fa 0x7c0cf44578b7e 0x30260cc8818980f)))) (q (q (q (w 0xa2614882890ae9 0x112422788110f55 0x30360e182b49817 0x303e17582e90e1d) (w 0x2b7e3da8b9315bd 0x1b12608c4e10755 0x68c48e4c1388be 0x148c47382ae982b)) (q (w 0x116c335860c982f 0x172c20f8421089e 0x183617e873711de 0x27ba60cc37f0755) (w 0x16743174c1b86fa 0x18be27283aa8b3b 0x307611d82350e1d 0x307e27e837909dd))) (q (q (w 0x87a610c4ff0e1d 0xf4428d4c23844a 0x5d40788624984b 0x2ef41588adf003e) (w 0x21dc2df866b1066 0xb342a6870d0f1a 0x28d2613c7b504aa 0x7bc1f783570722)) (q (w 0x15242a385c70aa6 0x172c327865f106a 0x1edc4498b93184e 0xb342a687af0f1a) (w 0x7be3a687b50ef6 0x115a1f7c5bb15f9 0x10c2b885a90b5a 0x13f41bd84ee88af))))))) (q (q (q (q (q (q (w 0x28d61e2849886f7 0x2d5a0f7c1ef0dc9 0x166e1e18a350b36 0x4dc3d68681076e) (w 0x309e3d881270276 0x149c2fb852f07b5 0x137407b80f10a46 0xabc15880af016a)) (q (w 0x21dc2df866b177a 0x95416682fd0b96 0x1c343c68c271126 0x1d343da877b0a9a) (w 0x11244be40f189a6 0x2e4c39b88ef0822 0x7ba613c7b50a9a 0x3c6372876501e2))) (q (q (w 0xeba0f7c12d0d89 0x3840924c298056 0x2ef41588c2b814e 0x30b612a88770b7e) (w 0x8845a3808b16d9 0x49c11281230242 0x30b42e582fd106a 0x55424c4c2f859a)) (q (w 0x7c22b4c318786 0x2bf415882af00fe 0x172c43b85bf177a 0x1e34449825505fa) (w 0x1dec166874d0e1a 0x266c260892c88af 0x30be61781211337 0x67e0cf85a70999)))) (q (q (q (w 0x2bf40d48357003e 0x20d42a38549177a 0x169e2e686510b6a 0x224c0938c2f0f69) (w 0x1d343d987b508ae 0x2b7a22bc77b0412 0x170432082af09ba 0x242c12a828f0b4e)) (q (w 0x1d3422b87b50f6e 0x1dec166854d0412 0x169e01583fe88af 0x3c607884570ec9) (w 0x172a22bc1430d89 0xb34616c2fd185a 0x30ce16a86c4985f 0x1c3a61ac0e70d89))) (q (q (w 0x6841104c37836a 0x5844de897a9873 0x30ee2bd88d692f7 0xc3c188895f11ed) (w 0x70c0cc856891ef 0x1a8c5ee821f0442 0x1ec04d45698e9a 0xd442978531071e)) (q (w 0x15542ab81150236 0x16342bc8489090e 0x30ec2e2861d0cd2 0x1b14073845f0562) (w 0x15a43d7878d018a 0x23da04dc74d04aa 0x15e408d8bdd02c2 0x1eb461a82b10b8a))))) (q (q (q (q (w 0x9542a6823f0136 0x30cc3da87650e9a 0x11a4552409b8eca 0x26c3724351866e) (w 0x70c0cc89168137 0x3c2297c21f0442 0x4bc362409b8136 0x8fc09388f68a63)) (q (w 0x26e078809b0a9a 0x2bf22b4c23f01e1 0x21442db8487018e 0x66415785c50b86) (w 0x87c110852f0386 0x1b14351845f05aa 0x9540ad81530f5a 0x8844af8c368a5f))) (q (q (w 0x23de18783110d42 0x1d343b287b50a5e 0x26e2b4809b01e2 0x49c078823f11ed) (w 0x224c17e409b8136 0x2d605a856681e3 0x22c2297cbd1055d 0x235a2b4c26b04d2)) (q (w 0x134459848d78b7e 0x35c011890e91ef 0x245e138827501b6 0x225246bc8d70b95) (w 0x235c17e4aa586ce 0x2f4601c807491af 0x14e261ac4510c75 0xefc28d453987da)))) (q (q (q (w 0x1c3c29d833d099e 0x1e3c3d88c390a06 0x158c04d87b90a0a 0x30de04d87b90ac2) (w 0xac42df85cb01e1 0x39c3a687b504aa 0x1d943bd86c50596 0xb2c36240f18dca)) (q (w 0x1b940f780f09877 0x30b43da40f18ef6 0x30360708c0c83df 0x1dec3a6889303dd) (w 0x1d9436282cb01e2 0x259c3da41ef8ef6 0x125c2128b44985b 0x1a043d68c3d892a))) (q (q (w 0x7bc0938457028e 0x1b143bd878f0f62 0x1a8c09f81ee88af 0x7be362877b08ae) (w 0x2aca22bc52f15f9 0x14be3d688550762 0x22c4238b010215 0x56441883cd0242)) (q (w 0x1e3c3d8886908d6 0x3c40f7809b0f72 0x18741f787b481e3 0x14448e410b890e) (w 0x14bc26284fb0446 0x1d943bd809b0f72 0xeb41d581ef0892 0x7bc22488550762)))))) (q (q (q (q (q (w 0x1dec3b286c50f5a 0x16fc61643ef844a 0x26a43408af70b96 0x8941f7846b01e2) (w 0x7bc04d87b90e9a 0x1dec3b286c50596 0x14be25d851a87df 0x12241d888318442)) (q (w 0x51c17e85d110a2 0xb2c0f784490f5a 0xfbc3bd87650d8a 0x50c46b4ab39126) (w 0x11ac07889a90d02 0x26c3dc88931566 0x1d9436282cb03de 0x1a8a078c3ef0ef6))) (q (q (w 0xa14149830d02c2 0xfbe11f80f083df 0xbb418582730ac1 0xbbc61c870e91af) (w 0x3c41f788d71567 0xfbc61b809b0f72 0x18742bd896691af 0x29460a98a50985b)) (q (w 0x26c3dc82ed1565 0x1b12559c0f107de 0x121c30e859917da 0x11243a686a316ca) (w 0x29c428c4bed8f5a 0x1e3c3d8850506ce 0x2fb415082a30e1e 0x1d942988ab30616)))) (q (q (q (w 0xfbc078809b0f72 0x2712298c7ad11ae 0x18543fa854b0992 0x2d941498141090e) (w 0x1c3c3628a510d46 0x112417682ef0ab6 0x42a4e2c7b70f5a 0x2d943b282210332)) (q (w 0xc3c0938153113a 0x1eb429886e5138a 0x3c404d87b90e9a 0x42e46b844907de) (w 0x5843728a2b0f69 0xc3c0f7812702b6 0x42c23589a91566 0x1d343b283ef11ae))) (q (q (w 0x1edc078809b0f72 0x3c62e089668137 0x175a085c2ef0e1d 0x108420f817508b6) (w 0x7be39b860d11de 0x2e4c0f781470d89 0x1ee43d7878d0f6a 0xb343d687330a12)) (q (w 0x1edc44987650f72 0x15da0f7c09b0ef6 0x126424b84110892 0x224c5c98c27024e) (w 0xf0c3dc877b0f6e 0x23541cf833c87df 0xfbc0f745318a32 0x1d943dc877b059a))))) (q (q (q (q (w 0xfbe459827c83df 0x15c22bbc4210999 0xa0c0318065015e 0x5d42e186230b6e) (w 0x2e4c12a8c17055e 0x1d34386878d0f6a 0x26c39985090eca 0x26c39982170f6e)) (q (w 0x26c39982150dca 0x15242bb854680cb 0x5d456f866b0c9e 0x1ebc2ba86250c5a) (w 0xb3c16985090e1a 0x192167cb930f72 0x1963b287b91866 0x9f22bbc24f17d1))) (q (q (w 0x289a0cdc2910336 0x13cc4be85150822 0x197c2e385530892 0xabc2e185bf0fea) (w 0x2bc05a42918786 0x2d9416a8628816b 0x55c0a986810d8a 0xa2416745d78f5a)) (q (w 0x189460585c705a6 0x2b7c292817507a6 0x16dc321865f0336 0x1c343d785c30b7e) (w 0x1ed412a8b930f72 0x259a167c5090f66 0x48407082cf1866 0x2e4c2eb87b50f5a)))) (q (q (q (w 0x1ccc3a687b90f6e 0x7bc03287650136 0x15b42ea8174859f 0x19ac131819b15be) (w 0x19a432f870f0b76 0x14c42e3824b048a 0x288c24b81c50892 0x1ebc1e1884b0522)) (q (w 0x9543c7870d0f62 0x14245c987b90f6a 0x66e3db874d02b6 0xb3c0cd8c330f71) (w 0x1ccc3b281ef00ca 0x8341f740658136 0x1d943da825515fe 0x66e04d87330e9a))) (q (q (w 0x83c109883b05f5 0x1d940cd87b504aa 0x224c04d87330e9a 0x14e4293419b8ef6) (w 0x71632581750a46 0x1dec3b28c3b0335 0x7be28487b28337 0x1bda085c2ed0215)) (q (w 0x42c2b1855f0802 0x14243d984fb13ba 0x26c399878f0f62 0x712032c19b00ca) (w 0x13ec28c409b8c4a 0x66e0ac8a148217 0x28520e2cbdd0dc9 0xfec298420f82c6)))))))) (q (q (q (q (q (q (q (w 0xb3e20884928523 0x2be21f7c8690929 0x13ba298c4f1009a 0x1c3a0ffc1f303fe) (w 0x2a7229cc24d048e 0x9c42af45d7878e 0xf3c4b6460d84e6 0x133c1e7851a8c97)) (q (w 0x1bde0af8c3c879f 0xbf2037c0d300dd 0xa3c35d40d3851e 0x1fa422787c28e1b) (w 0xbf42a785489077 0x8c06e48b38c9e 0x23560e7839a8047 0x149246bc22b1265))) (q (q (w 0x1142f649a987ae 0x27162688be8808b 0xc02515c23311f5 0xe3c2ab4a519396) (w 0xe3e14389fb0bbe 0x103a4fdc5090fc1 0x82559c3150632 0x8bc1804adf8442)) (q (w 0x2fa6284802095ff 0x223605c888d1409 0x15525f6c5090ead 0x25c40104c0b889e) (w 0x309e4588020982f 0x9fa619c417090d 0x113c2fe45b38b66 0x247c3a08698986f)))) (q (q (q (w 0x247c4c1869c8e83 0x200622788009307 0x30ee5ee80ad0d25 0x2f0e0cb800f1785) (w 0x26da61ec0610d15 0x4224dbc6b708a2 0x283a61fc013001e 0x13ec3774c418a12)) (q (w 0x7845674c438a12 0xaf2622c261001a 0x1f5c5834b9f973e 0x1f745e184ea960f) (w 0x1a341478678988f 0x312617f82fd0456 0x113c3414c4b858a 0x2d4c37a4c4d8d1e))) (q (q (w 0x2f0c61f82c296a7 0x117422c85e0987f 0x313e1d8871688b3 0x314620b828f14b1) (w 0x314e25484a50a89 0x31563d580b90e9d 0x311a62bc87b17d5 0x311e27d810b048e)) (q (w 0x4ec62bcc570601 0x42262dc21718b3 0x30fa62ec005000e 0x4c5ef4c3f8c9a) (w 0x117c3674bdf8012 0x318607b874498bf 0x1120e4c1c90fc1 0x172c5274045870e))))) (q (q (q (q (w 0x93612689c4870f 0x19ba4e2c03701ad 0x152a527c147029e 0x362631c28f082e) (w 0x1b4206cc3fb0806 0xa3c5c7470d8e1a 0x105c52c485d90ba 0x24009861a94b3)) (q (w 0xf1c03a4c65801e 0xf5c2934c67806e 0x80c1cd4c6984aa 0x113c3df4c6b8a2e) (w 0xf1c28c4c6d8fc6 0x31c609786be98df 0x145a639c4510d7d 0xdcc21c4c758406))) (q (q (w 0x7cc5e140f581ea 0x31de09786bc86e7 0x1a2263cc2ef1531 0xbb43ee4c7b80c2) (w 0x4e43374c7d85de 0xbb45344c7f825e 0x27860ae89e094d3 0x2b5e63f8ad70ce1)) (q (w 0x1b2263fc12f13a9 0x4bc4db4c818256 0x2fee1728bfa936f 0x1a72641c2450615) (w 0x1a4a642c13b026a 0x1a42643c13b029a 0x1aca644c135025e 0x322664486930282)))) (q (q (q (w 0x1dca645c4fb13b9 0x90c5f74c8d8846 0x32465e18bca991f 0x19ba343c68717bd) (w 0x2f5e5eb86910296 0x2f7e354814118c9 0x1a6a647c2ef191d 0x117c3684c8d991a)) (q (w 0x52c3494c938fd2 0x4d433641398272 0x1b2a09ac1390ce2 0x4e65ef86a90282) (w 0x1ee43db8b930aa9 0x1aa612183088aab 0x31e2553c37d154d 0x13ec55d4bdf8322))) (q (q (w 0x1b6444387f09577 0x1a0c07b867a98f3 0x1f9a64ac11b00c2 0xbbc6414c9798be) (w 0x65c00481769907 0x2cbc3b34177801e 0x92c268839a965f 0x14243554c998316)) (q (w 0x27a60ae89e89937 0x319264ec17909e1 0xb943544c658d96 0x252e4a581dc8d53) (w 0x31d61228c75061d 0x1b403983690079 0x1b651087c2807b 0xe821b4c3950ad5)))))) (q (q (q (q (q (w 0xcd41db4205840a 0xede19c8a788743 0xf2a2b5c08d1739 0x63448b432b8656) (w 0x245e0c88a988797 0xb02253c4a70b39 0x314c217459d976a 0x20f60ad883c885f)) (q (w 0xcaa1dbc32d076d 0x2e04148432b866a 0xcd60a3873a8523 0x1a5630d81410d29) (w 0x324239dc1f91785 0x3bc52f4a218c9a 0x28fe38f8a3e94f3 0x2a662b08a3d16e9))) (q (q (w 0x7825bac195112a 0x15ec15841f383e6 0x142463d4b9d8c16 0x1a3420e866c976b) (w 0x1264511842c98a7 0x2d665ac876498f7 0x31ea648c0ef0da5 0xb8c5c74c9f8786)) (q (w 0xb8c5834ca185ca 0x26f424c4ca385ca 0x119c2348b45194b 0x109453544678dee) (w 0x2acc3c64425892a 0x1ecc20e86aa88d3 0x1d9420b876894d7 0x5ce00181728ecb)))) (q (q (q (w 0x2b5c3428c810dd1 0x32063508bce968b 0x329e3e784170f71 0xac2654c1290d91) (w 0x32b616a8cab81ce 0x32be35681290d9d 0x2f1a5c4c4551711 0x32c63878b8f082e)) (q (w 0xc42659c7650ee5 0x11443e14cb5846e 0x2f645e286e6996f 0x32ee19f899c9973) (w 0xf610f81f70079 0x321e6428c870dbd 0xeaa65ec14b0cf9 0xdf42204cbf80a2))) (q (q (w 0x330e22885fc9983 0x1b7a662caf115dd 0x2c7e58f8c7198e2 0x2972663c0f90c35) (w 0x111c22283d30892 0x32f665e869c94bb 0x10dc21a83ed0bd9 0xde01b800e87db)) (q (w 0x1aca2f6cc730ef9 0x31c663881470276 0x243e06d890f01ad 0x31ce07c80fd0c3d) (w 0x1ed2664cb0515c9 0xa6457f4ccb882e 0x24dc0fa891695ff 0x156c5524abb9576))))) (q (q (q (q (w 0x33361668848954b 0x372561c26f1585 0xe9a1b1c35f06c6 0x117c35f4ccf8e3e) (w 0x105c4244cd18f16 0x327643a8c9c99a7 0x334466ac2d51091 0x19b266bc78b0d7e)) (q (w 0x331a66cc14f029a 0x2c7e58f80fd028e 0x186a663c3c71415 0x51433e4cdb828e) (w 0x3062527ca4f0d7e 0x2a144d74c19878e 0x248457b4cdd86fa 0x337e1c289ee9243))) (q (q (w 0x287600681051439 0x338618e831f074d 0x644101894f1361 0x2ac24d8c46b148e) (w 0x3fc2d24ab181f6 0x12b425785148b4b 0x23b6476855299c7 0x712473c8e712cd)) (q (w 0x9145e141c59876 0x33964048bbc9877 0x492673cbab09e1 0x2340924ce99602) (w 0xb7429588ee99d7 0x33be262891c99db 0x183a678c1550929 0x3f44d54cf39136)))) (q (q (q (w 0x1c2e18d870a99eb 0x1f124c1c9830e8d 0xa4c3554c919922 0x33e648e802099ef) (w 0x33ee09b812d0cdd 0x10d267ec8230041 0x1fc43028cff81ee 0x1a9c09886e89a03)) (q (w 0x2aa40104131826a 0x1f2409d8784826b 0x4b43634d038dde 0x4a436f4d058dce) (w 0x1a42683c6bf0d3a 0xb5435c4d098266 0x5243424d0b81de 0x126266cccd90d4e))) (q (q (w 0x7d44a54d0d879a 0x34260968d089a1f 0x27c265ac2a31969 0x4b437449f1879a) (w 0x3446638877f0d92 0xf3a440c8810235 0x13ec1b343cf8482 0x2ae61988ab886cf)) (q (w 0x27522b6c2950ad9 0x1dfa689c2cb0fde 0x343265eccd9197a 0xa3c38b4cd982c6) (w 0x34563a083009a1b 0x345e349813f0d65 0x345a56ecadd0de9 0x2a42683cd071a12))))))) (q (q (q (q (q (q (w 0x245c64d0981d2 0x345e0ea8178971b 0xf361e681590931 0x346635981430ce1) (w 0x1bca611cc230601 0x2ba268dc7cd0276 0x23ec31b4d1d844a 0x23ee17388b1047e)) (q (w 0x346261dc24b1875 0x24ac31e4cfb99f6 0x24ac2e34b899712 0x2b64140492b8562) (w 0x2b662e985bb0602 0x1a2c37880610e7d 0x2f740e286da9a33 0x2f7611f8020838b))) (q (q (w 0x1ae2685c4551a15 0x221c20746b981de 0x21ce4398972910f 0x2f6a4b9c85f0c75) (w 0x339a5edc11b0fe2 0x73c1034ce783ae 0x237c1bf860e840f 0x20c47f4d1f8756)) (q (w 0x1f447f408387d6 0x1414568407d87e6 0x2b4622f870091ff 0x1b3a547ca8f11c5) (w 0x2f43074d21828e 0x27b44f04d23817e 0x4844f6c049049e 0x514356868b1a46)))) (q (q (q (w 0x1e1c09386cf0282 0xa845834d219a42 0x4bc3674d258546 0x348669086f11a4f) (w 0x1bc24e2c9c5160d 0x49c6938d298246 0xa4424b4d219a42 0x34b612582909a57)) (q (w 0x12646968a73160d 0xf440cd8a4b0d42 0x4f4378868b049e 0x1e8435686cf195e) (w 0x34be69087cb024e 0x126424b827b0755 0x1f2c093832b0fae 0x1f2c1e18d2f1a42))) (q (q (w 0x3f44844d2f9a42 0x1e1c0a186ce9213 0x48a698c68b1a5e 0x1bc51a4d339a46) (w 0x4840918d230092 0x34843e58127078a 0x4b436740499a62 0x34bc3c380490de2)) (q (w 0x1ab409f86ce8093 0x12669787870092 0x1df2037c1a905ad 0x22c16141a98db2) (w 0x14ac445899685af 0x25840074bb39766 0x10ca4b8c1d512e2 0x1032690c5fb116e))))) (q (q (q (q (w 0x14ac4cb4d2f9132 0x954073888c9a63 0x34de1eb84389a6b 0x1da69cc2710ac1) (w 0x2bea100c1fb0402 0x181421c48e791ce 0x1c402582048c0b 0x32fc31c404b8756)) (q (w 0x816670870880e3 0x1ada31ccb211505 0x2982384c0e90c0a 0x88c0104d3b811a) (w 0x7840288a1c9a7b 0x1a740568746943b 0x7c40f682b29a7f 0x7c63a0898283db))) (q (q (w 0xa0a3a0c4731479 0xf341f7498384aa 0x204c3ce43ef82b2 0x15644b688689a83) (w 0x5400b45598926 0x28740ef4d438022 0xcf444a8ab083bf 0x6241ef8404943b)) (q (w 0x19543644ab184ea 0x29c26a2c77f0ed2 0x2ba26a3c4fb1026 0x308a6a4c0a90266) (w 0x24e415a4c2383ae 0xdd42f881cc9273 0x10e40f480470712 0x182415a82b119fe)))) (q (q (q (w 0x149c32386450af6 0x112421a404781ee 0x13cc1b7870683d3 0x115426084eb09e2) (w 0xba416187b901c2 0x1e3c0d98b8d04d6 0x7ec0eb82c50f62 0x8721c4c1d70446)) (q (w 0x95c4bb421d8a26 0x1484230846306ae 0x155439b85470a46 0x1ebc3da8b930712) (w 0x19ac3dc87b70f1a 0x1fd42e686610b96 0x89416282fb0b9e 0x10444be87ac8713))) (q (q (w 0x1c0443c844908be 0x1b140a1838888c3 0x12740eb82bd05d2 0x904340823f0ef6) (w 0x30846374389983a 0x1eb2231c24d0a72 0x146c5dc83b10912 0xb9412587dc8a73)) (q (w 0x12cc46b877b0a72 0xdf422345f18e9a 0x118c2f886808e03 0x12dc518870e8be3) (w 0x75c60e821b159a 0xf0c4ff87dc896f 0x5143bd87ad05ca 0x49c23186810286)))))) (q (q (q (q (q (w 0x118e25b87330be2 0xf440cd8d2d0931 0x50409487ad0dca 0x1c3c36282a30d46) (w 0x93c5fd86a10622 0x17c603281270f1e 0x11e45ae8cf51099 0x51c09687ad0dca)) (q (w 0x1a8c2f8877b00ca 0x17c43bd86c5027e 0x4ac41486e488f3 0x11e434081270d8a) (w 0x1a8c09e86c48be3 0x17c623c86810be2 0x1a8c454889b1099 0x1b14095813d0dca))) (q (q (w 0x11e4340812700ca 0x113c24344798be2 0x1c1e268851a8be3 0x1c3a4bbcce903c1) (w 0x219a172c2e305ca 0xddc56a486782aa 0x27fe1e083ab075a 0x21a44f8c42713e1)) (q (w 0x114421b4a318dee 0x308617389c295ab 0x30763878c1d1871 0x33a6110851100e1) (w 0x2ee429c84510f59 0x12f41d4453988f2 0x33a410c85390a1a 0x40c36287ab070a)))) (q (q (q (w 0x3412e8bbf159e 0x13ec60e82e90a06 0x75415e43a98a0a 0x68c419884d04a6) (w 0x143c110450d8332 0x754426834b098e 0xba41d4850d0446 0x151a1d4c505183a)) (q (w 0x157c294853b147e 0x1e3c0e78c1d05d2 0xea42e787f50f62 0x172c43b85d110a2) (w 0x14e623c828f0602 0x28fe17489d10abd 0x14e451f8a7f1839 0x172c43b80650752))) (q (q (w 0xa3c18085d110a2 0x24da1d4c74d08f2 0x183458a453983ae 0x21a42678bb899eb) (w 0x4042628ce89a5b 0x166454886e5075e 0x29542438a918c3a 0xda469686c50f5a)) (q (w 0x9cc070897f0892 0x33d42818c1d11f2 0xb9c185821f0d46 0x1dec5ef823f11f6) (w 0x1d3423c878f0752 0xea603285390f62 0x3074696827312fd 0x8fc18587b10f1e))))) (q (q (q (q (w 0x2a443624ce985ce 0x25fc2248369090e 0x9cc3d68a5501c2 0x140c60e8ce911f2) (w 0xc2c351821f19ea 0x11e45ef88fb05ce 0x89403285390e9a 0x13141d748fb8752)) (q (w 0x15841b4c3690442 0x307417488f904e6 0xa960328539054a 0x97429d80a304f1) (w 0x1c7c2828c1d05d2 0x12ec426851b0a2e 0x234c3d8878f0346 0x89403282a50442))) (q (q (w 0x28da051c8fb0752 0x28c3db41af835e 0xa96287821e8147 0x75c27585111279) (w 0x2b3c28682228753 0x21dc3308553058a 0x224c18085cb0b9a 0x11e4112823f0ef6)) (q (w 0x75c27584f30e9a 0xea428d450d80ca 0x75c275850d054a 0xb7423042a580ca) (w 0x8fc3bd88930d8a 0x1ee410f83a988f2 0x224c3fc89c088c3 0x882286c4790ef6)))) (q (q (q (w 0x12f411045398976 0x14e41cd47f987fe 0x11841d48065039e 0x1ee43db8b93054a) (w 0x24341c440a38146 0x8fc3bd88930602 0x12743a68479044a 0x1ed45c9821f00ca)) (q (w 0x28c25081d70f6e 0x13ec51f42a580ca 0x128425b81d7054a 0x10da051c0650146) (w 0xf6c2ef80e108a6 0x94c12b83e90586 0x18ac2f985230a42 0x151c1ab84cd0c4e))) (q (q (w 0xdbc3c687af0a92 0x12241e187ac84af 0x95c29489410892 0x1fd442887b71126) (w 0x173c2e886030cd6 0x1b141d882ff0b96 0xb1442082250ef6 0x69c26888f713ba)) (q (w 0x28fc53f870f1506 0x12743da874d08f2 0x128427d806509de 0xf04128836684af) (w 0x13243fd42a594e2 0xd5e28c8515044a 0x1e3c3db8893054a 0x14a43bd87b108f2)))))))))) (q (q (q (q (q (w 0x13ec2af85630802 0x63427d8b14854b 0xfe43d543898942 0x122422484511282) (w 0x21441e1871f0f5a 0xb1417f86c50ba2 0x134442083b10712 0x12843d884790f1e)) (q (w 0xa921c4c2250ef6 0xa96032870f05d2 0x28c152838911ed 0x1284032825703a6) (w 0x1ec43c7871e84af 0xe262598514854b 0x25a45e68401054a 0x128403284fb04ae))) (q (q (w 0xa961498b1c84af 0x154415e863f0cbd 0xea624e84f309c6 0x300c599815b11b9) (w 0x93c3db8b930752 0x138c31c830b061a 0x128405187330f6a 0xea603282570f72)) (q (w 0x300a1edcc130f59 0xa844f0830d02a6 0x1eb41ed848d0d46 0x1ee423c8b930786) (w 0xea41c487b70762 0x95c05187330e9a 0x138c4ee870e8713 0x12841c48a8303a6)))) (q (q (q (w 0x117c3d6438980ca 0x174c42884631772 0x2e4c2a986690cce 0x92c36284f30f6e) (w 0xb9417184d113ba 0x12840328389058a 0x23b21c4c2570f72 0x1ee423c828f1726)) (q (w 0x1eb456886c48753 0xa3c3dc84790786 0x2e4c1c4877b0e9a 0xb7436243f984ae) (w 0xfe41ab84f30752 0x11e43db88931726 0x1dec12b87b90e9a 0x242c2a842578712))) (q (q (w 0x184c33087b909e6 0x1eb41d884790912 0x22744f143898786 0x48409282bf014e) (w 0x10dc07080e90dca 0x180c1b7837d0f56 0x187430884e90b76 0x1b1422f84890712)) (q (w 0x1d3423c8d470f72 0xefc1d882570f62 0x14243d983c30f5a 0xea603280a30e66) (w 0x155446b82e70ef5 0x184c2e986610f6e 0x11e422884890c3a 0xdf43d586c5058a))))) (q (q (q (q (w 0x1a041d8874d00ca 0x1ecc1e187ad078e 0xea405187330a12 0xe2460987b88753) (w 0x1ecc1d484e909f6 0x1ccc1e187ad0a12 0xa9a1c4c2570146 0x18dc31c81c1169a)) (q (w 0xb9c5ef851b1696 0x21343178ace8753 0xb9450583ad0696 0x19428d85150496) (w 0x10444be83da87f3 0x1fd42a885490892 0xc042e685cf0cc2 0x11e43db8b931126))) (q (q (w 0x21041fc877b0f72 0x13cc11285090f66 0x28c39985150a36 0x303c2af43db8712) (w 0x11e41ab85291726 0x1ccc27d81ee87f3 0x2e4c28686c488a7 0x224c1fc84530f72)) (q (w 0xe2405180650ef6 0xf6c3db84d10992 0x58c0ad8c0287f3 0x19842a88c130f5a) (w 0x1ee45c985470ca2 0x1edc26480a30e66 0xe2428c84f3061e 0x1344172830b050a)))) (w 0x229c06507b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,1425454),(17,65288783413194361027068039),(18,109413823348873),(27,68915413320603656676008073),(30,435807790716392139002920181894),(34,32040223946949318993838107),(35,2332739577330310856679650824142879),(36,933921),(37,1067467472708444296),(50,1523798),(51,19948973277228446670471174),(54,7708172398803540427430645098569757),(55,1012672734756945604285275889698),(56,1053962173532438699),(62,16617236399593237087901235419493253126),(65,16617236416925606785221221818539524102),(77,1010270902270517682980631511090),(81,1433686),(82,1777718),(90,117570471175457090184601610),(103,11745411217),(105,11806461178467179749408),(108,8154420235271450837128),(114,123615100178952994481725446),(120,15385102504420222361626),(121,114859759342597481028821024),(122,12765628834200420605963),(133,139103993200816),(142,869282149592932502),(152,1008893188151312417),(154,11409694766),(156,6641602578040524382241),(182,80273610948643),(185,1338782651207984607975840436797446),(186,23757406307),(187,1026919682631073959),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(203,107214464712872),(205,123709823377553),(207,3874140539943628627974),(210,95668787273862),(212,846816880412436791966988501014),(215,31737992437986521508053026),(219,15637799081),(223,900821639964467334),(226,10604445719),(228,1053944579064004651),(230,10994736874783114616842),(232,129204428857517),(238,837765199746654346),(239,1053962721006289067),(240,1053937981860438154),(241,1053944578930204810),(242,1053944579064422538),(244,1558366973212639258),(246,1414190210337841178),(247,15704178735),(248,12886147129),(249,1053939631262097546),(255,129206173704365),(256,7674696810111240904840),(258,1139536065151606992),(259,71333560175304735186067596),(263,123709823656081),(270,1049463521774264490),(284,96218610188433),(294,1384593),(299,1859670),(300,1639370194860736556),(301,11289920815357093109778),(303,12483723443),(304,12081062034),(307,117269494144196338226946082),(317,1026942225639629000),(324,123617129618052973334986786),(328,995414828620726448),(334,693282995252667918627511648273),(335,2028399433919380983149711151349784),(338,299616551934913580619228512281),(359,123709823778905),(363,842270998262898835),(365,123315045737123898500644930),(370,869298644482064470),(403,1585388571379564576),(404,14499591248083033849922),(405,123708548317337),(410,4612122915974116999197),(417,179225227747334),(419,1646727),(424,15101288653),(427,71334297747797115429912608),(429,128452205653182433972502536),(432,15839338695),(433,7416487435122425118868),(434,1777865),(435,139103993143472),(436,1053963820652159131),(440,15772262545),(441,1026919682966642856),(442,1486246156249423882),(445,129207314784426),(450,1053962173263995018),(451,1855580357618237472),(452,1712214),(455,2329486767356351424437063343924869841002446768916767563810),(461,1135035764528513196),(462,6494028621052332032136),(464,138554170417353),(468,76473192103706629286265006),(475,1058473470882119885),(478,15101149382),(480,1026937277300359313),(485,57128423450335020332531856),(486,1013428676904345745),(487,13490315409),(490,70126110248358183530201282),(493,1900630),(494,12470512453668838203410),(496,119860996235410),(497,14832787602),(498,14631461010),(502,57491484122094753617131020108429475850),(503,76472970819351583290286225),(507,12617969311018801094687),(508,1572950),(510,16913440985),(511,128657491804298),(530,8412728728487013384345),(532,8707709930654252056605),(533,15034163352),(535,62476231120297846563851675032787419202),(544,120960977551507),(553,138551418552406),(555,52178486817342868605389232924977979442),(556,123314123386407213708361757),(562,2515266406971510306941989988876316),(563,68917073739262014017183889),(564,22951780374),(568,139103322202328),(571,138553499295962),(572,704545),(573,138553297944777),(574,1135030266232463564),(577,29319845736440270149992480),(578,2332717292596215012942302222221337),(584,37783396492986989851140125),(591,7121285487298574753916),(592,1917155),(595,32947139636544433371283490),(609,15235367079),(614,197919140020264),(618,120407194804371),(623,11585037204685372932122),(634,1135035764528775371),(636,8302030243596516425758),(640,139103993028781),(643,1135037413930541228),(645,27381284910),(663,13960085671),(664,71032804635591001436078219),(667,13724936101522781667380),(670,16913440980),(671,16913440948),(672,134706013634740),(684,76473598022165837576274114),(691,14351864145614343323654),(692,106115020251311),(693,103366643605651),(694,960678044181140015910979174434),(695,2312442300355490579888528234397714),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,15570837649),(700,3514655),(701,3547451),(702,1860050425496748082),(703,837768498281513018),(705,3350805),(706,3449113),(707,3514649),(708,3547417),(709,3416349),(710,3514653),(711,3547421),(712,3383583),(715,123158187999289),(716,3547423),(717,1026944423521681553),(718,8154375214670621786270),(719,14794739135668052885538),(720,26575978542),(721,26307543086),(722,120960977199243),(723,1053962170780434567),(725,2150183021712667094620374800023562),(727,3350827),(729,1589801458478759958),(731,3449143),(733,3547447),(734,869291496851218592),(735,3383611),(736,3416379),(739,14020088512500852293692),(740,80273610948675),(745,3547457),(746,3187043),(747,15772377233),(748,3187015),(749,8744783628215627874498),(750,8412728729038447321282),(751,14942313105852063088706),(752,15052993570294320398402),(753,3252579),(755,3285319),(756,1622091),(757,3318091),(758,981890278393356352),(759,711649014735487006),(760,12987070831177367224352),(762,14757908718808822603794),(764,3383639),(766,284755528881373903497283764246),(767,3514711),(769,3383643),(770,1292583126337929242),(772,3514715),(774,139104060121269),(775,80273610948722),(780,58336906358906057417785376),(781,80273610948636),(783,80273610948728),(784,1053922586415644778),(788,37783211944479808718872593),(794,125903880405126),(795,9334921798841869369497),(796,103366643884202),(797,12765561280206010277917),(798,11585118278274758623261),(800,3416435),(801,3449203),(805,15839338641),(806,1026919683100868776),(809,1135037413930401964),(810,11806208973589243494429),(813,1053937981860438171),(814,8633918497494601515146),(816,3416445),(817,4464634531228745654297),(821,3383667),(826,1292583676697788442),(827,14020088509751536410684),(831,62871484833978003927744538),(835,810742502202146832),(842,5608467799828595482657),(848,106115020226720),(852,7121285486748886106257),(859,86441553801710807428620317),(860,27808651491857247890653213),(875,1135035764528775372),(876,12618090910408166268950),(891,8412728728487013326993),(892,1053937980115337350),(894,80273610948662),(896,129207314825370),(898,864771402066083904),(899,13960085673),(900,225331384312115152915699851293),(901,3911155618682440335366),(902,4362543132),(903,98967590600790),(904,981864992377716826),(906,1008886590141939808),(907,71334297747781722267123744),(909,1053941280529547432),(911,125358554357954),(913,119859250946183),(915,1135006073687965820),(917,12618090910408166268998),(918,15772377223),(920,53332555817014),(923,309521584070535900715876286496),(924,27808651550416138681237526),(925,1067478468093370536),(926,4612122915974116933661),(928,16980385997),(929,1058448728716075162),(946,1008908579233275962),(969,37783211917454912755327005),(972,10551947485558790660121),(980,1135006073687965813),(1006,124806650757288),(1013,1026942225639678146),(1014,1654985),(1015,1292568831210225696),(1016,10551947470165694996502),(1017,9335110972568355045570),(1018,3449209),(1019,3088705),(1020,8634125685067827503242),(1022,8264979067335235330075),(1023,29319698112917294823981078),(1024,309521583664748077786442694688),(1025,36574286124865180886564896),(1026,12654903332112488210463),(1027,2892063),(1028,3088695),(1029,309517654212968340240143351840),(1030,2892091),(1031,1589803657770385434),(1032,129207382008018),(1033,15839617219),(1034,873792346357121158),(1035,842260551895662646),(1036,129205167055014),(1037,1585320401054523424),(1038,86441553801713007995387935),(1039,708131022280062442320593084447),(1040,1704007),(1041,106114617491601),(1042,10738720915),(1043,846779546229530771),(1044,87971601784967),(1045,119861331779730),(1046,1008911880251637793),(1047,106393737249305626826899510),(1048,13960085679),(1049,11437526296992653131814),(1050,11806479192865622130736),(1051,139104596893867),(1052,2629947),(1053,1135026960918650973),(1054,123708011438227),(1055,8154325639884241059904),(1056,139103993397456),(1057,139103993348298),(1058,14020088505352482938909),(1059,1013424278857834649),(1060,309521584070576447957808676896),(1061,15101264032),(1062,80273610948694),(1063,3121523),(1064,3514721),(1065,2892097),(1066,29319845686888028321480733),(1067,106115221495968),(1068,29319845686869884500394006),(1069,9335079445720152416409),(1070,810742502201499705),(1071,2842939),(1072,2580767),(1073,9335079445721964486850),(1074,9335079445721628819616),(1075,9335079445720152137881),(1076,9335079445721964413122),(1077,1139531664957218976),(1078,139102919434394),(1079,13651153631026661310546),(1080,106113543651481),(1081,120409610993822),(1082,14765744323),(1083,3383607),(1084,36574286084320138514333728),(1085,2629943),(1086,1445686270402805782),(1087,2810167),(1088,16926990787607296603275286),(1089,16980418780),(1090,3449175),(1091,1292580927314640918),(1092,26599578080260235488083990),(1093,3088727),(1094,26296202859679909463449626),(1095,86871821705350),(1096,1139516820342284448),(1098,9335079443522806939842),(1099,15033114678),(1100,2892119),(1101,102815075917963),(1103,14315123807345938333762),(1104,5866762749257175728218),(1105,16980418748),(1106,120960977199251),(1107,986376289995923603),(1108,842261101920067731),(1109,1139516821147631770),(1110,120409073901718),(1111,102815008735371),(1112,106115490054319),(1113,8357145076113027251948350610014240),(1114,32039338462675541940060166),(1115,3416411),(1116,2842967),(1117,1544785255830536218),(1118,10588976081698453446681),(1119,12765664863547799822362),(1120,1135013220848730158),(1121,139101174341792),(1122,68917073707744515891708064),(1123,13356097706),(1124,138542827675707),(1125,102262232326205),(1126,11812593707),(1127,1135035756071886909),(1128,1008926169741123611),(1129,102816149790859),(1130,76170960756886063776391339),(1131,96718529974000387191210001),(1132,128657893621807),(1133,128657894260832),(1134,138553499271261),(1135,1704071),(1136,12416557208),(1137,11806208971939372072977),(1138,1062977070576525478),(1139,287236849089221411937397956634),(1140,9298212957179056849065),(1141,7084382987553988771984),(1142,37783211994006760236449824),(1143,37783211921949166198521888),(1144,309520072027714081350872203293),(1145,3039543),(1146,138553499279555),(1147,139103992938665),(1148,102816753819802),(1150,614471),(1151,139102181105837),(1152,13872496542212319518776),(1153,13872496542762679066649),(1154,1134993975368638494),(1155,3088755),(1156,1058448728715944075),(1159,455612715245090992391564951686),(1160,1053947873034969143),(1161,13959880839),(1162,13651153631026661179442),(1163,16980082861),(1164,4464580488031405129753),(1165,1053944579265749130),(1166,1053944579131490442),(1167,83567246254135),(1168,160950341171325651746038169617),(1169,15034163405),(1170,990912328639144095),(1171,108862389870731),(1172,10671570967),(1173,309521584070553912365539541018),(1174,129207784136843),(1175,8264866511979503099959),(1176,15772377286),(1177,11806461178466844147744),(1178,1589837195895308344),(1179,139103993348266),(1180,11585343440663337033754),(1181,9335115473969026269372),(1182,129205167063215),(1183,7626953570371634206016490371997718),(1184,139104597401820),(1185,120410684514451),(1186,7084261359569871495198),(1187,107215269077047),(1188,13651108582383788974135),(1189,6862972516324592582815),(1190,76472970792326687528386754),(1191,16443449524),(1192,19647258430258388293386262),(1193,1008885487811026975),(1194,53332287078425),(1195,139100838338653),(1196,990912328639144083),(1197,15906234541),(1198,103915594293418),(1199,12685009069),(1200,11745444009),(1201,96218408771723),(1202,1053944579131490459),(1203,11585073225236054728730),(1204,1139540462862344379),(1205,106114214731921),(1206,15839396041),(1207,14026539062),(1208,8412557569709665632395),(1209,11621863147636018077725),(1210,8154447280511064170674),(1211,70728580689106612467744920),(1212,1693488158186602552),(1213,68917073739267513857351833),(1214,15101296856),(1215,1139544860908855483),(1216,1396207697464320022),(1217,11437499272096353927190),(1218,1704137),(1219,91819892490375),(1220,986404330495271062),(1221,8412728729038447247554),(1222,864759852227338299),(1223,792729752423358603),(1224,8412710712439907877058),(1225,96768768565387),(1226,15839535280),(1227,13872496542762007986201),(1228,13959913611),(1229,129204361584779),(1230,3579060207452397232153),(1231,869298094256423064),(1232,120407261962379),(1233,1013428677173059743),(1234,1135030815786868896),(1235,139104060383445),(1236,13651113095329869389874),(1237,123705729695889),(1238,29319845722916825407553568),(1239,129207314809030),(1240,1139534415481479341),(1241,79168461463583),(1242,95667175735327),(1243,29319808829440772280672285),(1244,120410617782426),(1245,10551929440923711389721),(1246,8412728726838417309849),(1247,139104597278893),(1248,11806479192865420607517),(1249,986391685037965471),(1250,3732409077475763985571115783299186),(1251,1544788004408262688),(1252,29319698144468883111936022),(1253,13959503921),(1254,931027631282565655659077173273),(1255,9298212983021070164176),(1256,134702725243050),(1257,26599578080272879938953242),(1258,10551803340134145040406),(1259,106114683740217),(1260,1704011),(1261,284755528881373903497283764250),(1262,15839273129),(1263,87421443293329),(1264,106115221364881),(1266,16926990841650492131721238),(1267,1622161),(1268,869295894494912657),(1269,4464548965583463874585),(1270,58336574452651509752668299),(1271,1843402),(1272,123708548259985),(1273,29319808829428677921341469),(1274,10671570977),(1275,1843398),(1276,13556654151),(1277,15704457263),(1278,106113543618705),(1279,1026941125792383121),(1280,1562802403186180128),(1281,1058470170535010474),(1282,10551929453568162258970),(1283,299616249518986732073845473305),(1284,1589819052812550166),(1285,15772287115),(1286,106115422855328),(1287,19109802615014329022975860717146882080),(1288,29319845722928921377816598),(1289,36574286156395326617550880),(1290,123709823385745),(1291,12987052816778589241376),(1292,2312442310028077872559061452996626),(1293,851283146058317978),(1294,626466576730713201534865498259),(1295,11437373169657520209951),(1296,76472970675220451356410024),(1297,123709354016928),(1298,1058469622188777682),(1299,1693481561117065304),(1300,1585381974309797920),(1301,102816082665617),(1302,12618009843415447429145),(1303,13318999627365622546498),(1304,9335079445720152088721),(1305,4381495706021261461097490666356870),(1306,123709554950289),(1308,114909770924184),(1309,139103993299125),(1310,16980345037),(1311,1139540460647653546),(1312,29319845722916825407553565),(1313,13873572905823675023437),(1314,106398090135931332912742422),(1315,139104060408025),(1316,1908944),(1317,106115489857681),(1318,102816485294234),(1319,105562780737569),(1320,11806853013625329090592),(1321,1654919),(1323,129207784661197),(1324,299610809352780439751368310816),(1325,1139516821147566234),(1326,542278793642921171429886263318),(1327,29319808829438021958082586),(1328,12685041810),(1329,842271548018737298),(1330,102815746965650),(1331,139103993274569),(1332,1139516820744831129),(1333,1053925883809448025),(1334,12953444518),(1335,1058452027854921882),(1336,76473265980763713637466300),(1337,7674696811761380884625),(1338,37782916796570231252451357),(1339,15772434637),(1340,29319808829438023770046493),(1341,11806479192865622130720),(1342,11806479192865622065184),(1343,1139513522142945450),(1344,1139544860908806325),(1345,103366643843242),(1346,8412701700842472407194),(1347,139103993200745),(1348,7084346957107501006992),(1349,128104917229738),(1350,1589821252104175642),(1351,240186966941167111731060932625),(1353,1932097572362125344),(1354,102816082509963),(1355,129757204816048),(1356,76472970796824789060649141),(1357,106115422945453),(1358,15772377296),(1359,109411608748178),(1360,71032435470999554815574154),(1361,8670996655769617268930),(1362,76472970801338834048491696),(1363,8670987648568281907338),(1364,11745443985),(1365,12619041168280206852168),(1366,139103993331929),(1367,13960298697),(1368,40545916543835764551501911759059501190),(1369,188022327369750),(1370,1558296054712647751),(1371,309519768837001462063827255318),(1372,123160135155913),(1373,1139539913509126318),(1374,93696068076206599713513494),(1375,1058449279075868826),(1376,124829265238709666251997271),(1377,139102986346675),(1378,76473229087281064648966338),(1379,869295894964723857),(1380,8264938578373996904592),(1381,15638077615),(1382,96768768688297),(1383,103366643761299),(1385,869296444452053046),(1386,12765583798203610013722),(1387,86871083065377),(1388,1072108970797933207916078432278),(1389,76472970792326687394119834),(1390,1134993971878535198),(1391,11812519982),(1392,16443138194),(1393,19647258443765338347929626),(1394,1135012671898673324),(1395,1135012671898673329),(1396,19647073926779507122053142),(1397,873796744135131270),(1398,91819959640199),(1399,873794544776331398),(1400,195),(1401,119860793917456),(1402,9298226495466602184889),(1403,11806208973588706598929),(1404,1026941125121294490),(1405,111829918476942290041921591),(1406,11437499272096421175334),(1407,11806461178465904492561),(1408,10201784459),(1409,12987070831177165439005),(1410,129207784284330),(1411,98967590600818),(1412,1026926829993599151),(1413,986391134678106271),(1414,8412526042313250930856),(1415,554655474912267365300886044768),(1416,810742502202261534),(1417,12416573609),(1418,139104060145844),(1419,864790096045736000),(1420,58035339234529919429312576),(1421,102815008759955),(1422,36574286124867380446691360),(1423,58035339139943329654644769),(1424,102816753819818),(1425,986399381686542483),(1426,138553095626845),(1427,8264857502583775559738),(1428,123705729687702),(1429,123709555343453),(1430,981868288160776281),(1431,1008926175781429306),(1432,139103993397424),(1433,986391685037899935),(1434,846779546699251858),(1435,1134986279055695888),(1436,846779546430947477),(1437,11745443975),(1438,1058470170803527855),(1439,1058448728514551943),(1440,8670811983991813693575),(1441,11812593799),(1442,123155906691105),(1443,96768768532615),(1444,103915661418669),(1445,1139516821147680944),(1447,139104597401788),(1448,128653464035358),(1449,9298140884736309698590),(1450,391234996059960054005507743774),(1451,15101149329),(1452,102264782659642),(1453,83568857112630),(1454,87421443252359),(1455,123155503587415),(1456,284755528844466903999347687453),(1457,8080547694432453124230),(1458,15033630809),(1459,1008889887065841751),(1460,869293696008568862),(1461,128657491828874),(1462,91819019944070),(1463,58639839069350577686372486),(1464,869293696008462390),(1465,95668115996726),(1466,9335038899579610693813),(1467,716156463526002742),(1468,1058471271456063642),(1469,869298093988094104),(1470,130305752514731),(1471,8633913992795529773191),(1472,1876144),(1473,864744459064320025),(1474,76471679385112646035685406),(1475,8080588237275466612874),(1476,37783396492986988307562525),(1477,15772377289),(1478,8412589094907057373352),(1479,98967590600824),(1480,12618581872587074895894),(1482,129205569806511),(1483,981871590588473482),(1484,128107064721583),(1485,68915893012529460567990440),(1486,1562782060006227994),(1487,8633923006042299809964),(1488,1139539913106530491),(1489,309521584070549423607439925273),(1490,119855156969565),(1491,68727329415222),(1492,8389566518),(1493,8043694750228364476574),(1494,10201276470),(1495,703177750375228977241928114187),(1496,8265010643666361106462),(1497,309521584070549423609117614102),(1498,128652524511263),(1499,13688047119174080364604),(1500,15571099824),(1501,106114617524393),(1502,11437499272096421175318),(1503,1139513522210095258),(1504,1053941280395296874),(1505,1026919682631098536),(1506,119850727104539),(1507,1008905284121591904),(1508,3039519),(1509,1139516821147631786),(1510,1139544861982597307),(1511,810744701695393960),(1512,7674750854956036858001),(1513,83566574952471),(1514,5387097863744826122273),(1515,83572548182049),(1516,86867525984283),(1517,10552375329722481238038),(1518,12953460782),(1519,16980123821),(1520,8301904123565698056246),(1521,837756401773658159),(1522,86869069389841),(1523,86871083204655),(1524,1425515),(1525,11437373169657520111647),(1526,15703916591),(1527,869298093987979409),(1528,129205167055017),(1529,87421510426759),(1530,777516413555760094553181634604),(1531,87971601784979),(1532,869298093920878737),(1533,869297544030847121),(1534,11812552750),(1535,11409891374),(1536,123708011438234),(1537,86871082975279),(1538,15772377169),(1539,1324083581899038743),(1540,129205167054887),(1541,14020088509750865256508),(1542,1414224301640867890),(1544,130307900334288),(1546,1053944579131261063),(1547,102815948292142),(1548,14698029195),(1549,15772426459),(1551,15772262570),(1552,9335038895730850152607),(1553,96722736381154319414001696),(1554,127558449758353),(1555,106115490054190),(1556,13557358727),(1557,10670530583),(1558,13023919262985399754778),(1559,393702715667657787947958591520),(1560,123709554942105),(1561,12987052816778924843040),(1562,12765583798204147130397),(1563,309519770017737215563647942678),(1564,11812593833),(1565,1026926829993599147),(1566,79172487995423),(1567,68916815340722098231640222),(1568,19109620060948193422948359197568548896),(1569,1139541008456212510),(1570,70729097265499619890413740),(1571,76473229087275015120158865),(1572,11806564761258609205280),(1573,11806767466672885719072),(1574,9298140877039728304144),(1575,71331087865690260811218976),(1576,299610809352780439751368302624),(1577,684626314170916880),(1578,119852807479319),(1579,215421213946507966182341214239),(1580,240186664156269352916145717279),(1581,240186664156269352916145791007),(1582,119857371897991),(1583,68727127941213),(1584,837719562094108699),(1585,113643491624268673533354039),(1586,98967590600732),(1587,792726453888426129),(1588,111829881506892948957519927),(1589,1135035764528619696),(1590,9298212975316300472413),(1591,15839133841),(1592,105563720261665),(1593,842260551895662712),(1594,127556302250144),(1595,837722860897443871),(1596,284753715345052498618726211606),(1597,1013424278790733976),(1598,1139535513248047272),(1599,10551974491763392094230),(1600,7121235942205115662496),(1601,139101174431917),(1602,864774697848676383),(1603,864778000075071521),(1604,86871619936289),(1605,139103993077929),(1606,837753100084912186),(1607,1139516820207952017),(1608,1135026961186775067),(1609,138546518958173),(1610,708167595791243854139286085654),(1611,138546116304989),(1612,138554170155177),(1613,128653061382168),(1614,581900130890490747562029564038),(1615,123708481208472),(1616,869298644482064504),(1617,869298644482064498),(1618,68917073689727917956006041),(1619,1135030259722166361),(1620,1008859095303970841),(1621,11584825526706189361181),(1622,11585118260681968443421),(1623,83570534391839),(1624,1008905284121591897),(1625,123157785288762),(1626,869290946692645017),(1627,981850695974756381),(1628,119857371111451),(1629,7342241038334381252633),(1630,1008911879848984609),(1631,13960044683),(1632,129207382007955),(1633,284755528844466903997535723542),(1634,96217066455174),(1635,15771771019),(1636,76170997623355363082789034),(1637,66528104685657),(1638,2535600816706162261670369016897568),(1639,1026937276830630082),(1640,1135012665723953216),(1641,309521584070576447957741568032),(1642,2535600816706162261670368614023197),(1643,5111642625669555764237300981522464),(1644,1013428676904624273),(1645,5387070839945555353633),(1646,8670996655768476369050),(1647,1053966022494224522),(1648,1704131),(1649,1876176),(1650,13909362977973501091862),(1651,71032730812568866141888670),(1653,98416962257043),(1654,309521584070553915114117136413),(1655,1053951726695342218),(1656,1013430876934234265),(1657,6899802946928724983922),(1659,8633760840166997958711),(1660,1053944578527281198),(1661,86871082803233),(1662,106114013339694),(1663,12765561280206010277919),(1664,27808651527885493341773846),(1665,8634085138376321482785),(1666,981871586225692705),(1667,105563720712225),(1668,10551947467966604615705),(1669,4612095886679368613917),(1670,71334297747781722267115552),(1671,6973707025061889966239),(1672,123158188507169),(1673,19647221536757595215470614),(1674,1441235448004739104),(1675,7158178969948368552070),(1676,95668115996786),(1677,1008893186003181601),(1678,53497365842395795596451862),(1679,120410483081330),(1680,1544785255830536266),(1681,716156463526002802),(1682,869296444452053106),(1683,62678672613407),(1684,87970997485598),(1685,8302012228650667475104),(1686,9335079445721964363952),(1687,1589819052812451862),(1688,113643639274792352479641625),(1689,720663361822474354),(1690,284752505349182113926925770781),(1691,12765664862997775466522),(1692,1139544860908789941),(1693,12685041815),(1694,11409866798),(1695,864774697177841687),(1696,15839289450),(1697,107212048482320),(1698,96722330575308745335046176),(1699,9335110972567818141884),(1700,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146422984fb0751 0xea61c480a300ca 0x209a229c53b1799 0x300c46f884d04ba) (w 0xb9439984e90702 0x93c26882450e1e 0xf6c1fc83a90a1e 0x19405182570712)) (q (w 0x28e051873303de 0x2c8447c84fb0cb5 0x135c21b41ef8c1a 0x235410f42578aae) (w 0xe0615088b085cb 0x1d4444b845f1091 0x1d643ae875b0713 0x150c57d43a98d76))) (q (q (w 0x16ec05c83f7177a 0x181c32188850c16 0x294c37e43db87ae 0xfe61608acf087a) (w 0x118635d82d50751 0x118e20984150bc1 0x12362e5864f1399 0x12de3a389eb0eb5)) (q (w 0xb1425b82e70751 0x49c3a88449057e 0x2ea43ae44b7887a 0x14a40f1883709af) (w 0x14442af84d689c7 0xadc5758913168e 0x2ddc34c84e3096e 0x10f4294874b024a)))) (q (q (q (w 0x33ac13044b780a2 0x7940f0865d0322 0x796028843d096e 0x9c0f28a27098d) (w 0x10f43a58b6f07f2 0x18543fa84a10eb6 0x2ddc5d68751090e 0x5aa0f2c1270892)) (q (w 0xea423682e70782 0xeb424781e5058a 0x2ddc093874b0eaa 0x12e444a84f483cb) (w 0x1d2c3aa83a5068a 0x1d14230875c8753 0x1ca438f81e508da 0xea41d6848f0a12))) (q (q (w 0x1d540928121024e 0xdfc3ab843d0e96 0x1d0c0138aea83cb 0x6e41b943a99032) (w 0x25da1b9c30f061a 0x13ec1fcc1910ad2 0x296c1308ae10abe 0x54c17382bf011a)) (q (w 0x111c1be83f8887b 0x17f4205874f07a6 0x29c04682610146 0x255458186110bf2) (w 0x1d4422f81270d32 0x10f43ae86bb02b6 0x1d6a1fcc75902a6 0xfe415f82c51092))))) (q (q (q (q (w 0x54c34c895508be 0x1aec0ad8751024e 0xfe621e875d0eb2 0xfe41618d3b0581) (w 0x1d3c077843687f3 0xcfc1d7893106de 0x1d142fc8603081a 0x11864aa8486887b)) (q (w 0x1aec053843d0145 0x118430883f912aa 0x56c3a881530d32 0x79457c443d824e) (w 0x1d72230c74b0eaa 0x330c5d9875110d2 0x1aec230874f16d6 0x484093874b0eaa))) (q (q (w 0x89418144618eb6 0x131430082210ba6 0x24943a783ff0db2 0x1d645d681f108c2) (w 0xb143a38699011e 0x28c1d48b770dfa 0x2a545b7812707f2 0x205c0928121014e)) (q (w 0x128426343038e96 0xea4230c51307f3 0x20ba1d4c1250e96 0x34542e888510786) (w 0x1d1c1d881270eb6 0x122c44c86d8896f 0x89425b44d78832 0x10f421486ba896f)))) (q (q (q (w 0x13943a784b7060e 0xebc1d4891d1262 0xa45a389130446 0x4940908987017e) (w 0x144c26343a9800a 0x1455083fe8853 0x9c11183a9000e 0x4045c3443d8052)) (q (w 0x9c01483af087a 0xea221ec3a9000a 0x248225bc8190e46 0x8fc3a384e38596) (w 0x2a7435d806b0cf2 0x70c1128745096e 0x38411182211032 0x12de21e81230752))) (q (q (w 0x1d442288a8d0911 0xec41b7812701c2 0x1aec49883af0e9e 0x12dc01583ad0752) (w 0xeb41e1843d0246 0x305221ec4b70056 0xffa25bc43d000a 0x12dc080850d8696)) (q (w 0xea600283a9087a 0xeac463805119dd 0x1144508443d875a 0x55435d8751112e) (w 0x29c54f874f0146 0x1340928121150a 0x231c1d28cef001a 0xec43aa833f06ba)))))) (q (q (q (q (q (w 0xd761d48303087a 0x1bf41c281e51149 0x1d4444b8a7883cb 0x5541eb83a58d76) (w 0xdfc58081270e9e 0x7940278927024a 0xebc1c987590146 0xc0c3a2843d06ba)) (q (w 0x130450141e58752 0xd7610f8223118e 0x49c500439383ca 0x1d6225bc74f08a2) (w 0x114425b843507ae 0x3ec07080a30e9e 0x1bf404581230d76 0xea40f2839303b2))) (q (q (w 0x1d6225bc3b112de 0x29c3a7869909ae 0xf0c3a88b79024e 0x4940908b770146) (w 0x1d2c3aa83b1096e 0x12de0f2839303b2 0x24ea26bc0ef15a9 0x342c35c875d058a)) (q (w 0x1d443a786bb08a2 0xea40e183030e8a 0x13941bc836f153a 0x7941c984b70756) (w 0x1ae40528b2a8a43 0x20f43a386bb0596 0xeac3a7836f0a42 0x76437e84b7153a)))) (q (q (q (w 0x1d140f283930386 0x12520ecc3a90606 0x8bc2b641e5814a 0x8b617f82fd045a) (w 0x8be1d983b5113d 0xeb4181c35f04f5 0xf5c45e435f8756 0xea6682877c8727)) (q (w 0x348225bc35f1469 0x1b9a290c72b07ae 0x14e6395840d18aa 0x150e3b9828f0ebd) (w 0x28522aac35f092d 0x2d5c51a842704f6 0x15b6642877e884f 0x76e48481db14c5))) (q (q (w 0x156e101855b0a0d 0x17ce46d8a8b0a2d 0x181e0fa820303f6 0x17cc284895b0041) (w 0xb5436445f38f92 0x197c33b85228c1b 0xabc2e185bf0c86 0x81c3b482550c1a)) (q (w 0x20dc3e7852b11b6 0x70c0fc81f70a82 0x6443e687510be6 0x7de30387c90f96) (w 0x7de0fb823511b5 0x131a103c21f11b5 0x218465643498692 0x17ce43f8bbc8a83))))) (q (q (q (q (w 0x18360568607881a 0xfa41ee462f883a 0x60a1eec40d081e 0x2e43da42c7858e) (w 0x15562aa884a87d3 0x18fe1df8ac50e3d 0x2c1a298c37d0a61 0x2c1a321c2450496)) (q (w 0xc3c18681b904e6 0x42c0de88408373 0x196e5708bcc8ca3 0x196a33bc15b17cd) (w 0x9a41b9465b89f6 0xdb44c84681861a 0x272206bc0d701b6 0x57403b436d867e))) (q (q (w 0x111423e844680ef 0xa463f5829088fb 0x15b2351c2350c99 0x1a9c374856d8266) (w 0x6a43bd46b9990e 0x1c8e5a986e88353 0x264a399cb811735 0x54c188478f847e)) (q (w 0xf5c2278d008f57 0x1ee620b8b028f5f 0x10643fdc0ad0819 0x234c5a38b6c902f) (w 0xd0a413c23f0442 0x333a2d8c5b10bce 0xcdc53b8379097e 0x55c11e898e8bcf)))) (q (q (q (w 0x2f2c2ce8ac2905f 0x12dc107459d85ce 0x15062a089d4896f 0x20de1e18ce30aa9) (w 0x224e0308c531805 0x219424b836510d1 0x338a1b2c3c319c6 0x8ec61c489d8786)) (q (w 0x231e1df8984917b 0x318a46ac19114fd 0xbac58348fb8fea 0x15ae2b581249217) (w 0x19f239dc4af0e75 0x33ec35f86df0256 0xede19b83b68cfb 0x28f22b6c0c50ad9))) (q (q (w 0x57c213446f88de 0xa465c08290884f 0x29c2486cce3139d 0x194462349219146) (w 0x65e0cb8b8c9277 0x6ba0b8c1710b55 0x6440f741af894a 0x1296149862e83df)) (q (w 0x224a2d5c3390bcd 0x9dc55845e78232 0x20e18c808284ef 0x76a317c0fd12e1) (w 0x62c01e41db801a 0x15662588558807b 0xe3a1f6c4a907d9 0x44298438f85f2))))))) (q (q (q (q (q (q (w 0x9de19782768a63 0x28a01ec2330079 0xa840044233940a 0x184419340098546) (w 0xcbe1018652864f 0x1b6a449c4171639 0x29643744945928a 0x14a44bf495b8dbe)) (q (w 0x1fb42ed83aa92df 0x25c607786c88bb7 0x2882118c2310b79 0x22c22dec2e71146) (w 0x14243ce497792be 0x8a4079859e930b 0x322465486a68453 0x263e561864c8b3f))) (q (q (w 0x37406d815d0075 0x264668d87888077 0x1d124e7c9450de5 0xa3c53d45438a86) (w 0x8e60d0823893c7 0x232435e82dd0ee9 0x1a8e11d86a293d7 0x111a500c22b0d05)) (q (w 0x202a1f1c44507c6 0x1764313480b859a 0x13a439d84f08bb3 0x166e4d2859a8c4f) (w 0x1c1239dc3c3197d 0x1e1a501c0ff01f6 0x1dec1b7843307ae 0x289e20b87889443)))) (q (q (q (w 0x28841d7833f081a 0x122430885f90c06 0x1dec0538127089e 0x2fcc26a87049443) (w 0xebc1bf816b146f 0x1df451389c9067e 0x29c1e3877b1442 0x11fc09383b1024a)) (q (w 0x205c44c8b029443 0xeb419f877b0832 0x1de456d878b1442 0x280a510c1270f06) (w 0x1afa513c101182a 0x1dfc34e8a271442 0xec446f43338666 0x28b42fc86110916))) (q (q (w 0xf7c382877b0832 0x1a74093833307a6 0x244c4c443338efe 0x1ac0b543df8756) (w 0xf7c0928b470ef7 0x24724c4c9430e0a 0x2624080843f1852 0x5aa4c4c9430e0a)) (q (w 0x1ac4928a218bba 0x261c4898b47123a 0x4940908a370e02 0x3052492c7830ef2) (w 0x1222513c9250202 0x1dfc16a81c3101e 0x11242ee878b0446 0x1fb44a683b10056))))) (q (q (q (q (w 0xdf454e89311022 0x1e0c3bc8127144e 0x1afc080875f01c2 0x24c448e402b924a) (w 0x48c407c0270052 0xae49281010056 0x1e0c3bc806b1441 0x5ac19989fe80d7)) (q (w 0x1d1c51b87830ef2 0xac50181210e02 0x24941b0898a924b 0x25642ad806b075a) (w 0x1de448e82210ad6 0x1c0451b81210f06 0x1ae0158a030e0a 0x24942ee84c50759))) (q (q (w 0x1c143c1877912b2 0x10f2035c06b0056 0x1de438084430bba 0xcf221eca030f06) (w 0x10f419989b9118e 0x28dc380874700d6 0x1de40158a030242 0xf0c4c4402b8f06)) (q (w 0x49451b80291262 0xac4a1870507be 0xac21f8a5280d7 0x2be2015ca0301fe) (w 0x1de4015806b06fe 0x3fc407402b8f06 0x48409181011406 0x864214402b8056)))) (q (q (q (w 0x2e943f3406b89ce 0xfec3f583d48667 0x1dfc0a1868487ab 0x5c21efca4f0d92) (w 0xac4157804303ce 0x1bdc4f8827a82e3 0x1bb40f3cb57146a 0x309467d443d8dc6)) (q (w 0xbec17e84c9044a 0x217c4b3455b8a8e 0x217e12a8b88901f 0x1b940b083d716a9) (w 0x104436f884b124b 0x1b6c48285490ab6 0x19a42e9898b0dce 0x1bc42e386650fea))) (q (q (w 0x21a437a86f30892 0x2da22adc6ed0dc6 0x584188830d05c6 0xa144e782930d26) (w 0x327a4a1c6f30db6 0xc341878b690542 0x26261eb866292b3 0xb7436f892512b1)) (q (w 0x1b744a1855b058a 0x1bc4379890510be 0x1bd44c586e70db6 0x1bb437186b310d2) (w 0x249667380208ab7 0x1e143ab89330fc1 0x3a45ec86bc9267 0x46a4a1cbc50ece)))))) (q (q (q (q (q (w 0x4b43bc46758cea 0x92c38346c38d86 0x2ef44eb896692b3 0x16542db85930b82) (w 0x275e630874e9373 0x1a4a501c23b11ed 0xcaa510c6f3083a 0x9cc69c4a2782c2)) (q (w 0x146410e84ea945b 0x22e431d421d8a2e 0x1a3245cc3d70db2 0x102a51bc7cd029e) (w 0x28f62fc8877157a 0x1a4435381470d39 0x295609f86c8949f 0x29663a8888d0dd1))) (q (q (w 0xa04531cc090ebd 0x29c62cc85bb0fe2 0xec453bca870f15 0x196424585f10a96) (w 0x1e242118a710c3a 0x2a423f856d03e2 0x298a538c69d0e8e 0x2a42dd8281177a)) (q (w 0x1874602848a94c7 0x108c538877d14c6 0x15b40f887470f12 0x29da531c69d08fe) (w 0x1964481854b0a56 0x1f2481c3b10846 0xa0400d806306aa 0x16ec08d80cb0192)))) (q (q (q (w 0xe3448185990b12 0x1ddc3c0848b090e 0x11fc2b684230e06 0x85c140401b8152) (w 0x8400d861d0b76 0x1e2434e80a914c6 0x205200dc1f10e8e 0x4845548829017a)) (q (w 0x1944128406393be 0x27c44c5407d8216 0xf5c1ed8cfe86ab 0x20562958afa8adb) (w 0x1bca481cd471081 0x1c02531c6af0266 0x1472538c08f0116 0x1b2a1ccc399073e))) (q (q (w 0xe7e3c186ed025a 0x29de3a18ae5157d 0x18042fc85d31165 0x18bc0ea8a1a9167) (w 0x5545ac462f96de 0x29fe1838b9a9437 0x28a400c4231001 0x1ab4542c52b1126)) (q (w 0x1fe2543c44f1002 0x153421882e511a6 0x28340e08b0c8ff3 0x2a365c083110d42) (w 0x1d4435389190f99 0x8fc46681c89523 0x21ec14148cd8392 0x66409380a705fe))))) (q (q (q (q (w 0x1d6c1118121024a 0x1e2410f86f3044a 0x3840e481c3119a 0xaae3b982ab055a) (w 0xab62248a3b1075 0x1552270c4e1098d 0x1d622aac7d70786 0x164408d88cd87d2)) (q (w 0x2a863c382ff0b96 0x33aa558c0f90c1d 0x1f7a55ec26101f2 0x101438f4ac58a12) (w 0xf9446f84770856 0x183c28487df0cb6 0x56c0a982c101fa 0x9b412e8b33061a))) (q (q (w 0x2af4171826f04d2 0x2af639f87a10fae 0xadc15d8ceb1669 0xa4c2d94ad1957a) (w 0x1f945af80ad1606 0x1f7c32d87b50fce 0x94c3ac873f0a12 0x49c15d8c010f96)) (q (w 0x1a0436781530d5a 0xc2c321825d0fae 0xade55e82b715a2 0x2fec69245b39a32) (w 0x1aa44e2465b82ba 0x1f7a32dc15d0cb6 0x34243e085090e02 0x2a413f85b90af2)))) (q (q (q (w 0x1aa614987e48d03 0x196c35686cf0d02 0x97404a80890b66 0x1d6439f8091011a) (w 0x23615b86f104a6 0xc2c030824f0d15 0x298439f82b70de2 0x236046826104d2)) (q (w 0x328a048c34b0c1d 0x2fec692830d13d2 0x1cfc030868b02ba 0x22a45ae8cf284c3) (w 0x21c407e8d3284d3 0x98613086f102a6 0x1f9a15bc1410d9d 0x114422f87c11842))) (q (q (w 0x21ac0dc897e8b67 0x196e224833305ce 0x55c563802500e9 0x58c3e54025875a) (w 0x328c1498801061e 0x13ec12687e70fca 0x1bc465785090fbe 0x31bc1e384c9004a)) (q (w 0x1ab43ac8577049e 0x98461e80258f82 0x2ac415f40758e7e 0x14243ef890911be) (w 0x3842f484368d03 0x2b4508833f057e 0x18443da860316ce 0x16cc34083b10912)))))))) (q (q (q (q (q (q (q (w 0x1d4378815b0f96 0x9843e086ad0eb2 0x1b3c093873f011a 0x10de30c87ca80eb) (w 0x328c3f383330cee 0x9403a82c505ce 0x1d6093873f04c2 0x21412d80330b61)) (q (w 0x32c205840d033a 0x17e4140827f0a6a 0xa4c58e85890b76 0x121c3f2861d0c22) (w 0x1d643da8b67015a 0xce3e586ad0552 0x1f9c17381b9169d 0x1a2c28480330fbe))) (q (q (w 0x283439f8261004a 0x9603a865b00ea 0x1262019c4e50779 0x1d42aa41b986be) (w 0x1f2c15b802480eb 0x9613086ad00ea 0x1f2c15b845f086d 0x1f9c36782610d5a)) (q (w 0xafc65182c51156 0x2a7432e4075811a 0xb0c03a873b0786 0x2b1203ac025011a) (w 0x23639f80251836 0x1ed41d88b670915 0x2b1404687cb153a 0x4a408d85910c22)))) (q (q (q (w 0x38408086f10152 0x1cfc01286cf00ea 0x9613086ad0eb2 0x1d639f86770aa9) (w 0x1d40b183c5096d 0xa4c54340758fae 0x1f9c350815d0d5a 0x13ec27f8b070fca)) (q (w 0x15dc637824d0992 0x1d6428487df049e 0x1f2c39f808d8092 0x24820aec7c100ea) (w 0x14544ee83bf18fa 0x96e55d84fb0966 0x1cfc378815d1879 0x142412d87de82bb))) (q (q (w 0x96e012873f0f42 0xd3c1a185d90999 0x205c1408801033a 0x105c0568293053a) (w 0x17e430e85bb0b12 0x6762278c330c22 0xbc265834106b5 0xfb445a84a7076a)) (q (w 0x15c029805507b2 0x211426b8c35022e 0x1c7413186cf01de 0x18742c78617082e) (w 0x198460586110c06 0xbe2278c330c26 0xb1401786430621 0x132463a402f861a))))) (q (q (q (q (w 0xbc1428d250a96 0x1fd40ce86ad02a6 0x1f9420b8c330c2a 0x113c284808d0d16) (w 0x1d6439f825b0fce 0x1f2c3e080250ee2 0x1ed40ae804900ea 0xcac4c58424805f)) (q (w 0x1562988aa680a7 0x1f5c02a84bf1261 0x1cfc562802f004a 0xbe562873e804b) (w 0x1ed403ac4170fc9 0x57654e8ac4811b 0x1f920cec73f078e 0x986356825b8846))) (q (q (w 0x32c066807b0139 0x27040d783590a66 0xa6c40085490b02 0x1f9c3f280f30452) (w 0x1c7411282270216 0x174c3e0873f0faa 0x184c330861d0b12 0x53424386150fea)) (q (w 0x1f92113c0250f0e 0x89c18082298536 0x534243861d0ba6 0x24ea113c0250f0e) (w 0x112422787e71476 0x2b143e087d7044e 0x1ab412d83c70e7e 0x8a43c3419d833a)))) (q (q (q (w 0x28bc2664227804a 0x1f942a4854b07e2 0x17443fa8851090e 0x98411388e30b9e) (w 0x1f543cf83b3076a 0x943c386ad029a 0x96e39f819d0d16 0x53414d8423151d)) (q (w 0x1cfc12d829d8fca 0x1a2c01287870d5a 0xcd429b425b833a 0x177c2c18649013a) (w 0xfcc03d85490bc2 0x121c06580cd0fca 0x1e7c1d983b504c2 0x1fd401881810faa))) (q (q (w 0x174442885cf0b0a 0xa5c0a6868b11c6 0x1cfc356819d04b6 0x1a2c14e80250f0e) (w 0x943c3873f033a 0x10743da40318d5a 0xb74367407b8d5a 0x1d6419f87fa813b)) (q (w 0x17e43da8c11098e 0x6cc1e187170b96 0x1fd42a584c91772 0x1ab40a488e30b9e) (w 0x1ec39f80250f0e 0x94401887cb0fca 0x1c5c26484ff1772 0x1fd43f2807b0a96)))))) (q (q (q (q (q (w 0x52439f88e30b9e 0x943c386ad0d16 0x89c01887cb0786 0xc0c425407b8d5a) (w 0x5645ab83ad0336 0x1e643a640cb87a2 0x164435687c11a12 0x32c1e88a9d0de2)) (q (w 0xc43e586cf0fae 0xc04065c5cb00f6 0x33601287870092 0x12436780cb1381) (w 0x42c3f380250f0e 0x1f2c1e880cd044a 0x212a018c07b0062 0x8a4018407b9a56))) (q (q (w 0x2b1401287870d5a 0x2a2427640318e7e 0xf5427e81bd096a 0x26f4148827b118a) (w 0xf0c24c832b1446 0x5545f240cb884e 0x14243ef80250196 0xc439f84270d16)) (q (w 0x942065c7d70f42 0x14641d184d103fa 0x26f427e83b706f2 0xf0c21380cb12fa) (w 0x1e843eb85090fbe 0x32e01880250e7e 0x1f02066c2110e7d 0x1242f88181953a)))) (q (q (q (w 0x66e06587cb082e 0x1f943ac828f18b5 0x1f2c39f87b5019a 0x67606580250f0e) (w 0x1f603e88ff122d 0x1744428808d0915 0x1e1c02487cb05fe 0x351a0dec0cb004a)) (q (w 0xb1456287d7077e 0x1e1c39f822b037a 0x6f63f383b1004a 0x6f60de83c70d15) (w 0x7f6012809d0f0d 0x17444288c5f0911 0x1a2c11581fd05fe 0x1243e5873f078e))) (q (q (w 0xec401287870196 0x66c3da41bd837a 0x174442881bd0fca 0x1240fe82ff158a) (w 0x66e39f80250f0e 0x5760de815d0e7d 0x1dc410689d91a15 0x8ac345815104d2)) (q (w 0x1b3c0ae87c10336 0xc401287870e7e 0x5760de819d0de2 0x13243f28c630eb1) (w 0x1fd456288410f6a 0x1cfc06682ff0b9e 0x943c380490f96 0x5743f381bd0196))))) (q (q (q (q (w 0x54413488ca8197 0x1bc401880250f0e 0xba018c0cb033a 0x5743f3803100fa) (w 0x183a012c025037a 0x9455f80f91682 0xebc2738428805f 0xd2c0d18b3b11be)) (q (w 0xcfc69740319686 0x32e3e083ff0be2 0x183c57580f90e85 0x9459f80250f42) (w 0x57608083fe819b 0x244c11088270ef5 0xa4013815d0242 0x348c23f8025000e))) (q (q (w 0x33c564415d819a 0x32c3f3419b8442 0x32e65188ab1386 0x28ac3f38bbf160d) (w 0x1e1c0b5828d066a 0x1b3c0cd81a10196 0x33435680a70092 0x2d9c3ac87a115d6)) (q (w 0x48423f8d230f6a 0x57430780f9004a 0x1e843eb862e8197 0x32c01280fd000a) (w 0x33654a80248197 0x24b402784c31031 0x1406140cd819a 0x1e1a065c0cb001a)))) (q (q (q (w 0x2bac16b415d85fe 0x943d08b3b0c1e 0xa3c6658334833b 0x1b3c3f28759037b) (w 0x1e845758bbf0fce 0x1e1c065860f0116 0x940e78b071946 0x83611f87f883fb)) (q (w 0x67445e81fd16dd 0x183c04587a1004a 0x10a4489419d8196 0x2d1c01380290942) (w 0x6760ce81fd804a 0x183c575808b0e85 0x32c0ce8b3f044f 0x89a065c0250f42))) (q (q (w 0x3340128b3f0f42 0x3406140cd804a 0x554580419d81fa 0x32c3e580c30242) (w 0x13d20cec19d001a 0xb0a113c3ab097a 0x183c04587a115d6 0x12e427a4229833a)) (q (w 0x2c1c5df83ab075a 0x8a40e783c3117a 0x6743078aeb0116 0x32c3e580250f42) (w 0x3340fe40cb819a 0x22f458340cb8196 0x2c1a066c025039e 0x67601288bd046a))))))) (q (q (q (q (q (q (w 0x17142bc83e913a9 0x87c0e182b30eb2 0x39c16a8127004a 0x1dc43f386cf0de2) (w 0x164446689d48453 0x89416a82ff0b96 0x96c11f878684b7 0x1f9c09380250452)) (q (w 0x8a63b886cf0de2 0x73412c85af0c65 0x7ac01f805709b2 0xeb201fc1170aae) (w 0x306c1e18057844e 0x1f9c199845f0f96 0x198401f41eb8d9e 0x89417f85cd0b16))) (q (q (w 0xfe10481c3043e 0x13cc24489950f95 0x197c08b855700d2 0x16fc112858d10a2) (w 0xfc15984e30b8a 0x31ba01fc02505aa 0x9041e383ab16fa 0x1f92034c0251552)) (q (w 0x45e36787cb037a 0x6f61e18b991771 0x45c0aa86ad1a3a 0x38409280a70eb2) (w 0x7ac034868b007e 0x1dc436781270332 0xfe01282290fce 0x1f2c1d8845f10a9)))) (q (q (q (w 0x2de448e873b197e 0x138c07080ef0f82 0x88c112868b0386 0x1f5c01f8221019e) (w 0x1b3c3f387710f42 0x1aa4140403f804a 0x1a6244861d0b76 0x1a408bc0ad0f69)) (q (w 0x6643ac852f0762 0x7ac012823f0442 0x54c11087cb0d5a 0xfc3c3823f02b6) (w 0xfe1148025024e 0x1a6112823f02b9 0x3bc0aecb790f81 0x7ae3d087d701c2))) (q (q (w 0x2742113c41d0ff5 0xba4485422983ae 0xb141128aa084b7 0x38409386f1127a) (w 0x68c3074261804a 0x98407c80fd0446 0x1092130c02503ae 0xfa408d426982c2)) (q (w 0xa5e11f80248523 0x122a14ec8310049 0x14bc1d882b79996 0xb5e42880250442) (w 0x1a401243038fca 0x14645be83aa80d3 0xc0c3e583c3043e 0x17142df85cb00d2))))) (q (q (q (q (w 0xc0e01282a90566 0xa02199c3671a8d 0x54c0cc86ad022e 0xc3c14886f10442) (w 0x16e445882850eb2 0x1f941e187cb05ae 0x184415b42d7804a 0xf0c3e582d70b22)) (q (w 0x1e1c3f2829d0762 0x1e1a15bc2c51196 0xc0c15b823f1196 0x9215bc2a9004a) (w 0x13fc10e42d7843e 0xc0e05c8758843b 0x316219acbf1160d 0xd342174341851e))) (q (q (w 0x1ffc2f8844b089a 0x132420b8c331112 0x349c3cf851b0fca 0xd3e11f87aa8687) (w 0xd661d7805107fd 0x946118a7b0ee1 0x42a1adc28f0092 0x2294307435f8666)) (q (w 0x27cc22487c10b4a 0x1ed446580751482 0x9459d823f0f0e 0x2ba21b3c2a9044a) (w 0x6643ac8787022e 0x1240128223047e 0xd9c3674117844a 0xd9e02482b70386)))) (q (q (q (w 0x1cf440c84110045 0x9b43f3860f02d6 0xaf45a78acf005e 0x1e1c06588af08fe) (w 0x1b3c0eb8b210452 0x9840914023804a 0x2c1c011825b14ee 0x8fc11d82350482)) (q (w 0x8e0658225004a 0x40407c809107fd 0x32c4578023024a 0xd9c07786ce8047) (w 0xeba017c0230ee2 0x347c1bf83b106da 0x1ed403a802f0f82 0x7f405380490c1e))) (q (q (w 0x1dc41b380e1024a 0x45c356402f8046 0xbc00680bd1236 0x1dc41b380e1024a) (w 0x7ac367402f8046 0xbc011877106ce 0x1b3c0f582b68047 0xefc50e80c0805f)) (q (w 0x1f0401f829d10da 0x38407781250242 0x1e843eb82a9056e 0x9410f81c30092) (w 0x2ac409240918d9e 0x9406588d3022f 0x7ac048877083d7 0x24601180251686)))))) (q (q (q (q (q (w 0x8820f5c0cb0249 0x87c30781d70b4e 0x234c0f5810101f2 0xada0f5c023004a) (w 0x124012821f0386 0x7f60f587710046 0x14457c436781c2 0x4940778d230f82)) (q (w 0x1dc41b381fd043e 0x8c04886cf03d6 0x8e01287a10fae 0x1dc415b80e70d9d) (w 0x8c37880490196 0x28243dc40918386 0x1f943da80b900ea 0x25c3f3875907a6))) (q (q (w 0x33412e809f177e 0x24401186f10092 0x1b3c0128b430c1e 0x1dc407382b68123) (w 0x1bc402486cf0122 0x2722048c1c30046 0x1ed419f83e900ea 0x1441d883af0eb2)) (q (w 0x1bc40248091197e 0x32ec3da40918046 0x32fc02883b1075e 0x17d2028c0230de2) (w 0x1741ac80030862 0x17e43ac83f7003a 0xf9c345833f0c22 0x1c7c1e3899d0916)))) (q (q (q (w 0x1f5c3cf871d0762 0x8c37880490f42 0x1e423f8b67053a 0x2d0c35680510c1e) (w 0xb5c04887b5004a 0x1f0407b82b68007 0x24f40e1877116f2 0x943d087d7043e)) (q (w 0xc01186f10092 0xd341a18a188007 0x10341f583b1071a 0x2341fb848b090e) (w 0x16443fa88850c22 0x1d6414880b90b2a 0x2d0c30780790f6a 0x1bc402487d50f3e))) (q (q (w 0xc4c980e10046 0x8a44654003804a 0x8fc3c384fb0abe 0x9411a823b160e) (w 0x1f9a00ec2c50006 0x124034801d013a 0xc012823f0f0e 0x45404c80da80a3)) (q (w 0x1b3c0b4845f0123 0x8fc011847f0092 0x27400180250482 0xa14208823f0f0e) (w 0x1ab405385cd0b16 0x172c2c8811b018e 0x124001802500a2 0x24204cc0230de2))))) (q (q (q (q (w 0x7436781690892 0x1ab404c87e71476 0x162c08d80a7018e 0x1442e585cd0b22) (w 0x2c1c11f847f0092 0x8c37882350476 0x104400180250482 0x16bc2854091850a)) (q (w 0x9410482b7039a 0xf2c59c40998092 0x75c40c816901b6 0x276011847f004a) (w 0xac404085730a15 0x2743b880990592 0x134c104879f0e3a 0x17c11a823b160e))) (q (q (w 0x1044120868b00ba 0x164408d80a70b7e 0x1e1c04883010b96 0xc1128025047e) (w 0x20601186f10092 0x1ab45b380a90e99 0x164408d847f0102 0x1e1c04883010b96)) (q (w 0xc1128025047e 0x20601186f10092 0x8bc2b982db0911 0x2d40578421083e) (w 0x2d3c3f387590fca 0x46c040827104e6 0x172c2e8859110a2 0x1e7c38e80910602)))) (q (q (q (w 0x1e1c11280490faa 0x8d411d8b07047e 0x904345805d00be 0x8c3788003004a) (w 0x17c41d881808103 0x142048c0490916 0x146048861d0ba6 0x28ec00e84491359)) (q (w 0x2c1c04080510fce 0x8fc11d82350f0e 0xc1128049004a 0x1f041be81fe803b) (w 0x7ec55f877101ee 0xc01186f1004a 0xcd2028c01d01c2 0x75c55f82c304d6))) (q (q (w 0x14400e80e1004a 0x1dc407b815c80a3 0x1bc43d087d700a2 0x7600e80e10046) (w 0xb1412d8c971359 0x6740c682250092 0xc012823f0f0e 0xd2c23088de80a3)) (q (w 0x14415f825d0c1e 0x1ed403a8a4d0432 0xc0ce8025152a 0x18445224003803a) (w 0x762ca8591110a 0x7408d80e10005 0x12404687b50606 0x1b3a001c0230de2))))))))) (q (q (q (q (q (q (q (q (w 0x12400e805193aa 0xc0c03a80030ee2 0xe3da80230de2 0x2ca413f80ad0d59) (w 0x22342e586f110ee 0x94c3c3828f0602 0xaf4112823f01c2 0x1f2c024893d157e)) (q (w 0x940eb80cb0006 0x9845028d28803b 0x8e065804901c2 0x293458386a30439) (w 0x172c2c880230e86 0x328c3f3878706b6 0x1f943ac801d04b6 0x943eb81d712c2))) (q (q (w 0x1fcc432401d8f6a 0xd7401240238e82 0x1240e1802e80eb 0x7600e80750ee2) (w 0x9400181bd0f95 0x1242c88050805f 0x32c457811680a3 0x20614b802e80eb)) (q (w 0x23600185550f95 0x104420680ad0eb1 0x21a42e5897d0bf2 0x1d43b8803f15ee) (w 0xeb446f833f068a 0x1ed43d087d70786 0x2043c3802f044a 0x1ab40ac868b0d9e)))) (q (q (q (w 0xc3e5808d02aa 0xeac0388baa807f 0x1f9c3a089bd08e2 0x1e843eb82c505ba) (w 0x1f2c1e180810f0e 0x1b3c01f801d0006 0x3942fb83dc80e3 0x46c35b833f01c6)) (q (w 0x17c2c885f9075a 0x59403882ff0b96 0x1243cf871d0d9e 0xf0c0408787044a) (w 0x1ed418180030f96 0x904345803f0de2 0x1a2012c02f004a 0x1dc402885cb1196))) (q (q (w 0x2043c38049004a 0x1bc43da802f0606 0x1f92012c759007e 0x125c20885071a1a) (w 0x6441e1884b06ca 0x1f2c02487a1033a 0x1e1c017801d0006 0xe3ac80250102)) (q (w 0x20c200ec1611949 0x3bc35f4025847e 0x1564200853c805f 0x171a01fc3c312fa) (w 0xe6a024c10f021a 0x14611f8c6b16f6 0x345202fc5090d2d 0x269c21640698ba6))))) (q (q (q (q (w 0x115a038c4fb14ce 0x1d612a85bb0af6 0x95457e820b055d 0x17e02f86aa8103) (w 0x25fa046c8bd054d 0x23447c827306d2 0x18e40eb854d093e 0x236173823f0616)) (q (w 0x23604681cf11a9 0x24618681ef133d 0x7bc2de409985ce 0x93c2bb830b0382) (w 0x11244b7409d85ce 0x29741be81de813f 0x330c3a781011666 0x23417386bb0006))) (q (q (w 0x2dcc0518b5b17be 0x1a6404686790296 0x2760468bdf013a 0x1d2c0468be106c9) (w 0x28d2057c09d0ea2 0x1d440578163014a 0x1144620409d813a 0x4f404c815b0ea2)) (q (w 0x1aec00189fd0cf2 0x29c0e288ad0e9e 0x2d6c3a486fb013a 0x1a6404687290146) (w 0x40459183e28133 0x103419f83f8813b 0x94c13f85b90bfe 0x6d40e088f7173e)))) (q (q (q (w 0x924057c30b050a 0x13942ce40b585ce 0x9bc4ba8474818f 0x25a42af8453072a) (w 0xc2a063c2e7018e 0x2d42de824f03de 0x58c0ab8b65038a 0x2f7c04682e70146)) (q (w 0x27c2fe40b58132 0x2d40b3409f9312 0x1b4404f86c6816b 0x28f4193897e813f) (w 0x2e843df40cb8a52 0x32c58e85090892 0x1cd466187c30526 0x1a9204fc09f1986))) (q (q (w 0x27e04f86911986 0x2e7c07081e91741 0x22dc13f8253057e 0x18042fd83d70b76) (w 0x27c4978b910f76 0x2f7c04682e70146 0xc5b281270132 0x13945e6409f816a)) (q (w 0x2ccc04e826f03be 0xb9c05a809f1386 0x2ba04ecbdf011a 0x28c04e85bd0496) (w 0x2645ef808d05ce 0x23dc64d409d96ca 0x276c352409f8496 0x9bc15f89c301c2)))))) (q (q (q (q (q (w 0x17c5d08b4f0892 0x1a5c04f85bd0006 0x2740e280ad0d4e 0x23417380a316ca) (w 0x17e093809917be 0x13ec5a78813007d 0xfe02f82e700e2 0xf5c352841d0f85)) (q (w 0x812038c40d081e 0x228c0c6898f091e 0x2f7c01f8b9f00be 0x2e7c62282e7011a) (w 0x2f7c04682e7007e 0x1a9c0568b90807f 0xb9c01f809080bf 0x31c274403f811a))) (q (q (w 0xd1c5ba409189f6 0x16f40d2800b18ba 0xc340a98b4b0366 0x2341738bdf0c6e) (w 0xd245ba4099807e 0x276263831d18ba 0x223c1b183d50075 0x143c263831d013a)) (q (w 0xaec561826d147e 0x92c2de8091173e 0x54c0b08b4b1146 0x2f7c31b830d0132) (w 0x24601f808d05ce 0x2c5420080c7199d 0x58445189690abe 0x2f7c31b830d02a6)))) (q (q (q (w 0x12fc27d803f05ce 0x24604883230942 0x2ae406183fb0075 0x7cc0ef800508ea) (w 0x9b45e68b4f0a06 0x30ec4c7826f04ba 0x24452d88ab0496 0x2d2c186816102a6)) (q (w 0x2345ef803f0c6e 0x146201dc2e71146 0x11ac221403f9242 0x2661e1807a8123) (w 0x27618e831f0779 0x21d204fc9b90235 0x12143e240af88d6 0xf5c38440b58f9e))) (q (q (w 0xc3c5468c6a818f 0x194c1cb83bc8197 0x8dc65082bc819b 0xa0412981990436) (w 0x1d6c2ca85b7143e 0x258465088b081c7 0x1f0a071c0e3050a 0x7540bc8103041a)) (q (w 0xec07187e903ae 0x2d0a071c7a50146 0x1bcc07180e5847e 0x1f340f3868c81c7) (w 0x4a4097812b0d5e 0x1b443d287db024e 0x11444f787cc821b 0xf5c69b867506de))))) (q (q (q (q (w 0x28142c988b70006 0x4343db875b0172 0x40c37986d10f86 0x15ba087c0e101f2) (w 0xa1c1eb808505b2 0xa0c20782ff0516 0x16dc44285cb0f12 0x22042ca859101c6)) (q (w 0x66419f80b9140a 0x1b4411183af0eb6 0x13c3db810d0f86 0x31cc30f86f3020a) (w 0x38439087d91676 0x13e10f82250552 0x2e3a042c95f171d 0x43c5678a4d12ba))) (q (q (w 0x21416040e392c2 0x13a042c961149a 0x119a027c08501c6 0x341c33e839f024e) (w 0x22dc3308256810b 0x43608c859e81c7 0x43e33881330cd9 0x43c0a481370d25)) (q (w 0x9541438170821f 0xb5437a4115835a 0x4de1aa86f6822f 0x32a0aeccb70f99) (w 0x62c47440cb847e 0x6061478cec82e3 0x2ef20cec9730c79 0x6ce2e581ad90ee)))) (q (q (q (w 0x1f0a0dac1951531 0x1f0a0dec7bb082e 0x226439541c19066 0x73622884171866) (w 0x7a63e68c350da1 0x7ae366812f0ddd 0x248a0f7c3931375 0x268437e41f388e6)) (q (w 0x1a6433c8b5d114e 0x28c433c41fd8db6 0x56c0aa81f08417 0x1aec0a08750841b) (w 0x86e3a5875510d2 0xf3210ec1410d75 0x4a433c86db014a 0x8743a886bb027a))) (q (q (w 0x2dc210dc6990436 0x2b4c563830d05da 0x219c3a8421d991e 0x1d5410e8679028a) (w 0x8a610d81270e96 0x50c105c20b0ea1 0x8be3a58755028e 0x1d54097812b0415)) (q (w 0x8a436d420b8e96 0x86c11787470416 0x87436d421b8d76 0x1aec117820b0e8e) (w 0x2941f7420b824e 0x4a40a086db0ea2 0x1a643a587550d76 0x294678420b8416))))))) (q (q (q (q (q (q (w 0x51434c86db0ea2 0x19e435d813d0256 0x268a105c21b0416 0x29424d421b814a) (w 0x1b6c09586790792 0x86e35d81270436 0x2b4c5b8805900e5 0x51433c89e10542)) (q (w 0x86c3a881410d32 0x19e41dd81270d76 0x1aec10d8751028a 0x90c56989e080b3) (w 0x80406889de8437 0x49c1888bef15a6 0x792100c21b078e 0x1a640a08751024e))) (q (q (w 0x33c20f2c6bb0402 0x51434c8751137a 0x1d540f28679027a 0x16602c86bb0e96) (w 0x1a643a886f70cf1 0x1b6c094812f0256 0x1aec3a5875500b2 0x51409781fc80b3)) (q (w 0x49c3a884770282 0x4a635d80590416 0x1d2c3aa87eb1095 0x16602c8129024e) (w 0x4a402c80a50931 0x4dc2cd4059824e 0x82c09f86990e96 0x1d440a18679024e)))) (q (q (q (w 0x1aec02c8747028e 0x20417d40598eaa 0x174c01081c9051e 0x9542bd82af0b76) (w 0xd9455483de8253 0x257c48b412b824e 0x26fc2948546826f 0x19643f08aa5051e)) (q (w 0x840948be9130a 0xbac1628193026e 0x7ec28285170992 0x82094c003122e) (w 0x4a43c285091516 0x141428b81f517be 0x21e2094c91703f6 0x4ac1e185291966))) (q (q (w 0x1dbc5528be9137e 0x1dcc3b1875f0a86 0xb145ef81930252 0x23fc0fd81f505d6) (w 0x204c31f4129922e 0x64c48b88ff0252 0x91c63741298a0a 0x4ae461850507be)) (q (w 0x4de093819310ca 0xdac28e81fb122d 0x1fac1fd81f3067a 0x4aa09ec5050326) (w 0x159447f83c3024e 0x64409b894f027a 0xbac58a412b8a0a 0x257c01041378322))))) (q (q (q (q (w 0x1e5c0a78d42827b 0x1de404e8ce1078e 0x49c461812b0016 0x53e51b87888257) (w 0x1d7c35e81470ed1 0x146424784748393 0x2ae401f41e5865a 0x79464182a702c2)) (q (w 0x6442b1855f0802 0x230c12285050316 0x26dc36e403f85de 0x1af43b387690eca) (w 0x4a401f418b8146 0x2fac57e86dc807f 0xbe017877c83cb 0x112469684890ed1))) (q (q (w 0x21442a385290aba 0xbf42e785d10fea 0x1dcc2a187630ebe 0x1eea0fec5170992) (w 0x259c244820192e2 0x172c2e885bf10a2 0x12240778c2c8437 0xbf46a2877d0d7e)) (q (w 0x3bc3e1421b8436 0xbc386828f01df 0x122430e857b12ce 0x11241e1821b0b2e) (w 0x7ec47f83b103fa 0x4a409b8917058a 0x64c282812b007e 0x245c1e188fe8437)))) (q (q (q (w 0x1df447d87ba843b 0x259c47385c30f86 0x26a410981c08453 0x21dc2df866b055e) (w 0x87c0108c490b96 0x31bc0518229005e 0x86c4df8529043a 0xec426481fd04aa)) (q (w 0x7ec0fa88ff0a2e 0x64c48b8137058a 0xfc09581290a0a 0x3be07786d0807f) (w 0x36201fc03f0005 0x36620180db037e 0x9f206dc23f06bd 0x1eda09bc27f180e))) (q (q (w 0xa8c00941bf815a 0x35e00a80d70542 0x1f1c376812f0d95 0xcf401c80768383) (w 0xa01cc24f0782 0xec35e80778ada 0x11b436386d10d8a 0x54224805b0072)) (q (w 0x140c54b41fb801a 0x1dc0c541fd849e 0x1eec3e684790076 0x7ec01c812f08da) (w 0x70400a84490b3e 0x345a281fd00b6 0x1de688820b0256 0x62c20b88b90005)))))) (q (q (q (q (q (w 0x1b9c05384790076 0xe4050846d01ae 0x1bcc37486b31912 0x7040fe805b00ee) (w 0x34445a2820b0256 0x11240938015001a 0x2401a80de8073 0xa84151800e8013)) (q (w 0x37c1768036801f 0x242f7800f0612 0xcf2004c3fb0806 0x322400483c117a2) (w 0x70401c86e30dd2 0x49c5a281fd049e 0xc42004cd110256 0x4bc30d400f801e))) (q (q (w 0xd41ce40378e2a 0x242cf800f006e 0x2d140e0824f0256 0x2601c81271a22) (w 0x3312007cbe90d11 0xf3c01040318062 0xde0a68a54806b 0x293c01b8b830efd)) (q (w 0x1a1c0a28c64806f 0x1af40a2867a8073 0xf5c45d86d880ef 0x224465a8b8481af) (w 0x6dc0cb40df97f2 0x62e135825e8257 0x1f340dbc52b0cc5 0x7f60568bbc83f7)))) (q (q (q (w 0x31a2105c7510ed2 0x205210dcafd11e6 0x3f454a421d976e 0x8be66d87048453) (w 0x17fc428848700bd 0x90e41d87cc846f 0x2e02123c0f90ad5 0x2bac09242498432)) (q (w 0xba40bb82490586 0x2db400a80f9048e 0x91e0d081a30452 0x143463942499032) (w 0x1a4300424b8202 0xf5c68b840f1636 0xffc3e1833f0696 0x92c09280a715e2))) (q (q (w 0x11b44ff816a80d3 0x2c6c04788a50122 0x94e090812515e2 0x95e46f834b0851) (w 0x484093825300d1 0x8a43ed87890496 0x66a129caf11a2e 0x23c4128b1b0122)) (q (w 0x2c62048c0f9024a 0x18042e980d3117a 0x2441ff833f00e2 0xb141748127014e) (w 0x3e42b58825024a 0x95c68b8b1b04a6 0x88c110822515e2 0x76412382490942))))) (q (q (q (q (w 0xec01080a30452 0x1e2c1eb81b68123 0x174c069877d0d3a 0xffc19f80710c02) (w 0x107451e899680e3 0x19843fa85c70d62 0xbf42e585cd0b9e 0x1c401588a50892)) (q (w 0x7c41628127014e 0x2c6c2b58825024a 0x1c611481d901f2 0x88e5a181a304ad) (w 0x8a42508071198a 0x91e0eb835c80e3 0x894034898b1149 0xa040cc82210336))) (q (q (w 0xbf42e58877118e 0x2dbc58d82c503e2 0x13c0ec8af115de 0x49405387890fb6) (w 0x8a41258121024e 0x91c25080710446 0x21c458040698146 0x2f1a111c8af01fa)) (q (w 0x1c9c3438c650c52 0xc1c11081a10f52 0x15ac5b282c505c6 0x20940ab883d1636) (w 0x88c0728cc501f2 0x1a6010809100d2 0x3964f5898d0f15 0x229c4d08b5d0c69)))) (q (q (q (w 0x49c09c81c10072 0x1f1c0c9818f032a 0xcec441889d08ea 0xc1c09041398672) (w 0x13ac3e98be9043e 0x38407381c30dda 0x18742bd8967055e 0x9543ed870f1866)) (q (w 0x1d5436581390006 0x64c0c784ab032a 0x157c162889d0f8e 0x220c22484af0962) (w 0x64c0ca82f10eda 0x4e625784b10abe 0xb143aa8c510f61 0x1b2c0a388830892))) (q (q (w 0x1f1c25784b10abe 0x4e42de8b17113a 0x1f6c0c98195031e 0x2c941eb84828273) (w 0x189c1b7837d0f7a 0x1e0c11f8be90fa6 0xc3d4880310ba 0x32c43878b810956)) (q (w 0xec40c78193032a 0x1f6c25784ad0a2a 0x70609c889d0f8e 0x63c0ca824f0071) (w 0x2e0444e87c70326 0x2c5c39e86ca8447 0x32c45c082250446 0x4e4393889d0f8e)))))))) (q (q (q (q (q (q (w 0x7040ca8193031e 0x102c445854a8273 0x64e07b8604831f 0x1fc2007c061001d) (w 0xc8457c41938326 0x3e0078020832b 0x30c0e0c3c31225 0x329c3f44223811e)) (q (w 0x3944f5875e8453 0x105c4e3840a81cb 0x2fa2123c7e10f92 0xec405182471596) (w 0x91c1e38b44848f 0xf4c053891307f2 0x30c0148931004e 0x1222061c223011e))) (q (q (w 0xf92111c685189a 0x102a061c08f0186 0x262c4154247900a 0x5544238499092e) (w 0x4e404783210182 0x9261e180c31226 0x244c20583b1138d 0x29c05180c116ca)) (q (w 0x92e124808f07a6 0x94e19b837707c1 0x96e047837d07c9 0x66c124824b11b5) (w 0x30409080270492 0xe1421f80c3011e 0x23c580825304b6 0x92e04783e48337)))) (q (q (q (w 0xdfc12d8cc50df1 0x66c04780bf0496 0x4e40ca819b8186 0x66e0cd83ae832b) (w 0x6140c480550e35 0xa4662817d030e 0x65408080ff0336 0x4e4061808f0642)) (q (w 0xf920cac08f07ca 0x15437c419b9616 0x5e4575819b07ca 0x5f40618cc50642) (w 0x2d92047c139011e 0x66e06180bf0492 0x1eec352814b15e5 0x22dc09080e10872))) (q (q (w 0x29c0cd840b0bf6 0x2fc093824907a6 0xdbc06181950146 0x52c21f81208297) (w 0x23c0148913075e 0x23e0ca81270186 0x30c0ca81271341 0x215a047c08f0496)) (q (w 0x14ac11440c38546 0x145a0a5c5470a96 0x277425987dd048a 0x66e09c833c832b) (w 0x21a2124c13910c9 0x4e4462424b8272 0x96e09c889484a7 0x4a12fc1391379))))) (q (q (q (q (w 0x4e43f940138272 0x9ae09c8af884c3 0x2532136c1390c99 0x4e442d426f8272) (w 0x9ce09c85dc84e3 0x9ea13ec1390e3d 0x4e4584427b8272 0xa4609c897a84ff)) (q (w 0x30fa14bc1390ded 0x4e45e1429d8272 0xa9e09c8cdc8547 0x65a15bc1391315) (w 0x4e46a341978272 0xb6609c842685af 0xdca175c13910cd 0x4e451842ef8272))) (q (q (w 0xbee09c863e85e3 0x5da181c1390a61 0x4e42ed41778272 0xc2609c83d4860f) (w 0x2de20f3c13903cd 0x4e40dc43218272 0xc9e09c83328373 0x29fa196c1391205)) (q (w 0x4e413443338272 0x14e09c805284d3 0x2a8a02ac13900a9 0x4e401143358272) (w 0xcde09c835e8047 0x72102c1390409 0x4e4431401d8272 0x36e09c80da8673)))) (q (q (q (w 0x236a095c1390255 0x2c4c5e74139847e 0x2c3a19dc6a10622 0x49219ec8db0d42) (w 0x2dfc00689930182 0x23841a1c21f03c6 0x236c589833d02a6 0x4e4103433d8272)) (q (w 0xabc12a8002840f 0x24bc14085b50b82 0x264c11089290332 0x1d4410381c303c6) (w 0xb143b488db0622 0x2d2409c833d0616 0x4e446d833d0616 0xe6a103c03b0273))) (q (q (w 0x20c410f81cf1596 0x81e1038139047e 0x32a19ec231178d 0x32e11f830f05ce) (w 0x1a841888b130679 0x15e411942e7847e 0x87c0e182b30b8a 0xccc3b486c901ce)) (q (w 0x81c37487511932 0xb1411f82e7024e 0x30e45e342339162 0x22c44bb823305da) (w 0x39c3644233847e 0x2a411081991102 0x2c4c5e383810d4e 0x49c10386e90ed2)))))) (q (q (q (q (w 0x8cc1828285047e 0x2343a8803f05ce 0x66454880a2811b 0x2f1c11084c90702) (w 0x5c417383050736 0x7dc119823f011a 0x4b405c8d12811b 0x5c605c8468825b)) (q (w 0xc6c43741f78f1a 0x8245f442078632 0x151c26482e48467 0x1ccc458864f050a) (w 0x81c397866b047e 0x1e9c64c82330a56 0x1e8c26980030076 0x1b84618808c8467))) (q (q (w 0x102405c8411082e 0x191434f85ff08d2 0x9543d18527094a 0xc6c18a80030f1a) (w 0x8cc5f487610632 0x17fc0b8423389a6 0x81c03886450dc2 0x1c63d1878d0a9a)) (q (w 0xc9400081ab033d 0x25f41e182048003 0x152c63184110f2a 0x16ec3278beb0002) (w 0x2e455986010bf2 0x1e9c01f80910dc2 0x1e343d1828f00e2 0xc119877709a6)))) (w 0xcbe90412 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102811518394423),(1,114),(4,1139533865859399713),(7,128654538571807),(9,98967590600851),(11,657604719695413264),(13,71031476136694140270805023),(14,8301971694054998024345),(16,1425454),(17,1139539913442082976),(18,13960224943),(21,986393883255758912),(23,981890276178485275),(24,129204361511050),(25,1067482319404187819),(26,13490069550),(27,123158188458017),(28,6641602578039987511329),(29,16980123835),(30,6457139636505010118790),(31,16979959863),(34,32040223946949318993838107),(35,2332739577330310856679650824142879),(36,114852565094406978030247963),(37,1067467472708444296),(39,102816082641016),(40,9298212983018720977048),(41,1013430325702033561),(42,1058470171944370350),(43,138554170278055),(44,442401),(47,846818694760563543327973761079),(49,7158124918505697648785),(50,1523798),(51,19948973277228446670471174),(52,842267698989522990),(53,71032103555721862493626539),(54,7708172398803540427430645098569757),(55,1012672734756945604285275889698),(58,1072109273214080734491128037431),(59,837748702038147105),(61,1013424278388211872),(62,9335110961571560800400),(64,6369444173129812637842476311650351),(65,2028471242300489109506482273075206),(66,8302021228153206456353),(70,1053965471060451424),(71,1728663),(76,123708078686368),(77,1010270902270517682980631511090),(78,1843395),(79,3914940843157395123115444261830678),(81,86),(82,1777718),(87,139103322202307),(90,343041848662060286301341744304889037848601),(97,106114214789273),(99,284753715308100461477128036381),(101,1053948428227567776),(102,9298226494919262388396),(103,11745411217),(105,11806461178467179749408),(107,34760011924706101771321366),(108,4482947376886669760739649415938182),(109,1139539911294550191),(111,626455997006279913567046213662),(113,126035128862779262621941786),(114,138551351525437),(119,119854820974619),(120,15385102504420222361626),(121,114859759342597481028821024),(122,12765628834200420605963),(133,139103993200816),(134,123155503128607),(135,711652313672458273),(138,427413762655321143917864083924467887513646),(139,9297870615429802868765),(142,869282149592932502),(148,139102919172151),(149,128105185665196),(150,26296534919090934823247901),(152,1008893188151312417),(154,11409694766),(155,93702597957880921314410536),(156,8634085138927956779104),(158,12684992558),(165,113648325211661136739237944),(167,1008911879311917089),(174,1008926171352244253),(182,80273610948643),(185,1338782651207984607975840436797446),(186,23757406307),(187,98967590600871),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(192,309521584070553915114050027549),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(197,12685099187),(199,36573843362474465589395478),(201,27506087995559712257204246),(202,129757607370932),(203,98967791960232),(205,116561924391106),(206,37782326473739374294351901),(210,95668787273862),(212,103371201222221288081719318),(214,15237528551280588808214),(215,3874140543242767532066),(217,11843327641718031310870),(218,9335043403179238064309),(219,37783396492984790827851801),(220,123709890887840),(222,1008926169338945623),(223,65974388858903),(224,15100731527),(226,10604445719),(228,1008911882129981473),(230,299616249703454172813558284317),(232,129204428857517),(236,11745353782),(237,1058448727440834699),(238,837765199746654346),(239,1053962721006289067),(240,1053937981860438154),(241,1053944578930204810),(242,767579045237236939775961128998),(243,1013416579524927633),(244,12766155771300345954363),(245,1053929181337624609),(246,1414190210337841178),(247,299616249482075199291347124249),(248,12886147129),(249,139103053750477),(251,188020985094175),(253,554634920774896850668200845337),(254,93695994163116321169399833),(255,129206173704365),(256,1008926169741352987),(258,139103322218704),(259,1666400589724934211),(261,767590531065540951830738436121),(262,123705863954489),(263,123709823656081),(269,284755831075917288663650066470),(270,2535600816705977789725482202652727),(273,871585958248666644077842006032),(275,12618117929805699014681),(276,138553498501209),(278,7870367244415686452791706793541649),(279,7084207325725359611937),(280,106114617548960),(281,106110053277751),(283,8701708382996231855811773403160608),(284,11745435793),(289,1135030266030391389),(291,240186967199498103152007438358),(292,1139534415279964320),(293,1139534415615557826),(294,1384593),(297,8301989710652933456032),(299,124256693567623),(300,1639370194860736556),(301,1139532216458084546),(303,1013429226861772953),(304,1139539912905294018),(307,117269494144196338226946082),(308,1013430875458117785),(309,120410080821402),(310,98968060395688),(311,9335038905077705801922),(312,1139534413803561113),(313,1013431426891784386),(315,544759813944144032382082695302),(317,121510599155912),(318,14228791490),(319,106114953126063),(324,123617129618052973334986786),(328,8302021233650899099801),(331,1013430875457790097),(334,8043622688235273388190),(335,2028399433919380983149711151349784),(337,98967590625448),(338,299616551934913580619228512281),(339,1058466322378703002),(341,8633913962000344662043),(342,8670951598876112199773),(347,1013431426891710658),(355,1000285777286429109445917474850),(359,123709823778905),(363,1139539912368390332),(364,15100747921),(365,123315045737123898500644930),(370,9298212983018318332079),(373,1139534413803282585),(375,869298094256513184),(376,1139534413803233425),(381,1139539913039552706),(385,129207784661131),(387,130306356625602),(388,1044956624149086402),(400,129207314694298),(403,1139539912368292016),(404,14499591248083033849922),(405,123708548317337),(406,1139539913911894204),(407,1135037413930401981),(409,7121294495597542572193),(410,1058466323519602882),(411,139103993036976),(412,1139534415615631554),(413,869291496851210400),(416,299610809168213914324107051039),(417,70729023428980979902177432),(419,1646727),(423,869295894897615001),(424,15101288653),(427,71334297747797115429912608),(428,128657491804331),(432,15839338695),(434,139103321997472),(440,15772262545),(442,1486246156249423882),(445,129207314784426),(448,869298094323654809),(450,1053962173263995018),(451,1855580357618237472),(452,554634920996343333100349292573),(455,284361177655804617240852458975203837999482091549876258),(460,127558181560496),(464,138554170417353),(466,8264551217671906443296),(468,981890282486972449),(493,859166961513258265664530341919),(495,123158188392481),(497,120410080493714),(510,16913440985),(533,15034163352),(542,8301755495981364944926),(544,120960977551507),(556,123314123386407213708361757),(561,123314123386405015691821122),(562,2515266406971510306941989988876316),(564,22951780374),(567,16980336845),(568,139103322202328),(571,138553499295962),(572,704545),(573,138553297944777),(574,9298167939876360110234),(577,29319845736440270149992480),(582,124527033810825405953998873),(584,37783396492986989851140125),(592,1917155),(594,36574249186331140179812377),(595,32947139636544433371283490),(609,15235367079),(614,197919140020264),(618,120407194804371),(619,12765583798203610259485),(623,11585037204685372932122),(624,8744815164407733076134),(634,1135035764528775371),(636,8302030243596516425758),(640,139103993028781),(646,128657491312775),(656,34760011924706101771714630),(663,13960085671),(668,103371201069098900751310918),(671,16913440948),(672,37781108803955435071840278),(673,105565598990393),(684,9335156006915294232770),(685,1013431425616298014),(691,14351864145614343323654),(692,106115020251311),(693,846779544954421395),(694,299616249518986732075724759071),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,15570837649),(700,3514655),(701,3547451),(702,1860050425496748082),(703,837768498281513018),(707,3514649),(711,3547421),(712,3383583),(715,123158187999289),(716,3547423),(720,26575978542),(721,26307543086),(725,15772262594),(731,3449143),(733,3547447),(735,3383611),(736,3416379),(739,14020088512500852293692),(740,80273610948675),(745,3547457),(746,3187043),(747,15772377233),(751,14942313105852063088706),(753,3252579),(755,684626314170589215),(757,3318091),(758,981890278393356352),(759,711649014735487006),(760,12987070831177367224352),(761,12654984380961251581974),(764,3383639),(766,284755528881373903497283764246),(767,3514711),(769,3383643),(771,284752808613717738307371589654),(772,3514715),(774,284752808613717738307371589657),(783,80273610948728),(784,1053922586415644778),(788,37783211944479808718872593),(797,12765561280206010277917),(800,3416435),(805,15839338641),(808,139103993200809),(810,11806208973589243494429),(816,3416445),(817,4464634531228745654297),(821,3383667),(830,105563720646689),(831,62871484833978003927744538),(842,5608467799828595482657),(848,106115020226720),(859,86441553801710807428620317),(860,1008911880251703329),(865,107215268880415),(875,1135035764528775372),(876,12618090910408166268950),(894,80273610948662),(896,129207314825370),(898,864771402066083904),(899,13960085673),(900,225331384312115152915699851293),(901,3911155618682440335366),(902,4362543132),(904,981864992377716826),(907,71334297747781722267123744),(913,9298167939323516395550),(915,1135006073687965820),(918,15772377223),(920,53332555817014),(923,309521584070535900715876286496),(924,27808651550416138681237526),(926,4612122915974116933661),(928,16980385997),(967,106114617401483),(969,37783211917454912755327005),(983,2535585955985303265378411156332566),(988,106390084357094681826557981),(1006,124806650757288),(1014,1654985),(1015,1292568831210225696),(1018,3449209),(1019,3088705),(1022,8264979067335235330075),(1023,29319698112917294823981078),(1025,36574286124865180886564896),(1027,2892063),(1028,3088695),(1029,37782916774043986778521632),(1030,2892091),(1031,12802558334100885135386),(1032,129207382008018),(1033,15839617219),(1034,916113412467674390415538610231),(1037,1585320401054523424),(1038,86441553801713007995387935),(1039,708131022280062442320593084447),(1040,1704007),(1041,106114617491601),(1042,10738720915),(1044,87971601784967),(1046,1008911880251637793),(1047,869290946021433483),(1048,13960085679),(1049,11437526296992653131814),(1050,11806479192865622130736),(1051,1843360),(1052,2629947),(1055,8154325639884241059904),(1056,139103993397456),(1057,139103993348298),(1058,14020088505352482938909),(1060,309521584070576447957808676896),(1061,15101264032),(1062,80273610948694),(1063,3121523),(1064,3514721),(1065,2892097),(1066,29319845686888028321480733),(1068,29319845686869884500394006),(1070,810742502201499705),(1071,37783396492986988307603485),(1072,2580767),(1081,120409610993822),(1083,3383607),(1084,36574286084320138514333728),(1085,2629943),(1086,1445686270402805782),(1087,2810167),(1090,3449175),(1091,1292580927314640918),(1094,26296202859679909463449626),(1095,86871821705350),(1097,36574286124867380379582496),(1099,15033114678),(1101,102815075917963),(1103,14315123807345938333762),(1104,5866762749257175728218),(1107,986376289995923603),(1108,842261101920067731),(1112,106115490054319),(1113,849264650346164774728439889952),(1115,3416411),(1118,1433769),(1119,12765664863547799822362),(1120,1135013220848730158),(1121,139101174341792),(1124,138542827675707),(1127,1135035756071886909),(1128,1008926169741123611),(1130,139100771688618),(1131,96718529974000387191210001),(1132,128657893621807),(1133,128657894260832),(1134,138553499271261),(1135,1704071),(1137,11806208971939372072977),(1138,1062977070576525478),(1139,287236849089221411937397956634),(1141,7084382987553988771984),(1142,37783211994006760236449824),(1143,37783211921949166198521888),(1144,309520072027714081350872203293),(1146,138553499279555),(1147,139103992938665),(1148,102816753819802),(1150,614471),(1152,13872496542212319518776),(1154,1134993975368638494),(1155,3088755),(1158,1135035764528881872),(1159,455612715245090992391564951686),(1160,1053947873034969143),(1161,13959880839),(1162,13651153631026661179442),(1164,4464580488031405129753),(1166,1053944579131490442),(1167,83567246254135),(1168,9335115465721481019580),(1170,71032730812568866141749294),(1171,108862389870731),(1173,309521584070553912365539541018),(1175,8264866511979503099959),(1176,15772377286),(1177,11806970155047147929632),(1178,1589837195895308344),(1179,139103993348266),(1180,11585343440663337033754),(1183,7626953570371634206016490371997718),(1184,139104597401820),(1185,981886983951605787),(1186,864777997994369054),(1187,107215269077047),(1188,13651108582383788974135),(1189,6862972516324592582815),(1192,19647258430258388293386262),(1193,1008885487811026975),(1194,53332287078425),(1195,139100838338653),(1196,13960224937),(1197,37222278495847171376844260680000602142),(1201,96218408771723),(1202,1053944579131490459),(1203,11585073225236054728730),(1205,106114214731921),(1206,15839396041),(1212,1693488158186602552),(1214,15101296856),(1216,1396207697464320022),(1217,11437499272096353927190),(1219,91819892490375),(1220,36574286205931623916429337),(1224,1008911880251441185),(1225,96768768565387),(1228,13959913611),(1229,129204361584779),(1234,1135030815786868896),(1236,13651113095329869389874),(1237,123705729695889),(1239,129207314809030),(1240,1139534415481479341),(1241,79168461463583),(1242,95667175735327),(1243,29319808829440772280672285),(1253,13959503921),(1254,931027631282565655659077173273),(1255,105563719933982),(1257,26599578080272879938953242),(1258,10551803340134145040406),(1259,981886976972283931),(1260,1704011),(1262,15839273129),(1263,87421443293329),(1264,106115221364881),(1265,96718677800160054364004384),(1266,16926990841650492131721238),(1267,1622161),(1270,58336574452651509752668299),(1271,1843402),(1272,123708548259985),(1274,10671570977),(1275,1843398),(1276,13556654151),(1277,15704457263),(1278,106113543618705),(1280,8043428983966091583535),(1281,139103992930473),(1282,10551929453568162258970),(1283,299616249518986732073845473305),(1285,15772287115),(1286,106115422855328),(1287,19109802615014329022975860717146882080),(1288,29319845722928921377816598),(1289,36574286156395326617550880),(1290,123709823385745),(1291,12987052816778589241376),(1293,8301872591221346213946),(1296,711652309981650974),(1297,123709354016928),(1298,1058469622188777682),(1299,123708548587673),(1300,1585381974309797920),(1302,139102986379445),(1305,4381495706021261461097490666356870),(1308,114909770924184),(1309,139103993299125),(1310,1022573837773095336522956595222),(1311,1139540460647653546),(1313,13873572905823675023437),(1315,139104060408025),(1316,1908944),(1317,106115489857681),(1318,102816485294234),(1319,1008911879848075288),(1320,11806853013625329090592),(1321,1654919),(1323,129207784661197),(1324,554644893711891847116704972826),(1326,542278793642921171429886263318),(1327,29319808829438021958082586),(1329,711652312061845537),(1330,102815746965650),(1332,1139516820744831129),(1333,1053925883809448025),(1334,12953444518),(1335,1058452027854921882),(1336,129207314342035),(1337,7674696811761380884625),(1338,37782916796570231252451357),(1340,29319808829438023770046493),(1341,11806479192865622130720),(1342,11806479192865622065184),(1344,1139544860908806325),(1345,103366643843242),(1346,37783396492990289057087520),(1353,1932097572362125344),(1357,106115422945453),(1358,15772377296),(1359,109411608748178),(1365,12619041168280206852168),(1366,139103993331929),(1367,13960298697),(1369,188022327369750),(1370,1558296054712647751),(1371,309519768837001462063827255318),(1372,123160135155913),(1373,1139539913509126318),(1376,124829265238709666251997271),(1381,15638077615),(1382,96768768688297),(1383,103366643761299),(1387,86871083065377),(1388,1072108970797933207916078432278),(1390,1134993971878535198),(1391,11812519982),(1393,19647258443765338347929626),(1395,1135012671898673329),(1398,91819959640199),(1399,873794544776331398),(1400,195),(1402,9298226495466602184889),(1405,111829918476942290041921591),(1406,11437499272096421175334),(1407,11806461178465904492561),(1408,10201784459),(1410,129207784284330),(1416,810742502202261534),(1417,12416573609),(1419,864790096045736000),(1421,102815008759955),(1422,36574286124867380446691360),(1423,58035339139943329654644769),(1424,102816753819818),(1426,138553095626845),(1427,8264857502583775559738),(1430,981868288160776281),(1431,1008926175781429306),(1432,139103993397424),(1433,986391685037899935),(1435,1134986279055695888),(1437,11745443975),(1438,1058470170803527855),(1442,123155906691105),(1447,139104597401788),(1448,128653464035358),(1452,102264782659642),(1453,83568857112630),(1454,87421443252359),(1456,284755528844466903999347687453),(1457,8080547694432453124230),(1458,15033630809),(1462,91819019944070),(1476,37783396492986988307562525),(1477,15772377289),(1479,98967590600824),(1482,129205569806511),(1483,981871590588473482),(1486,1562782060006227994),(1489,309521584070549423607439925273),(1491,68727329415222),(1492,8389566518),(1493,8043694750228364476574),(1494,10201276470),(1495,703177750375228977241928114187),(1496,8265010643666361106462),(1498,128652524511263),(1500,15571099824),(1501,106114617524393),(1502,11437499272096421175318),(1503,1139513522210095258),(1504,1053941280395296874),(1507,1008905284121591904),(1508,3039519),(1511,810744701695393960),(1513,83566574952471),(1514,5387097863744826122273),(1515,83572548182049),(1517,10552375329722481238038),(1518,12953460782),(1521,837756401773658159),(1524,1425515),(1525,11437373169657520111647),(1526,15703916591),(1529,87421510426759),(1530,777516413555760094553181634604),(1531,87971601784979),(1532,869298093920878737),(1533,869297544030847121),(1534,11812552750),(1535,11409891374),(1536,123708011438234),(1538,15772377169),(1542,1414224301640867890),(1546,1053944579131261063),(1547,102815948292142),(1548,14698029195),(1549,15772426459),(1551,15772262570),(1555,106115490054190),(1557,10670530583),(1559,393702715667657787947958591520),(1560,123709554942105),(1561,12987052816778924843040),(1563,309519770017737215563647942678),(1569,1139541008456212510),(1572,11806564761258609205280),(1573,11806767466672885719072),(1575,71331087865690260811218976),(1576,299610809352780439751368302624),(1579,215421213946507966182341214239),(1580,240186664156269352916145717279),(1586,98967590600732),(1587,792726453888426129),(1588,111829881506892948957519927),(1589,1135035764528619696),(1590,9298212975316300472413),(1591,15839133841),(1592,105563720261665),(1594,127556302250144),(1595,837722860897443871),(1596,284753715345052498618726211606),(1597,1013424278790733976),(1598,1139535513248047272),(1599,10551974491763392094230),(1600,7121235942205115662496),(1603,864778000075071521),(1605,139103993077929),(1606,837753100084912186),(1608,1135026961186775067),(1609,138546518958173),(1610,708167595791243854139286085654),(1612,138554170155177),(1613,128653061382168),(1614,581900130890490747562029564038),(1615,123708481208472),(1621,11584825526706189361181),(1622,11585118260681968443421),(1625,123157785288762),(1628,119857371111451),(1630,1008911879848984609),(1632,129207382007955),(1634,96217066455174),(1635,15771771019),(1636,76170997623355363082789034),(1638,2535600816706162261670369016897568),(1640,1135012665723953216),(1641,309521584070576447957741568032),(1642,2535600816706162261670368614023197),(1643,5111642625669555764237300981522464),(1644,1013428676904624273),(1647,1053966022494224522),(1648,1704131),(1650,13909362977973501091862),(1656,1013430876934234265),(1659,8633760840166997958711),(1660,1053944578527281198),(1662,106114013339694),(1664,27808651527885493341773846),(1665,8634085138376321482785),(1667,105563720712225),(1671,6973707025061889966239),(1672,123158188507169),(1674,1441235448004739104),(1675,7158178969948368552070),(1678,53497365842395795596451862),(1688,113643639274792352479641625),(1690,284752505349182113926925770781),(1691,12765664862997775466522),(1694,11409866798),(1695,864774697177841687),(1696,15839289450),(1698,96722330575308745335046176),(1700,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3844b382cb0d81 0x29c05c86e1024a 0x19142bd85ff1566 0xc6c12a85270c8e) (w 0x1ddc3b080030632 0x63c680010466 0x34c11282c5066d 0x2522038c28f0602)) (q (w 0x7da048c3190636 0x95429386450bfe 0x5c600183190636 0xc820cfc2150569) (w 0x7de000879b0626 0x414081872d0b91 0x1d84000879b03ee 0x934009417182e2))) (q (q (w 0x10e407486c083ef 0x2e423485fb116e 0x5c43c88319062e 0xbec54e41718f1a) (w 0x1e44224863a8467 0x5540298cf10d82 0x1e8a173c3190626 0x1a7c1738795082e)) (q (w 0x10245598411015a 0x5c43708319062a 0x24432286090bfe 0x291a048c78d0006) (w 0x1e9c27d826103e6 0x10242fd8641040e 0xc6418983150822 0x1e520f9c78d0f46)))) (q (q (q (w 0x11ac03886c1028e 0x148430087910ba6 0xc6418b83150812 0xec3bb878d0f46) (w 0x1e6c04887610006 0x8a173c4490002 0x105c34f879502aa 0x25e2011c313083a)) (q (w 0xb9c2fc89410c9e 0x1ddc14780230812 0x1e8c18c83150076 0x1d840b886e10f1a) (w 0x8e000879b0122 0x112402984330f21 0x105c3ca8cf102aa 0x1a7c2ff86090812))) (q (q (w 0x1e9c10381b70c8a 0x1e8c3c681f30046 0xc641898317062a 0x1b8400180010f36) (w 0x3034278400182e2 0x24610284928047 0x1c020b8c2cb1955 0xadc4be41f381c2)) (q (w 0x60008748840f 0xb9e3e7803b0efd 0xc741a283790335 0xc4e3f7811a860b) (w 0xc562228441020d 0x238a09fc13f0ca9 0x54c41441498292 0xc6622f8cd4862f))))) (q (q (q (q (w 0xc6e63f886102e1 0x5220d9c1b30ca9 0xa3409f4149851a 0xa360008570827f) (w 0x119218ec0010ae5 0x42ef43258002 0xd26000889e867b 0x159a194c0010651)) (q (w 0x450743558002 0xb6e00082da86b7 0xe3a1aec00108b1 0x4231435f8002) (w 0x19e000806686c7 0x192000c00102e5 0x4644a141738552 0xda6057836486cf))) (q (q (w 0x1eb21b5cb1f18e1 0x105c3f0405f80be 0x441bf826a86db 0x19f40f38d0686e7) (w 0x9aa0f3c1271a22 0xebc00884c512c6 0x221c502437986fe 0x117c477438f8172)) (q (w 0x273c4ad86f28727 0x2fa400786ee872b 0x30644f78b44801f 0xe5e1b980ff06fe) (w 0x15ec4b38c43022d 0x29d437441178c8e 0xf4c1378a250dea 0x13cc18381170a4e)))) (q (q (q (w 0x1bbc18184ef093a 0x84008850904aa 0x1fb402680e106f2 0x1b6c1cb83ab0762) (w 0x3fc36e86b306fe 0x3fc3788373020a 0x3064007411786e6 0xc0e1b980ff06f2)) (q (w 0x1da43e782550a81 0x289422488590d92 0xe3c1e9826f1022 0x1fb408280e10172) (w 0xeac1d883af067e 0x28c0018117072e 0xc0c02684ef060e 0xc1e008837306fe))) (q (q (w 0x1d721cdc3c51369 0xe6c3a88a7505f6 0x13cc18386bb0e8a 0xe5c08b830309de) (w 0x13408283ab0762 0x441bf837906e6 0x1346608c9c809b 0x45e220804d02fa)) (q (w 0xbee24a82730931 0x2152181c28f127d 0xf0c3c587cf11ba 0x266446082250762) (w 0x1dd407f82091326 0x14a183c6d301fa 0x11ac51d405382aa 0xabc02182b086e7)))))) (q (q (q (q (q (w 0x64c2e084de8087 0x7b42ab41938b26 0x2bb466241ed85a6 0xde60628bd685a7) (w 0x20bc4fe80271989 0x50409386bf104a 0x32f20a6c379029a 0x11fc0a680cf14da)) (q (w 0xf464040cf818a 0x8f406281a30342 0x33c35c81311046 0xf6062847f024e) (w 0xdc40398a7300b5 0xf1c1278a4b198e 0x2fa40a081270d9a 0x11fc0628037007a))) (q (q (w 0x241c2a3403d86f2 0xc12a8b370a46 0x2fa202dcb05093a 0x1a3402d86890462) (w 0x7d463a84c91186 0x8202dc245061e 0x1d457e82af0426 0x151c32c85bb0af6)) (q (w 0x1b4c00182550a56 0xb1402d81450da2 0x283418784c900ee 0xe4461824518ea) (w 0x30c02c82850542 0x284202dc12717ae 0x105c46e83b1067e 0x28c0268a0b124e)))) (q (q (q (w 0x1b4405380bd17aa 0x49c3668829121e 0x1ce5eb8ad708fe 0x24ac341808f03e5) (w 0x1a3412a8b89121e 0x1a2422f80031052 0x1dc03981450d1e 0xe417682e304ea)) (q (w 0xc345f48245058a 0x30c02d834f0622 0x2b5c5eb8059024e 0x277a01cc47f07be) (w 0x2fdc117405b817a 0xf45278127198e 0xe41e388df08fe 0x1d7c09d86dc80e7))) (q (q (w 0x1bd409d878a80ef 0xc64128030811f 0x321c23f8c671059 0x5e2062c23b024e) (w 0x158c39140cf95e2 0x2a44f241318892 0x24e441940a98526 0x259c41c80d2829b)) (q (w 0x3234152869a83e7 0x3dc3af422f8ee6 0x31dc36e42458efa 0x2c440978bc68543) (w 0x213c291412f98ca 0xa9637989050b8e 0x1da2177cd0f05dd 0x23c3e7407780ee))))) (q (q (q (q (w 0xc365318788811f 0x821a7c4b509d9 0x1b0c37143798482 0x1e140a386cc86ff) (w 0x4844f68122828f 0x1a240a381eb024e 0x1b340a086ab028a 0x51c02d8620828f)) (q (w 0x1a240a086ab16ba 0x50636681eb028a 0x31bc4fe80d10095 0x12e12789e1078e) (w 0x346454889b0c41 0x1d5c534803f1781 0x1882061c1530186 0x5160a98829009a))) (q (q (w 0xcfc053840d0f65 0x20a431089270246 0x1efc2f886110bf2 0x5160a98141028a) (w 0xdd412c85eb0c61 0x135c0f68baf0716 0x1b3407082d5108a 0x12c3448141023e)) (q (w 0x54c45387bf017a 0x163c2bd86030cc2 0x17c430e86110c26 0x51445387bf18da) (w 0x30c3f181530282 0x12c1b687b28097 0x1dbc18b80d08097 0x26da025c1530096)))) (q (q (q (w 0x1d5c3d986cd06da 0x30e3df804b0dde 0xa0c1628213184d 0x17042db8967056a) (w 0x22342c98595050a 0x1ecc05c8141140a 0x1dbc12a804b0dde 0x39c36640d18eae)) (q (w 0x1dbc02586ef01a2 0xeb419f860681a3 0x51e1d88481028b 0xd8c206834d0915) (w 0x1f820f5c45b05b6 0x164430886cd0f72 0x1d5c3d98141140a 0xec3f1804b0dde))) (q (q (w 0x14ac449404b81a2 0x1ecc0a082850fc2 0x7b6068803b0fc6 0xb0454d88b103bd) (w 0x50420b8849058a 0xec3f180c30f66 0x7b402580e101a2 0x117c366404b8fc2)) (q (w 0x34401d87e30096 0x2b43d9404b8006 0x30e3ab804b0d56 0x2c743088a3d0f65) (w 0x30c2118293090e 0x1d5c02586ab0fc2 0x259a068c0030282 0x170406481110226))))))) (q (q (q (q (q (q (w 0x2ef42dc85b50b0e 0x32401d876e8193 0xc068845f0fc6 0xa4c21186cd0186) (w 0x1d5c02586ab0fc2 0xb14069404b8282 0x187429485d30ac2 0x1332061c48b1006)) (q (w 0x6ac26640c9834e 0x2f04540876f15fa 0xcf401f862b0192 0x14ac1a9838d0fc6) (w 0x152c480848b0a52 0x21dc3fa88510a92 0x1f442e585cf0ba2 0x146a064c1410892))) (q (q (w 0x30c0da83b1099e 0x12c3c281410f3a 0xb1422488cf044a 0x324499878501a6) (w 0x233a068c04b0282 0x3240698bc1007e 0x34402587850282 0x24cc112870681a3)) (q (w 0x1f8a088c04b0282 0xec4401852b0186 0x32422480d10222 0x32602587850282) (w 0x1df43e2873d0f75 0x73c01040d18d8e 0x20745e488148223 0x69e45e80208227)))) (q (q (q (w 0x1b7a0e7c6d90f85 0x1cda00dc77f0036 0x17cc36c41df859a 0x2cc4176812a83db) (w 0x9665ca80208257 0x1b6c3a28cb903dd 0x113c1ad42db8e9e 0x2214181840a86c7)) (q (w 0x2a4a181c7f50b6e 0x1dd21b6c5d10762 0x821bac767186e 0xa342d4438b967a) (w 0xe6e3fe87ba872f 0x74208ac2f90229 0xc0c0e741d1846a 0x22140d481cf910a))) (q (q (w 0x278c03887c4846b 0x8d43e1877d0b9e 0x5ce0b980b918f2 0x13c217cca3b1621) (w 0x5600a831f019e 0x1eba067c0b91305 0x105c11486f30172 0x2e463c431f912e)) (q (w 0x12440f986ba873b 0x14ac473439f859a 0x1f0c147812c8747 0x243a096c74f0d8e) (w 0xd5411643b782d2 0xef616581f28777 0x1d6c3f482cd12cd 0x4641d443c18f12))))) (q (q (q (q (w 0x2cb414d87368753 0xd6a14dc7c30d4a 0x1bfc3b48cb3165e 0x11d21e4c06509a6) (w 0x158c337840106e2 0x2b8c16282cb169e 0x13ec108821500c2 0x2f6a10ac0f70042)) (q (w 0x1c405c85cb0b22 0x1943af87730e8a 0xf3653c86ba8797 0x5d402382550749) (w 0x134c10485a10bc6 0x105c0b9404787ae 0x8543a3877f0f12 0x92c4be4047808e))) (q (q (w 0xf0c3a0896d04c2 0x204c03283cb008e 0xec4528404789f6 0xc0c123818f0b9e) (w 0x2e43b987691966 0x16545ed417380ca 0xf0c04884110606 0x1941eb80b902e6)) (q (w 0x1d7c3b987450a86 0x95405c819282e7 0x1e243ad87e1103e 0x63e1eb80f70f9a) (w 0x105c12a828f14b1 0x19fc1d64193912e 0x2bfc16482c6842b 0x174c1aa828d045a)))) (q (q (q (w 0x285c33c861d00ba 0x2dc10a83b1078e 0x1d443a986fb0162 0x4640c9839d18f2) (w 0xe7202ec3d701ee 0x1743a3877f082e 0xe74052405d831e 0x1741e180910822)) (q (w 0x11e023817300ca 0x1bfc3b48cb306c5 0x1e4c35e405d80ca 0x1dd4295806507ae) (w 0x5ce023875f0ee6 0x17142bc881d00c9 0x63e07b875b0782 0x1d7412a828f1119))) (q (q (w 0x64e1eb80f7073e 0x64c3a381130f15 0x11c0b9818f00ca 0x44e11d8706808f) (w 0x89a023c0470005 0x208411341738bf2 0x29f43fb8544831f 0x146428a82250992)) (q (w 0x272c2a241938a56 0x19942e987f514fa 0x64c27985530cd2 0x1920c9c52b059a) (w 0x11c3b3877d025a 0xf6c4ec8d36808f 0x1dc4c8839b025b 0x33841d4812706ca)))))) (q (q (q (q (q (w 0x16408c867d078e 0x856023813b08f2 0x23c1cd82cd0745 0x11e408c80771322) (w 0x11242b6413b8276 0xb6424b830d0d36 0x49c09982150276 0x19f41e383a908f2)) (q (w 0x4ce02380590232 0x9143af812d0f11 0x19f41e383a90266 0x11c23c80590232) (w 0x105c03240478006 0x4ce1f38304825b 0x19405c831b0da1 0x1dcc3ad87cd04aa))) (q (q (w 0x2124628875c8277 0x89e0728215882e 0x1124113887304b5 0x4640328a53022e) (w 0x4ec023837d0fda 0x8b605c8ab6844f 0x8cc032823b8f9e 0x1da43cb87510b2e)) (q (w 0xc0a113c047044e 0x2e2c12d42458172 0xb1e5298116848f 0x274a113c2270005) (w 0x297407087ff13f2 0x1d1c03284170172 0xdf4113877f0f12 0x3842214227808e)))) (q (q (q (w 0x1c3411686d2860b 0x9cc557422d8d76 0xdf41638273856e 0x11c1138873058f) (w 0x150435f42278232 0x4646888226861b 0x46450a867c8637 0x21cc042439b824e)) (q (w 0x11c113831b0232 0x1dcc6198768810b 0x15241628956844f 0x185432c80d3044e) (w 0x2e41228ad90b9e 0x13409481e300ca 0x1bc0f542279966 0xc0403280b917d6))) (q (q (w 0x22cc2e985bb10a2 0x152458e86590cae 0x89c3ba852b0e6e 0x32cc3a2854317d2) (w 0x1dac37f87690ede 0x1be09d8047010a 0x31fa0f5c2cb0d75 0x16440c1828d0032)) (q (w 0x2b8c2e581c70396 0x6d200cc0e705fe 0x133c42e819b04ee 0x44c28c851b0a0a) (w 0x30cc50b84490762 0xeec0334113809a 0x31fc15980b70082 0x18742e985990af6))))) (q (q (q (q (w 0x39c00c82250226 0x13437e80790d76 0x1bec3a982950532 0x2fa40f58c15051e) (w 0xa3c3ab80a50a12 0x1bc032804d0b2e 0x46443980850276 0x2aaa00cc04708de)) (q (w 0xca40b885e50a3e 0x285c1a9838d064a 0x1fd4428854b1866 0x174429685bf0bf2) (w 0xbf443c85cb0b9e 0x1534218875303d6 0x285a020c065082e 0x91430a8c33028e))) (q (q (w 0x105c02080678172 0x34d4364404180ca 0x19400c80410ea2 0x6609d804700de) (w 0x105c3ae83190d75 0x1bc0328597051e 0x1d72020c0190276 0x19e20b81df00ce)) (q (w 0x104033823b0ea1 0x4ec03780650032 0x2fa412088308033 0x464681882d078e) (w 0xd7200cc019010a 0x259c61982d10512 0x16441a685c10c22 0x31fc4e987ff0b26)))) (q (q (q (w 0x2e420b80e71a6a 0x1c0c3a380650d7e 0x1dfc3c4875f0f02 0xc08c8d110032) (w 0xe841bf82b68033 0x2732020c1190736 0x2fa42e78ad90cb2 0x1dcc3b7869b048a)) (q (w 0x78c0f88bd3028a 0x10444d8825f00ca 0xf0c2378471014a 0x21402380af009a) (w 0x1cda033c0030032 0x1dcc2a1877501ca 0xe8415b897d0822 0x2740238067010a))) (q (q (w 0x2f4c4a8406f8032 0x39c4e940af83e2 0x1941d3822d067e 0x394057825f06ee) (w 0x1bc12a84110786 0xe8415b897d014a 0x2740238067010a 0x512033c0030032)) (q (w 0x97c03281f117a6 0xf0c23784710822 0x19c3a3875f0ef2 0xc32037c0470032) (w 0x1bc3c580650172 0x19c3a3875f04aa 0xda402040678006 0x49c00c8085008e)))))))) (q (q (q (q (q (q (q (w 0x16fc0a6401980ce 0xc64363404190ee 0x19e1678192808f 0x301450b406f8786) (w 0x46c0708a5c815f 0x46416c867c8227 0x4ee30984888237 0x58c24a8cd9056d)) (q (w 0x51e0468020828b 0x179a089c8070225 0x10440a282fb02c2 0x5360b082fa828b) (w 0x285c26482851269 0x7d41d885171162 0x87c41881e303f2 0x5c63ab8be9047e))) (q (q (w 0x1aec13783190eb9 0xc845c581070126 0x1d6c44b817106fa 0x19402681190e96) (w 0x285c368409388fe 0x27c1d8885101ce 0x33c11f88310b72 0x12c5f4891d0332)) (q (w 0x2162083c0b9009a 0xec407081170892 0x24c454e83210696 0x2e4578810706fa) (w 0x81a049c0650126 0x1d2c05284710742 0xdf41398810820f 0x221420583d3020e)))) (q (q (q (w 0x2d6c35d89d50b2a 0x1d2c3a8814d038a 0x236a083c119014a 0x33dc3f0408d811a) (w 0x5c45368be882e3 0x5c61a888730522 0x27da0c1cbe90d99 0x16e42ff840d067e)) (q (w 0x60c48e8199019e 0x41c05c804d13aa 0x6640b84183811a 0x16542db80cf177a) (w 0x41c05c81190306 0x5c6049808d00ca 0x2754368841d0d21 0x66406785b90af2))) (q (q (w 0x5140a68021123a 0x23457881710822 0x24c08380b9009a 0x8c223408d80ca) (w 0x149429183d3093a 0x1704656402386fa 0x96c2c987cf0d92 0x38408b8a0504e6)) (q (w 0x24c41908b8b0696 0x954046837d15e2 0xc0328093020e 0x13242958a12811b) (w 0xec409485170eea 0x87c29781e303f2 0x1d140268417123a 0x24e3b78be9047e))))) (q (q (q (q (w 0x13240cc89190d35 0x2645dc822102c2 0x2fa411f80930ed2 0x24e3a287630ede) (w 0xdf405784170225 0x1da41398314820f 0x464049837d020e 0x1d1405c8763009a)) (q (w 0x2343b9800300ca 0x1f1429587c2811b 0xf5c1e640938a46 0x11fc3a288970e9e) (w 0xd9c04f411380ca 0x4a605c823f013f 0x17fc1d6833f0a71 0xa0c34185b9078e))) (q (q (w 0x4641ce821700c2 0x1f720a2c2550172 0xfc55d8c8b055a 0x105c1eb831f1a02) (w 0x2fa40258145037a 0x11fc08c81290042 0x19404681130172 0x1dbc0128be88253)) (q (w 0xec44ac857f1476 0x17e422486110916 0xdd436c85fd007e 0x2e409487671966) (w 0x11fc04680650226 0xbb41c041138006 0x58450386988253 0x25f442580650892)))) (q (q (q (w 0x1d6c3a8874f13ae 0xb640074145814a 0x95407b80a91936 0x236c3b787e10f7e) (w 0x3e08c8be90042 0x9543e285410d8d 0x2bec2a787ce8153 0x1704320897d12ce)) (q (w 0x340420885930892 0x3dc1eb839d103a 0x3252054c0b90152 0x14a412785231792) (w 0x127463e855f066e 0x2a427d8c8b1576 0x95400780210172 0x1940468113028a))) (q (q (w 0x1a6c16c8be28153 0x1d9c1eb8775036e 0x25b41258a3a81ef 0x3dc01f84fb0afe) (w 0x1da41e1895900ca 0x51400780a90ee6 0x44c046811915e2 0x1d72007c0030042)) (q (w 0xf5c34c849104e2 0x1d3c03282db0d76 0x1d2c3a2875b0ea2 0x19405c809e8153) (w 0x46404681130152 0x19204fc00f047e 0x58434d836703de 0x1dcc3b387690132)))))) (q (q (q (q (q (w 0x23411f809f0ec6 0x3e001800f0226 0x672046c85f0d91 0x8f45a2409f88aa) (w 0x6e2054c1270622 0x236a07bc20f078a 0x26ba089cbe90282 0x5061e38577096a)) (q (w 0x1540a0803912a5 0x50600781130042 0x5162da85c1033d 0x11e40a28217019d) (w 0x841b3805904aa 0x1b42067c141001e 0xfc63a84c90296 0x39c0e18bbb179e))) (q (q (w 0x19642e08967055e 0xb145de80750b6a 0x2a418786a1050a 0x46412a80cf047e) (w 0x11e402c80b9024e 0xa843b440cf801e 0x33e0078119019e 0x3c073c127106d)) (q (w 0x1f22007c003019e 0xf1c418404b8096 0x2c0088014819f 0x58c07b400b8646) (w 0x2ec3858c68802b 0x2a7c05f8cc481ef 0x840918825075e 0x3ec538811e8233)))) (q (q (q (w 0x48c54f8930823f 0x15408f817d1052 0x1341be81190412 0x209416989648233) (w 0x2b345e7411f8242 0xfc11f81e30d42 0x134119804b17d2 0x5165f4804a8283)) (q (w 0x53608c814b823e 0x18442bd866b0045 0x1bcc48280af0c3a 0x3c36e825500ca) (w 0x1ee2011c00f0de2 0x1d435980650c3a 0xc3c14282c50de6 0x2fa411f80030622))) (q (q (w 0x1ba436e80230096 0x5340a0800f0dea 0x8fc19d4023809a 0x105c1ad41419576) (w 0x322c63e80650262 0x1b9c37486d50282 0x3c37984fb09a6 0x4c6007803f0de2)) (q (w 0x1940b1c41706c5 0x134c00786e70daa 0x1bc400786f50de6 0x3c37480230262) (w 0x38c1d8813a8263 0x80c22886f50a32 0x2c4465c86b3007e 0x1a841878b13058a))))) (q (q (q (q (w 0x12c5f4823f0622 0x1b9c37486dd0262 0xc2071c00f0046 0xb5a018c1211336) (w 0x65442082ed077e 0x4c627d81410966 0x29a4060413b807e 0x4844c9812304fe)) (q (w 0x52c5f48005001a 0x16071813b0096 0x50611f82310675 0x134c1148b2506b5) (w 0x58a0b8c7c50e4a 0x5b630f871102da 0x1d9c3e181bd008d 0x1b4435a8162808f))) (q (q (w 0xf5c02e8255033a 0x19426988dd008e 0x11e032802302e2 0x1eec3e7808d0f99) (w 0xc023876900bb 0x482002c023000a 0x12c0a58be90f1e 0x532002c0e3000a)) (q (w 0x1400786db009a 0x11e46181308047 0x1d74227889706b5 0x1d4437d84d3008e) (w 0x1403280230e9e 0x160018141028a 0x8e17781911295 0x3407f838307c5)))) (q (q (q (w 0x11e20b8318801b 0x23612a8c690125 0x1ba2049c1410041 0x12071c00f0272) (w 0x91c08b40ff95e2 0x1a9414981fc8263 0x1ad41ad41398f86 0x12742be41418d8e)) (q (w 0x121c55d85290c22 0x105c06d8b4f0892 0x2c4403282ed1476 0x1bcc3788c8b04aa) (w 0x51600786dd007e 0x3841be8a5708f9 0x95442f892b0dce 0x52e37a86b305aa))) (q (q (w 0x52a0a6c41906b5 0x95437982a5093a 0x1acc16a845f0de2 0x3c0a286f50dba) (w 0x36c11f812a828b 0x14ac11740db9576 0x1dd435e877308be 0x158c55c832c8257)) (q (w 0x350463e84b30466 0xfc27d8c8b01b6 0x2bbc02a40db89a6 0x3ec498834b097e) (w 0x13447a85ab08fa 0x2d8409c40fb86fa 0x2d940a082370b72 0x54c269812b00ca))))))) (q (q (q (q (q (q (w 0x36c07d8b250006 0x59a07dc14501fe 0x33c0d081770252 0x3fc5f4823f0442) (w 0x4a601f80fb0096 0x54c5f4823f0685 0x3ec02580ff0252 0xc640014129807e)) (q (w 0x1bcc09686f30d66 0x3c36e81290dea 0x9456580508257 0x2fa407f81530252) (w 0x9609580fb0096 0x34c2028c0db01c5 0x24bc032820b1012 0x1443e780030f9a))) (q (q (w 0x9437481530d4e 0x1fa2012c00f01fe 0x82028c77300da 0x56c41b406d847a) (w 0x3ee10481a481c7 0x8207fc1d70041 0x8240ee41298346 0x4e610481e08257)) (q (w 0x820a2c20904a1 0x864010414b83aa 0x60e10488ea82e3 0x820c8cacb0041) (w 0x15a4010419395de 0x1561048054832b 0x820cec2091575 0x65c010419f97f2)))) (q (q (q (w 0x6861c08020832f 0x820d1c1d90041 0x2cec01041a585ca 0x71e11880208373) (w 0x82015c02b0041 0x744010406b80d6 0x74619980208397 0x8203ec20900f9)) (q (w 0x13c010406380c6 0x1d603a8020809f 0x820eac8310041 0x37c01041d79a2e) (w 0x76611c802081bf 0x820eeccc50041 0x32c01041e192ca 0x7ae18380208197))) (q (q (w 0x82062c0c50041 0x82408941ef9406 0x8e10480228227 0x82067c0cf0041) (w 0x3054010411f823e 0x2a6054802083eb 0x82018c0310041 0x80c17940218082)) (q (w 0x93c52586a10a32 0x49c08c4041878e 0x117c4954119804a 0x1acc37a86690092) (w 0x1a4c16280df00ea 0xe401e806d033e 0xa143798255024e 0x3c36e86e90152))))) (q (q (q (q (w 0x5da024c003004a 0x1b467e86a1038e 0x49c018406d83b2 0x19642a44031804a) (w 0xc4024407580ea 0x51c03680388063 0xc601281270062 0x292c6378af50621)) (q (w 0x49c06d8039049e 0x44c00786e9004a 0x12608c8031004a 0x49c3b480410071) (w 0x10401c805c80db 0x49c024813b00da 0xc40898003004a 0x31a40014025804a))) (q (q (w 0x1d2c1194031893a 0x1060128757004a 0x1d444aa8ba90c51 0x1aec3a2875d05aa) (w 0x1a640ab86790082 0x1643a5800502a6 0x106012800f0db6 0x1bec001814d0145)) (q (w 0x1d3c22881530d32 0x1435d87510082 0x3c36d80590e96 0x14240d14005804a) (w 0x14012800f0db6 0x47a012cc1b000b 0x2d3a020c12103d6 0xbb413084f90ab2)))) (q (q (q (w 0x322c58887411476 0x14007854d007e 0x217c01286e68093 0x1b7402486f50d66) (w 0x1b92012c00f0de6 0x5840cc86931232 0x146c04c8adf0992 0x1bbc28483c317ba)) (q (w 0x1bc2024c005001e 0x3c3798049004a 0x940718004804b 0x94c27e834e804b) (w 0xcac12f830904f6 0xf0c51184971096 0x25b41a284e08093 0x12463d84cf0fda))) (q (q (w 0x237c4ac802301f6 0x140ad83c30126 0x1404e80248047 0x1b6c3a58022804b) (w 0x24a011c025001e 0x1b6c011815b17da 0x160128005001e 0x1c8c477821d08f1)) (q (w 0x3e37a82cd0dce 0x865de8c2b0041 0x8e20b8c4f142d 0x7ca012c851015d) (w 0x1b4c46481b31856 0x9446e405d851e 0x232432a8c510ba2 0xf7a012c28f0da6)))))) (q (q (q (q (q (w 0x148a036c12700c6 0x72204cc4a90946 0x2ad420740a9800a 0x36e30885f90c06) (w 0x18a067c379019d 0xb145a7406382a2 0xae01586de81bf 0x49434880e10779)) (q (w 0x3a071c0a7015a 0x8a007c6f3120a 0x1c405180fb90a6 0x77c37a811989f6) (w 0x1b743798945025a 0x47e00280850dbe 0x1bd427d80fb00e1 0x2514051841703be))) (q (q (w 0x3ee37486df0de6 0x2601f800905f1 0x1bd448282cd00e9 0x31420b83790012) (w 0x1ba407d8479105a 0x1d636f86f3128a 0x16b409b817f17e9 0x7c062c28d0b52)) (q (w 0x3ac43b85bf1066 0x6cc0f985cb01da 0x134c35982cb0caa 0x3ae12a86d50de6) (w 0x43c1e8803518f5 0x10f433e4035824e 0x1d40758127006a 0x1bcc4a286dd0dbe)))) (q (q (q (w 0x1d9a01ac005010a 0x200c22783b1153a 0x3941c986bc80eb 0x150c08c87750a56) (w 0x143b487730ebe 0x10c1cb813681d7 0x2bf42a582c50356 0x1fd45a780bb0166)) (q (w 0x14a451e85bb0af6 0x224c30e86110c2a 0x28ec20b8449090e 0xfc0f78b170146) (w 0x2a1207dc70304aa 0x3ee07d878b19a2 0x1c1421d80bd012d 0x70c5f9800d09de))) (q (q (w 0xac415780e1005e 0x14162818b04ea 0x21041b0806a801b 0x132412d8843126e) (w 0x148c2a2877d093a 0x2d3c19b85291352 0x15ec33587f5001a 0x121c30e86110c2a)) (q (w 0x28c51d84170892 0xfc27d81ef162e 0x28a006c255000a 0x7c4006878b008e) (w 0x1e243bf86bf01f6 0x3601a80eb000a 0x10c05d80b30189 0x21dc2df82cb0366))))) (q (q (q (q (w 0x172c05187130d92 0x95426980710232 0x1fc062402f851e 0x2ef4021816f003e) (w 0x172c43b85bf15fa 0x39400fc0d303e6 0x14269828f005e 0xbe00680eb04aa)) (q (w 0x19ac021831d0135 0x172c05d80b30b7e 0xb2c12a82fd0366 0x3bc40788be808f) (w 0x28ec22482330f86 0xfc0f78b8f0f6e 0x452035c6d10596 0x1fe42a8489101a))) (q (q (w 0xeac1d681330651 0xec41d983b50b46 0x247c031868d00fe 0x1ac3f48c93185e) (w 0xbc3ec87cd0da2 0xd426980eb001a 0xbe039877e801b 0x341ef8063006d)) (q (w 0x2b02006c035000a 0x112419c876716b2 0x92451d837302aa 0x9842bf85cb0146) (w 0xfc3a081ef00e2 0x1d7c3b9800d006a 0x33c45ac406b800a 0x60439b84490822)))) (q (q (q (w 0x1af403580e50eea 0x143b9875f0a86 0x20fa035c00d006a 0x2c5c20e8a3b03da) (w 0xfc2a6869d1a7e 0x21dc0718bbc80ff 0x83403f80710b96 0x984051824902aa)) (q (w 0x25e23f874103de 0x1a7469f8ce51a61 0x28c3be805303e2 0x26e35f878b10be) (w 0x39404d828f003d 0x1ac12a84d3012e 0x7e0028035001a 0x924131820d008d))) (q (q (w 0x7bc1308b8f0146 0x134c2a6803f0e82 0x6fc35740478e42 0x180c330805100a6) (w 0x6cc2e585cd0b7e 0x1b4402382cb05fa 0x34035801f0f12 0x1eda028c005006a)) (q (w 0x14c3e1809f07ae 0x11c3f48051123e 0x95400f87890da2 0x3401a800500d6) (w 0x36005800d01ce 0x16ec2bd80811069 0x15200fc2cd0ba6 0x28ec58b4035893a))))))))) (q (q (q (q (q (q (q (q (w 0x2144514803f0ca2 0x31a41ad86450892 0x67424e82330efa 0x14381875f09a6) (w 0xc6435f4047825a 0x28c0238cd680a3 0x1d7c006877f025a 0x1fa023c0050f12)) (q (w 0x1e24175865103e2 0x1afa029c3c308fe 0x1e2c163877d1712 0x95402380a300a6) (w 0x2143af87890dbe 0xf243b34047800a 0x1d458e40538466 0x32cc02987750a56))) (q (q (w 0x143b985430ed2 0x14a406f82ae80a7 0x19ac41985230426 0x1c42e588770b7e) (w 0x18240f4406b84aa 0x1f0c1eb8c690c8a 0x127403582330146 0x340298047033a)) (q (w 0x21408f86e880eb 0x943e7407f800a 0x191c48a40258146 0x77c55b801f080e) (w 0x95414780a3004a 0x7fc0954025801a 0x11f425a837b0732 0x1cb408b88a1054e)))) (q (q (q (w 0x1341be80550fda 0x10c07b40558862 0x172c05986470b7e 0x95453d8ab7003e) (w 0x13dc4054081859a 0x175419e857504ce 0x122204bc6230c4a 0x214432f8a7d06be)) (q (w 0x191c322866b0ba6 0xa1c04b8175011a 0x104c20a80810516 0x1543e1824306b6) (w 0x1f643e687e90146 0x1d403f80250e42 0x3402384d300a6 0xd940ac807c804b))) (q (q (w 0x97c61840538786 0x6dc1ab869b09fa 0xf5c02987750a56 0xf0c16380a30ece) (w 0x3400280850dba 0x156023828f004a 0x1ae0ce849d00d5 0x140728c9103e5)) (q (w 0x19c22488ee80eb 0xb1c03a852b059a 0xa3c02a806b0786 0x11e0128047001a) (w 0x1fa41eb809f0da1 0xb1c02980a30f86 0x11c3b986f304aa 0x340028085004a))))) (q (q (q (q (w 0x1dc0398768804b 0xbc36f4047800a 0x20b41268008805f 0x84c10082b48013) (w 0x8cc3dd82550436 0xc4323857b0b2e 0x2403982330f76 0x11e4006819d093a)) (q (w 0x140428025008e 0x20b42eb800e8013 0x148c01a87ba801f 0x14ac00f8647102a) (w 0xa3c00780730f9e 0x24017825508f2 0x214012800d008e 0x1cc3e64009800a))) (q (q (w 0x1404280090de6 0x940938837004a 0x124a004c0030016 0x4fc366400d8496) (w 0x26040f0400f8d56 0x240918121014e 0x50c366401f824e 0x78409240258d12)) (q (w 0x1afc5b080a2805f 0x1d7c096802b0efa 0xae00280190f12 0x2d8c141887f0351) (w 0x29c0f08199004e 0x11e40918121082e 0x2412a802b024e 0x1b7c3c487790ebe)))) (q (q (q (w 0xc002877f0032 0xc63bc82ea8057 0xeb4051833f0949 0x1d7c018869d0786) (w 0x1400c86df0f12 0x1e1428480030056 0x772015c0050012 0xc602684d503ea)) (q (w 0xf5c0e688fd0905 0x28c0188767165e 0x2a43b480090d7a 0x66468e8bfc806b) (w 0x11e0048cf903c6 0x11c243804d165d 0x28c05683030c2a 0x2a465980350d36))) (q (q (w 0x1dcc015803f0ed2 0x11e00280190dba 0x28c19f81730919 0x49c1d6869b16b2) (w 0x11c1b283c305d6 0x643b187730dba 0xd22023c02b000a 0x30c1aa854b06a6)) (q (w 0x11741f880ed0fea 0x21e42e780bb0892 0x19540d98c5103e6 0x17bc03c86b30596) (w 0x1b544e7804d03ea 0x24051812d0dd6 0x1400c86f30056 0xb240d74055808e)))))) (q (q (q (q (q (w 0xabc180854b069a 0x172c32785390916 0x13742ff88510b82 0x98c2dc85b510ee) (w 0x66458881e50436 0x95401f8adf034e 0x4b437786d5139e 0x11c379802b0146)) (q (w 0x6400480550dce 0x206c29c4067800a 0x172c2e885f910a2 0x15403382250602) (w 0x4b405180cf105a 0x6437489cf0de6 0x8202ac02b000a 0x86147825510ee))) (q (q (w 0x7541d88a171a89 0x172c3088301044a 0xa3c00280210146 0x19e02a80470056) (w 0x3bc1658b9d117d 0xc4368815d0f86 0x2b40d986d08063 0x28c01881f10d5e)) (q (w 0x24015800500ce 0x19e02a804704aa 0x2db4060801100d9 0x48404581e1004e) (w 0x15403381270246 0x1232008c009000a 0x97c34981c5035a 0x24420887170a06)))) (q (q (q (w 0x44023802b0786 0x6437186f3139e 0x49c1b24027800a 0x1400c86e3004e) (w 0xe1c0ea40278022 0x9c14783c30042 0x8601580470022 0x28c19f84110c19)) (q (w 0x8341d680910d5e 0x841b283c305d6 0x9c0088047013a 0x46001801101ce) (w 0x1400c800916a1 0x32400140218022 0x19542e88851090e 0x24443f0812d0d9a))) (q (q (w 0x1428488d90ede 0x44c008802b0012 0xa013c0110012 0x21dc05180ad177a) (w 0xbac355800f0b96 0xa3c284809d0ede 0x9c01080110056 0x2400889fb0012)) (q (w 0x251c031814e801f 0x4600f828f123e 0x7e1e8837900f5 0x142008c0050021) (w 0x1e2c3c4877f025a 0x86002800f0ebe 0x1a6c45983b1031d 0x14ac58e88030146))))) (q (q (q (q (w 0x1b742848cb3006a 0x1dd43b985430ed2 0x1400c800f0ede 0x1bd2013c0210012) (w 0x20a015c7e900ba 0x245447683910836 0xaac29585c703be 0xabc021809902de)) (q (w 0x19ac3308afd12ce 0x173405d88770b7e 0x2453d8ab70b96 0xb3412a80050032) (w 0xa3c018891e806b 0xac0518035139e 0x1400c8009001e 0xc601382550042))) (q (q (w 0x1f84488812d03bd 0xc428488d90fc6 0x240028021004e 0x18c34e4021801e) (w 0x1b7c3bf803d0072 0x10404740278ef2 0x44c093800f000a 0x38407840318012)) (q (w 0x344400881210b6a 0x2a40138031059a 0x2401081270226 0x33e2008c0050032) (w 0xa010c02f1602 0x286c43c40118022 0x1b74295883701ca 0x1d7c3ba87730a86)))) (q (q (q (w 0x440028019001e 0x3c015878a804f 0xae01380050032 0x1bcc36f855b00dd) (w 0x27404d8788805f 0xe84013802b005e 0x2400c8011001e 0x83441b4031800a)) (q (w 0xbc01880a3006a 0x1400c80270056 0x2400780110742 0x12f401040278006) (w 0x27bc1d6815509ea 0x3c00483c3106e 0x2740f340218022 0x9c00880050042))) (q (q (w 0x31ec16c80248043 0x8428487850786 0x441d08027024e 0x260078009000a) (w 0x68a007c4f50755 0x1400c86db0012 0x28406e40118012 0x6400486da8043)) (q (w 0x11246664019800a 0xdf411981170eba 0x1d1400287470e5a 0x243ad812d0e96) (w 0x9e398835a804b 0x134c03280250e9e 0x243ad812d0df6 0x9600487510006))))))) (q (q (q (q (q (q (w 0x243ab85090021 0x2eb40ef4025804a 0x14c618820d0eba 0x6400880a51096) (w 0x943a280050e8e 0x2fb400180090e96 0x243ad80110012 0x4c2002c00900b2)) (q (w 0xa5a004c00b06fa 0x2e37189f10ab6 0x12008c2a90009 0xb8c002401984ba) (w 0xae1748004804b 0x12017c1d30009 0x414002403181fe 0xf60818004806b))) (q (q (w 0x12020c1010009 0xaec002404381fa 0x14607c8004808f 0x1202ac2bd0009) (w 0xb0c002405d857e 0x196088800480c7 0x12033c14b0009 0x29bc002406b8572)) (q (w 0x1be567800480db 0x2c9a039cb330009 0x2c6c00240758022 0x1e6160800480ef) (w 0x1203dc5010009 0x23e4002407f982e 0x20e59080048103 0x12042cbab0009)))) (q (q (q (w 0x2efc002408b9762 0x23e5fd8004811b 0x12048c29d0009 0x249400240979506) (w 0x26e51f80048133 0x1204ec2590009 0x76c002409f834a 0x2a62b580048143)) (q (w 0x12059ca650009 0x235400240bb8716 0x30e0e880048183 0x12000c0110001) (w 0x293400240118076 0x13e02780048077 0x12062c36b0009 0x1a400240d383ae))) (q (q (w 0x32e065800480d3 0x65a002c2e70009 0xec03f80dd97fe 0x1d743dc86ba80ff) (w 0x26c06e40df8eb6 0x149a071c03109f6 0x3d4219800109b6 0x198405880b701e6)) (q (w 0x36c2e986030cd6 0xf5c30e86110c26 0x2c606280748003 0x7e093801f0cf9) (w 0x48205bcadd0dbd 0x11ec51940c582aa 0x24424980870106 0x97c16c8b970212))))) (q (q (q (q (w 0x1adc3be40838786 0x65402e40918e8e 0x326406582a30186 0x30e01880650022) (w 0xd2c26381910759 0x37c3a840e58252 0x31ac25d8ade81bf 0x1dfc6688cd281cf)) (q (w 0xc407340eb8f16 0x1d741c486ba81cf 0x144c52440ed8eb6 0x9ac1bb832f11ca) (w 0x1284073803102e2 0x234418940e78062 0x23740758215051e 0x3a41c740eb8172))) (q (q (w 0x3ac3e186d107ae 0x3b41ca8359067e 0xc405182c511ba 0xd6425c800e81d3) (w 0x17407380e90786 0x69c151808d0186 0x342007c0650062 0x64007408d837a)) (q (w 0x69c15180e501a6 0x3e01884a100ca 0x32c00f80cf1059 0xc400780c3824e) (w 0x28c07580ec801f 0x241447886b281a3 0x1b7c4e786e70dea 0x17c4227800081cf)))) (q (q (q (w 0x1bec05188970ea2 0xc007807e8003 0xf407280d2801f 0x1fe01884a1001e) (w 0xf5c21a84491459 0x22dc5b281bd076e 0x2e42c98595046a 0xf5c52f40e9940a)) (q (w 0x1d3c35d88970ea2 0x6d2074c0a301d2 0xf0c1c282050fda 0x105c52f40eb8e82) (w 0x1b9c35986e907ae 0x4407580e90de6 0x33c035806701c2 0x223c03281a70546))) (q (q (w 0x34c043807f0146 0x3c01884a101ca 0x59c25c80cc80cf 0x68451c809f0a32) (w 0x6f204fc0cb17ba 0x165411a88b7117e 0x32e50280b90b26 0x1d743a780010e8d)) (q (w 0x28c46e80cb0eae 0xeb425c890c8003 0x59406a82788197 0x32c4be849707fa) (w 0x2dc1ca40cb8786 0x27c06588dd0002 0x34c051808700ce 0x33c0d380e50546)))))) (q (q (q (q (q (w 0x11c035806501c2 0x1fc01884a1001e 0xc600180310186 0xf401a817d0175) (w 0x130c69e404786fa 0x38a033c099010a 0x269463d407f8182 0x72c4cc808302ca)) (q (w 0x307c09a8bff0786 0x3c01881b9008e 0x20c06880e68107 0x1fc03382c5013a) (w 0x3c0dc804f008e 0x26c3ee40478062 0x64a033c93709f6 0xd601e80350372))) (q (q (w 0x1fe04688dd117d 0x1bc288899902f5 0x374015809b00aa 0x1be0dc80c117fa) (w 0x224a041c03117f9 0x23743748905139e 0x34f2000c0a30002 0x2f7400083c300ae)) (q (w 0x13c01a806f0106 0x11c018800f01c2 0x4d400f882c8003 0xc400081270126) (w 0x4f403c40018006 0x1940dc8186801f 0x3c00080510086 0xc000806900ca)))) (q (q (q (w 0xf0c1e382228003 0x204185400f8762 0x31643e4401f804a 0x1aac48880a305b2) (w 0x8445da87851a92 0x440008509042e 0x45f6800116a2 0x1c5c16c8a208063)) (q (w 0x8c37483c300fa 0x4436f80010dca 0x1c42e8885109f6 0x4436f86f3139e) (w 0x1cb400440238062 0xc9c0158b8e8013 0x1f201ac8f70216 0x1a743bf83c305e2))) (q (q (w 0x1e24000841d082e 0x165404886be808f 0x441198047046a 0x8c05180b90062) (w 0xa0443d8d14809f 0x15e48f82170422 0x66c015853b169d 0xdc4126864b171e)) (q (w 0x1c2032c4fb0d1a 0x85c032828f10fa 0x2e4027803f00c2 0xc400080230146) (w 0x1d4444b80268047 0x192c00680a30df6 0x243a784fb078e 0x8c05286db1366))))) (q (q (q (q (w 0x26000803109a6 0x361348a270ab5 0x36200dc0570035 0x223c08b8169066a) (w 0xd2c1e383b904fa 0x1fb44988a9d0642 0x4163801b06fa 0x1f3c1a087e88037)) (q (w 0x58c3c440238f16 0x9e381877d0efe 0xc63dd83410f85 0xeb41b7833f0e71) (w 0x18406d800f0756 0x90c1478c56801f 0x9c01883d7001e 0x1afa007c0b90046))) (q (q (w 0x8e3be83d70e12 0x57c34180c70cdd 0x20dc1b7802300ae 0x2e400d800f13de) (w 0x18410b82110146 0x6e00484d30002 0x5a018c1b10a89 0xc841a583c7007a)) (q (w 0x5e0268931153a 0x8a43e788dd0bf9 0x29242bb403d8f8a 0x58c342404f878e) (w 0x1a343418673007a 0xf0c00e866c807b 0x2cdc1eb803d0cc6 0x5c02786830d1a)))) (q (q (q (w 0x16ac05180b900c2 0x2400084d30036 0x1e144888c58802f 0x142410b821111b2) (w 0x274a00dc0010146 0x25f420883f5060a 0xeb415b819b067e 0x6c1e183a106a2)) (q (w 0x844007401b8146 0x3e0518509042e 0x8c02b815f1769 0x3c4f7883706de) (w 0x28c05c80090036 0x12a007c001002e 0x292436b401b8a12 0x2400d83c306a2))) (q (q (w 0x760078001002e 0x19bc1b780c70d05 0x6c03089ef002a 0x5c051800f003a) (w 0x18b4521400f8002 0xb840d88289094e 0x2c742a8854504ca 0x117c33087f51092)) (q (w 0x2bc35986130c2a 0x1ba448286f3082e 0x1bac36a82c70dca 0x134c00780090dea) (w 0x1ba40b186f2802b 0x134c00486f50daa 0x3c00a86e70dca 0x13cc16e88ec802f)))))))) (q (q (q (q (q (q (w 0x1bcc36f89cf06ae 0x262434986b3001a 0x5c1e189050de6 0x1bd400a86e70dca) (w 0x3c5a8800f0012 0xc414f400f8002 0xb8416f87f51126 0x2ac30a845f05ba)) (q (w 0x41c05786bb01da 0x1bec3ad8ba7112e 0x1d44051875d0ea6 0x1d3c0b1875a802b) (w 0x1d7437d8751002a 0x26ca00ac4d30146 0x1d3c5d1869905b2 0x54163875b0d76))) (q (q (w 0x2fb4051875d0002 0x4004800f0db6 0x3e013878a8013 0x49c5a2808f025d) (w 0x434127896b0d42 0x2200ac127168a 0x46c68340179a22 0x5200ec009002e)) (q (w 0x24093801d106e 0x341c005867c802b 0x2e00a8009002e 0x1ba401c808b1495) (w 0x2c0068017824e 0x1bba006c009002a 0x262428486e7058e 0x1bcc482800d0d26)))) (q (q (q (w 0x2c0088059002e 0x40048479002a 0x2e0bc80b28013 0x3609381210011) (w 0x2e00480a10015 0x29c05f8b65039d 0x24841e38c4a802b 0xd1c00084fb11be)) (q (w 0x17b4023835a802f 0x1424381877f0efa 0x8413e401d8002 0x1f40a281830376) (w 0x2f45fb8151006a 0x1ec0008b65082e 0xdb462440218012 0x4c162824d0ca2))) (q (q (w 0x8e27d8a3b0ac6 0xb1401581f71891 0x100430e8b4f0ba6 0x8c2248475090e) (w 0x742d5807b0042 0x1dc00440218002 0x8c5b2805e8047 0x1f3403885cb0bf2)) (q (w 0x2ab400e80210ea2 0x11424440218146 0x180c428807f0866 0x8ac62485cb0ba2) (w 0x1b4434683d705ba 0x8a45fb81510fb2 0x2d9420b8413037a 0x2c94051800f082a))))) (q (q (q (q (w 0xb1414d87c48047 0xf1c02d80a91582 0x1f12013c4870c22 0x312416e872506b6) (w 0x50430e85d3004e 0x3c5928023090e 0x1b22011c5090146 0x1f343e788dd0302)) (q (w 0x8400780230ea2 0x28c00085090012 0x4e2010c00b0642 0x1cc02687e3007e) (w 0x224c16287bf0a56 0x105c0648c5106b6 0x1c643c289110fc2 0x28c01088d90eae))) (q (q (w 0x8600085090012 0x5aa00ac0150e9d 0x48405f802913ce 0x860048021024a) (w 0x24dc393816d1099 0x6140c481870c42 0x10c03a817d02f2 0x8e00480510082)) (q (w 0x6ec69b80150059 0x173c26088f70c06 0x5c49b80670b96 0x1ec16b801d00d6) (w 0x237c1a3804101c2 0x28c1a583af06de 0x8400085090046 0x34dc50040158012)))) (q (q (q (w 0x235c3e6401780fe 0x184406f82230912 0x5c30586030ba6 0x28c00a88dd001e) (w 0xec41e383af06de 0x10407088df0696 0x428480210046 0x104011850d0012)) (q (w 0x428480210086 0x2d74058400f8012 0x3c4fa83df006e 0x12fc153400f8012) (w 0xdf423e833114ae 0x2f408e40158022 0x2564202827c802f 0x254044826d0a7e))) (q (q (w 0x2d435840198032 0x8dc1d886670aae 0x4c4ee895909e6 0x174162802501da) (w 0x28c5b2842b0032 0x5446e847700da 0x2400780170022 0x7c15140138016)) (q (w 0x261c036825713ba 0xa41d784e509ce 0x4c00380b3024a 0x400d800f0012) (w 0x14240114007801e 0x34c2009c0070002 0x1f1435287c30526 0x180c3fa88bf0e9e)))))) (w 0x2d9424386110c2a 0xac0110146 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(1,114),(2,123153624596544),(3,1008912979494592544),(4,13020414067),(5,8670843497643393466483),(6,106662963601441),(7,123158323003507),(8,2072769),(9,1008912978152415264),(10,4543799551411381725335595325325338),(23,15772000427),(25,1067482319404187819),(29,12148097178),(32,14698143899),(33,10671579275),(36,8670983131223685333145),(39,1581201),(40,10671579283),(41,76473229073756520461885487),(42,12617924778),(49,11946770586),(58,1008893738108371040),(62,9335110961571560554543),(75,12617941162),(81,86),(84,103364764582035),(98,123705729695897),(107,34760011924706101771321366),(162,7084346956007787855919),(164,11806208971389616201745),(188,873792345753075846),(189,873796743799586950),(195,873793445264703622),(196,873797843311214726),(224,15100731527),(253,554634920774896850668200845337),(385,1042382087327481035551121268758),(395,106113543643271),(572,704545),(784,1053922586415644778),(842,5608467799828595482657),(928,16980385997),(1044,87971601784967),(1134,138553499271261),(1135,1704071),(1161,13959880839),(1234,1135030815786868896),(1237,123705729695889),(1333,1053925883809448025),(1395,1135012671898673329),(1400,195),(1458,15033630809),(1500,15571099824),(1514,5387097863744826122273),(1515,83572548182049),(1536,123708011438234),(1615,123708481208472),(1636,76170997623355363082789034),(1647,1053966022494224522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1eec35383d703f5 0xbdc00a80050ea2 0xc5c00888dd0146 0x1c07080410026) (w 0x34002c00f0012 0x10c34a8074800f 0xf1c5eb400d80a2 0x1eec5b280d68027)) (q (w 0x48c05389130026 0x38423c8127001a 0x1c008804111ba 0x36004800f000a) (w 0x20a403a804f17a9 0x1440218127001a 0x3c0028009000e 0x18c6648096800b))) (q (q (w 0x1f400040078076 0x2ee2006c0050786 0x25c0038ae70966 0xca003c03b00c6) (w 0xf0c5dc85190972 0x63417a80a8801f 0x1c017800f028a 0x144d58001001a)) (q (w 0xc0a003c00b0012 0x5243f085cf14d6 0x1aac3448757015a 0x405185090f0a) (w 0x2400289ab000e 0x1c0e08124800f 0x12003c0050012 0x1e0038009018a)))) (q (q (q (w 0x1c0028c010011 0x62417a8054800f 0x10c0bd818702f2 0x2e004800700a2) (w 0x2400280530001 0x1d0466f400d8022 0x1c0208043000a 0x2a006c00d0012)) (q (w 0x141e1800d11be 0x56c4d28c9e8017 0x104002800b001a 0x1882005c009000e) (w 0x20a40bc85090092 0x10c028800b02aa 0x40048005000e 0xaf10006))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h78 h95 h103 h115 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1119 82),(R u98 Z2160 98),Z3724⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2446,(R Z3907 u107 107)⟩,⟨Z660,(R (R Z1631 u31 31) u64 64),Z2788,Z3986⟩,⟨(R u18 Z891 18),(R u103 Z1894 103),Z3417,Z4071⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2240,Z3769⟩,⟨Z489,Z1432,(R Z2539 u121 121),Z3927⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R (R Z2933 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨(R u115 Z950 115),(R u98 Z1950 98),Z3493,(R Z4098 u121 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u120 Z1218 120),(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1497 u95 95) u125 125),(R u123 (R u115 Z2635 115) 123),(R Z3947 u78 78)⟩,⟨Z790,Z1755,(R (R Z3015 u121 121) u124 124),(R Z4032 u124 124)⟩,⟨(R u82 Z1011 82),(R u103 Z2044 103),Z3591,(R Z4130 u121 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1285 u91 91) u121 121),Z2348,Z3874⟩,⟨Z618,Z1520,Z2732,Z3967⟩,⟨Z822,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨Z1072,(R Z2112 u107 107),Z3641,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R (R Z2191 u47 47) u59 59),Z3739⟩,⟨(R u65 Z440 65),Z1398,(R (R Z2459 u47 47) u64 64),Z3913⟩,⟨(R Z666 u78 78),(R Z1653 u95 95),(R u63 (R u55 Z2821 55) 63),Z3991⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z3439,(R Z4077 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R (R Z2270 u107 107) u124 124),Z3794⟩,⟨Z518,Z1447,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2965,(R Z4017 u91 91)⟩,⟨(R u18 Z971 18),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3505,Z4102⟩⟩,⟨⟨(R u65 Z225 65),Z1225,Z2329,Z3848⟩,⟨Z588,Z1502,Z2647,(R Z3952 u78 78)⟩,⟨Z794,(R u115 Z1782 115),(R (R Z3094 u59 59) u64 64),(R Z4036 u91 91)⟩,⟨Z1038,Z2052,Z3613,Z4136⟩⟩,⟨⟨Z369,(R u82 Z1316 82),Z2357,Z3879⟩,⟨Z622,Z1533,(R (R Z2747 u119 119) u125 125),Z3972⟩,⟨(R Z827 u78 78),(R u98 Z1838 98),Z3318,Z4056⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),Z3651,(R Z4167 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u55 (R u7 Z1139 7) 55),Z2223,Z3758⟩,⟨(R u65 Z449 65),Z1403,Z2479,(R Z3918 u78 78)⟩,⟨Z678,(R (R Z1657 u95 95) u128 128),(R u120 Z2901 120),Z3998⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3460,Z4083⟩⟩,⟨⟨Z158,Z1210,Z2276,Z3816⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z782,(R u98 Z1735 98),Z2972,Z4021⟩,⟨(R u18 Z985 18),Z2011,Z3559,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1229,Z2333,Z3859⟩,⟨Z599,Z1508,(R u120 (R u115 Z2680 115) 120),(R (R Z3959 u78 78) u124 124)⟩,⟨Z808,(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),(R Z4041 u91 91)⟩,⟨Z1053,(R u120 Z2057 120),Z3618,Z4143⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1325 82),Z2367,Z3897⟩,⟨Z630,(R Z1547 u78 78),(R (R Z2752 u119 119) u125 125),(R Z3978 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z3325,(R Z4062 u121 121)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3670,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1156,Z2230,Z3762⟩,⟨Z459,Z1412,(R (R Z2486 u111 111) u128 128),(R Z3923 u91 91)⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4007⟩,⟨Z917,(R u98 Z1942 98),Z3467,Z4090⟩⟩,⟨⟨Z185,Z1214,(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨Z531,Z1481,(R u123 (R u115 Z2628 115) 123),(R Z3943 u78 78)⟩,⟨Z786,(R u98 Z1740 98),Z2991,Z4026⟩,⟨(R u82 Z1007 82),(R u120 (R u103 Z2040 103) 120),Z3578,(R Z4123 u107 107)⟩⟩,⟨⟨Z289,Z1256,Z2342,Z3864⟩,⟨Z613,Z1514,(R u55 Z2704 55),Z3963⟩,⟨Z812,(R u34 Z1815 34),Z3220,(R (R Z4047 u91 91) u121 121)⟩,⟨Z1065,Z2077,Z3633,(R Z4149 u124 124)⟩⟩,⟨⟨Z406,Z1337,(R Z2379 u78 78),(R Z3901 u91 91)⟩,⟨Z656,Z1617,(R Z2776 u56 56),Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1881 103),Z3337,Z4066⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3716,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1120 82),(R u98 Z2161 98),Z3733⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3908⟩,⟨Z663,(R Z1632 u64 64),(R u120 Z2793 120),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,Z3420,Z4072⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2242,Z3773⟩,⟨Z495,Z1437,(R u34 (R u18 Z2551 18) 34),(R Z3929 u107 107)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),(R (R Z2934 u59 59) u61 61),(R Z4014 u124 124)⟩,⟨(R u115 Z962 115),Z1955,Z3495,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1222,(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨(R (R Z564 u91 91) u107 107),(R (R Z1499 u95 95) u125 125),(R u115 Z2636 115),(R Z3948 u78 78)⟩,⟨Z791,(R (R Z1769 u39 39) u51 51),Z3087,Z4033⟩,⟨Z1023,(R u120 (R u103 Z2045 103) 120),Z3593,(R Z4131 u124 124)⟩⟩,⟨⟨(R u7 Z314 7),Z1288,Z2349,Z3875⟩,⟨Z619,Z1527,Z2733,Z3968⟩,⟨Z823,(R u98 Z1829 98),(R (R Z3227 u125 125) u128 128),Z4052⟩,⟨Z1074,(R (R Z2114 u107 107) u121 121),Z3642,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1130,(R (R Z2193 u47 47) u59 59),Z3741⟩,⟨(R u65 Z443 65),Z1399,(R (R Z2460 u47 47) u64 64),(R Z3915 u121 121)⟩,⟨(R Z669 u78 78),(R (R Z1654 u95 95) u128 128),(R (R u55 (R (R Z2829 u39 39) u51 51) 55) u56 56),Z3992⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3452,Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R (R Z2272 u107 107) u124 124),Z3799⟩,⟨Z519,Z1455,(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨Z779,(R u98 Z1730 98),Z2966,Z4018⟩,⟨(R u18 Z974 18),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3521,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),(R u120 Z1226 120),Z2330,Z3849⟩,⟨Z590,Z1503,Z2667,(R Z3954 u78 78)⟩,⟨Z795,(R u115 (R u103 Z1791 103) 115),(R (R Z3096 u59 59) u64 64),(R Z4037 u91 91)⟩,⟨Z1043,(R u120 Z2054 120),Z3614,(R Z4138 u121 121)⟩⟩,⟨⟨Z399,(R u82 Z1319 82),Z2358,Z3881⟩,⟨Z624,Z1535,(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨(R Z829 u78 78),(R u98 Z1839 98),Z3321,Z4057⟩,⟨(R u18 Z1082 18),(R u34 Z2122 34),Z3656,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u55 Z1142 55),Z2224,Z3759⟩,⟨(R u65 Z450 65),Z1404,(R (R Z2482 u111 111) u128 128),Z3919⟩,⟨Z690,Z1659,(R u120 Z2904 120),Z3999⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3462,Z4084⟩⟩,⟨⟨Z159,Z1211,(R (R Z2297 u47 47) u61 61),Z3817⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),(R u123 (R u115 Z2622 115) 123),(R Z3940 u78 78)⟩,⟨Z783,(R u98 Z1736 98),Z2977,(R Z4023 u107 107)⟩,⟨(R u82 Z997 82),Z2026,Z3572,(R Z4119 u107 107)⟩⟩,⟨⟨Z249,Z1235,Z2338,Z3860⟩,⟨Z600,Z1509,Z2700,(R Z3960 u78 78)⟩,⟨Z809,(R u34 Z1811 34),(R (R Z3199 u61 61) u64 64),(R Z4042 u91 91)⟩,⟨Z1058,Z2064,Z3619,Z4144⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1329 82),Z2369,Z3898⟩,⟨Z632,(R Z1551 u78 78),Z2753,(R Z3979 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z3327,(R Z4063 u124 124)⟩,⟨(R u82 Z1103 82),(R u34 Z2135 34),Z3697,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1177 u95 95) u119 119),Z2231,Z3763⟩,⟨(R Z483 u2 2),Z1413,(R Z2487 u128 128),Z3924⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4008⟩,⟨Z922,(R u98 Z1943 98),Z3488,Z4093⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1215 120),Z2307,Z3825⟩,⟨Z532,Z1490,(R u123 (R u115 Z2629 115) 123),(R (R Z3944 u78 78) u91 91)⟩,⟨Z787,(R u98 Z1742 98),Z3010,Z4027⟩,⟨(R u82 Z1008 82),(R u103 Z2041 103),Z3579,Z4124⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1260,Z2343,Z3866⟩,⟨Z614,Z1515,(R u55 Z2712 55),(R Z3964 u91 91)⟩,⟨Z813,Z1824,Z3223,(R (R Z4048 u91 91) u124 124)⟩,⟨Z1069,Z2086,Z3635,(R Z4150 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z1344,(R Z2380 u78 78),Z3902⟩,⟨Z657,(R (R Z1628 u31 31) u64 64),(R u120 Z2781 120),(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,Z3339,(R Z4068 u107 107)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3718,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),Z2166,Z3735⟩,⟨(R u1 Z426 1),Z1394,(R Z2457 u47 47),Z3909⟩,⟨Z664,Z1644,(R u120 Z2794 120),Z3988⟩,⟨(R u82 Z901 82),Z1903,Z3434,Z4074⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2262,Z3774⟩,⟨Z501,(R (R Z1442 u91 91) u124 124),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1714 34),(R (R Z2935 u59 59) u61 61),Z4015⟩,⟨(R Z964 u91 91),(R u103 Z1985 103),Z3496,(R Z4100 u124 124)⟩⟩,⟨⟨(R u1 Z212 1),(R u120 Z1223 120),(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨Z565,Z1500,(R u123 (R u115 Z2640 115) 123),(R (R Z3950 u78 78) u107 107)⟩,⟨Z792,(R u115 (R u103 Z1778 103) 115),(R (R Z3092 u59 59) u64 64),(R Z4034 u91 91)⟩,⟨Z1025,(R u103 Z2046 103),Z3595,Z4132⟩⟩,⟨⟨(R u7 Z317 7),(R u18 Z1299 18),Z2354,Z3876⟩,⟨Z620,Z1528,Z2736,(R Z3970 u107 107)⟩,⟨(R Z824 u78 78),(R u98 Z1836 98),(R Z3229 u128 128),(R Z4054 u107 107)⟩,⟨Z1075,(R (R Z2116 u107 107) u121 121),Z3644,(R (R Z4165 u121 121) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1133 55),(R (R Z2195 u47 47) u59 59),Z3745⟩,⟨(R u65 Z446 65),Z1400,(R Z2461 u64 64),(R Z3916 u124 124)⟩,⟨Z674,(R (R Z1655 u95 95) u128 128),(R u120 Z2897 120),(R Z3995 u107 107)⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3456,(R Z4081 u107 107)⟩⟩,⟨⟨(R Z139 u71 71),Z1196,(R (R Z2273 u107 107) u124 124),Z3800⟩,⟨Z522,Z1464,(R u98 (R u82 Z2583 82) 98),(R Z3937 u121 121)⟩,⟨Z780,(R u98 Z1731 98),Z2968,Z4019⟩,⟨(R u18 Z981 18),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3524,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1227 120),Z2331,Z3854⟩,⟨Z591,Z1504,(R (R Z2670 u51 51) u56 56),(R Z3956 u78 78)⟩,⟨Z796,(R u34 Z1800 34),Z3177,(R (R Z4039 u91 91) u107 107)⟩,⟨Z1046,Z2055,Z3615,(R Z4139 u124 124)⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1322 82),Z2361,Z3895⟩,⟨Z626,Z1539,(R Z2749 u119 119),Z3974⟩,⟨Z830,(R u98 Z1840 98),Z3323,Z4058⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3661,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u55 (R u7 Z1145 7) 55),Z2228,Z3760⟩,⟨(R u65 Z452 65),Z1407,(R (R Z2484 u111 111) u128 128),Z3921⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4000⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3463,Z4085⟩⟩,⟨⟨Z172,(R u120 Z1212 120),(R (R Z2299 u47 47) u61 61),Z3820⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),(R u115 Z2623 115),(R Z3941 u78 78)⟩,⟨Z784,(R u98 Z1737 98),Z2978,Z4024⟩,⟨(R u82 Z998 82),Z2029,Z3574,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨Z261,Z1248,Z2339,Z3861⟩,⟨Z610,Z1510,(R u55 Z2701 55),Z3961⟩,⟨Z810,(R u34 Z1812 34),(R (R Z3200 u61 61) u64 64),(R Z4043 u91 91)⟩,⟨Z1063,Z2067,Z3620,(R Z4147 u121 121)⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1331 82),(R Z2377 u78 78),Z3899⟩,⟨Z633,(R Z1552 u78 78),Z2761,Z3980⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1875 u39 39),Z3328,Z4064⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3703,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1178 u71 71) u119 119),Z2233,Z3764⟩,⟨(R Z484 u2 2),Z1414,Z2488,Z3925⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 (R u65 Z1689 65) 98),(R (R u120 Z2911 120) u128 128),(R Z4011 u121 121)⟩,⟨Z934,(R u98 Z1944 98),Z3489,Z4094⟩⟩,⟨⟨(R Z191 u66 66),Z1216,Z2311,Z3830⟩,⟨Z539,(R (R Z1495 u95 95) u125 125),(R u115 Z2630 115),(R Z3945 u78 78)⟩,⟨Z788,(R u98 (R Z1745 u66 66) 98),(R (R Z3012 u121 121) u124 124),Z4029⟩,⟨(R u82 Z1009 82),(R u103 Z2042 103),Z3582,Z4126⟩⟩,⟨⟨(R u7 Z302 7),Z1267,Z2344,Z3868⟩,⟨Z615,Z1516,(R u55 Z2713 55),Z3965⟩,⟨Z820,(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),(R Z4049 u91 91)⟩,⟨Z1070,Z2089,Z3637,Z4152⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1363 u31 31) u59 59),(R Z2381 u78 78),Z3903⟩,⟨Z658,(R (R Z1629 u31 31) u64 64),(R u120 Z2782 120),(R Z3984 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1892 103),Z3341,Z4069⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3719,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1126,Z2174,Z3737⟩,⟨(R u65 Z437 65),Z1395,(R (R Z2458 u47 47) u64 64),Z3911⟩,⟨(R Z665 u78 78),Z1646,Z2804,Z3990⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z3437,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,Z2267,Z3793⟩,⟨Z512,(R (R Z1444 u91 91) u124 124),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨Z777,(R u34 Z1719 34),(R (R Z2938 u59 59) u61 61),Z4016⟩,⟨Z970,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3498,Z4101⟩⟩,⟨⟨(R u1 Z213 1),(R u120 Z1224 120),(R (R Z2328 u111 111) u125 125),Z3841⟩,⟨Z575,Z1501,(R (R u115 Z2643 115) u119 119),(R Z3951 u78 78)⟩,⟨Z793,(R u103 Z1779 103),(R (R Z3093 u59 59) u64 64),(R Z4035 u91 91)⟩,⟨Z1032,(R u120 (R u103 Z2047 103) 120),Z3596,Z4134⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u18 Z1303 18),Z2356,Z3878⟩,⟨Z621,Z1530,Z2745,Z3971⟩,⟨(R Z825 u78 78),(R u98 Z1837 98),Z3317,Z4055⟩,⟨(R u18 Z1077 18),Z2117,Z3647,(R Z4166 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u55 Z1136 55),(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨(R u65 Z447 65),Z1401,Z2476,Z3917⟩,⟨Z675,(R (R Z1656 u95 95) u128 128),(R u120 Z2898 120),(R Z3996 u107 107)⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3458,(R Z4082 u107 107)⟩⟩,⟨⟨Z148,Z1199,(R (R Z2274 u107 107) u124 124),Z3813⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),(R Z3938 u124 124)⟩,⟨Z781,(R u98 Z1732 98),Z2971,Z4020⟩,⟨(R u18 Z983 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3525,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R u120 Z1228 120),Z2332,Z3858⟩,⟨Z598,Z1507,(R u120 (R u115 Z2679 115) 120),(R (R Z3958 u78 78) u121 121)⟩,⟨Z797,(R u34 Z1802 34),Z3196,(R Z4040 u91 91)⟩,⟨Z1051,(R u120 Z2056 120),Z3616,Z4140⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1323 82),Z2363,(R Z3896 u78 78)⟩,⟨Z628,Z1541,(R (R Z2750 u119 119) u125 125),Z3976⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3324,Z4060⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3668,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u55 (R u7 Z1148 7) 55),Z2229,Z3761⟩,⟨Z455,Z1411,(R (R Z2485 u111 111) u128 128),Z3922⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4004⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3465,Z4086⟩⟩,⟨⟨Z184,Z1213,(R (R Z2300 u47 47) u61 61),Z3821⟩,⟨Z530,Z1478,(R u115 Z2624 115),(R Z3942 u78 78)⟩,⟨Z785,(R u98 Z1739 98),Z2990,Z4025⟩,⟨(R u82 Z1000 82),(R u103 Z2039 103),Z3575,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z262,Z1251,Z2341,Z3863⟩,⟨Z612,Z1513,(R u55 Z2703 55),Z3962⟩,⟨Z811,(R u34 Z1813 34),(R (R Z3201 u61 61) u64 64),(R Z4045 u91 91)⟩,⟨Z1064,Z2076,Z3632,(R Z4148 u121 121)⟩⟩,⟨⟨Z405,(R u82 Z1332 82),(R Z2378 u78 78),Z3900⟩,⟨Z634,Z1606,Z2773,Z3981⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1880 103),Z3333,Z4065⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),Z3706,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2235,Z3765⟩,⟨Z488,Z1415,(R Z2511 u51 51),Z3926⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2922,(R Z4012 u121 121)⟩,⟨(R Z940 u51 51),(R u98 Z1948 98),Z3491,(R Z4097 u121 121)⟩⟩,⟨⟨(R u1 Z200 1),(R u120 Z1217 120),Z2320,Z3833⟩,⟨Z543,(R (R Z1496 u95 95) u125 125),(R u123 (R u115 Z2634 115) 123),(R Z3946 u78 78)⟩,⟨Z789,Z1746,(R (R Z3013 u121 121) u124 124),(R Z4031 u121 121)⟩,⟨(R u82 Z1010 82),(R u120 (R u103 Z2043 103) 120),Z3589,Z4128⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1283 u91 91) u121 121),Z2345,Z3873⟩,⟨Z617,Z1519,(R u55 Z2716 55),Z3966⟩,⟨Z821,(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),Z4050⟩,⟨Z1071,Z2097,Z3639,(R Z4159 u121 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2435,Z3905⟩,⟨Z659,(R (R Z1630 u31 31) u64 64),(R u120 Z2783 120),Z3985⟩,⟨(R u18 Z890 18),(R u103 Z1893 103),Z3385,Z4070⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3722,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
