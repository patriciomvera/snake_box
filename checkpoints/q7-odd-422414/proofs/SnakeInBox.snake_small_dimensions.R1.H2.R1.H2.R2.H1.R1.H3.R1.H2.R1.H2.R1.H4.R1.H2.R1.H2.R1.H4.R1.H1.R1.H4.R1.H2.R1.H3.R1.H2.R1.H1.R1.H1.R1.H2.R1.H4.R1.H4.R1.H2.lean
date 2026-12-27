import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 933923) (lf 90119) (lf 90119)) (lf 1417385) (lf 5973352521) (lf 132507057856721)) (node (node (lf 918828892453707914) (lf 15033319520) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 132506252353741) (lf 3490077)) (node (lf 116560313360530) (lf 3825639475) (lf 66526963769417) (lf 3490139)) (node (lf 8117414157133615939724) (lf 1414163272303001626) (lf 7047274595) (lf 10469212184))) (node (node (node (lf 4764917767) (lf 12214288438) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1486229663507824650) (lf 7852679253)) (node (lf 11745222795) (lf 97318524510351) (lf 14228807826) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 16443187381) (lf 6241804315) (lf 3342697)) (node (lf 18144022470673) (lf 106115557073053) (lf 127008761233574) (lf 16643981336))) (node (node (node (lf 40134926082057) (lf 1876026) (lf 40134926082057) (lf 40134926082057)) (lf 11879653543) (lf 14832771277) (lf 136905574121656)) (node (lf 114910844559497) (lf 62126769446929) (lf 14832836821) (lf 3391803)) (node (lf 48932092846101) (lf 100617260679318) (lf 123709890863261) (lf 3252619)) (node (lf 53328528744465) (lf 106115489988768) (lf 9150634525732254580904) (lf 10940039198))) (node (node (node (lf 11476787339) (lf 1876035) (lf 11476787339) (lf 11476787339)) (lf 11745452171) (lf 1712209) (lf 3449251)) (node (lf 3422773267) (lf 132504104607889) (lf 972895731106496662) (lf 3162439)) (node (lf 3959644171) (lf 94298575369917379513745432) (lf 123709823844512) (lf 9663873040)) (node (lf 1008911880453079184) (lf 1630279) (lf 13429734148748914294828) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 14027399367) (lf 132506990739664)) (node (node (lf 25840603766799) (lf 16108003440) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 123709085524113) (lf 3440927)) (node (lf 17044108140551) (lf 4094107701) (lf 123709622509781) (lf 3408225)) (node (lf 1288047087694594070) (lf 35738222026805) (lf 57731273252903) (lf 11677319192))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 5436448843) (lf 112434528969722038816768052)) (node (lf 11745353871) (lf 96768768688270) (lf 7852433491) (lf 3211569)) (node (lf 100615985488007) (lf 1499191) (lf 190221015138330) (lf 3342701)) (node (lf 35736342749209) (lf 35738222010417) (lf 66527500754985) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 16643981370) (lf 2885787659) (lf 2885787659)) (lf 12416589993) (lf 14832738445) (lf 208914994790492)) (node (lf 7674638247921714299016) (lf 132503030849709) (lf 9003002018649834406036) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 35737953558569) (lf 121510263619740) (lf 3449251)) (node (lf 106113677910173) (lf 614467) (lf 1941707) (lf 105563719991326))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 53331750363153) (lf 3391755)) (node (lf 14161191059) (lf 1466419) (lf 1777753) (lf 3162443)) (node (lf 86871821664394) (lf 106115288719529) (lf 1859683) (lf 95667175669776)) (node (lf 352291) (lf 15503794375) (lf 1080994217999302828) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 117659421818926) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 14564335817) (lf 1085497268139327664)) (node (node (lf 87420906365063) (lf 16644874360) (lf 87420906365063) (lf 87420906365063)) (lf 3288719403) (lf 1728595) (lf 3178789)) (node (lf 47832447000599) (lf 7852236853) (lf 136903762043081) (lf 3539297)) (node (lf 88521357582479) (lf 4094124085) (lf 128108608643271) (lf 548888))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 7315529805) (lf 2039929)) (node (lf 82208726765350394861289480) (lf 35737416622125) (lf 5973385237) (lf 3326259)) (node (lf 819742003734659206) (lf 1396146124410372118) (lf 794717) (lf 3482023)) (node (lf 53330676293663) (lf 1441187618644951072) (lf 132506789404873) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 12885729344) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 14027415695) (lf 3162371)) (node (lf 1204243) (lf 106114751783057) (lf 1540279456911474710) (lf 3473729)) (node (lf 1946378251) (lf 66524279136297) (lf 1585320401323098144) (lf 3219847)) (node (lf 123708011454623) (lf 11953940565911115726914) (lf 1859755) (lf 10604027934))) (node (node (node (lf 9887797121270329483274) (lf 126458199326806) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 16174948557) (lf 3227925)) (node (lf 12013756563) (lf 63225878470707) (lf 66526963769431) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 136902151184553) (lf 860261) (lf 9664225296)) (node (lf 1400995) (lf 14430036103) (lf 201218144911406) (lf 14362632278)))) (node (node (node (node (lf 4764803079) (lf 126455514972206) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 14564270217) (lf 1666395641519685682)) (node (node (lf 10671497359) (lf 16107061360) (lf 10671497359) (lf 10671497359)) (lf 3154468879) (lf 7718199315) (lf 3309861)) (node (lf 30238650327047) (lf 12148170901) (lf 1117015867454570708) (lf 3342691)) (node (lf 87971601760398) (lf 4362575925) (lf 127558852821190) (lf 1875992))) (node (node (node (lf 7305658333200028598407) (lf 548922) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 14027432139) (lf 1693419988130136120)) (node (lf 97317584773263) (lf 62125695688721) (lf 14564368595) (lf 3506487)) (node (lf 963870386419851398) (lf 828762948696850582) (lf 6241755165) (lf 3506547)) (node (lf 35736342732817) (lf 106115288670369) (lf 136905372803273) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 12885835840) (lf 9597722763) (lf 9597722763)) (lf 32438747488267) (lf 114362766901390) (lf 3293443)) (node (lf 5570207763) (lf 132504104607917) (lf 119311441748119) (lf 3178821)) (node (lf 32437673615371) (lf 35737953443865) (lf 123709890961569) (lf 3441021)) (node (lf 123708011454609) (lf 1745101) (lf 1941613) (lf 10604134430))) (node (node (node (lf 95118293049483) (lf 15033213024) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 14027399313) (lf 3424537)) (node (lf 10182981059645284720658) (lf 100617462112403) (lf 66526426882073) (lf 3539287)) (node (lf 121508719730829) (lf 33539064487979) (lf 1908965) (lf 126453501706256)) (node (lf 434217) (lf 1646665) (lf 7584194609) (lf 15435874339))))) (node (node (node (node (node (lf 155659) (lf 1335410) (lf 155659) (lf 155659)) (lf 1482921) (lf 7047159881) (lf 132507057856689)) (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 123709085556881) (lf 3522845)) (node (lf 1237015) (lf 4094074931) (lf 53332287234073) (lf 3539291)) (node (lf 8117414155484147122316) (lf 1414163272302936090) (lf 57731273482279) (lf 10603446296))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 1679563) (lf 7852679221)) (node (lf 96217938911367) (lf 97318524477583) (lf 14363025554) (lf 3309867)) (node (lf 100615985488019) (lf 12685058197) (lf 190221686292554) (lf 3178861)) (node (lf 35736342749213) (lf 105565801316524) (lf 1908841) (lf 86871887822876))) (node (node (node (lf 92368641532038) (lf 15435874362) (lf 92368641532038) (lf 92368641532038)) (lf 12416524455) (lf 15906513101) (lf 136905573990584)) (node (lf 114910844690577) (lf 91882494582086001678942224) (lf 16443449557) (lf 3440955)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 123160135106764) (lf 3375481)) (node (lf 53330676293657) (lf 106115221553312) (lf 9150666052578913616040) (lf 95668115193886))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 783720904639398026) (lf 62128917192781) (lf 3514795)) (node (lf 5570453523) (lf 7084346957107568115856) (lf 118761685926038) (lf 3211591)) (node (lf 87421711769747) (lf 94300641405253634983526424) (lf 123709823778976) (lf 85771570872336)) (node (lf 1008911880453062800) (lf 56630687899719) (lf 16175177933) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 11677417518) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 14564270279) (lf 132506990739632)) (node (node (lf 87420906365067) (lf 933989) (lf 87420906365067) (lf 87420906365067)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3473695)) (node (lf 30238650343447) (lf 3825639445) (lf 136903762043093) (lf 3440993)) (node (lf 1288047087694594062) (lf 35738222026797) (lf 6913024071) (lf 12214255640))) (node (node (node (lf 13355786375) (lf 12214640694) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 6241755211) (lf 136905641074869)) (node (lf 6420178585566483398790) (lf 96768768655502) (lf 5704933397) (lf 3162419)) (node (lf 118208171532423) (lf 1396146674501828646) (lf 1810525) (lf 3162479)) (node (lf 53328528793625) (lf 1441187618913452080) (lf 66528037642281) (lf 10469457948))) (node (node (node (lf 5033271307) (lf 12885450816) (lf 5033271307) (lf 5033271307)) (lf 11879653513) (lf 15906480269) (lf 208914994790460)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 1761367) (lf 3375425)) (node (lf 1269787) (lf 35737953558553) (lf 1843297) (lf 3506553)) (node (lf 123705863954589) (lf 680003) (lf 1941675) (lf 10603749406))) (node (node (node (lf 15944059559947) (lf 123159664394326) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 62128917192721) (lf 3244301)) (node (lf 10403111059) (lf 32439284441139) (lf 53332287348821) (lf 3244363)) (node (lf 1286173) (lf 136902151184567) (lf 13060754226330580041762) (lf 100065222246416)) (node (lf 417827) (lf 13490512007) (lf 925799) (lf 12886237248)))) (node (node (node (node (lf 89070240874630) (lf 123156980039726) (lf 89070240874630) (lf 89070240874630)) (lf 30239321546759) (lf 15638077641) (lf 64329148424243)) (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 7718215763) (lf 3195173)) (node (lf 30238650327059) (lf 7852171285) (lf 136904298930389) (lf 3162467)) (node (lf 87421577519247) (lf 33539064438813) (lf 128108608643239) (lf 14362001432))) (node (node (node (lf 11208417415) (lf 12214747190) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 5436448781) (lf 66528305946681)) (node (lf 82209907429036952849072140) (lf 35737416622121) (lf 7852499029) (lf 3359031)) (node (lf 963857191810515078) (lf 101717107957911) (lf 6510321693) (lf 3359091)) (node (lf 18143888220177) (lf 106115557171377) (lf 132506789404841) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 14027382927) (lf 3187075)) (node (lf 1543675923) (lf 132504104607919) (lf 1540279456911376406) (lf 3506497)) (node (lf 3959660571) (lf 66524279136281) (lf 1585320401323032608) (lf 3375485)) (node (lf 106113677893777) (lf 1679561) (lf 15235375275) (lf 15369224222))) (node (node (node (lf 86321394720907) (lf 131955757547606) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 14027432081) (lf 3277077)) (node (lf 14161240211) (lf 63225610002451) (lf 53332287348761) (lf 3408215)) (node (lf 85837127663781805736280076) (lf 864792845495992488) (lf 893029) (lf 117657408552976)) (node (lf 1466531) (lf 15503777927) (lf 1974385) (lf 15033172003)))) (node (node (node (node (lf 1543626759) (lf 131953073193006) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 15638012041) (lf 1666395090623021106)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 3154436111) (lf 118211795902611) (lf 3326245)) (node (lf 47830836371463) (lf 16443154611) (lf 1117012018962530504) (lf 3178857)) (node (lf 87421510402190) (lf 4362575917) (lf 127558852821158) (lf 15435874328))) (node (node (node (lf 40133315338247) (lf 14362001466) (lf 40133315338247) (lf 40133315338247)) (lf 7046832169) (lf 14832738507) (lf 1693419987324829752)) (node (lf 114910844559503) (lf 35737416605713) (lf 14832804051) (lf 3522871)) (node (lf 31337759301653) (lf 101167352135846) (lf 761885) (lf 3539315)) (node (lf 53328528777233) (lf 869298094524989600) (lf 136905372803241) (lf 10469916700))) (node (node (node (lf 10403029131) (lf 136352327729216) (lf 10403029131) (lf 10403029131)) (lf 10994466657705893576714) (lf 13960298638) (lf 3326211)) (node (lf 1812127763) (lf 106114751733905) (lf 119311441649815) (lf 3195205)) (node (lf 2080595979) (lf 66524816023593) (lf 123709890896033) (lf 3506557)) (node (lf 864779649745649808) (lf 1876173) (lf 7584194637) (lf 136350046027806))) (node (node (node (lf 95118293082253) (lf 15369764960) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 16175079633) (lf 3490073)) (node (lf 10182981059645553156114) (lf 819754100241744018) (lf 66526963769429) (lf 3359067)) (node (lf 6936696433977169445004) (lf 33539064487963) (lf 1941733) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 7584161873) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 7047028745) (lf 132507057660081)) (node (node (lf 17043571204107) (lf 15436914790) (lf 17043571204107) (lf 17043571204107)) (lf 12684992653) (lf 132505178579089) (lf 3359007)) (node (lf 17044108140563) (lf 3557187605) (lf 66526963769369) (lf 3318163)) (node (lf 8117414157133615890572) (lf 1414162721943142426) (lf 7047274567) (lf 286744))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 1663115) (lf 8121131093)) (node (lf 10671480967) (lf 792729753094504590) (lf 1744981) (lf 3326251)) (node (lf 118208171532435) (lf 16443220149) (lf 190221686292506) (lf 3244397)) (node (lf 53328528793629) (lf 103915929829532) (lf 66528037642343) (lf 10469269532))) (node (node (node (lf 109962438189190) (lf 16107044922) (lf 109962438189190) (lf 109962438189190)) (lf 11342766217) (lf 14027432077) (lf 136904768684216)) (node (lf 6493974569610265067656) (lf 106114751783085) (lf 14564368533) (lf 3506491)) (node (lf 84628054252196339615170568) (lf 35737953558581) (lf 123160135106716) (lf 3408249)) (node (lf 53330676293649) (lf 869298094524989600) (lf 1941731) (lf 100066161770526))) (node (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 53331750395921) (lf 3547567)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 118761685827734) (lf 3342663)) (node (lf 87421711769739) (lf 106115288719541) (lf 123709555343520) (lf 86871082516496)) (node (lf 1335331) (lf 12027736542807803314182) (lf 16175177901) (lf 475171)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 15638012103) (lf 132506990543024)) (node (node (lf 96216999387275) (lf 1876082) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 132506252353681) (lf 3490079)) (node (lf 47830836387863) (lf 7852204085) (lf 123709622509769) (lf 3490145)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 6913024039) (lf 475160))) (node (node (node (lf 10134610055) (lf 15369420854) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 7315497035) (lf 136355885383860)) (node (lf 44533509398541) (lf 96218677297294) (lf 6241853525) (lf 3227955)) (node (lf 118209782210711) (lf 1396146674501828630) (lf 6510321749) (lf 3211631)) (node (lf 35736342749201) (lf 1441187618913452064) (lf 108807456308923179341512744) (lf 105563585773596))) (node (node (node (lf 2885804043) (lf 117660629778496) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 8707854109071898132620) (lf 208914994659388)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 48934106587159) (lf 3408193)) (node (lf 32437673631771) (lf 66524816023607) (lf 53332555800657) (lf 3539321)) (node (lf 106113677910161) (lf 811075) (lf 15906463915) (lf 117658348077086))) (node (node (node (lf 24740957921293) (lf 14362124374) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 12396716473473078755400) (lf 3457297)) (node (lf 12013723795) (lf 63225878454323) (lf 48934106603545) (lf 3342667)) (node (lf 51129237069845) (lf 136901614297257) (lf 126459139874978) (lf 9664151568)) (node (lf 811043) (lf 127008023060679) (lf 925743) (lf 1335363)))) (node (node (node (node (lf 1105927) (lf 11677769774) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 14027399305) (lf 1666395641519816786)) (node (node (lf 9731956871) (lf 15435972710) (lf 9731956871) (lf 9731956871)) (lf 3288719375) (lf 7718232147) (lf 3227941)) (node (lf 47830836371475) (lf 12416622771) (lf 136904298930377) (lf 3195235)) (node (lf 87971601793174) (lf 4094124077) (lf 128108608413863) (lf 15033171992))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 7315628109) (lf 1693419988130267224)) (node (lf 82209907429036952849072136) (lf 35737416622097) (lf 6241820693) (lf 3408183)) (node (lf 963870386419851410) (lf 101717107859607) (lf 761941) (lf 3391859)) (node (lf 35736342732825) (lf 106115557171361) (lf 136904835915977) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 13960298694) (lf 3195139)) (node (lf 1812111379) (lf 132503030849681) (lf 1540278906820018198) (lf 3522881)) (node (lf 32437673615379) (lf 35737953542169) (lf 1585320401054597152) (lf 3391869)) (node (lf 123705863938193) (lf 1745097) (lf 1663147) (lf 126454441230366))) (node (node (node (lf 95117487743115) (lf 14362230870) (lf 95117487743115) (lf 95117487743115)) (lf 7315234829) (lf 15101206729) (lf 3326229)) (node (lf 14161436819) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3424599)) (node (lf 121506840682651) (lf 1116994424628740264) (lf 958565) (lf 123154966773776)) (node (lf 1859747) (lf 127008023044231) (lf 7584194665) (lf 15033720928)))) (node (node (node (node (lf 2617368583) (lf 11677876270) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 8560262142083443769480) (lf 2007157)) (node (node (lf 96217938911371) (lf 16643981426) (lf 96217938911371) (lf 96217938911371)) (lf 11142049619144025096206) (lf 14363033811) (lf 3309863)) (node (lf 47832447049751) (lf 12685090997) (lf 1117015867454570696) (lf 3211625)) (node (lf 1318945) (lf 4362575901) (lf 1044962122311188646) (lf 16107044888))) (node (node (node (lf 22541666230281) (lf 15033172026) (lf 22541666230281) (lf 22541666230281)) (lf 7046897705) (lf 15906480331) (lf 136904835801273)) (node (lf 114910844559501) (lf 35737416572945) (lf 16443416787) (lf 3211577)) (node (lf 48929945346069) (lf 101167352135830) (lf 6510321693) (lf 3309941)) (node (lf 53330676293661) (lf 106115490054320) (lf 9150666052579048063144) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 11745468587) (lf 13960265870) (lf 3350935)) (node (lf 3422740499) (lf 132504104607913) (lf 118211661586583) (lf 3293509)) (node (lf 3959676955) (lf 66524816023577) (lf 123709622460577) (lf 3539325)) (node (lf 1008894837821505680) (lf 1876181) (lf 7584194605) (lf 11677319203))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 15101206673) (lf 3522841)) (node (lf 99516339626131) (lf 98968060313746) (lf 53332287332377) (lf 3391835)) (node (lf 8117288054694580748428) (lf 33539064422427) (lf 2007269) (lf 9664610320)) (node (lf 1384611) (lf 5973286983) (lf 7584161841) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 99135754527527676485877768) (lf 132506789224625)) (node (node (lf 17043571204103) (lf 16107044965) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 132506252353737) (lf 3408159)) (node (lf 30238247673875) (lf 7852171315) (lf 66526426767385) (lf 3375457)) (node (lf 1302559) (lf 1548349) (lf 7047274535) (lf 1335320))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 1679437) (lf 8121131061)) (node (lf 11745222791) (lf 96768768688294) (lf 5973385299) (lf 3440943)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 190221686226970) (lf 3309933)) (node (lf 18144022437905) (lf 1581121) (lf 66527500755017) (lf 95667980976156))) (node (node (node (lf 1006739467) (lf 933946) (lf 1006739467) (lf 1006739467)) (lf 15637749927) (lf 15906611405) (lf 7852499005)) (node (lf 7674566190327676371080) (lf 97318524526737) (lf 16443482325) (lf 3522875)) (node (lf 84628054252200188107210760) (lf 66524279136309) (lf 123160135041180) (lf 3424633)) (node (lf 88521357631633) (lf 581699) (lf 15906660555) (lf 10603675678))) (node (node (node (lf 13624369291) (lf 933955) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 62128917192777) (lf 3383707)) (node (lf 12013707411) (lf 8855301943827363070096) (lf 118211594469526) (lf 3457353)) (node (lf 85772310036618) (lf 136901614297269) (lf 1013430876934635680) (lf 10939924496)) (node (lf 319523) (lf 14430052551) (lf 15906480301) (lf 1335354)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 13490512009) (lf 132506722107568)) (node (node (lf 9731956875) (lf 16643981413) (lf 9731956875) (lf 9731956875)) (lf 26941189349415) (lf 8855446076609772716176) (lf 3522847)) (node (lf 47830433718279) (lf 4094074901) (lf 136904298930391) (lf 3514795)) (node (lf 1288046537603203086) (lf 4362575931) (lf 6912794663) (lf 12885426200))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 5167996941) (lf 134705476960436)) (node (lf 44533509398537) (lf 1450033) (lf 7852466261) (lf 3309875)) (node (lf 118209782145159) (lf 1396146674501730326) (lf 6510321741) (lf 3285391)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 136905372803303) (lf 10469531676))) (node (node (node (lf 5033287691) (lf 123158187999296) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 14027415751) (lf 208914457788476)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 1540279456911474758) (lf 3440961)) (node (lf 2080612379) (lf 31339772715033) (lf 1585320401323098192) (lf 3187075)) (node (lf 123705863954577) (lf 630857) (lf 1859787) (lf 123155906297886))) (node (node (node (lf 42333143965709) (lf 15369683030) (lf 42333143965709) (lf 42333143965709)) (lf 3288702989) (lf 15101206733) (lf 3178773)) (node (lf 14161207443) (lf 32439284424723) (lf 53332287348809) (lf 3293521)) (node (lf 51131384569877) (lf 136902151184565) (lf 827491) (lf 105562780467216)) (node (lf 1368227) (lf 15503909063) (lf 843823) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 15369355310) (lf 1006706695) (lf 1006706695)) (lf 30239724199943) (lf 15638143177) (lf 1666395641519816754)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 3154468903) (lf 5839151123) (lf 3260709)) (node (lf 47832446984211) (lf 12685058227) (lf 1008925627905638600) (lf 3309923)) (node (lf 87971601793166) (lf 4094124061) (lf 127008828350631) (lf 827416))) (node (node (node (lf 13356032135) (lf 12885426234) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 7315496973) (lf 1693419988130267192)) (node (lf 88520417992841) (lf 62126769446959) (lf 7852433429) (lf 3424567)) (node (lf 963870385950048390) (lf 100617327796375) (lf 761933) (lf 3424627)) (node (lf 53328528777241) (lf 106115557105825) (lf 136904835915945) (lf 126454307012636))) (node (node (node (lf 80396297311661228071944203) (lf 131954281152576) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 32438747504683) (lf 114362766901390) (lf 3227907)) (node (lf 3422724115) (lf 106114751766673) (lf 119311441748167) (lf 3547567)) (node (lf 2080595987) (lf 66524816023605) (lf 123709890961617) (lf 3416479)) (node (lf 123708011454621) (lf 1876169) (lf 129757540335786) (lf 131951999451166))) (node (node (node (lf 112709673787531) (lf 136353804124246) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 16174948553) (lf 3211543)) (node (lf 1220629) (lf 92487031301390908245950482) (lf 48934106505241) (lf 3490135)) (node (lf 103914386186381) (lf 1116998273120764072) (lf 1876195) (lf 15369109520)) (node (lf 368681) (lf 1035945575462789254) (lf 7584194641) (lf 1876003)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 1663051) (lf 8121131123)) (node (lf 10671480971) (lf 97318524510375) (lf 117661972979858) (lf 3375401)) (node (lf 47832446984199) (lf 12416622741) (lf 1117015867454554312) (lf 3309929)) (node (lf 18144022470681) (lf 106115557138589) (lf 127558852591782) (lf 933912))) (node (node (node (lf 40133852274697) (lf 827450) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678582280) (lf 13758980237) (lf 136905574121688)) (node (lf 114909770817673) (lf 62126769446953) (lf 14295916693) (lf 3359035)) (node (lf 48932092846103) (lf 101167352037526) (lf 123709890928797) (lf 3342709)) (node (lf 35736342700049) (lf 106115490054304) (lf 8855486620552901755048) (lf 10603487262))) (node (node (node (lf 10403045515) (lf 15033172035) (lf 10403045515) (lf 10403045515)) (lf 11611234443) (lf 13557612686) (lf 3416479)) (node (lf 5570224147) (lf 132503030800529) (lf 118761685926086) (lf 3342661)) (node (lf 3959644179) (lf 66524279021593) (lf 123709823844560) (lf 3383707)) (node (lf 8265006124671624773776) (lf 125358554317000) (lf 7315497005) (lf 11678277678))) (node (node (node (lf 918828891648401546) (lf 131956428636256) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 16174948497) (lf 3391773)) (node (lf 117108525670547) (lf 1482805) (lf 66526426865689) (lf 3440987)) (node (lf 8117414157133615939732) (lf 1414163272303001642) (lf 1892455) (lf 136349106503696)) (node (lf 1482915) (lf 7047028807) (lf 7583965233) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae615c82c11019 0xae43b482b70edd 0x206404d87788573 0xf7a44fc5eb0bda) (w 0x102422d48a18822 0x17b440c48a388be 0x17bc40d48a59126 0x1a12452c8a50bd6)) (q (w 0x22a636588a78ebe 0x1d2435348ab8312 0x22b6282879a8d4f 0x1e72457c75f0d95) (w 0x22c644d887f0a0a 0x2aa459c15d0311 0x11cc22d48b580c2 0x1b5245cc09b116f))) (q (q (w 0x22ee1d886d58cca 0x22b644b88ad10f9 0x1a341d886630da5 0x22fe3a48746917b) (w 0x230e31b88c18d9e 0x57441e48c58762 0x2326208851e918f 0x1d1c465c7490e15)) (q (w 0x16962d28634919b 0x1c1a467c15d1085 0x1d7c3a148d1914e 0x1afe3af86be91a7) (w 0x235e1c188d58e0e 0x2366449846b0ef1 0x236e3eb846b0ec9 0x1e4a469c8d30d65)))) (q (q (q (w 0xd0c19e48dd8a0a 0x238612385c291bf 0x2282471c02d08b9 0x239e22e88e58872) (w 0x23a6239847907bd 0x1a3a3a5c6630e95 0xd743cd468f8cca 0x23b627c879491d7)) (q (w 0x65a477c5330f71 0x47445948f182c6 0x23d61c687b891e7 0x62a47bc1030679) (w 0x23ee0d888f982ba 0x1dd2473c8e708bd 0x1de247ec1b1035a 0x117247fc77307de))) (q (q (w 0x73c0cc490188fa 0x1aae3a786aa9207 0x24160fd82f70d22 0xcaa483c12d0335) (w 0x16542e04909869a 0xe3c1d5490b881a 0x243e0148044921b 0x24460d5810b0319)) (q (w 0x1b2a17dc31505f5 0x7440cc49138d7e 0x245e344818c922b 0x19c248cc47b0c11) (w 0x12e447246718e82 0x246e113859a91cb 0x24761d788a90319 0x247e3aa87570e11))))) (q (q (q (q (w 0x11ec2b249218aa6 0x249605481969247 0x2022493c7f10025 0x199c3a949298152) (w 0x24b6387870c9257 0x24c62a9892f8da6 0x1592499c2dd0785 0x198435b4935890e)) (q (w 0x1a164958684926f 0x1b3249cc8d10aa5 0x1bea49dc7550eae 0x24fe383893d8ebe) (w 0x1b024a0c6630d89 0x251634389438eae 0x1d4a4a0c9410e01 0x1fac0094947927a))) (q (q (w 0x1fd63fa80128fd7 0x1a5a3f3c7e70025 0x3e40fd86730e5e 0xf0c13f83a49293) (w 0x197436f494b877e 0x11524a6c69b07a2 0xa0c1e0494f87de 0x254e11382a692a3)) (q (w 0x1fd24aac92f075d 0x2a44094957813e 0x256e23783de92b3 0x18e2359c75f0d65) (w 0x230431c474b8e96 0x257e35986ca92bb 0x198c35c4961865e 0x2596346832f12c7)))) (q (q (q (w 0x1a244b3c7490de9 0x1bc24b5c4d312d3 0x25be3a1896d8ebe 0xcc24b8c9370d11) (w 0x4a4b9c68d12c6 0x1d2c37b47e38fc6 0x25d616283c08e97 0x2134413834d10ed)) (q (w 0x25e6113834092ef 0x20a441384f11069 0x25f64b6870692f7 0x1a323aac7570ea9) (w 0x22bc378468d8cc6 0x213c1a688828de3 0x1d44349497f9052 0x154a4c0c1fb0d7a))) (q (q (w 0x65a331c6630e1a 0xb141064983813e 0x261e05482a8930b 0x1fc643787f10419) (w 0x16b24c4c6d907a1 0x1a6a4c5c5ed0bde 0x65a32ec1fb0cba 0xb2c4c2469b813a)) (q (w 0x263604f87ea930b 0x263e0f781f30681 0x66a4c8c09d0335 0xb4c1de49938152) (w 0x265e4a186b4932b 0x266e19889998702 0x1bf24cec0a90f11 0x2686379899f8eae)))))) (q (q (q (q (q (w 0xfbc22e49a38a4a 0x21cc2d78870934b 0x1adc3a48916934f 0x1a9e35386b6922f) (w 0x158a35bc3430c85 0x2a4237845b0876 0x26ae16c83c09353 0x26b60f781f30675)) (q (w 0x117422a80630155 0x115421d83de935f 0xc5c19d49b18ac6 0x26d64b5818c9367) (w 0x26124dbc46f1361 0x26164d682271366 0xab24d6c2270b3d 0xe343db49b3844e))) (q (q (w 0xe3442349b99086 0x125442c49bb8f76 0x26fe1ce87a6937b 0xb24306827d054d) (w 0x22f40c649c188f6 0x223c4c083629387 0x26063ef801286c7 0x175a4c7c98f0025)) (q (w 0x179e211825d0bce 0x8ba4e2c49b09c5 0x104c2e0422f83de 0xbf24e3c60d0c16) (w 0x5343db49c98636 0x19024e5c8430faa 0x183a4e6c5790afa 0x123a4e7c411082e)))) (q (q (q (w 0x117422f84110872 0x2044278881e93a3 0x275629d87b293a7 0x275e2bd84430bd1) (w 0x27661ea83d9091d 0xdd24edc3f308b9 0xec24eec201040e 0x1b041bf49df856a)) (q (w 0x1cde3a487368d83 0x1d7c39949e18d86 0xb8a4f1c6cb0ebf 0x24ec1d649e58492) (w 0x1ad24f4c64d13cf 0x24ac39949eb8eae 0x24ae18e83a48e67 0x1d1c32686610eb1))) (q (q (w 0x4ac09280128cc3 0x27b6230845c8e8f 0x19244f7c7550e89 0xb4c30549f18c6e) (w 0xeb4489838093e7 0x27de0e1879293eb 0x1942353c6a70655 0x1434889f98e9e)) (q (w 0x168c31b49fb83f6 0x27fe282863893fb 0x1cd2500c61f0fb5 0xd743ca47358eae) (w 0x28161a587929407 0x194632986510009 0x1172329c40907ed 0x187c30c4a07806a))))) (q (q (q (q (w 0xdfc4cb83309413 0x117c329845a9417 0x28361ae87928ca7 0x283e0f781f10559) (w 0x28461a5834d0f41 0xef2509c9130705 0x285e16e8a15874a 0xf7a50cc2010406)) (q (w 0x19943634a1b88ee 0x1b1e2ec864e8ccb 0x27fa50ec61f0c99 0x15dc2b649ff86a6) (w 0x1afc3a9456d83ea 0x28860528198943f 0x18ea511c42508bd 0x9541564a25919a))) (q (q (w 0x265c1954a27841e 0x28ae1a987929453 0x186a516c34d0f91 0x1840cb4a2f85e2) (w 0xd2c3ca4a3180ca 0xeb44af832c9467 0x265e4cb837e946b 0x28de13c827f0551)) (q (w 0x8c251cc2410551 0xaa415682410066 0x28f617883809477 0x31251fc3690779) (w 0x11dc22e4a4185b6 0x29162d886089487 0x1ba2523c5d90c11 0x11ec2af46e98e9e)))) (q (q (q (w 0x29405489809493 0x293620c80ce9497 0x293e40d82b50ef5 0x293a528c28d056e) (w 0x83c1974a4f8572 0x2956174833c94a7 0x66a52bc35310b5 0xf7a52cc0a50066)) (q (w 0x139c27183e70a12 0x14341f384e494b7 0x157c22784e494bb 0x296c1ef84b90976) (w 0xfbc22f4a5f94ba 0x298e1cb87ac94c3 0x2996019803709cd 0x116a533c4c107bd))) (q (q (w 0xf9c22a4a698152 0x95432f86c094d7 0x2944c6465f8d6a 0x263610382e68d83) (w 0x1702472c8e509c9 0x29b6304860d049a 0x29be284850d07bd 0x158a538c3f109cd)) (q (w 0x11ec3064a738396 0x29de28a83de94eb 0xdda4f5c9eb0df9 0x29422f4a798402) (w 0x29f653784e494f7 0x18ba53fc4bb07bd 0x2a0631f86450642 0x187c541c4f90c71))))))) (q (q (q (q (q (q (w 0x190c12885be950b 0x9841564a878c7e 0x256e23a895a9513 0x115e23e809908ad) (w 0x25464eb828712a1 0x1152545c0a908bd 0x90c1174a8d88f6 0x4a547c341067a)) (q (w 0xc741e047878f0e 0x1d4c3274a918786 0x11406346678cce 0x2a4e04580cb05b6) (w 0xf4400289f90db1 0xbac17789fa8db3 0x7f60fe801293f3 0xf041df824906e9))) (q (q (w 0x121e24383de952b 0x2a5e31f857d1501 0x158254cc08b032d 0x245254dc5650882) (w 0x7ea54ec19701d6 0x10442b0494d929a 0x54c3d84a9f8ac6 0x22c0e781969543)) (q (w 0x2a9607781369547 0x151a4aac9550aa1 0x15522a2c54507b2 0x27c0cc454788d6) (w 0x18fc1288642954f 0x2aae4b484d09553 0x622556c8d10aa1 0x165c2b64aaf821a)))) (q (q (q (w 0x2ace17c833c9563 0x158a55ac7570d0d 0x51a55bc1d90906 0xcb255cc03d06be) (w 0x1254178852513d6 0x104c204859e93d7 0x2af64a283829577 0xcb255fc50f09c5)) (q (w 0xe741d64917922e 0x25764ae83ac9583 0x199e29186670df5 0x2b0e26e84db0991) (w 0x112562c2dd0c15 0x93c015c02b081e 0x2b1e2d7860e881f 0x22cc37ecab50df9))) (q (q (w 0x183a55ac15d0a4e 0x18ec564c2af0b46 0x29da565c35d0762 0x12042434a778a26) (w 0x121e46885548903 0x5340c44acd8316 0x1d840d08780959f 0x32c012804495a3)) (q (w 0xfbc2734ad3819e 0x2b5e298852695ab 0x26ba51cca390559 0x116a56cc45d005e) (w 0x154256dc06700be 0x1ce256ec525127e 0x2b7e38086150e1e 0x108432d86c90dd9))))) (q (q (q (q (w 0x26422e4ae1800a 0x2b960d5878895c7 0xcb24b1c9630ded 0x2b9e0c4897192e2) (w 0x1bd637a88cb0aa1 0x232e26889690319 0x622574c4870311 0x2bae08e896b92d6)) (q (w 0x6dc3e181650f4d 0x16cc2cd4aed8356 0x7043c44aef8446 0x2ba2579c76915e3) (w 0x2b943e14af5821a 0x1b7e36f83d095cb 0x203457bc1c30f11 0x2bee04f819a95f3))) (q (q (w 0xeb457ec93b0c9d 0x154a57fc38f0386 0x247c3244b0188c2 0x2c1627987889607) (w 0x154a37bc70f0ded 0x1b5456048d591aa 0x7244064b078e22 0x1aee36b86ba9613)) (q (w 0x2c2e26f803509c5 0x1152586c46108a9 0xe02587c45b0062 0xd422f4b11872e) (w 0x2c5623d8b0e9627 0x1c34387875b0c9d 0x2c5e35d83308e1b 0x1da458cc0990f85)))) (q (q (q (w 0x115458783f69637 0xdc01a833e961f 0x2c7e1b68644963b 0x157a590c50f150d) (w 0x13a42af4b238a1e 0xcf4019822e964b 0x24fc2a94b278676 0x2cae08e81889653)) (q (w 0x2cb622384430abd 0x1342597c249067d 0x3bc19e4b3192ce 0x166c12186449667) (w 0x88c2cd4b358b6e 0x2ce61f985a0966f 0x23862cc88e10b41 0x117259dc5af0c7d))) (q (q (w 0x1d1c5724b3d805e 0x152c28b47478fbe 0x2b96582854e8fbf 0x256c59fc423161d) (w 0x91c2df4b4187be 0x2d160ae85269687 0xf425a3c51f09c5 0x71458d46dd8dba)) (q (w 0xb843b44b1b8362 0x2d260d881af101a 0x1bea380c70f0e01 0x47419646fb915e) (w 0x2c1e5838550915f 0x2d2e31d88c10759 0x15925a6c3870779 0x182a5a7c5630982)))))) (q (q (q (q (q (w 0x168c31a4b518b46 0x2d561f784de96a7 0x18225abca1f0c99 0x66c3e14b598b5e) (w 0x2d761ae895c96b7 0x243a5afc36b0c85 0x7cc17e490f848a 0x8b60f7822c85fb)) (q (w 0x98a317c57d0c5d 0x7bc118426383e2 0x242e2bc890a8463 0x16f2316c57d0c59) (w 0x15e42df45bd8af2 0x170e2bc85c28b7f 0x17022f4c57b0bd1 0x7cc17d45c18af2))) (q (q (w 0x27260f989c885f7 0x292a527c3a7149d 0x7a412d4a4b813e 0x16b62b885ac84b7) (w 0x18a2210c3c90841 0x7ac17b46298aea 0xbd60f582f485ef 0x86a2f0c5730bc1)) (q (w 0xf1c1f2421b83ce 0x15ae0f6856a87cb 0x2a224c5c5711315 0x283c51d4b61813a) (w 0x24160f58904941f 0xd8a4c2c3b31309 0xf245704363900a 0x26de1e989b69477)))) (q (q (q (w 0x12570c1a71165 0x196c00246598cb2 0x195632a80048cb7 0x15a002c6570009) (w 0x1a440fd40578cd2 0x19a634981fa8caf 0x7ea348c69503f5 0x1a640fd46938d2e)) (q (w 0x8fe34f823e83f7 0x101a1e8c6db07a1 0x1cb42f844078dce 0x17c639585f08d2b) (w 0x15a33fc7570cfd 0x1d2433c40578eae 0x19b6398866c8cf3 0x19ea203c731080d))) (q (q (w 0x1c3c340467b8e1e 0x19f636b867c8d03 0x1c4a341c6d70d05 0x1d3c37046978e9e) (w 0x17c63a785f08d33 0x195234fc7510e29 0x1d4433446558ea2 0xf463a883d08cd3)) (q (w 0x12356c7410d59 0x1d0434840058e82 0x1a4e39786928d23 0x196236bc7050ddd) (w 0x1c1436e46598e0a 0x19d636486748db7 0x1ac2352c6c90d49 0x1b2432d46b18d92))))) (q (q (q (q (w 0x7be0f780128cb7 0x4a0ffc1ff0025 0x79400941f583ea 0x7c60f8801283cb) (w 0x4a0f9c1f30025 0x1f0400946c98fda 0x1b863fd80128dbb 0x4a373c8030025)) (q (w 0x201c00946ef8ffe 0x4e3b380128e0b 0x832005c00b0419 0x44106400f801e) (w 0x15bc1e6856a8023 0x15ae123890a841b 0x1152387c3db136d 0xdac404471387c2))) (q (q (w 0x54c5884715901a 0xbee19982fa8e57 0x1cb6007800b03e5 0x1e243e1815d155d) (w 0x158a397c19d0396 0xe341d647318a56 0x14940a987a68e83 0x2b023a4c52b0a82)) (q (w 0x111c306474f86ba 0x1d5e1ae83b08ea3 0x1d9e2d385a91299 0x1f0600480ef151d) (w 0x62a3f6c6d5075d 0x25bc26847fb8dfa 0xe6c32e47ff8c72 0x193c4a385269007)))) (q (q (q (w 0x201e1cb853b02a6 0x193a485c3a10781 0xd741d6494d8d0a 0x15a447049b7871e) (w 0x124456a4b1187c2 0x2d9657e83ae96c7 0x60407283230201 0x1c620c0c19502fa)) (q (w 0x7542b143238cb6 0x18ea5b3c5410906 0x168c5b4c3b11182 0x2dae3068609055e) (w 0x3c008800b1301 0x2dbe004816696db 0x1e243d3814f155d 0x1fb25b8c19d03ae))) (q (q (w 0x17643068703055e 0x2dd617488de96e7 0x183c2ec82af16c9 0x2cc25b2c5af0c12) (w 0x2d32598c68909f2 0x4bc4c04b4d8686 0x90419d4b77824e 0x2dee1fa84e696f3)) (q (w 0x13424a3c9470a49 0x4342928b7d9342 0x1ffa5bfc49509f2 0xd0c1df47ff8222) (w 0xdbc1b88b6c9703 0x1bf42924b83902e 0x1e240a78aaf170b 0x2e1e0ce81d10f86)))))))) (q (q (q (q (q (q (q (w 0xe5c0a989470c99 0x2e2e5aa88109713 0x2e3624a8b891015 0x2e3e40e881f0c3e) (w 0x2e4632683971015 0x14ac4528b8f1715 0x14fc3d384bb0982 0x1f0a5c5c81707be)) (q (w 0x202c22d88b30322 0x19243ae868f0b92 0x29b42b285d9033a 0x204452d847b0206) (w 0x12ec260852b171e 0x207c30f853f0f4e 0x2e2c40b83df103a 0x14ac5c688109717))) (q (q (w 0x207c30f853f0f4e 0x2d5440b83df103a 0xf7c25d84c11716 0xeac38a4b8b902e) (w 0x193c39585f905e2 0x24f436a86650ea6 0xe5c0a985250e06 0x206c24a83431016)) (q (w 0x2b021d5c7a70a56 0xdac2b2880d033a 0x1cac178880908f6 0x149438186d50cca) (w 0x1c561a1880b02a6 0x14ac40884950756 0x190c40e853f0f4e 0xf7c26084c71716)))) (q (q (q (w 0x184c29243ab902e 0x2a1a5c6c64d0e56 0x18325c7c81716aa 0x2e0c1dc8b938bca) (w 0x1cac309864c972b 0x1b2c36686bf0eaa 0xe5c5ca880d075a 0x6741a1880b0e2a)) (q (w 0xeac5c7847b0aca 0x14fc3d384bb0a56 0x131c5c58643103a 0xeae40b83df0982) (w 0x43426886f10761 0x1e243e184f906ba 0x75c0e582b9101a 0x2b9a378c19d03aa))) (q (q (w 0x1d3c3c4471585e2 0xe74326875d0daa 0x67430f880d0a76 0x2e2e08184e48e9f) (w 0x2dc4598c10d1661 0x1e240e887c3092a 0x2e3e08884d096e3 0x23da5cac02f03dd)) (q (w 0x6fc1d848f785d2 0x1b5423e87690572 0xd7430f86390e9a 0xd4c3ff4b97901a) (w 0x198633086388fff 0x2e6630f853b073a 0x232a38fc6db0e3d 0x2e6e27c810d034e))))) (q (q (q (q (w 0x25b43e1810d09a1 0x178436d8726973b 0x16b25d0c273173f 0x8325d1c6690e3a) (w 0x162c30a43238646 0x18c4c04ba5899e 0x2ea60488198974f 0x2aba5d5c4f916b9)) (q (w 0x2dc43a74bad834e 0x206c24a86f10f4e 0x20445aa88a48de3 0x1bc62b08a490de2) (w 0x187c29d89471721 0x7443d387c3029e 0x10b451d494783ae 0x21404381051723))) (q (q (w 0x62c45985290c96 0x1e24453893d0eaa 0xe3c1d786cb0d9a 0x1f74405861f02ba) (w 0x15843e1880d033a 0x157c23e82b90ed2 0x1e9a5d7ca491036 0x251c5d781cb0e9e)) (q (w 0x207440f86f10922 0x2e22378c3ab0ac2 0x40c0cc49478a76 0xefc13f82e49713) (w 0xe1c1df4baf8786 0x18e42fa83430c96 0x2ec63a187530c6a 0x1d7c2678b110c29)))) (q (q (q (w 0x229430f8bb112da 0x206c40e881f102e 0x125423d881b172e 0x2044274881d103e) (w 0xf7c37887890a12 0x2c461d58563102e 0x1e9c3a181cb1739 0x125430f8b990c72)) (q (w 0x2c445b8880d06ba 0x13a428488110f12 0x207c40b83df0de2 0x125440846f1903a) (w 0x2dc624884e29623 0x190a5cbc5e50c15 0x19341a18b998c3a 0x6244a2872a973b))) (q (q (w 0x2ece0a7810b05e2 0x12f44a38b551621 0x20241b586430c3a 0x1e243d387c31766) (w 0x67428981d703a2 0x14ec0a98b8c9623 0x2b841f78b8a971b 0x1cbc3c487c31022)) (q (w 0x1d545c687a70396 0x1b3445386bf127a 0xae41c783af0d96 0x144c4528b11101a) (w 0x202c3b4881b033a 0x158440e8a4908fa 0xf7c28983ab0abe 0x14921d5c6f1102e)))))) (q (q (q (q (q (w 0x1f02378c14f0a76 0x4fc31a472f81ea 0x1cdc37f47c18c6e 0x2e2e56f85229623) (w 0x2db25d9c03109cd 0x8f42d64b6d902e 0x2ede2b4861a976b 0xeb25dcc3d90a3d)) (q (w 0x1d543244bbb8386 0x137c07784a0977b 0x9cc2f04bbf89ca 0x17825e0c6490c9a) (w 0x16c42cc4bc38e4a 0x168c5234bc587da 0xf025e3c6350c92 0x83430b4bc985c2))) (q (q (w 0x103420486089797 0x2f3e170860e979b 0x2ed631a8bb50c71 0xf0a5e8c1d30781) (w 0x2dea5e9c1d305c2 0xf3c5da4b7b825e 0xb841e24bb59782 0x193448f8550878b)) (q (w 0xeb4497855097ab 0x1b6c3938bc097af 0x1684206859a97b3 0x2f761fa84e497b7) (w 0x6225dcc3d31771 0x3c419e4bdf9272 0x2f8e240856297c3 0x2f965f185090ac1)))) (q (q (q (w 0x10261ea8409177d 0xfb61ea83ed177d 0x2f1e3aa88bf178d 0x19341a1861d0c81) (w 0x1c2436a8755075a 0x2d9423085530e22 0x1a44350825a96cb 0x2fa60958bdc97cf)) (q (w 0x2d925f5c12b09c9 0x7043b44b658b5e 0x65c3a387890116 0x67440887c3032a) (w 0x2fbe1b583bc97db 0xe5c386c70d0aa5 0xdc1164bf18a7a 0xbf25f9c59b0b32))) (q (q (w 0x2fd61a0833f062a 0x2fe60948bf78456 0x138c5fdc1251301 0x2c142674bfd9616) (w 0x144428583de97ff 0x300e0978bdc9803 0x2cec602c4c71501 0x11044504c078b5e)) (q (w 0x16e454048a18982 0x178c3044c0987aa 0x30362da8a809817 0xeb2607c24916d9) (w 0xe3c1d74c11871e 0xf542098a809827 0x203415c8c12982b 0x30662308ac6982f))))) (q (q (q (q (w 0x2c7a60dc3250c5d 0x2e0c57c4c1d8b6e 0x307e13b82e295f3 0x30861ea83d90755) (w 0x308e21c843b1645 0x30962df82030c5d 0x2d6a613c41f0a51 0xe3c4aa4b5b82ba)) (q (w 0x30ae0ae87c29853 0x183a616c93f0a4d 0x12046054c2f88c2 0x2d24230860c9817) (w 0x2fca5a4c5510a9e 0xe3c5b24b35966a 0x30ce08581889863 0x153c3248461148d))) (q (q (w 0x291e29887070ea6 0x182430785e5181d 0x30d60038130981f 0x98a389c41f0e25) (w 0x18342eb827700c2 0x116c2b688a50bc6 0x2e3261bc423129e 0x71c0cb4b8d872e)) (q (w 0x1f0c3d38c398132 0x30ee0a5815d02a6 0x1924371862107a1 0x17ac2fb846307ca) (w 0x2d2440d43fb87f6 0x172404c87c307f6 0xf84010845508ba 0x1d4c26784d10a9e)))) (q (q (q (w 0x267c49e89670e12 0x205461d85250dfe 0xfee4058495101e 0x24f426787130a45) (w 0xfec579471392da 0x125438987070aa2 0xbd2579c4e91022 0x1e2430d811106f6)) (q (w 0x193c1f286230b16 0x10b437286af0c92 0x28ec32d8659079e 0x149401080db00a6) (w 0x1d5426784d10a46 0x1c244b6893d0ebe 0x2bcc230854f0e0e 0x292a311c811092a))) (q (q (w 0x1f0c0e4818102c6 0x2e3460b88f90f4e 0x1d5422f80831016 0x1b543478665127a) (w 0x1c1c38483ef0382 0x206c45287690e22 0x11c422284730a9e 0x30dc3c484611142)) (q (w 0x205c600850b0846 0xf7a0c0c81d09d2 0x60431146af8bc6 0x207427487dd101e) (w 0x188e1f785988303 0x2bb404c87470331 0x7043e18bed0ed2 0x65a576c19d0356))))))) (q (q (q (q (q (q (w 0x6044094af38132 0x11542058b0e8303 0x2bb62658aec9693 0x28ec37283cf07c9) (w 0x14c372c0db0cb6 0x133c29185250042 0x25b449e8bed89a2 0x1e2260bc54f0e0e)) (q (w 0x4944e24c3b95da 0x23e43e18a4b187b 0x116c1f3808307be 0x1f0a61fc81708aa) (w 0x148c0ae849117fa 0x107c2128bfd95ae 0x1c1c347893d187e 0x202c61d85510e22))) (q (q (w 0x2fec3e14c41986e 0x108402a838497f7 0x26245ec86e90c26 0x57455a85250852) (w 0x1f0c0928a4a9887 0x203c40a81031886 0x14945258c2a9887 0x310c27184910936)) (q (w 0x1d5438385530802 0x1a1c4538943133e 0xf7c252845b187e 0x30ec40b845507ce) (w 0x202c4a788190bd6 0xb45bb822c9857 0x16dc272845d0b42 0x18ac3214b7787de)))) (q (q (q (w 0xb645c18b6d1887 0x203457b8c129707 0x2ff438186d51706 0x16ec30683df055e) (w 0x10945bb88a51812 0x30ac20f85cf0b92 0x30dc40e88171016 0xb0c33486a895ef)) (q (w 0xfc447184e48587 0x238e57b8c408d53 0x12f45aa8c0f1149 0x18fc3228a810c56) (w 0x117a471c81711c6 0x12f41ef4af7811e 0x254047898096ef 0x148c3a38b2897fb))) (q (q (w 0x2ff422f841f084a 0x12f424d8b3b13b2 0xfbc2488bbf09ca 0x1d1e230881316aa) (w 0x175c0168a4b1169 0x126c291841f08be 0x22d626f84e50922 0xdfc0cb838f1611)) (q (w 0x20244c082f100ca 0x22cc3e1812d024a 0x2d6a4c0c2550206 0x138c24885250296) (w 0x202c5c687a71302 0xfc422784530bae 0x199449e8755116a 0x1c4438387090d1e))))) (q (q (q (q (w 0x30ec227c4610aa6 0x2ef245ac47f0c02 0x154c22787090bb2 0x1874227cc3b08c2) (w 0x11c41ef88b50c7e 0x1d1c2b688a508fe 0x238c204881d102e 0x10823a3c1811026)) (q (w 0x1c4a374c9890dd2 0x22d624a8707160a 0x15440e083fb0ed1 0xfee45a878909e6) (w 0x133c26880210dc9 0x148c2928b0500a6 0x203c383896d127a 0x15fc24a88130fba))) (q (q (w 0x118440e881315ca 0x1d1c408881d07f6 0x2e4c57c40219026 0x20343218aa91706) (w 0x11745c58b1b0c3a 0x154426783e10b16 0x267c38486ff12ce 0xf7c58284950a46)) (q (w 0x3024587841f0846 0x2064452881d102e 0xdec40543fb9022 0x186c374842d0c9e) (w 0x203c40a858b07c6 0x11dc23883df094a 0x14945ff8053102e 0x24f43af87550a46)))) (q (q (q (w 0x1254383870912da 0x11fc3b48af10aa6 0x206445283fb08c2 0x1d1c408881d0042) (w 0x2e3a010c8130302 0x2e9c22e418189e6 0xdee1f7894f0d52 0x40c016818d17f5)) (q (w 0x24f4291849109ce 0x154438887070d1e 0x1094041878915da 0xfbc4a7845d083e) (w 0x187c31a43e389d2 0x1c1c3a1854f0bf6 0x20441fdc4950e26 0x207c40984e907c6))) (q (q (w 0x1392372c81d0042 0x2d541f7837b01de 0x20444e983fa86f7 0x207c40986e506f6) (w 0x19221bdc81d0042 0xfee30f86350bea 0xfea372c49517d9 0x1c243858755117e)) (q (w 0x207c27487478a9e 0x2056230881b103a 0x126c5fe85cf08bd 0xfb45df88e113b2) (w 0x22d640b8b5507de 0x20444e98495182d 0xdec2308815116a 0x204c3ee880f0afe)))))) (q (q (q (q (q (w 0x229440d881d0042 0x1c8c30f8bb486f7 0x1d5445f85f10e36 0x11842a787090e16) (w 0x15fc2f984e907c6 0x19242168bc087c7 0x18545c587370eb2 0x1a54391869f041a)) (q (w 0x12442f8c61f0be2 0x20742bf83e316aa 0x2d4c52343e38be6 0x1c245e3870a8fbb) (w 0x1e2457688158aa2 0x22d640e861f09d2 0xb64174832716d9 0x20343058617158a))) (q (q (w 0xe3c2d185810686 0x18d431c85d9070e 0x1d5445f86490c9a 0x1c2c26184c50ebe) (w 0x153c1ef87070e12 0x22d4230841108e2 0x207440b880b0c3e 0x206640c881f09d2)) (q (w 0x22d61ea83e7177d 0x1d743478c3b187d 0x29b42ec85c90c92 0x187c4058817186e) (w 0x238e40e881f1032 0x11fc238844f07bd 0x207440b861f11c6 0x113e40c856d103e)))) (q (q (q (w 0x113a471c06108b5 0x207c1f18819116a 0x113e3a187dc87c7 0x113c4b6875f1749) (w 0x17cc2f884950c3e 0xf8c40889d3092a 0x8440f881306f6 0x17f41d84021903a)) (q (w 0x295430b437b8c76 0x17c6466855087c7 0x17ec32489ef0c69 0x17f630f87470bee) (w 0x1c4a3a3c11d0319 0xc0448247dd892a 0x206620f845a8603 0x18a2466c36b077d))) (q (q (w 0x299a39ec6db0e7a 0x20c22d49818876 0xc44257873c93a7 0x12be212845a8623) (w 0xc4632783110c91 0x182239ec423116d 0x11c42d7894f087a 0x22de2118454887b)) (q (w 0x29aa4f7c4711435 0xf4c59f4a1b88ee 0x295645d8710948f 0x65a535c2490c1d) (w 0x2b9622f8aa980ce 0xf02576c5c70c11 0xb643068af1850e 0x2c160e483c095f3))))) (q (q (q (q (w 0x29fa584c5b31589 0x24f43724b1b8876 0x2ca62a8870712da 0x193a59fc4291475) (w 0x13c42aa4b5b8bee 0x2e0e1f9845e96db 0x28d61c782f11469 0x8640985310041)) (q (w 0x167a409c22b1671 0x12825c7c22b07e6 0x3bc5aa4b938972 0x167a5d3c3ef09ca) (w 0x3ac56a4bb58482 0x105c4704bbd81e6 0x1bdc39c4bc78b32 0x2fee07f818297db))) (q (q (w 0xf7a5ffc2410459 0xfac22e44438886 0x305e24a84d0981f 0x202a615c495099d) (w 0x1f0c61dc10d156a 0x1d4c1fd4c3f9022 0x30844ad87dd0e86 0x207440d88170042)) (q (w 0x30fc0d4880d179e 0x115404c841f0f86 0x207c3c4881108ba 0x29bc29584170816) (w 0x158c27483ab14ee 0x30844ad856516ce 0xfee01081d5102e 0xeaa4aec61f12b9)))) (q (q (q (w 0x116c22e840b0846 0x205c0108c2112b6 0x43424a88ca9883 0x204461b8a6e9197) (w 0x84610895b1196 0x20c40e84e9102e 0x1f0c620c7891882 0x157c2b1819d0396)) (q (w 0x205c0108c2112b6 0x311e0918194988b 0x207430f84950ffd 0x292c0b18c471012) (w 0x13a42958c3f1497 0x29bc4088789103e 0x115420f845d14ee 0x15041d585650816))) (q (q (w 0x84610895b188a 0x292c3e14c3f902e 0x204422e8c3f034e 0x29bc205881f0f12) (w 0x256c2b284e914ee 0xfec3b488171842 0x8462285410756 0x148c4d084d49497)) (q (w 0xf9c61d8810987f 0x256c22d845d083e 0x841d588171842 0x12842704c3b8f12) (w 0xf9c4d78009005a 0x107c1f08a8c9893 0x303429184d5114a 0x1a2440f899f12ce))))))))) (q (q (q (q (q (q (q (q (w 0x12540c68b9b0d0e 0x256c6248811021a 0x1da440b80211842 0x30ec40e80830f86) (w 0x15640e587c30f12 0x15041d58a4b033a 0xfec0108c450a56 0xfee211894e8757)) (q (w 0x22923b4c42308b5 0x256c28783ef14da 0x292e40b80211842 0x19944cf8b8d1015) (w 0x30ac3a986f90de6 0x292c40884950e26 0xf4c387844707c2 0x15942b184e90a92))) (q (q (w 0x205c0108c2112b6 0x30361d587a70a76 0x256c1fdc3fb1149 0x30ee40b80211842) (w 0x30ec45b85e31495 0x30844ad850d14de 0x2c62525c8170042 0x29dc52787691882)) (q (w 0xabc2ec881f0c1a 0x19341d7864f0c3e 0x20343658753137e 0x204424a8b870e26) (w 0x30844ad84e91496 0x1e9c29d88170042 0x1c4e606819d0756 0x84610895b186d)))) (q (q (q (w 0x157c1d58549102e 0x205c610895b0e26 0x25041c14a4b8042 0x9543a481531633) (w 0x2a042c885d71016 0x1154596874f103e 0x152421d83d3161e 0x30844ad87130abe)) (q (w 0x2e1c40689bf102e 0x1e9c29d8c0d092a 0xeac0108a4b1022 0x42c48b4021903a) (w 0xf7c22386088757 0x1d2608889ea8e27 0x10ec2238b591691 0x202e2d785988e9f))) (q (q (w 0x191240bc46f14ed 0x131c60d491786e2 0x18ba4dfc643077e 0x2e1e3208a4b8986) (w 0x303629e81bb17a9 0x170a610c0990331 0x147a61bc417049a 0x54c2924c3b8972)) (q (w 0xcc07781ee9883 0x31261f884e4988b 0x78a625c4f30f15 0x27c3f14c4d8186) (w 0x30a62988c28989f 0x12c418580d91291 0x149411b826f0282 0xeb41d7817302e2))))) (q (q (q (q (w 0x1c1c36a8683127a 0x1e2a06cc38d0e22 0x2c1a0a0c8350a0a 0x13e43c5426f8a7a) (w 0x7043c5430b906a 0x25262f689288963 0x304a583c35d1069 0x1e2a628c5311262)) (q (w 0x6d43c54c53836e 0x315e16882aa98ab 0xaa262cc3970c9d 0x12e44734c5b84aa) (w 0x317653883f109ca 0x2f5a57ecafd1825 0xeb25ebc50506ba 0x193262fc3570732))) (q (q (w 0x31861cc83ad061a 0x318e15882b30cad 0x31961c78a131825 0x319e2a0853f07bd) (w 0xd541d64c698abe 0xacc0fd4c6b8712 0x108c45c4c6d8562 0x4400787e29173)) (q (w 0x252422e4c6f905a 0x31ce30f861498e3 0x2ffe01782a317fd 0x20bc2cc85cf08a9) (w 0x31d620584170822 0x105c22a85c90c11 0x17ac41884110816 0xe5c6064c7598ea)))) (q (q (q (w 0x187c2988814981b 0x31de2998adc902b 0x1e2a637c00b18dd 0x2f3c4114c798356) (w 0x1e2c0e081c30ed6 0x1d6445f86350b46 0x13a429888150c92 0x1f743a94bcf8c3e)) (q (w 0x20c22e4c7b8c92 0x1ea40e587c51196 0x209c0ce8c7b0a76 0x20a453785630f16) (w 0xf7c260861f179e 0x13a441685d90bc6 0x208a63dc83318ea 0x75c0ce878b0eae))) (q (q (w 0x14ec41487a90ac6 0x5123abc52b0a62 0x2e341af804101f6 0x2f6417a86910206) (w 0x1264249830309ce 0x83430a86170922 0x1c9434b86ab0ce2 0x109c3c58bc10e46)) (q (w 0x1f84412882d14de 0x192413984e91056 0x1daa020c61f0c9a 0x208c40a82e10962) (w 0x1934020838f1052 0x24f43af87550eae 0x1d1436a867d0cca 0x15fc31a874d0e86)))))) (q (q (q (q (q (w 0x183453685a3055e 0x18c463d861f0c12 0x17cc63a84e9105a 0x3002020c8211066) (w 0x10441a8145916e 0x17bc4944041905a 0x16bc63c882f0f8a 0x172438386090aa2)) (q (w 0x14c422a845d0fba 0x302c2d78a4685eb 0xbd4414851314ee 0x209c41984e9105a) (w 0x2ffc22e42f58082 0x18542b485a10607 0x168c31a87430ebe 0x187c304860d14da))) (q (q (w 0x125417a883518f6 0x13a44168041104e 0xe0a020c83318ea 0x14c459442f58296) (w 0x209c41481af0963 0x23843b5850b0a26 0x173c04d87c507be 0x115422e8c710846)) (q (w 0x17b441788091066 0x20b402088310bd6 0x31d427487e1104a 0x24e04982aa8083) (w 0x1e2a355c38f1439 0xb541544723821a 0x71462888208e4b 0x118415782d31046)))) (q (q (q (w 0x20562ea82a88eaf 0x20a40548a8b0eae 0x10423f876b08f6 0x1f8c6278a228eaf) (w 0x209c273812b024a 0x1c1c4b6893d0dca 0x17bc41985310a9e 0x1f8441287571012)) (q (w 0x11ec414846109d2 0x10423883df0972 0x3142372c82d18ea 0xb44411878b0386) (w 0x175441082a9055e 0x118463a854b091e 0x17b4404845f0082 0x20c44a488e707b2))) (q (q (w 0x14a23abc82d0dca 0x12540a5810316fa 0x157441381970332 0x20cc3ab882914de) (w 0x239c22f83d9083e 0x20b437288311292 0x2082372c04109d2 0x134437c868f15c2)) (q (w 0x1e2c0868833092a 0x256c3b58509104e 0x20b402084e908fa 0x153a3abc6e50f8a) (w 0x2084298815d185a 0x252623084e9083e 0x1c4434788f91041 0x11fc3b581af0aaa))))) (q (q (q (q (w 0x26c4044a2388c2 0x288c418848f0bda 0x13a44a4845f0106 0x1b943e2804118ea) (w 0x25261ec87571052 0x14a2511c6050551 0x239a5bec4951476 0x1a3c41088f90106)) (q (w 0x1dac0d785470e22 0xf7c23884731062 0x10463a84e9105a 0x20a44a486e50f8a) (w 0x17b440440418eae 0x1d5e16482a88dcb 0xab24a4c0a108bd 0x9845e0ca390462))) (q (q (w 0x30b6298854e97b3 0x2ec431c835d1045 0x20c441a878b0c3e 0x20a423d855d102e) (w 0x13a44168461185a 0x208a5d8c7430e0e 0x26de41a878b136e 0x158c28981d7033a)) (q (w 0x30e43b54c4f8982 0x10a437487c508d2 0x148c0a5815d02c2 0x20a42988c2d0a4a) (w 0x20942528bb1189e 0x1c1c36a84951056 0x19945c687a912da 0x1bcc4cf87550df2)))) (q (q (q (w 0x1041f084e91856 0x1f7e63a87de9763 0x6740e588f90f89 0x256c22d80830ac6) (w 0x108c3ef88290a82 0x2e343d48bb107be 0x1a3c332899f0eaa 0x209c61586f90de6)) (q (w 0x13a4416882f07de 0x208402083e118ea 0x143c53647df9066 0x313e23d8a470bc6) (w 0xf7c5378bb1104d 0x208463a882d189e 0x17ac418857f1066 0x17645e74c4f8fbe))) (q (q (w 0x20d463a882d14da 0x168c4f98822979f 0x22fc3268635071e 0x1c2438585cb0eaa) (w 0x11842298c2d1782 0xfc441a861f179e 0xf7c5d888271802 0x10463a84e9105a)) (q (w 0x20c42bf88331042 0x1f7c2f788090bd6 0x10662788290a62 0x116c2eb82a10c19) (w 0x10421184710bc6 0x17bc2b688311012 0x1063ef857f0bd6 0x1f7e61584951345))))))) (q (q (q (q (q (q (w 0xab2404c04f1475 0x4344da49f3806e 0x144c6058a76936b 0x2f3e16a82aa9763) (w 0x1832616c19d0781 0x2a422e4c4f8b96 0x24fe49f852298e3 0x26842674c758aa2)) (q (w 0xf5428e4c798a52 0x20b463745198a32 0x31be23e85628a3b 0x20c2485c2d71215) (w 0xefa63dc2d10dca 0x92c0154c7d873e 0xaaa015c0c70196 0xe7c28e4c7f8136))) (q (q (w 0x106c5694c818742 0x8c2641c0cf04a6 0x7341e14c85848e 0x322610f82a6990f) (w 0x1fa645c00d026d 0x32360be817f050a 0x2416282d70155 0x53c0c54c8f801a)) (q (w 0xfc404a845c9923 0x3016602863e9927 0x2a1a64ac2f10c2d 0x1152540ca81184a) (w 0x31142724c2588ee 0x42c3ca4c9789be 0x25864b083b09933 0x1fd25c9cb9309c9)))) (q (q (q (w 0x3b40f94c9b8256 0x327e16981e2993b 0x2a2c472c8e508b9 0xcfa650c3f114e2) (w 0x7bc1564ca3844e 0x4ac6504ca583e2 0xd2c4b04ca18152 0x2b9604f8ae492c3)) (q (w 0x16642d082470459 0x32a65de8194994f 0x6e41d74cab824a 0x12e42724cad871a) (w 0x1dd2657c3f114e2 0xadc15a887f08fe 0x28a651483809963 0x167a659c1250329))) (q (q (w 0x4943c34cb5882e 0xfbc2d04cb78f26 0x32ee1f78ca69973 0x80c12182fd0679) (w 0x190265ecbf5045e 0xbc430c4cbf8636 0x330e4e688909983 0x2212662c2f10655)) (q (w 0x331e2bb85790c46 0xfbc53088e515a9 0x12e426b88e691cb 0xf342b789fa89af) (w 0x332e1f7859e9993 0x1c2666c47f05c5 0x2fd2002c0050cd6 0x19ae65e8071805e))))) (q (q (q (q (w 0x304a667c46b1131 0x48c4934cd1856a 0x1c6454cd38252 0x3356669819a9917) (w 0x327240cc4611031 0x335e19f833b0252 0x166a1f5c3eb1485 0x90450a4a438b5e)) (q (w 0x4a411782030402 0xfda50ac33d0676 0x14143304cd988ee 0x14fc4ad4cdb8c3e) (w 0x2944ed4cdd8aca 0x33864c0856299bf 0x1aba65ac3e91969 0x10341fb4ce3939e))) (q (q (w 0x190c263855e99cb 0x115a673c3df14ee 0x102c1fb44578056 0x33ae0b2819699d3) (w 0x1b6035806d13f5 0x1342676c5b90c11 0x6bc3b74cef823a 0x1ee2678c84f0f92)) (q (w 0x33ce42287d7029a 0x152267ac53d0aa1 0x5d62af856502ea 0x1a8a67bc4f30f05) (w 0xb4442c4cf98cb2 0x2c3734cfb8efa 0x2a67ec88d001e 0x1f9a67fc2cb058a)))) (q (q (q (w 0x3406420800f0016 0x2c0f881ef054d 0x17c5ca4d03801e 0x2b725cac2a9054e) (w 0x446804d05892a 0x340e0088d029a03 0x1f4c005800f0db9 0x1faa683c7d30022)) (q (w 0x214c005800f0022 0x27405181fe9a13 0x343630f89469a17 0x17c431c4d0f892a) (w 0x344e24a89469a23 0x34561248243054d 0xab268bc0f10681 0x14143c04d1984ba))) (q (q (w 0x12043074d1b8f7a 0x32ce0b18cb29a3b 0x15042b184450309 0x4ac051819a9a3f) (w 0x348e096898e9a43 0x2b72692c2250681 0x126c1ef4d278a62 0x22c048898e9a53)) (q (w 0x15142264d2b825a 0xf642508b469a5b 0x187c3be4d2f87a6 0x158454d85489a63) (w 0x1bd637a8c169a67 0x1fa69ac1b30ed5 0x34de0bd817f0892 0x34e61e983d50a91)))))) (q (q (q (q (q (w 0x2a7a4eac53113a9 0xdc41e14a9f9a72 0x120c24483de9a77 0xb401982aa9a7b) (w 0x341a6a0cc9d1a7f 0x175a6a1c2cf0592 0x17bc3e14d458ada 0x105c5a147c38faa)) (q (w 0x19126a3c6410c86 0x18bc26183d51686 0x14143c14d499a8e 0x35362d7860a9a97) (w 0x1e0a6a7c0830551 0x12042af4d518386 0x355623f81dc9aa7 0x355245dc2af1175))) (q (q (w 0x355e3068d5588f6 0x170a6acc4bd12b5 0x18f41288d5b882e 0x17ac56a87d48c7b) (w 0x6dc3c14d5d8fae 0x16dc2cd4d5f8f46 0x358e2f687d69ac3 0x1e0c3ffc4f90ffd)) (q (w 0x178c2d883de9acb 0x35a621286dc9acf 0x35ae23e809b08b5 0xcea6b6c19d0785) (w 0x13e43c64d6f86d6 0xdc64b4d719092 0x104c2e14d73800e 0x82414389c69aeb)))) (q (q (q (w 0x35e61b586449aef 0x28c09482250071 0x21ec2788cc29af7 0x23b627888ec9afb) (w 0x23b43d084f31105 0x237646e886a9aff 0x311a6c0c3690785 0xbf268bc1231a2e)) (q (w 0xaa26c1c31b01ea 0x361620985bf0c0e 0x361e6bf88dd10ed 0xcf26c4c31b0675) (w 0xdac5af84e31b06 0x3636399864a9b17 0x363e3cf84f31101 0xa9a6c8c00f03dd))) (q (q (w 0x3b417e4d9380c2 0x365e19f833b1b2b 0x36661d0839f1a0d 0x341a6c9cd930555) (w 0x341a6cdc2dd05b2 0x338a6cec37106de 0x338e32286410986 0x186a6cfc1110f05)) (q (w 0x2fb624a8c1717da 0x368612682470555 0x368e6728d8508b9 0x361a6d2c19f1865) (w 0x18fa6d3c4e90c8a 0x15f41ee85790a2e 0x1a943764da987ae 0x1d940e287ce8ddb))))) (q (q (q (q (w 0xb6c28e48fd91fa 0x14244ad4dab85ae 0x29bc2b24dad8ac6 0xba430e83269b5f) (w 0x5c41c0864d01ee 0xe5c33f89430eaa 0xc9e391882681ef 0x2ff2391c5791685)) (q (w 0x4b46694b438136 0x23f647e8cf097fb 0x1cb246ec8ed11b9 0x11dc676472d8022) (w 0x1d5e12e875688ef 0x1022476c12f1a49 0xf5c60444098822 0x334e4838cd49813))) (q (q (w 0x359a0f6c1ed1991 0xf643874cc98af6 0x2fe60048bf88e1f 0x351a374c3c90dd1) (w 0x1c5494cd5939a 0x1d9e2b887669527 0x4d609a80090271 0x2a4a09cc5111169)) (q (w 0x70c5eb4a93839a 0x33b651c8da297af 0x340206cc15301b1 0xb45d94cf19082) (w 0x34061128bf49767 0x3496410810b0f19 0x1d2a6a3c39d13d1 0x6623a5cc2b0c3e)))) (q (q (q (w 0x58c69b4d678066 0x34de006839f01fa 0x341629981531a09 0x32125b7c00716dd) (w 0xef26d1c0370b2a 0xd946814db186ca 0x29dc5af4db386d2 0x36de69c8d529b6b)) (q (w 0x2aca6dcc3670679 0x33645454ab38246 0x241174cd994d2 0xc5c6ddcd9705fa) (w 0x15e42bd860a9b7b 0x370618b833c9b7f 0x271a6e1c4530b41 0xcfa6e2c227043a))) (q (q (w 0x58c6234dc7805a 0x372e1138cd49b93 0x116c1f0841f18f1 0x37360db87ac98f3) (w 0x170a6e7c0651729 0xd826e8c59b17b6 0x421b0c6690d7a 0x2f8462346699566)) (q (w 0x27467546bd8246 0x37560e48c7c9ba7 0x1f721f5c0a507d5 0x8940f747318e62) (w 0x4a46524dd799ae 0xc943204dd98246 0x240e04b89029bb7 0x377605380a10db9)))))))) (q (q (q (q (q (q (q (w 0x1e0a6efc0a7140d 0xc6c19e4de18382 0x36641df4de38c82 0x379e1cb8a1c9bcb) (w 0x3c6f4c0111949 0x37ae16282cb19fe 0x33fc00780110dc1 0xce26f6c2cb058a)) (q (w 0x37b26f7c2250252 0x37c6442885506ca 0x2c00780110e09 0x2f826fac8911be7) (w 0x10943294be18246 0x2f844c94df7800e 0x2f860548dd71bb2 0x37e64408c1710d5))) (q (q (w 0x22026fdc5d91a89 0x187c43a4dfd83a2 0x38064ec85169bff 0x18ea701c09b03b9) (w 0x3ac09845f18be2 0x381e1c389949c0b 0x2d7a20dc41b0089 0x112c0404e098a16)) (q (w 0x382e04d80c88897 0x185251fc2dd147d 0x13e43c14e0d892a 0x38462a08a6e9c1f) (w 0x4ca709c53b16fd 0x15dc6d94e15806a 0x224430f888c9b67 0x1c1430f8cfc9c2f)))) (q (q (q (w 0x385c005800f0022 0x3c00881f49c2f 0x7ba70cc5770016 0x38760078e1b8022) (w 0x226270fc4bd0c5d 0x14ec3dd4e218c3e 0x389630f88349c47 0x2e0a713c30b104d)) (q (w 0xdc22e4b83814e 0x14c03581729c53 0x38ae235855280a7 0x4ca716c50f0265) (w 0x17c36e4e2f89b6 0x139c2058a669c63 0x13e460b4a6789c6 0x371e0178dc69c67))) (q (q (w 0x104e20984110c89 0xcf2718c02d1c61 0x89c19d4e35824e 0x38e63998a1c9c6f) (w 0x247e2a8891f1439 0x35e271dc47b0c1d 0x38fe2dd8e3d970e 0x1f52644c2cb1911)) (q (w 0x292c3224e418bd6 0xdc42db8e438c82 0x391e1b886409c8b 0xcb2724c12d1945) (w 0xdbc70c4e4b85e2 0x32da723c6411c8e 0x1e1a65bc4cb0256 0x2672726c1230252))))) (q (q (q (q (w 0x443c3499d8bda 0x1e640058799001e 0x4400581f09c9f 0x394e17c833a9ca3) (w 0x1a2272ac5af17e5 0x396630b8e578e6e 0x340a72dc5ef0dc1 0x9541534e5d9b7e)) (q (w 0x29fc5854e5f841e 0x1e4c1d5882694ff 0x47408587929cc3 0x39962f7879a9cc7) (w 0x1fd2733c5ef1129 0x39a600780110016 0x39ae0dd81b70ec1 0x6140bf805b00fd))) (q (q (w 0x30ce0ae8c329cdb 0x39be0a9815d0f45 0x20ea738c14f0f55 0x39ce3c687c7021a) (w 0x1dd2193ce63064d 0x4a73ac1a70356 0x14142a74e77801e 0x39a643d8e688a9f)) (q (w 0x4473cc00b0dc1 0x33f273dc885001e 0x11fc3074e7d8022 0x3a0608e832e9cff) (w 0xf02741c14d1b49 0xadc1d74e85839a 0x3a260d487949d0f 0x3a2e1a581a90759)))) (q (q (q (w 0xdfc1c0805104b5 0x3a3e2db89169d1b 0xcba748ce89109d 0x250c49b8383052e) (w 0x3302749c6870d12 0x14843264cc1892a 0x1cd43aa83810c32 0x1ac439f45219286)) (q (w 0xc1e18382f70c52 0x15f62be85790c7d 0xae652882b910ad 0x18a63cd81a90fa9) (w 0x335a358c2d10781 0x25c392473f9b26 0x3a5616b83c094a3 0x303a53cc20714f1))) (q (q (w 0x149a607c95b014a 0xc9c38a4b199632 0x2240c54e97904e 0x65a74dc15d1d33) (w 0x304c4264e9d83a2 0x1594157819d03ae 0x2a34206840b0c1e 0x1f3445388f89d3f)) (q (w 0x20c74f81cb0d96 0x102c2b2819d08b6 0x102c6a98549151a 0x21bc2408a8d07be) (w 0x1c9e39385e09d3f 0x2432401c3991005 0x8a459c4ea1941a 0x86e00f821a9673)))))) (q (q (q (q (q (w 0x1972751c3270f99 0x2d12752c351068e 0x6a43c94ea7883e 0x21d46ff8c949d53) (w 0x276e04a89da992b 0xaa2755c097032d 0x14c42a94ead84c2 0x3ac605082a89d5f)) (q (w 0xaaa759c24117e5 0x2a6275ac0a7044a 0x27841bf4eb782ca 0x14c44f449e18c2e) (w 0x10041388b9e9d73 0x154432784a70852 0x24b43a985250aa6 0x2c6436286bf0e02))) (q (q (w 0x14c40ae8c650706 0x1942253c1b1071e 0x17ac438415982b2 0x3aee2d786409633) (w 0x358275ec5eb10e5 0x1a445e14d61843e 0x3afe0a687b09787 0x2b5a760c9ef0c19)) (q (w 0x3a7a761c41f02ba 0x3b1623d8b0f07aa 0x34f2763c47d0ac9 0x3b262b285610a7e) (w 0x27a4274852b1491 0x3b2e43a8dff12ba 0x1b0c49b83271c95 0x5741c04ecd904e)))) (q (q (q (w 0x21d4178838f1d9a 0x281442687cd104e 0x3b3641d884d104e 0x40c767c14b1325) (w 0x1acc35f8e4b0702 0x6fc3c94ed185e2 0x25c76ac7731da7 0x3b6603289269daf)) (q (w 0x24dc3c9834b1c95 0x40c0a583810d86 0x3b6e76b8199032e 0x3ac1548d3f1db1) (w 0xeb476886ca9db3 0x21345028875071e 0x67476d4a05904e 0x3b3443a82f1140a))) (q (q (w 0x20ec413884d071e 0x3b3619388b2940b 0x2cfa768c6c50d1a 0x154c0898119009e) (w 0x14c45568ae0967f 0x3b761d087f09db7 0x62c1c1808318b5 0x3b7e04182aa98b7)) (q (w 0xa9a770c2430fe1 0x199462d4ee3841e 0x34ec76e4c5b8d1e 0x2b5a772c3c11522) (w 0x24b445988f9167e 0xe04362868d0e02 0x1ba259fc53102ba 0x15421484930802))))) (q (q (q (q (w 0x2b5c29285510aa6 0x250c4cf8707070a 0x14c47668687114e 0x57441382f110da) (w 0xbc476883809d9b 0x3b4641d815d104e 0xaac12a820f1415 0xe7c76e4a0b8552)) (q (w 0x21d476887cc9dbb 0xd0c0eb83be9da3 0x5747668e9710d6 0x3b441c383970f62) (w 0x3a5e41d88750f9a 0x24ac19582791dc5 0x3b361e083c30686 0x63a74bce971409))) (q (q (w 0x3b8e1c18ed1928a 0x1dcc773c1a70f25 0x5344cc4ee985a2 0xe1c41d87b11d9a) (w 0x197c72549998782 0x266476e83271a2a 0x20ec413887505e2 0xf0c1a183c1070e)) (q (w 0x3a5c0ce87cd1dd2 0x40c725465f940a 0x7246ea81990686 0x1aec332872b0f62) (w 0x11ac757499985e2 0x16842e882ac9d2f 0x245409b80350066 0x3a5c43581d1153a)))) (q (q (q (w 0x21c405489990e22 0xb4c439865f0bd6 0xb143f882d10ee6 0x209c43a8a050596) (w 0xdbc6ea49999076 0xaac51b8ee09d9b 0xf041e18a910152 0x5c409d8cc49dc3)) (q (w 0x1b0c0a58681126e 0x40c1bf819b0d8a 0xaac5058255041e 0x14f41cb80a90552) (w 0x72443587b10f26 0x282a09dc2f103a2 0xf041c380a91712 0x209c43a82f10276))) (q (q (w 0x266432f8a051076 0x167c1b78d748277 0xd40198ddf1baa 0x3ac645813702ce) (w 0x21c405481970332 0xb1443987f10bd6 0x4ec0ce82d30596 0x28147708a050cbe)) (q (w 0x4ee09d819d0cbe 0x6643b982d51db1 0x197e76b8ed3032e 0x1b624ccc0f11325) (w 0x12dc069801b0802 0x154c3268433008e 0x5c40c581890aa2 0x1a34496875302e6))))))) (q (q (q (q (q (q (w 0xe0436286bf0d02 0x11e1cb814d0a7a 0x2f7a219c2d117a1 0x1b660ae84b78a62) (w 0x28163d8819f0f25 0x282e18b83151329 0x18da5c4c02f1909 0x157a5e8c7430476)) (q (w 0x353c47c4ed392b6 0x34762dc8d1c9a9f 0x3b665f185130ac1 0xdfa770c4c50309) (w 0x28f272fccc51cbe 0x1832774c6cb0d7e 0xdbc3f84b019602 0x3bb62988c309dd7))) (q (q (w 0x17b42f7887310e2 0x269c6718d4c9ddf 0x3bc6438886f10e6 0x2ec45ac85c51669) (w 0x21cc43889a708f6 0x204443785ed0bde 0x37fc4fb8eb8966b 0x25dc41d838f10d6)) (q (w 0x3bba75cc84d10ee 0x3bce4088eef93ee 0x3ae277ac5a31cfd 0x4ec41d886b1de6) (w 0x14ac3304eb9909a 0x6742b2856309d2 0x21dc4bb8dff1d96 0x157a330c47b109a)))) (q (q (q (w 0x19844d38bb1180e 0x17bc439887108f6 0x1986408886f0bda 0x18344e7844707bd) (w 0x3bce641861092ef 0x21341c786611d71 0xcaa330c83b0276 0xbc443a4997932e)) (q (w 0x1dca75cc827132e 0x1e4c6c383271db6 0x22fc4fe4edb83a6 0xdfc2b486c30b36) (w 0x21d46ff82f113c2 0x17bc438883b104e 0x278643b813b1022 0x27824fec5011315))) (q (q (w 0x278641d8eb9041e 0xbc466285210d69 0xa5c43b88751bfe 0x204441d882713c2) (w 0x21dc4138a2b0276 0x21ac0ce8eda93c3 0xa76353829c9d73 0x1d0c31c89fd0c6d)) (q (w 0x1c841068c950ebe 0x1fbc436865d0e32 0x37fc1c883950bde 0x18dc1708ef48d4f) (w 0x1acc04487430ee6 0x1a9c108832b053a 0x20ec43a8dff05e2 0x21ac3e68661104e))))) (q (q (q (q (w 0x4ec40885ed10e6 0xe1c5c089e110ee 0x27841cb87b11d72 0xa7641d86610f9a) (w 0x325408981190645 0x1ad43468735031e 0x27f63f7885d0d72 0x44c08c835113f5)) (q (w 0x21d44fe8331198a 0xa5c12c837d06f2 0xe541c8829d0532 0x1fbc436885d13c2) (w 0x17bc3e688271076 0xa7643b813b1022 0x265c3598bd10d4d 0x37fc1498291198a))) (q (q (w 0xa74515887505e2 0x21ac41d882710ee 0x39fa14ec13b1022 0x1fbc59f437d85c2) (w 0x6bc413887505e2 0x17bc4d3837d0ee6 0x265e40885ed10e6 0x1cd438c861d1795)) (q (w 0xd0c343865d1d76 0x1e4c7308911069e 0x204404483950722 0x21ac1be8773035e) (w 0x209c438887505e2 0x269c4cb886d0fde 0x17b42f78873053a 0x198409d88111076)))) (q (q (q (w 0xcaa14ec86b0f9a 0x5624cbc3510422 0x56632b815582aa 0x292430484e916a5) (w 0x2874325852b0bb2 0x1b0c35f88bf0ea6 0x16724f0c47b06fe 0x16c41f48aed15b2)) (q (w 0x25dc28d8e9f05c2 0x2d3c2b285630a82 0x21c443787b103ae 0x17b4439847b0bde) (w 0xd440f64aed9022 0x44c08c8c95068e 0x27f44cd8737198a 0xa5c12c82570d86))) (q (q (w 0x5344f08a3d0532 0x21dc6ff8aed072e 0x17b443985ef0f9a 0x2cd443a82f11022) (w 0x4ec41d829d104e 0x361c60641138cc2 0x7340e487730f62 0x234c72541ed90d6)) (q (w 0x1e4c12cc35313fe 0x1a9a14ec1950206 0x14c450e83951d4a 0x265c64a820d0e32) (w 0x1afc49b87370ea6 0xbc43f7886d0d86 0x113a1a3c5ef10ea 0xd0c66286b31b0e)))))) (q (q (q (q (q (w 0xe141c38297077e 0xa740a58347147a 0xbc443585ed10e6 0x21dc6ff81ed10ea) (w 0x20ec09d8811104e 0xefa0f6c6610226 0x3b743f8829d86de 0xd1e77282dd05b2)) (q (w 0x2b5a227c5310c99 0x72455046a7927a 0x3aec16c8eea91a7 0x187443988711612) (w 0x19342f685ef0bb2 0x27f635f87530c9e 0xd1c576c5ed10e5 0x234e4698aa1068f))) (q (q (w 0x27f432785d91a99 0x1d4c43988710a62 0x28f435f85ed0bde 0x234e43a886b11a6) (w 0xe5c3d881c9068d 0x209c41d81ed11a6 0x1984089813b1022 0xd1e4ee892a83db)) (q (w 0x256c469ca770ac9 0x29da4fec53f0a82 0x2a862b185650a82 0x195c584c6970419) (w 0xbfc4cb8c95167f 0x1d4c3f886bb0ebe 0x287416e82d90eba 0x158c12b852b12ee)))) (q (q (q (w 0x11ec49189e1169e 0x21bc43685ed10e6 0x37fc43a82f10fde 0x21dc41385ef03a2) (w 0x16ac240887285ff 0x15842b2865d0a7e 0x18dc10684e90e32 0x1cd43a18c950c72)) (q (w 0x21b466286b50d66 0xe441ca87ef10de 0xe5c3d881d10bde 0x16ae43a8dff1456) (w 0x18e431b84031315 0x32524f0c75f0e86 0x1c846ff89e1041a 0x16ac108865d0e32))) (q (q (w 0xe541c88a2b0bde 0x1fbc436887705fe 0x44c0f68b35104e 0x4ec408883b0cc2) (w 0x4ee55d8a448227 0x158a0f6c5ed1021 0x31ba17fc1cf091a 0x13044bb45ab83b2)) (q (w 0x361c0e1895c8cc3 0x21d443b886b0f26 0x21dc506883b071e 0xd9c1b687f0904f) (w 0x193c2ec8b0093c3 0x1b343698755125a 0xdfc07083009457 0x37451d40e18706))))) (q (q (q (q (w 0xe042188055010e 0x23e44598b450c9e 0x14c40ae8c51094e 0x229c35f893d0eaa) (w 0xebc3b986cb0d9a 0x21b442e82af05aa 0x20ec1c7886b0fde 0x14c451543018be6)) (q (w 0x193a515c38f10d6 0x1c0c3ae8ec31bf6 0x5742538c5b04aa 0x21ac436885d0a62) (w 0xd0c778857f071e 0xe3c1808a2b075a 0x17cc40888271076 0x89c2128cd88603))) (q (q (w 0x19a46eb800716c2 0x21bc16482cf13c2 0x261a253c113104e 0x3ab46eb4a2b84ba) (w 0x8743f886691a16 0x129c51589e10e7e 0x1f34089882710de 0x1dca180c8110602)) (q (w 0x129e43582c71d2e 0xa9c515c2271631 0x974369892d094e 0xe3c1a189e1075a) (w 0x44c40888271076 0x22ca253c30110e6 0x21c46518abb8206 0x2c06089883b0bd6)))) (q (q (q (w 0x2cd604182551365 0x1b2c580c8a71601 0x2d4e41d838f075e 0x1d4c2fc85310c9d) (w 0x21ac2538b531602 0x21cc408883b071e 0x1ec06544a78602 0x118404b81c7058e)) (q (w 0x2e342a987730f62 0x24f43aa892d1d2e 0x1b2c36686d30d7e 0x44c1a189e1075a) (w 0x21d4413883b071e 0x2f8203dc86b0a62 0x31442308a69084a 0x278643581131076))) (q (q (w 0x27841578a2b0e7d 0x44c25387cd00f6 0x1ee18088731022 0x328c19d8d931a81) (w 0x3bbc03d4301844e 0x2134413886b1076 0x335418d8d4880f7 0x21344fb807a894f)) (q (w 0x2cd41c1407b90d6 0xe0239fc15d11f2 0x1afc459882791ee 0x5741d786cb114e) (w 0x27de6e282a693c3 0x2912515c251166d 0x122c3074b018916 0x2834765448b8b62)))))))))) (q (q (q (q (w 0x20ec1c7807b141b 0xc7419d4b35909a 0x2cd475e4b37862e 0x2ff259ac87710e2) (w 0xba43e6834116c2 0x89c41d85210e7e 0x1afc45386cd0226 0xd0c18045218d96)) (q (w 0xe3c60983ad055e 0x21d46ff852096a7 0xe3c59a8b5310ee 0x2044089884d1076) (w 0x21cc1c78a0c8a43 0x213441d807b0bda 0x1592290c52110ee 0x1ec24bbcb4f12ee))) (q (q (w 0x29dc5c68c0918d2 0x24f43aa847b148e 0x304c36586cd0d7e 0x3b12506c87510de) (w 0x11ec523860d0b92 0x1ec2908a0d055e 0x2922506c83b109a 0x2cd62d78bb1180a)) (q (w 0x148403d886f141a 0x2fe45b089268a43 0x1ec43e681cb1b92 0x24f43aa8b8d0e7e) (w 0x1b2c36688a70d7e 0x17ac438822716a6 0x1ec43a852110e6 0x44c426883b071e)))) (w 0xe7f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1541626551262151097847801211600902),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,1425454),(21,7674741838959682371724),(32,14564114486),(35,2028481140682241370808809882378269),(41,703177750375228977241928114187),(43,126033247002113479417102347),(54,16616688715103144019930474951534026758),(56,824241204979949703),(61,123159665180758),(73,792729752825897095),(108,7159938205905474400056364501303325),(112,52174511276858908223245567086349860904),(123,8458230325794783707760594209972250),(137,14362787926),(154,117659959279767),(156,16711868617),(157,1085497268072161446),(160,1116992769656299574),(162,9187505488733838901446),(170,117570471193471488694116358),(172,16616688732437931716369072554770653190),(186,8302007727251003113627),(192,12618009843415447429145),(242,80273610948643),(246,117659422040150),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,99515601338502),(262,23757373539),(269,10847144907794660253719),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(287,124523196595302106745061384),(300,299616552599018869327990562838),(301,1342097980676988938),(305,95669055742090),(311,3579064702804747878429),(334,1121502422705283232),(348,8855301942176215605295),(353,2271877479334687806636249575604240),(378,1414215499172503594),(379,11289920813158069854226),(381,101716839293074),(382,12081062034),(383,1085491220019667089),(384,1040432681274704047),(385,936857586359476391),(387,36272091640008663909163026),(389,1116992769119412278),(392,63140763971218915807341201539184787522),(401,30831261152755906758393862),(403,117659958239255),(419,1116996623853338780),(432,2028399433919380983149711151349784),(433,614054529363309102598229131288),(445,931027628072796158036596424736),(446,132506721984657),(469,16926990841650492131713038),(482,8892199941622528737425),(488,14499591248083033849922),(497,111832427540413526741770338),(498,1468229558448218118),(501,132504641331335),(502,127008090284233),(509,1080982122029228206),(515,128452205653182433972502536),(516,14430118089),(519,13356179593),(521,136903225057464),(525,128104380047494),(528,181424519471114),(537,869298093920854161),(542,1121528813870309581),(545,1067478470241165512),(549,1067447680156934282),(551,208914994700348),(555,557135889274246353561635111052),(571,136905372827849),(576,1085492869623087313),(579,1292586425275514912),(581,1085494517279621265),(595,75264487744119317680513191),(599,13959807115),(600,284757040223102351170800468000),(603,3579028655864109285398),(619,1026940026482221198),(652,136354476007638),(654,819754099772031030),(656,1085485170826068000),(674,15034196124),(675,12987016787981636993041),(679,12987052816778924785689),(693,136355079839911),(694,1884387),(702,16711983320),(722,13872496542763753201752),(725,123709823656081),(726,13282160193960348811304),(734,1117024664621465768),(735,1080992019110232232),(736,1117020816129196200),(737,1117024664621220008),(752,1639371844329504812),(755,124258572689581),(756,131957301805228),(760,36573843403009611417452576),(766,4464630041923776381016),(785,127558852821207),(788,1035914782559445025),(790,16645005492),(791,16443408564),(798,131957033476281),(808,14351864145614343323654),(809,1035945575596540038),(810,14499438098204019736582),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,596751782923983764317893304353),(816,8892357585753643548848),(817,1932097572630560800),(818,3547451),(819,486439342794424380),(820,68915560944106289157628051),(821,8486326528305781686415),(822,3481873),(824,3252501),(826,3350805),(828,3449113),(829,3514649),(830,3547417),(831,3416349),(832,3514653),(833,3547421),(834,3121439),(838,3514655),(839,3547423),(840,14647165183078376472610),(841,14794739135668052885538),(842,215511796072494),(843,3187043),(844,3187015),(845,788217906391629963),(847,3219811),(850,3350827),(851,227055661301786),(852,118761685909639),(853,14020070494802264203323),(854,3252531),(855,1085497817626738888),(856,869298093920878737),(857,3383607),(859,136905573990457),(861,3547447),(862,828762947488833683),(863,3383611),(864,864778549428609088),(867,208923114831932),(868,80273610948675),(874,3547457),(875,3318097),(876,3579028670707583410198),(877,14942313105852063088706),(878,711649014735487006),(879,15052993570294320398402),(880,1035908187906162790),(882,100067235995702),(883,80273610948722),(884,3689727158897085054986),(886,2711851),(887,1080944184179867760),(888,190221014786077),(890,34760196396650438494257174),(891,3514711),(893,2842945),(894,2842911),(896,3514715),(898,1116972981198831736),(902,3984933619668022165536),(903,123708817064096),(905,72846340947973834312122568),(906,284744042757759830836367278102),(911,13318999627365622546498),(913,1080992019110232231),(914,1085463728873414798),(915,1819515829424324652),(917,172627285393437),(918,1026919683100868776),(919,1035943925054292115),(920,124829892846880322728165463),(921,3121523),(922,3416435),(923,3449203),(926,13758505102),(927,963875885118308384),(928,11806208973589243494429),(931,10551929453568162258958),(932,284754017539487811691310432281),(933,4464630028179209764920),(935,75264524597069023152832717),(936,1085489020191482032),(938,3416445),(939,132502896615566),(943,3383667),(947,2454431560583041301546289728946210),(948,13960323214),(963,80273610948632),(992,13872496542763148582935),(993,126455515430942),(1006,15237947416834676031575),(1007,4243165516503265624090),(1009,819735405792378934),(1011,80273610948666),(1013,864771402066083904),(1014,1950094376806252576),(1016,963869287847886934),(1018,1008886590141939808),(1021,1562766664964194318),(1023,4464634531228745654297),(1025,15089887047995372142626),(1027,59378594439197),(1028,2804242887868810387462),(1029,1121528813870399686),(1033,127008761110663),(1034,111612242813070),(1035,1121521666642092241),(1036,9530122315),(1043,94907466065759236446699543),(1103,126453434687504),(1104,125359158403281),(1105,13557637262),(1106,16108011694),(1107,3383583),(1108,2629919),(1109,1445673074652561430),(1110,1117019166458298457),(1111,11437373169657520209951),(1112,1117024664016519257),(1113,1288061931168718870),(1114,14497276105),(1115,13960323270),(1116,13758750865),(1117,1950155949793017888),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,1445722008624889912),(1122,36574286156377732283760672),(1123,123151745015835),(1124,1117015867454554321),(1125,34759864332708323501744142),(1126,1121502422705299616),(1127,126450682552347),(1128,2892063),(1129,9187505493131415617696),(1130,1418687215110324256),(1131,1589803657770385434),(1132,8855473062466563088465),(1133,8855148803293056737310),(1134,123159664599129),(1135,100617260548153),(1136,74962256293719262832951494),(1137,114362766680203),(1138,1040456872677785742),(1139,1026940026280788110),(1140,125358554357905),(1141,1035894441594331193),(1142,968374537145409671),(1143,1080949679992873053),(1144,720663362090983566),(1145,10551929455768729026591),(1146,8855139778499468304443),(1147,101167351095319),(1148,1288061931168718862),(1149,10551974495063806042126),(1150,1008911880251637793),(1151,896295497529737232),(1152,123708346867854),(1153,1013406134097330321),(1154,282280554095039643588122443794),(1155,968374535870169230),(1156,11437526296992653131814),(1157,869289846577012881),(1158,1441187618846343216),(1159,13423141001),(1160,10551974489564368805902),(1161,2629947),(1162,1013416029701980302),(1163,1121523865061171369),(1164,132506990739681),(1165,1044962122311065775),(1166,19647258394216945615552526),(1167,36574249231379233027620896),(1168,1715924790516776992),(1169,132506252411040),(1170,96218006151322),(1171,963850593868234838),(1172,819742552952848430),(1173,103916265373852),(1174,3514721),(1175,2892097),(1176,1445708812874547232),(1177,1085473625417785504),(1178,1085491219751575712),(1179,3449143),(1180,1292586425543950368),(1181,3121473),(1182,3383643),(1183,194069976989770),(1184,2842939),(1185,3416379),(1186,2580767),(1187,63777177821213),(1188,111063963394187),(1189,869295895233167516),(1190,157787167096892),(1191,127008023118026),(1192,1080994216724144288),(1193,1040432131049119914),(1194,29319845722916825407553568),(1195,8264857497636577525856),(1196,1008893737302753326),(1197,125359426797777),(1198,36574249190831991095230496),(1199,2629943),(1200,19647073926779507122053142),(1201,2810167),(1202,1292563883072208918),(1203,3449175),(1204,2810143),(1205,26599578080260235488083990),(1206,3383639),(1207,3088727),(1208,1292563883072307222),(1209,1292563332980850710),(1210,869298093920985248),(1211,72846193360510445484900512),(1212,1040432131183337622),(1213,9150593984536427307062),(1214,2892119),(1215,9150593972441799458873),(1216,1026942225639629000),(1217,87971601793163),(1218,69823878667341090608521391),(1219,96768768688287),(1220,14315123807345938333762),(1221,1621353595046060072),(1222,8855301946026721869968),(1223,824241204979908742),(1224,788217356300238987),(1225,96217939001494),(1226,1085473625686343855),(1227,11437526291494759424041),(1228,806240551238287507),(1229,18136064257745605194104854),(1230,87420771901464),(1231,3416411),(1232,2842967),(1233,188572418850842),(1234,127008023117966),(1235,9187528005075795230806),(1236,1013422627845570719),(1237,1085473625686253728),(1238,1044962120432017583),(1239,7674737343057508827270),(1240,68917073707744515891708064),(1241,1040432130981970062),(1242,26599578080260235488075790),(1243,96723216019022081887223840),(1244,1035913683047817277),(1245,85769557909565),(1246,105558955417664),(1247,9187473962985214902432),(1248,1085491216999882918),(1249,19647110820264355939139598),(1250,972895731307430035),(1251,74962293209726508034556072),(1252,16443138194),(1253,1035914786183626779),(1254,16711983288),(1255,132505715417264),(1256,8855446081007416115342),(1257,13960298511),(1258,15033663581),(1259,131957301846188),(1260,1080987070167130256),(1261,127007552839815),(1262,136351858475181),(1263,11806208971939372072977),(1264,455617245211614288446318968863),(1265,3039553),(1266,7084382987553988771984),(1267,1715907196183052320),(1268,4280058992004488953888),(1269,284754017539487811691310432278),(1270,13288718417),(1271,132506453704913),(1272,4464634542775094444088),(1273,896312544523829383),(1274,19647258443769736931311642),(1275,614091105974070521880817033386),(1276,16616688732438838669006218255830958086),(1277,2028404384168011861222355525255174),(1278,9187505493132287672477),(1279,13872496542762679066649),(1280,1116979576859156510),(1281,1008872843427455033),(1282,963856087935885343),(1283,114359343890567),(1284,1666398390298755122),(1285,1085473625216540847),(1287,8486322025257252348046),(1288,136343804387383),(1289,1445688469694529562),(1290,569510755531297408036413628572),(1291,72844901903755158689751196),(1292,1085473625417785500),(1293,132505581207753),(1294,1711434386572542012),(1295,3121467),(1296,87971601760391),(1297,8892398111550401233038),(1298,1589837195895308344),(1299,96216797241383),(1300,18136064262251954405949466),(1301,1040455771153162409),(1302,7084261359569871495198),(1303,13651108582383788974135),(1304,94018982895755),(1305,1008859097451667511),(1306,34759015656393339046199318),(1307,103915594293390),(1308,96218677321870),(1309,2804242887868810346502),(1310,11585073225236054728730),(1311,1085473625686335657),(1312,58336906516558436010918024),(1313,1121528813870399654),(1314,1085497268072218825),(1315,126458200195277),(1316,132506252443864),(1317,16443449524),(1318,65591900464948588764602508),(1319,1080959577744744497),(1320,1085463728873529489),(1321,1396207697464320022),(1322,1589806406348177440),(1323,9150449786876590481433),(1324,91819892490375),(1325,8412728725739308417174),(1326,123709488177302),(1327,8412728725738905755798),(1328,127008023068814),(1329,864776894657568827),(1330,118211594215559),(1331,8412710711340798935190),(1332,114362766712991),(1333,1085495067505270953),(1334,74962293209726508034818248),(1335,1026944424662982860),(1336,118211594076295),(1337,1013430876397363357),(1338,132506990682288),(1339,1121521666642092236),(1340,136352328261805),(1341,111063963263111),(1342,8412728725738905714838),(1343,68916926151810173283926151),(1344,75264487744119319828267208),(1345,13872496542762007986201),(1346,13872496542212252172313),(1347,75264635363109006095352008),(1348,96218408665227),(1349,111063963394207),(1350,132506252296390),(1351,8486326530506415587462),(1352,106115020226720),(1353,62871522186872349894213771),(1354,9150454358654328406176),(1355,136904768684244),(1356,720663361889640587),(1357,123709555318944),(1358,8301904115868982468750),(1359,123708548317340),(1360,9187505493131415257245),(1361,1013397337668722827),(1362,963886330949066886),(1363,87971601760395),(1364,914318695957905547),(1365,1292581477406097430),(1366,1292586425544015904),(1367,10551929440923711389721),(1368,15235342503),(1369,828762948898119827),(1370,3394534208372723671062),(1371,1013430876196315281),(1372,693282995252667918627511648273),(1373,1288112510515544095),(1374,1292566082363932698),(1375,1121520016703504534),(1376,1441187618644819997),(1377,73752592532275843088703636),(1378,1085497268139204777),(1379,1121528813870252208),(1380,132505110650929),(1381,7626978365443625745080110658355225),(1382,29319698112917294823981070),(1383,10551803340134145040406),(1384,702640708921843736),(1385,62871522110316105037914252),(1386,127008023134358),(1387,190222021771290),(1388,7674737343058112921744),(1389,13959913611),(1390,3579082729849385910298),(1391,1562812850090295378),(1392,10551803339583986515985),(1393,114362498146449),(1394,108862389870731),(1395,16926990841650492131721238),(1396,29319698112917294823981078),(1397,26599578080272879938953242),(1398,131955757334575),(1399,1085494518957400233),(1400,1067459226371465376),(1401,87971601793169),(1402,240186967199489069562191888409),(1403,111063963148427),(1404,1085481872359006368),(1405,87421510402187),(1406,32644391623271515362295840),(1407,32644576212312191175950361),(1408,1085497268072161425),(1409,194071587815516),(1410,869298093987979421),(1411,9150404751430072582169),(1412,26106183779),(1413,118761685926023),(1414,13557612625),(1415,1035945575999684808),(1416,3039579),(1417,111060809007239),(1418,132506252296327),(1419,1950088878576943126),(1420,126458199416918),(1421,1026942225236975816),(1422,109413756493959),(1423,1121523865061089449),(1424,616567892894588977933727752392),(1425,1121520017039089872),(1426,123709823778905),(1427,8486331036855090659496),(1428,2332729673507802039258933757231136),(1429,10551929453568162258970),(1430,130307229155533),(1431,824256049930616982),(1432,10588976081698453446681),(1433,950360688727310483),(1434,1121528813870416097),(1435,103916131229862),(1436,127008761045127),(1437,1121530463808970968),(1438,114362498211975),(1439,30831298194872739230449698),(1440,8486529218330855375048),(1441,80274080784430),(1442,1558296053571608607),(1443,74961665925842512922607766),(1444,1035947225669828810),(1445,36573843362462369485094944),(1446,106114683740217),(1447,123709354016928),(1448,132506990280809),(1450,127008090284242),(1451,173180866756668),(1452,1121528814205984976),(1453,1711429986982436924),(1454,36574286084320138514137113),(1455,1121530462130938039),(1456,96218408804491),(1457,127008022642771),(1458,616566985867583820107105140768),(1459,123708816728209),(1460,36573843362462369216593952),(1461,596758433233301074223644999712),(1462,12987052816778589241376),(1463,10470252679),(1464,118761685434451),(1465,104883207119021259148984352),(1466,100615380738099),(1467,1103507267192979656),(1468,828762948696940713),(1469,1040449725516931207),(1470,7017998475369454239003046335037446),(1471,36574249208858482286215193),(1473,127007150432391),(1474,157786093273114),(1475,1121523865128206516),(1476,1049465169229701263),(1477,4280162592940008030282),(1478,14021083914121372983325),(1479,127558852468871),(1480,4021727996733640753158),(1481,968389931650171026),(1482,792729753094414482),(1483,132506721845421),(1484,136903694680181),(1485,36573216146123571549315086),(1486,14020647011079904788537),(1487,277331515718236839119298248748),(1488,277331515718236839119298248765),(1489,2271889873848535090615370251567138),(1490,916178996508921049908308009042),(1491,127008090284179),(1492,720663361621205127),(1493,36574286079816538886766617),(1494,10551929440373620023313),(1495,72542670448848202592682128),(1496,9187564043776204480729),(1497,118211594018951),(1498,1044962120431968425),(1499,1666456664415027250),(1500,136354476007629),(1501,11806353092076122865689),(1502,127008022683795),(1503,118761685942470),(1504,8486322025257252274310),(1505,277331515718200797126260490274),(1506,1085494518957662409),(1507,74962256293719262833090758),(1508,1085473625686147217),(1510,132506990485703),(1511,1085463728604979342),(1513,1085473625417687185),(1514,4280081524847911862304),(1515,4464548965583463874585),(1516,8486322025255373201542),(1517,127008761258150),(1518,1040450275608019079),(1519,29319845686869884500394006),(1520,828762948495466634),(1521,8892357587952868163744),(1522,8892357587952868188320),(1523,247603725590029681966163705866),(1524,1040450275608092807),(1525,972895730300870791),(1526,4243192538101029683222),(1527,1121502422705299632),(1528,3984933613069542883357),(1529,8560329705972183711912),(1530,100616455241874),(1531,1040432129304051847),(1532,127005875232903),(1533,66498779238543056822231180),(1534,824246153117778006),(1535,100067437764751),(1536,1121521666105204940),(1537,1040450275608289415),(1538,1121523865866707160),(1539,9187564043226448634072),(1540,136905372664009),(1541,8892375604000980631757),(1542,4280081522646942195729),(1543,8412728724089436627079),(1544,1441187618846343200),(1545,1441187618846277664),(1546,1121521666038046921),(1547,1540294300385599510),(1548,1121528813869989969),(1549,16443408573),(1550,1121523315305275561),(1551,7084346957107501006992),(1552,87971601760401),(1553,1121520016703463627),(1554,132504708784326),(1555,190229135376410),(1556,3579064702804949336096),(1557,1540294300385599558),(1558,106115489988641),(1559,132506721845329),(1560,616566985867583820107105132576),(1561,10551803352778595885081),(1562,819742003734659211),(1563,1117024664621359281),(1564,87421711761553),(1565,1117015867454546120),(1566,972895731307503763),(1567,3394592767815082098710),(1568,1558296054108479517),(1569,1121515068766748853),(1570,116009685147786),(1571,824246703410593939),(1572,118761685434503),(1573,819708464468779062),(1574,8265082702908995412124),(1575,132505111232683),(1576,3579028674007930372128),(1577,819708462119526429),(1578,819690869933482013),(1579,869290946491195534),(1580,1711427238203187229),(1582,1026938922607952007),(1583,1441218405574549536),(1584,14020966698481915174944),(1585,117269494144196338226946082),(1586,2398342468351354470426),(1587,1026944424931295389),(1588,8412728726288929980573),(1589,11806208973589042167833),(1590,122105197422654854925770786),(1591,123709823385745),(1592,114362498277535),(1593,1666398390298886226),(1594,3579082729849386254368),(1595,3579064712148986077210),(1596,62871485063661584923639834),(1597,8855306450176104865846),(1598,869295895300276381),(1599,96768768655505),(1600,7121294492848293650486),(1601,8597119583838905966732),(1602,1049465169229701254),(1603,869295894964723857),(1604,1040437628540108969),(1605,117659959222411),(1606,544755278406032920444406988938),(1607,7121240444704291709071),(1608,1288047087694618638),(1609,118211459817607),(1611,972895730300936330),(1612,1008859096780365847),(1613,67707778714526292569571424),(1614,98416425255046),(1615,72846045570359781772984464),(1616,1026938924285812871),(1617,1040432681274695830),(1618,788210208669253766),(1619,8523413684433464967302),(1620,8523364123945299263635),(1621,1040449722161291411),(1622,11806208973588706598929),(1623,118211795402887),(1624,8265082650124920168495),(1625,968361891486474387),(1626,127008157278374),(1627,968361341193633816),(1628,127008761372838),(1629,8523413693779313803398),(1630,8486326528305781686406),(1631,1121523862913589427),(1632,13651113095329600725047),(1633,15369437304),(1634,11437499272096421175334),(1635,15369691238),(1636,1085497817962438868),(1637,127558852731046),(1638,72845492235592665281167528),(1639,1080926589241925649),(1640,11806208973588639514641),(1641,6752224487990373728342),(1643,828762947891486858),(1644,72846267097936696846835846),(1645,36574249231379231148539929),(1646,8412728729038245593245),(1647,127007552954503),(1648,68917073730262514229903520),(1649,75264524669134864467296432),(1650,1049465171377447046),(1651,75264044999732556740493496),(1652,1035947225669755014),(1653,720663362090942603),(1654,70428415458692594754764934),(1655,12617969311018801094687),(1656,98967590600762),(1657,1080950782457413659),(1658,1585320401054203933),(1659,711622073411887134),(1660,11031450212346624032774),(1661,797233348962942992),(1662,810742502202163314),(1663,8412584591307564245127),(1664,824254949143756935),(1665,8412526042313250930856),(1666,34760196378635488349913117),(1667,810742502202261534),(1668,864790096045736000),(1669,815247750492995727),(1670,544998782333837341),(1671,544998782669381661),(1672,36574286124867380446691360),(1673,522480784532529181),(1674,101716571013289),(1675,824250002012627091),(1676,96218878623886),(1677,1116978476005138460),(1678,75264524628598618456662192),(1679,8301958174457740894356),(1680,968370137823658119),(1681,7932924197847889428614),(1682,100059450695703),(1683,436897547869749274),(1684,8412683687543608770707),(1685,7932924197847889485967),(1686,71334888435469579178967180),(1687,9150593985087727124626),(1688,79172958330896),(1689,1013428677642551452),(1690,6715263390865646919705),(1691,477899565403894972799394144400),(1692,14832705692),(1693,1121502421899878560),(1694,1026944424327389329),(1695,96768768532615),(1697,8892141388779454971934),(1698,129757808771242),(1699,4280058992004220321821),(1700,75264487744119317680521383),(1701,711635268088307742),(1702,1121528814205984944),(1703,86444690144583328991543327),(1704,711622071800832030),(1705,8892357587952868196564),(1706,1085482419967213724),(1707,8892393589807892381852),(1708,1103507268132561105),(1709,1117024664621359272),(1710,8855405544759794778142),(1711,711654509541335070),(1712,1121523315976298665),(1713,131951998918686),(1714,47757034509309081146548254),(1715,752189109372567687),(1716,914317595573796894),(1717,123708615549073),(1718,106115221553185),(1719,1121502422369714342),(1720,136345415245882),(1721,118761685573767),(1722,1117024664621293736),(1723,74962293182682366792278184),(1724,1121523865061171383),(1725,7305734908138730094727),(1726,1031447472318914647),(1727,136354474958935),(1728,869295345208991904),(1729,16443400371),(1730,70428415436174596618125454),(1731,136354475982937),(1732,1103483076057931942),(1733,9187451444437322227862),(1734,203967192465468),(1735,123152953450583),(1736,68915413320611904489668742),(1737,96768768655499),(1738,12081062039),(1739,101167352152230),(1740,7121294485151041167390),(1741,8892199937224012447774),(1742,9187347845151808798750),(1743,711616573571579927),(1744,128104850071694),(1745,128106460790951),(1746,10551785325185745502233),(1747,1044958273215070297),(1748,136904567423190),(1749,7121262966551994310710),(1750,8412728728488557338784),(1751,8412728725739174199456),(1752,869298094457921712),(1753,68613661539609205741576364),(1754,75264635309063060177035447),(1755,72846193360507696974471324),(1756,1121496924677357718),(1757,69520023853918002529812648),(1758,69520208325863988520140968),(1759,16175112368),(1760,851281496925184150),(1761,1040455772763635855),(1763,101167351849095),(1764,824246703410618515),(1765,75264635363083714307678375),(1766,7084252339176946802713),(1767,792729752087707787),(1768,9150666051479267508390),(1769,788217906391654539),(1770,869295895300268189),(1771,6789226074074862731402),(1772,6752296548333794738314),(1773,1121523863249158325),(1774,788216806007496734),(1775,114360954577031),(1776,711622069653323793),(1777,9187523484988258820246),(1778,58337459954917691727519774),(1779,14020070494802264154141),(1780,564555066033151200969620537478),(1781,8412584591307564245134),(1782,69521647212432485109850214),(1783,6789226075725204021383),(1784,69520060747404500412448832),(1785,9150611980242568675448),(1786,1116991675178483832),(1787,126458199654539),(1788,12618581870388051640342),(1790,869283249439785056),(1791,117655865303126),(1792,72543814295621553272455312),(1793,8264929563477959475343),(1794,819742004003135622),(1795,1085473625417834557),(1796,9187577545228230860983),(1797,7674638264414590042248),(1798,1666395641519816791),(1799,711635267551420446),(1800,8412728729038313152669),(1801,36574249186309697689567257),(1802,963879732268687506),(1803,1116991675178483829),(1804,124806650757288),(1805,68915413320611904489603206),(1806,8412526040113757872262),(1807,16443400372),(1808,131949516464240),(1809,10469916765),(1810,1116992770998689846),(1811,1117010367546597430),(1812,114360417632391),(1813,12987016787981905428497),(1814,75263934283211826116313222),(1815,8006783231187345358982),(1816,5829869268257387700254),(1817,12618117945200002408470),(1818,968375087236792467),(1819,1040432681274720431),(1820,1670901989926207548),(1821,132506722246832),(1822,9187523489936128270516),(1823,75264524470950089563996329),(1824,126454441320478),(1825,136904768422068),(1826,1121523313761747113),(1827,9187577554575019221164),(1828,8523364137141049614495),(1829,11437499272096421175318),(1830,824246153117777944),(1831,98967590600728),(1832,8412526040113959207050),(1833,828762948898177171),(1834,75264524642109965081100456),(1835,3039519),(1836,1292596872448065586),(1837,1035908187906162735),(1838,8892141388229699272872),(1839,52178486817342868605389232924977979442),(1841,117651435413527),(1842,15435423768),(1843,15435972655),(1844,1008905284121591904),(1845,79171347030045),(1846,544755279439118145865691332752),(1847,86871888060443),(1848,85765799534619),(1849,117658347847703),(1850,1008885483583037465),(1851,564555065922452710034360025104),(1852,569521333484595538356677460070),(1853,1035926881885814886),(1854,1026919682631073906),(1855,132506721845393),(1856,11437373169657520111647),(1857,10551803352778528759833),(1858,869298093987979409),(1859,11806425149670160719904),(1860,1008859097451470879),(1861,11806208974138932191257),(1862,94911671369464737698267180),(1863,1121523315305357481),(1864,1008911876089978911),(1865,710595718614070529746301829142),(1866,869298093786661009),(1867,1585329197751205905),(1868,10551749296938616569873),(1869,10551803348380549373969),(1870,1013416029702013070),(1872,96721961320616719938969648),(1873,963870386419318807),(1875,1558357077674909727),(1876,963817603619627039),(1877,788217906391629969),(1878,96768768458891),(1879,193520556703776),(1880,96768768688267),(1881,70126220951324129169359015),(1882,100617126535303),(1883,720663362090967179),(1885,1121530463808970936),(1887,7895909072372517560347),(1888,1085497267870924976),(1891,123709554950289),(1892,8412728726285708402833),(1894,1121502422235340957),(1895,96217938968603),(1896,1418650926796947470),(1897,1026944424864317652),(1898,963849490866380833),(1899,64683988425959420795035681),(1900,9187564041576979857568),(1902,7896075762190894997590),(1903,96768768655375),(1904,66498926925102680015872140),(1905,18136064199188363872485390),(1907,963817601472126993),(1908,11843327642267988451354),(1910,75264524642039038728429600),(1913,72846488431829688939323532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc408852115d9 0x1cfe10e8d968a43 0x3a82506ca770ac1 0x37fc326875d0daa) (w 0x14ac41d8877071e 0x1ec0ce847b0ac6 0x29da5a9c84d0a42 0x11ec2b18b530e9e)) (q (w 0x67403d886f1246 0xbfc76a474f8a42 0x197a5a9cea90f9a 0x197e75487cd033a) (w 0x120629f84811541 0xad43b9848d12ed 0x21bc5a9865f1022 0x14843a782af033a))) (q (q (w 0x1ec203dc84d00f6 0x2ff43c98165036a 0x67476b8199032e 0x44c0f68ea90f9a) (w 0x2134290807b10e6 0x14c45568e9a80f7 0x1486671860a83db 0x10dc02482750009)) (q (w 0xe0c32781050212 0x19943aa8acf02e6 0x1c44384868f0d06 0x1fc2002c14d072e) (w 0xd941b48edd1d2a 0x3b7232fc11300f6 0x197c1df83c305b6 0xb4c593465f80f6)))) (q (q (q (w 0x1eea3a7c36b0b5e 0x125430c48118c3e 0x25de32385508c33 0x39fa5a9c0a70559) (w 0x10c43274b818b66 0x2f2e1a28c6d0db6 0x2f461e383cb09a9 0x183a62dc2ab0041)) (q (w 0xaf41d84c6d8b76 0x2caa66ac349192b 0x28e2671c11d12e2 0x9fc6a64d418142) (w 0x12543784dc5850e 0x3986279878e9bf7 0x190426084170a2d 0x14c437a4e958c86))) (q (q (w 0x3a8616382a89d3f 0x1e2a752c5ed0f39 0x1e3a583ca11160e 0x17c252bca1114ae) (w 0xc9c6cf45f18a62 0x26cc0104d9f8996 0x3ae610e82aa9d53 0x3c7284ebd859a)) (q (w 0x1b8e37183e49ca3 0x39f2761c3e11855 0xd343b54e7d911a 0x7bc19d4ec58efe) (w 0x3b5629581829d97 0x1ee276bc39d0f71 0xa5c1c24edb829e 0xeba775c3311dcb))))) (q (q (q (q (w 0x250c36583830522 0x2e32777c687114e 0x3bd649e8ef18eaa 0x319277bc2231b2d) (w 0x3bbc47c82950532 0x191214ac38f02ba 0x10c45d04eef8b5e 0x1be25d0c6490c9a)) (q (w 0x4473b4b17962e 0x240b44e778016 0x5744104ef9800e 0x3b2e0f98eca9df7) (w 0x2e02090c6770241 0x7143b142df85be 0xd346fa4677837a 0x44377451d8a3a))) (q (q (w 0x186a5c0c00f0016 0xcba77ec2f1092a 0x196277fc20f0206 0x182a0afc15f02c2) (w 0x9dc7284f01850e 0x3c0e0a6818a84ef 0x24e629989391921 0x3c16101820705c9)) (q (w 0x1bba75fcebf1075 0x6bc0f64f078bda 0x35c255830683db 0x1cac3788b8d0c9a) (w 0x250c4cf875502e2 0x68464886870cfe 0x1e3a06bc3970112 0x3542183c1b10356)))) (q (q (q (w 0x6943c04d518362 0x357e6af8f098356 0xefc1de82e103b9 0x2e064448b809e17) (w 0x212273cc00f1cf1 0xb5c7424f0d8a0a 0x39de3bb8e769e1f 0x39ac3c081c10ec5)) (q (w 0x634044876c9cd7 0x3c36786878c9e23 0x57474d8aaf0ec1 0x3c4c7398f109e27) (w 0xb845c04f118996 0x3a643e64f1385ae 0x74c69d4e998ee6 0x74c1e14f1585b6))) (q (q (w 0x37860d78de09e2f 0x37843b281ab0ec1 0x24ce1b489329e33 0x1ee278dc4f30f35) (w 0x365a78ec79d036e 0x37fc3264f1f966e 0x2ab44594dff90ee 0x18ac28b4aad8a62)) (q (w 0x330e661872c9e43 0x3c8e0e982d70775 0x27bc28b83e915b1 0x35e418d862b0676) (w 0x3aec2d78bd31c7a 0x74c5e44f2586d6 0xc947928f0a9e4f 0x273475d85af1c7a)))))) (q (q (q (q (q (w 0x1ff42584f0b86d6 0x3c42792c89910ca 0x20c1f0845d08fe 0x1a3c4b6818d09a6) (w 0x232a788c7110e0e 0x14c42a84f298112 0x4340d58f111e57 0x6ac7924f1189e6)) (q (w 0x3c442f685ef09e6 0x305c4b488b29e23 0x218c25888949e4b 0x3a7c44c4f2d8ff2) (w 0x3cc62f78f2c9e5f 0x11c1de83a10f61 0x2174436883b05b2 0x197a799c7f10fde))) (q (q (w 0xb6c0ee465f83a6 0x80c1d283bf077a 0x14442df4f358402 0x3cde1b58b5f0c82) (w 0xe841de82810305 0x3cee36c8f0c9e73 0x139a791c3a11e45 0x3c041de4f3d8b2a)) (q (w 0x3c5c79a4f3f85b2 0xe7c6c84f1785b6 0x364679181d3077e 0x1e61d080790305) (w 0x1ec4485c1d31215 0x7b42a88773000a 0x20ec3f88d870a62 0x6ac2a587ef10ba)))) (q (q (q (w 0x103c20c84e4800b 0x5743b6440f808a 0x3cd60c681890112 0x3d06093812f03e9) (w 0x15446d3859508a9 0x229c55a8707083e 0x1b64459853108c2 0x36c27a1c54b1076)) (q (w 0xb940ee8f45873e 0x35e2172c207175e 0x3d1e2d7843d1802 0x3c08084411e71) (w 0xb9424789d903ba 0x2984047805f175e 0x3d1c0f78425129e 0x152c7a18e350272))) (q (q (w 0x35bc4e68f110356 0x4061b5828d164e 0x4027a1c08f14c1 0x4060818d6f0066) (w 0x1ec40e981ed0ee5 0x2174436883b008e 0x74c6964f498fde 0x171417280770186)) (q (w 0x3aec0ff8c010b9e 0x2d7c1b589cd0b42 0xb8430389ae80ef 0x4bc26d80771e6e) (w 0x19042a5828d1e92 0x23345af84e906d6 0xbf418b831b17de 0x40417480ed066e))))) (q (q (q (q (w 0x2ab203bcf110356 0x4062a5883b1b0e 0x11840c68f3b090d 0x121e530894f0106) (w 0xcec59381ef084a 0x4040978127051a 0x6ac788810300ee 0x32e42e78486955b)) (q (w 0x34b63838f2a890f 0x17945364f37914e 0x22d44488df308c2 0x6ac27485051e76) (w 0x6ac79b8f349be7 0x172450d4f378206 0xdf46df89c70b82 0x121c6f98f3705c2))) (q (q (w 0x22926f9c1030356 0xd9419a8df3090e 0x6ac1468101155a 0x2ab603b81031e22) (w 0xf9c56186af14d9 0x15542958461135e 0x17bc45646af8aa2 0x229c38386af1587)) (q (w 0xa341708f35090e 0x121e08181ab0a96 0x2e422d842503e5 0x4bc24382e50186) (w 0x6ac2a5828d0202 0x82c03b81031e22 0xefc6d883190636 0x3b417e8337166e)))) (q (q (q (w 0x38f203bcaad0666 0xdac18b8dbd0b5e 0x181c01b8ad88203 0xbe46f18ebb197a) (w 0xb64170872d0636 0x2734146810117de 0x4061b5833d067e 0x139c74a84c70c5d)) (q (w 0x3c407380f51e72 0x38f466182fd0b2a 0x18c45d782e503ba 0xcfc19e89cd094e) (w 0x128427342e586d6 0x16542748f490a16 0xbe46f188cd16be 0xba419f83170636))) (q (q (w 0x1ec2199c36b067a 0x2174436883b008e 0x3c8c07a84e70fde 0x38f466182fd0b2a) (w 0x40425382e50666 0x2734318854b051a 0xdac19e82e9067e 0xdac6f18e3c808f)) (q (w 0x152c6c38f488203 0x2b541f78b9285cb 0xbe41df82e50667 0x121e19e82e9062e) (w 0x3ccc357c0f515a9 0xcf4174848705fa 0x82c65789ee890f 0xefc17e8ad905ca))))))) (q (q (q (q (q (q (w 0x8bc6de8009006e 0x3c44023828d090e 0xcfc19e82e90356 0x15ac27342e580ee) (w 0xbf47998f3f01ea 0xef46df83170e5a 0x3c4402382e505c2 0xcf4174833f0356)) (q (w 0x2b544e342e580ee 0xf7439682d90bca 0x139c271840b0a3e 0x152c5fa834101ea) (w 0x11c1728365000a 0x121e78881ab00ee 0x2b6427284b913dd 0x15fc56a83ef198e))) (q (q (w 0x299465784a08a3f 0x147c11780090fdf 0x18c2eb4a65851a 0x182c1da8593018a) (w 0x1d412f85e50516 0x1d61708dbf001e 0x15ac1ef849b09cd 0x1794306860b090a)) (q (w 0x103c03a81ef0022 0x36fc1b2822b0916 0x1794005407585c2 0x36fc03a822f138e) (w 0x142438a6505c2 0x3c4403b8047051a 0x1617283650356 0x1dfa03ac5950c1d)))) (q (q (q (w 0x253a12fc84903da 0x2f1c25c85cf1192 0x2b541f78cc709ca 0x11c2a5857f15da) (w 0x140d58f1100ee 0x1de58c8872808f 0x1414680471149 0x11e2128af6800b)) (q (w 0x331c5e383ed11c1 0x263a145c57f07de 0x32f2172cbf50456 0x103e5fa866b1c52) (w 0x192a242c2031ded 0x1d542f788950c3e 0x17642aa825f0e12 0x38f43078ac508c2))) (q (q (w 0x80c0d58d97048e 0xe1c2a58f17090a 0x141b482dd077a 0xda41468485114a) (w 0x35e4561425f800a 0x12141018d97048e 0x1412f84e906d2 0xa3445240058a96)) (q (w 0x1dec69885a484bf 0x1212243c77f11b2 0x80c71f456b86d2 0xfbc27248c986d2) (w 0x29962f6889a91c3 0x2ab6396800b151d 0x2b0e007800b1c35 0x1282562c3ef11cd))))) (q (q (q (q (w 0x2bde07a8d831c12 0x2f4c5e483691b31 0x2f1e7a38f0a9633 0x2f1c6c1c5ef0fa9) (w 0x143e9854b051a 0x262a6d8c0051ac6 0x19745e18721079e 0x18e41ca839106be)) (q (w 0x22fc32686490c6a 0x1544384870b0eaa 0x14143e887bf0a62 0x1f6c3e387d91402) (w 0xd7e2f980051b62 0x357c6f08b190ec9 0x358c002835f033a 0xe7c6af4005800a))) (q (q (w 0x152c3b08f171c9e 0x6741df83c304fe 0xf3e0028ea486bf 0x3bd258ccebf1d31) (w 0x1c243c08db18cca 0x15445e987110e0e 0x14c40f6835f0ec2 0x3a94002878d0f3e)) (q (w 0x8f41b0435f800a 0xd862d78d78847b 0x1d543838ba10aa5 0x6bc74d8687114e) (w 0x12445aa4de18a62 0x1d845e98d1b128e 0x187c27d85011bc2 0x1e343cf87a11b0e)))) (q (q (q (w 0x13a42a587970f22 0x53406b4df38be6 0x3826424877f0f7a 0x13a41b080051be5) (w 0x2fba1afc3cf06be 0x39921e7cf05064a 0x35246cb4df3800a 0xd7c6f94d49939a)) (q (w 0x37ce01b822e86bf 0x1e0a6ddcdbb164d 0x37821afc00506be 0x1e5c0f684fb0a02) (w 0x1e8430f87830f22 0x242c3b085f3000a 0xda41b28e4f0f1a 0xd7c1b580050f3e))) (q (q (w 0x28726f0c0051d4a 0x18343cf84611242 0xe5c75282d90bca 0x378478487810a7a) (w 0x393c3c1878d0f42 0xd7c1b2836b06d2 0x59c6694005800a 0x285a1afc0071b8e)) (q (w 0x70437a49218402 0x3b740078d7d0eee 0x14c4081812d1d96 0xe8419e8cfd1c9e) (w 0x37246ea83bf05fa 0x202a50bc54b0392 0x104c2058a450b8a 0x404261812d0a2e)))))) (q (q (q (q (q (w 0x104e1b085af1d76 0x3b2a405c4251d95 0x134c1f0845f013e 0x21d45c687b099a7) (w 0x202c6694cfd9076 0x2ca2669c1030246 0x35f637381e50d92 0x35f404f89ef08b5)) (q (w 0x272410583190992 0x35f6251880b05fa 0x39f43fb88611651 0x3b02334cab30cd2) (w 0x132410482d90bca 0x39c07a862d0cd2 0x334c19e8d7d1566 0x25b449e875519fa))) (q (q (w 0x1c4438387090cca 0x15fc6c385190aa2 0x15144ea856b17f2 0x104e2a580050826) (w 0x139425c80f50941 0x4b419e83ef15aa 0x285c73584130993 0x104e0028bf90ad6)) (q (w 0x33f228cc12d081d 0x24f438886651e62 0x154438487550e0e 0x14642a2c54b13aa) (w 0x2d7c32084e90c0e 0xc5c4e48e6b077a 0x36ec5938ab31baa 0x104c002828d1192)))) (q (q (q (w 0xf0c16e8dba8a33 0x1512316c1c91baa 0xd7a2a2c54b1b0e 0x132c6dd822f1566) (w 0x28642a2812d067e 0xa3428c862d1cd6 0x21ca1afc413000a 0x260a209c79d09e6)) (q (w 0x13cc41d451982ca 0x13cc3d845458f1a 0x28c4131462d8f02 0x2ebc24288a48cd3) (w 0xd7c002828d0392 0x40457b8f3c8fef 0x2186096833d067e 0x21943fe8b291131))) (q (q (w 0x1d5467e88c98bda 0x1c1c3848665127a 0x152c4ea85510e22 0xcf4174872a9307) (w 0x24b42a989ed0322 0x19343ae875b0cca 0x18b42a28e6b072e 0x18741e78d970b2a)) (q (w 0x260c2748da70c86 0x15fc735800510c2 0xa341af8485175e 0x21863fb854b13aa) (w 0x12464c8c915d9 0x361c46444c98992 0x15fc4ea88610992 0x1fdc735835f0a96))))) (q (q (q (q (w 0xd7e1af828d114a 0x1ee47108c0d0ef5 0x132653285ed108a 0x1fde765822b19ad) (w 0x2ea2430c08b1551 0x3adc76549838252 0x285e0e68dc91306 0xd7a518c5eb0dc1)) (q (w 0x175a50bc005142e 0xf6476585e910c2 0x4b42da85930a2e 0x370450a86430c82) (w 0x19a418b8b37064a 0xf0c16b82e1074a 0x73435e8983119a 0x23242f68f1c8a2f))) (q (q (w 0x15fc2a589d51b0e 0xc5c6e08a15025a 0xf0c16b82e1074a 0x285c28b81cd077e) (w 0xa342a5800506be 0x34ac096819886bf 0x23260e485188a2f 0xf0250ac09f11c9)) (q (w 0x263a50bc2d91e02 0x345a554c05f177a 0x112559c009045e 0x105606280cb082a) (w 0x21243de8b8d1139 0x168c5cb8e1695ef 0x22fc57b863b0c72 0x1c2c332893d0eaa)))) (q (q (q (w 0x154438887070e12 0xd942a58d8713aa 0x140e483b906d2 0xd7c1a1836b033a) (w 0x1d545128af6972f 0x1994383893d0e12 0x152c4ea85530e22 0x14145c6879e944b)) (q (w 0x2bdc5128d1b1e1a 0x1c24332893d0eaa 0x168c2a987110e0e 0x1794306860b08c2) (w 0x152c4ea8dbf0022 0x2fd450a81ee944b 0x36fc5cb812d144a 0xda41b583650686))) (q (q (w 0x7241af83b9033a 0x1322512c00517f2 0x2382606c54b1b0e 0x4b42648cd389d2) (w 0x140e48a25181a 0x2ab2512c35f06d6 0x4b46df89c70bca 0xda41b2828d172e)) (q (w 0xdac51280050772 0xa3451288a506be 0x26ae1d089aa944b 0x168419a8aa703dd) (w 0x361c3f8874b07c2 0x39f46e48bf90686 0x6523a5ce191bea 0x1d2c09682e502ca)))))))) (q (q (q (q (q (q (q (w 0xdac1b28dc91356 0x285c70b42e586d2 0x2bdc31d86390b46 0x199449e8755117e) (w 0x1c4438387090e16 0x152c6c389d50aa2 0x39ac512836906ca 0x1d2e1af834306d6)) (q (w 0x4b40ca8aa90331 0x152c172874a954f 0x28945fc8aa706be 0x14647834aa9800a) (w 0x2aa42648aad9b92 0x152c5fc8aa71b0e 0x28941af836b000a 0x17bc4428e788993))) (q (q (w 0xd940028dc91356 0xd7c2648a2506d2 0x19ac0cc474b8e96 0x2292335c12d1566) (w 0x2894264866b0e96 0xd7c1b48005051a 0xa1404c84148993 0x152c172892b0cd7)) (q (w 0x2f244c1835f06d2 0x13241708005039a 0x372475b8e5a8e97 0x35dc4954a259306) (w 0x2f24170874b144a 0x7341af836906d6 0x30823a5c0050992 0x1426481cd0246)))) (q (q (q (w 0x10542f68f12944b 0x3c1c045819700b6 0x1d2c0e68983144a 0x141b283690992) (w 0x94c20d400586be 0xd7e144844a84a7 0xae220dc0a91bb9 0x64c71842b9851a)) (q (w 0x112e1948d9e8327 0x1ea264c2db1e25 0x22146f6465f8cbe 0x28960e38eb68e97) (w 0x378a554c3db1815 0x81c69b4ab386ce 0x302e1018e44972f 0x271a3a7c5bb0e9d))) (q (q (w 0xf5c60a49c79b7e 0x305618e8dc0981b 0x2f0a5cfc573173d 0xf5468e4bc38ae6) (w 0x7ae0f589f899fb 0x303a4fcc36b1c79 0x27342534c0f87aa 0x14866df8520894f)) (q (w 0x2a720c9c0eb0325 0x7245cb4a9d83a2 0x30362088c0c972f 0x9ba330cdbf0cc1) (w 0x69449c426f837a 0x111c22086109273 0x4a409181f08c23 0x121e23584869a3b))))) (q (q (q (q (w 0xf1c4338c2b10b9 0x21cc7108a829a57 0x2e4a69bc79d1136 0x1d8a5c9cbb30062) (w 0x54c63b4bb38a66 0x35de2f68b8098ef 0x35f63b681c10f19 0x36026bbc3651aed)) (q (w 0x17ac43e4d8185b6 0x369e2f6887e9b3f 0x21f26e0c26b06fd 0x140e88ddd8bde) (w 0x1ecc689883c9bc3 0x220430f886b0392 0x744441800503a2 0x3ca43ba4de3800a))) (q (q (w 0x251c3d981d30f2a 0x21ac0ce883d092a 0x361c00288810c3e 0x146f187cf1106) (w 0x1f5c79488989bdb 0x2bb42f6879d0ef6 0x2bb427c8ea49c37 0x1f1a70dca651c36)) (q (w 0x38a63d18a011a26 0x272c3db8e130f35 0x167c23d8ad89c27 0x18d426985a307c2) (w 0x3cd434488bf12ce 0x344c3c04e31851a 0x38c40868e731c7b 0x38a430f85ef1c26)))) (q (q (q (w 0x173c2d04e299c36 0x11ec5468ad91c63 0xf842f788951c7f 0x1df43cf8089136a) (w 0x386c1468e290fb2 0x187c6898d709c37 0x386c27c87810f3e 0x14ec3aa8dfe9c37)) (q (w 0x20ec58c83970d0e 0x2c6670d87cd0f62 0x250c4cf875515ed 0x4340c68af78d0e) (w 0x1dfc3d088770112 0x75c0ec8b190fb6 0x2c666f1819d1bda 0x21f443f874f1a99))) (q (q (w 0x17bc2f682e90bb2 0x1d4c320872b18b2 0x1c0c49e861d0cca 0x275424a8c41128e) (w 0x22041b581c90f66 0x21fa6f1c005107a 0x17bc2f6887d178e 0xdac4e6828d1bc6)) (q (w 0x144358b19000a 0x378e0868ace978f 0x210c06bc53b01ad 0x1de43db87d51396) (w 0x37b62f786310652 0x2ec62d78bb106c1 0x386e1b589cd0fae 0x1dec42280d70f71)))))) (q (q (q (q (q (w 0x37b470d8bb119e6 0x273431883290bda 0x2c640ec81d706d6 0x369a06bcbc703a2) (w 0x1af43fb4b19800a 0x2ec62428bae8fef 0x37725e3ca250fe9 0x344c3d94ded800a)) (q (w 0xf0c13f8e691baa 0x20f4499861f077e 0x36c43a24e1b800a 0x2a0c3d9874d0e86) (w 0x37b470d834305ca 0x187c58c883d0f2a 0x14441886b1102 0x2d3c28d42e581ae))) (q (q (w 0x28826d8c5650a37 0x35c441d4e1b8252 0x13e471e8d709c53 0x2e343dc4e3d8c3e) (w 0x24f43aa8e45908a 0x1d0c3a285ed0cca 0x187c71e86390e9a 0x2fe45768aad14ca)) (q (w 0x97c1468bb10686 0x17b444c4aad81ae 0x1322556caad15db 0x28943fb44c98bda) (w 0x14ec3d54e3d874a 0x2a7c23e8db09cf3 0x2ab412f8e3d1baa 0xb941df83c304fe)))) (q (q (q (w 0x13241e04e3d81ae 0x17b43358b809d33 0x38f41b28e990766 0x35c55689831b02) (w 0x1d0c23d87308cd7 0x37d43f884f91506 0xb6473e8e4f1c2e 0xefc1e0834306ca)) (q (w 0x35c172866b1266 0x7bc2ce86e08e63 0x303c20b840b001e 0x248c23d8db107ae) (w 0x38641d28dc90bde 0x35c1e1827f1266 0x4a46e38914955b 0x2a7c23d8db09c7b))) (q (q (w 0x1cc45568dd51d33 0x2ab617280d70cd6 0x11ec28dc9cf0a35 0xb9433583b31246) (w 0xb96556873101ae 0x1582335c47b0ac5 0x1d8a398c53f1dc2 0x6846484aad834e)) (q (w 0x1f643be87bb0112 0x16ac570877a9923 0x2dfc37c852b0d1e 0x2114086815d1c66) (w 0x1f5c43988990f3a 0x146d385ed1136 0x2b443c14eb785ca 0x1f5c0cf87b895a3))))) (q (q (q (q (w 0x3b060cf8ace9d7f 0x2ab6568819f1559 0x2a0c3a1896d1c65 0x385c6fa8e4f021a) (w 0xb646cd8e7d0fe2 0xefc1e0834306ca 0x3adc06b893305ca 0x63c14c83829b37)) (q (w 0x57437c868f0cca 0x1e5441e810d1bf2 0x385e43587cf1b0e 0x1234170851b0ac9) (w 0x102c00589ae8a37 0x248c23d8db107ae 0x3a6428d89ab073e 0xa346cd83871c2e))) (q (q (w 0x35c49982e5000a 0x9344fc42e59d6e 0x446c8451b8406 0x36461d28d970016) (w 0xdac4e6870f1b69 0x2cdc59386410b2a 0x2ebc6c88317064a 0x9fc4e6828d1632)) (q (w 0xdac1e1851b119a 0x190258cc2e501ae 0xdac18b83250e9e 0x27e42d78dba8e9f) (w 0xf0c28d8b190e9e 0xa34172836b119a 0x2f4442e40d781ae 0x15945268ad285cb)))) (q (q (q (w 0x1d3e0a987b68a37 0x4ca4fcc2cb0041 0x35c4fc4a4d8322 0x2c6674f87ce93f3) (w 0x37e42aa84871e5d 0x229c45f89670e0e 0x2c643ec44878d12 0x1862243c487031a)) (q (w 0x3a5c3be4b198c3e 0x2c6444088991b23 0x1b14361892d0e6e 0x39cc19c82e906fe) (w 0xe1c03b84870206 0x17ac44b43399b0e 0x72419c84879136 0x20c12a83a503a6))) (q (q (w 0x8410e82ab054e 0xef41008203033a 0x75c1d2433986d2 0x80410180d70672) (w 0x12141b489f9077a 0x367c43f433986d2 0x2c661138dd093f3 0x21126cdc5eb1e59)) (q (w 0x366c44c87b91bce 0x27542a887090eaa 0x1e740868f2e9b3f 0x367c0e48d9b0fae) (w 0x27e403b8d87033a 0x20ec278883c9c2f 0x367e6cf80769d33 0x367e6cf84f100ed))))))) (q (q (q (q (q (q (w 0x20f475bcd0f0f65 0x367e6cf886b1102 0x34da70bce17090d 0x15443858d9b117e) (w 0x29326cdcd8713aa 0x38646518dc71ca6 0x26cc15382c50772 0x385c1138dd10ba2)) (q (w 0x293619c80d70042 0x16943a1896d182d 0x210c73984f90c3e 0x1e3441d8847108a) (w 0x384c43845a59092 0x20ee2f588950faa 0x1a1c4a1899f1de1 0x1f5c3dc8bad1c27))) (q (q (w 0x21cc3bd879d19e6 0x1e7a70bc83b1132 0x1692770c7811bce 0x75c2d2c4871c2e) (w 0x385e52681d903a2 0xcec6e380ed0265 0x26cc15383b91946 0x841138b190ba2)) (q (w 0x35c52681d11c2e 0x89c78f43398672 0x385e1808020949b 0x271c6df85e51a05) (w 0x844ca82d306ca 0x3bc606b8339147e 0x9f42e88dc30c19 0xa9c1558dbf1a06)))) (q (q (q (w 0x265411382d306ca 0x35c51f8ef10042 0x173466c4a3f8672 0x844c380d70042) (w 0x35c0108def01ae 0xaa42e6865299b3 0x31fc11281dd0136 0xe945058cd903ba)) (q (w 0x841db89c7050e 0x28fc1da8a1901ae 0x1cfc6814cd98672 0x36fc66c839f0742) (w 0x35c0108a4d076e 0x336619c8a3f076a 0x17041ea89cf1b6d 0x36fc6aa860f1b6f))) (q (q (w 0x192c29d88109b87 0x28646e148118c9e 0xb4c51f83b5149a 0x33640eb81d10042) (w 0x2e0219cc0d70672 0xe9c1b28df10bd6 0x367a1dac2c50596 0x121c51fc9f91cd6)) (q (w 0xd941df4a4d85a2 0x2c642bb8e19130a 0x293466cc2c50596 0x25c6af8d9a949b) (w 0x121c03b8a3f13f2 0xd0c13c8953146e 0x2a441e083c3074a 0x17ac3a54077949a))))) (q (q (q (q (w 0xefc3a5c39f1702 0xb141658077076a 0x2214681495399b2 0x2e0458c8a3f8bd6) (w 0xf0c1d083691b66 0x1dc4a98a910782 0x1de19c80d70042 0x2a454e8df71949)) (q (w 0x8466c83b51c7a 0x169419c807701ae 0x35c0108cd905a2 0xed41df874b0672) (w 0x8466c82c50596 0x37da1dac33901ae 0x3afc46545a58142 0x1e7404180a90fae))) (q (q (w 0x17ac51b889910e6 0x35c427c8ee08e97 0x17ac69b49539bfe 0x14ac4a98759117e) (w 0xe1c3a584e90ac2 0x28dc054883a8e97 0x1d2e1d2874b1126 0x20ee1b48a3f1701)) (q (w 0x20ec1d0874b090d 0x2a4406b802100ee 0xed41e183430782 0x174415340778672) (w 0xda403b8b19044e 0x35c01083b50786 0x2a4472e40778672 0xed6499802105a6)))) (q (q (q (w 0x84143827913ed 0xed410482d90782 0x1de06b833900ee 0x2e0206bc0ef0265) (w 0xefc16582c5073e 0xe844ba43398786 0x20ee75f879c8e97 0x36ea4a9c19f0f65)) (q (w 0x3b024bacd970482 0x1e6c3ea89cb104e 0x209e3db884303a2 0x209c43e88ad19e9) (w 0xe0a413c19d0f6e 0x27de15489cb84aa 0xa866a282a108b5 0x28fe42285eb1085))) (q (q (w 0x1a3c332892d104d 0x14ec326875d0eb6 0x22543db861f072e 0x116a413ca3f0bd6) (w 0xa7c4058d4512a2 0x38d459388ed0546 0x9fc12083a5062e 0x1dc1df83c31e3e)) (q (w 0x10bc3768420949b 0x149c025826904b6 0x199449e81730706 0x19343ae87530d06) (w 0xe5c2f7853b02a6 0x209c71088930f72 0x209e51f8a4d033a 0x336c19a8a5b10f9)))))) (q (q (q (q (q (w 0x251c29d82a70922 0x187c1cb825d0bce 0x210c3db8e7b0f36 0x15b41a18895110a) (w 0xcd452d887e949b 0x14ec153849119b6 0x179e12e85e7128e 0xd941d38df11499)) (q (w 0xb142f34a4d86d2 0x1ee43ce8b81072e 0x22644448e21108a 0x1dc4528a4d0bd6) (w 0x209c1b483650686 0x80c39f45e78ada 0xe8416283bc8e7f 0x293629885fc904f))) (q (q (w 0x17ac44a887d115a 0x39ea6b8c1d71a6f 0x25d41658d9b8bd6 0xefc1e183a1073e) (w 0x39ea6cfc5e71ae2 0xda445285eb0e96 0x179c6b88d9f06ca 0x6c0428b909ae3)) (q (w 0x2b8447c8b450c92 0x1264347893d0eaa 0x2b7438887070e12 0x1e74298815d0aa2) (w 0x21fc458877b0fae 0x6740eb81d30392 0x2b8642287fd1132 0xf0c19c839f12e9)))) (q (q (q (w 0x353a19ccae1077e 0x206c3a6825d0d1e 0x22c43eb80050c72 0x75c0e483b910fe) (w 0xd945c08343033a 0x1d2c452481b86d2 0xd941b48b811036 0x35c471088450672)) (q (w 0x8219cc4870bce 0x28464e45e78bda 0xee4651833b1b8e 0x2c642e889b3054e) (w 0xce42b585e7044e 0x224709818a9037 0x76467987d70ef6 0x84002887f03a2))) (q (q (w 0x25d642287b9033a 0x3dc3eb868711f1 0x14ec0a98e491b2e 0xa9c04189850772) (w 0x89c58c85d11366 0x222442287b912ea 0x1dc2b5881b1132 0xe0240dc19d0672)) (q (w 0x1eea4bac397029a 0x3d024c2c79f033e 0x38d4145880b1e86 0xe941158317182a) (w 0xf0c13f8bb11e3e 0x206c19c8077077e 0x2a9e5fc8aa695c3 0x167c387833514f9))))) (q (q (q (q (w 0x29f62bf83ef198e 0x21fc53e8a9f0b85 0xda401080050bda 0x206c19c807715c2) (w 0xa9c13c892a8b87 0x89c66c83c30782 0x170e19c881b0b86 0x142e181d71b4d)) (q (w 0x5944c7481b8042 0x2fe40968dc9032a 0x123c19a8d2e931f 0xf0453e859f191e) (w 0x11541d08d750812 0xa2c2e78e1914c2 0x15ac5d8836507de 0xce42e1881b131e))) (q (q (w 0xe7c264440980ee 0x242c6bb83bf0786 0x170c19c856b0812 0xc02204c81b0042) (w 0x3d02264c3690596 0x33641dc8ca30142 0x2c642e889b3054e 0xce403b82270992)) (q (w 0x67c3d043398812 0x13262748b708813 0x28722e1cde10041 0xe5c29d8e9b0d0a) (w 0x1de43db87d51086 0x75c0ce85ef112a 0x142e18ddd03b2 0xd9463e45c38042)))) (q (q (q (w 0x170455485488d0b 0x11ec54f85090ac6 0x37b419c89331246 0x206e01085c300ee) (w 0x263e1df839f1b75 0xd9453ec5ef1cf5 0x24cc40d89ab131e 0x170e19c80210b86)) (q (w 0x206e44b85ef103d 0x11ec4d245c38b86 0x2d8c4a349338106 0x20f444087b30c3e) (w 0x170c03b812d03a2 0x2aea4c7c021000a 0x12443ae8ad50d1e 0xe5c4ea8947143a))) (q (q (w 0x1f3c44087b30c3e 0x26960108005107a 0x379a554c3ef1c7d 0x7645544ae18a76) (w 0x170c03b898f134a 0x29824c7c19d0672 0x1fd440585d700c2 0x2b6409383350c02)) (q (w 0x32e4311822b0a3e 0xe7c70c406187de 0x17c02c80790306 0x2d5405584c1098a) (w 0x298424889ef16f6 0x15a42e78615129e 0x23e4343873500c2 0x21ec3ba861f0112))))))))) (q (q (q (q (q (q (q (q (w 0x72441e87cf1102 0x144c781d703a6 0x170c2b580770042 0x62a030c19d0672) (w 0x24cc424814d15ee 0x75c0e887bd0fb6 0x18440f80051106 0xce42e18077033a)) (q (w 0x26940cf879480c3 0x24aa03cc7cf0f66 0xf0c569860d0512 0x2f24170848b091a) (w 0x15ac03c8aa90513 0x1dc2e18061154e 0x26c203cc0050672 0xfbc23d8cc70a12))) (q (q (w 0x39a470c8bc51246 0x1403c89ab0d0a 0x170c030856b0afe 0x382203cc0770672) (w 0x2f9429583290512 0x14441889100ee 0x1a146fa42898672 0x1e43ed82891356)) (q (w 0x15ac0308aa70042 0x18619c80770b86 0x1e610183691241 0xb4c05485cb0551) (w 0x172c70182a88513 0xb4c03c89c70512 0xa246e1833900c2 0x1841698079138e)))) (q (q (q (w 0xda439f42898672 0x17947a28d028a3f 0x147c4e38dbf0512 0xa2619c806105a6) (w 0x271c1448af10769 0x184169828d0a3e 0x174465c42898672 0xb4c1448227054e)) (q (w 0x18603b833900c2 0x1d9203bcb79164d 0x2ab456887a30366 0xce66cd8b808513) (w 0x226c43984f110fd 0x147e74c8848876b 0x23e22b5c1af0a8d 0x3ab22e1ce9711a2))) (q (q (w 0x4343ce4601811a 0xaa413d84148d0b 0xc1c6a887c884f7 0x207e0e0876e9017) (w 0x248642a85eb10ad 0x1e32495c1c30f0d 0x1e6a499c8370386 0x71c623498f8bd6)) (q (w 0x116c14189d6934b 0x109405082a91a8a 0x28c437749c784c2 0xe3c2988bd69463) (w 0x28fc4908d370f3a 0x2f52553c0610a96 0x3d45fa4aa98a62 0xd743cf4aad8682))))) (q (q (q (q (w 0x2b4e04784ae95a3 0x2a6440fc81f0f1d 0x6dc3c74ad9833a 0x1132578c1650f5a) (w 0x138c03d444d8846 0x1e1a57bc4e909e2 0x5943c04b6381d6 0x149425486e896e3)) (q (w 0x22fc1bd44a98a4e 0xdee388870b0daa 0x15542ff85fb16d1 0x7fc1bb437b86f6) (w 0x1faa2fdcecb03fa 0x70c3c0492b9256 0x2bc65788165037a 0x27da5b4c1231325))) (q (q (w 0x27448349f78cca 0x2a9e553848696f3 0x3cc2471c06911c5 0x8403d8b7b89e2) (w 0x2ec614a87d49703 0x210c0108cbd025a 0x845c085ef10aa 0x32525c0c00d00c2)) (q (w 0x7840bf4bc586b6 0x116c51185d697ab 0x288e13084250142 0x2e06553856d1702) (w 0x1f6263ec5ef1085 0xe3c5544c8f91f2 0x210c44a8c958c3e 0x336601085ef10aa)))) (q (q (q (w 0x1b84093872f15ed 0x2dec03d8cd90bde 0x1cbe03080211702 0x1fac3f38c950dcd) (w 0x30ac2c2863496f7 0x1c1c385896d117e 0x211c30f85310aa2 0x185266cc4f11086)) (q (w 0x1c1c0ae875f1402 0x2c32679c55115ba 0x14c46794b0d883e 0x34b2679c4950b16) (w 0x2da46798c2b12da 0x1cbc66c84f116f6 0x33ce030807b1702 0x13c46798c9510a9))) (q (q (w 0x33ce030807b19b2 0x2d14327842d1011 0x1d54459811b11f2 0x1c243ec868f127a) (w 0x15445b487110e0e 0x21644008531071e 0x2dec0688cd919e6 0x2e04397807b09e2)) (q (w 0xd0c1f1472f80c2 0x22fc31a86390b02 0xf8e383870b0ebe 0x2026298861f0aa2) (w 0xf8a66cc843108e 0xf8e2a881270c3e 0x1d541f186ab10a9 0x49c66c85510e12)))))) (q (q (q (q (q (w 0x1e7a1f1c0610a62 0xe3c29886ab97ae 0x18466c83e310b2 0x1845c085fb024e) (w 0xe3c4f443e38e5e 0x1e3c298861f19e7 0x1e7c03083430a0a 0x3d471a8f0d0a0a)) (q (w 0x17ec09383e315ee 0xf8e5c080610e5e 0x2152397c5ef0041 0x34be0108d2d8bde) (w 0x1de2599c0f51665 0x27bc22a4d37856a 0xd6c13289049ae3 0x19941d683810706))) (q (q (w 0x15d431387110daa 0x14c45548551123e 0x21626bbcc29071e 0x3362404c8551012) (w 0x52c40483291aee 0x2e045bd80eb01a2 0x17ea404c3e300c2 0x14145b18af701e6)) (q (w 0xf8c0308b811012 0x202645d871087c7 0x22ee0e281c30ec1 0x24ac0ce8ad91532) (w 0x184405819d188e 0x2d8c6104a9987c6 0x1fac0e281c30026 0x1d8a56ccaf1033a)))) (q (q (q (w 0x34b40de81c50132 0x2b6407581630332 0x8403083e3033a 0xf8c030880b1532) (w 0x2b4e23f8ad295b3 0x1dba57bce5b0041 0x25c33b87ad0376 0x24ac07581630332)) (q (w 0x2a64405819d15e2 0xf8e56c83e300c2 0x2de42d246779036 0x206e1f187050cee) (w 0x206e40d8b690ced 0x21dc3298495184d 0x15b451187049257 0x19de1f18aa70cee))) (q (q (w 0x1c0447d80831255 0xd8a47dc15d0d1a 0x2b74138823709e6 0x304c630864f075a) (w 0x5740d8838f0a62 0x23ec369875b0fb6 0xca443b84951092 0x18442d881b0fb6)) (q (w 0xe021b1c3e3113a 0x1b4c36283ad16ea 0x1494264855090ef 0x21dc380892d0993) (w 0x21240ae838f0a62 0x1f6c0d88363024e 0x19dc030885b1036 0x72c0b3436387c6))))) (q (q (q (q (w 0x206e0e581988cef 0x29c247dca131959 0x12860048caf0942 0x3292495c0091725) (w 0x18c22e4a238152 0x2a6663481da94e3 0x2b6652e8d2914b5 0x2bc62bc857b0c11)) (q (w 0x32e2257c09f095d 0xfbc5d38c9703ea 0x1216515848496c7 0x18524f3c9e70c95) (w 0x52c51e4b7593c6 0x2dee2118a6e96f3 0x253c53685e314dd 0x2e06524850d16f6))) (q (q (w 0x2d8a225c44b1d45 0x1aa44a78b93884a 0x325e0dc8760984f 0x1d8a5d4c12b1751) (w 0x1e02657c1b5037e 0x7f46e84c97992e 0x7d466f81fd83de 0x187c4f44cd999be)) (q (w 0x18744f44d29873a 0x35de322863f0686 0x27325f5c3f117d5 0x366e105820506e6) (w 0x1bba6cfc1d10ac1 0xd1c1e04db3813e 0x2940cd43478786 0xc8a6e1c12b1b77)))) (q (q (q (w 0x32bc64b4323879a 0x32be5488374992f 0x139252bca571045 0x1d8a018c031005a) (w 0x14923b1c1ad0346 0x22cc37e8de182ba 0x1e5473a87ce9bcf 0x1c0443b4ded9e32)) (q (w 0xa761cf829c9bdf 0x1eb43c7819f0f91 0x37d60d487809be3 0x37fe63381cb1269) (w 0x380e745810b1155 0x22ec3ca81bf0ee9 0x382616e8d3a9177 0x18342dd85e51a0d))) (q (q (w 0x11043a84e138c1e 0x3204793876a8ea3 0x38fe5488e689c7b 0x111e220844714d9) (w 0x39a2724c2e11521 0x397670489ab053a 0x1d8258fc5bb163d 0x39d60d687618352)) (q (w 0x159274cc3f918cd 0x3b417d4e9b8912 0x3a8e160877885f7 0x320a543c57d150d) (w 0x2a82641c4410892 0x68c6fa4ead83ae 0x3afe4cf8b449beb 0x3a264278e890f9d))))))) (q (q (q (q (q (q (w 0x25940c44ec19016 0x122e16a848a92cb 0x213a1abc3570cad 0x3a6a40fc8bb103e) (w 0x1ac46f64e9b83b2 0x39bc1c04ee1833a 0x23d647a88569de3 0x1e8a77bcb070761)) (q (w 0x37c46fa8783036a 0x2f7669f8bdc9be3 0x20f2049c2290125 0x8a42d049339266) (w 0x42c3ce43f587ea 0x3c262638a869e03 0x1592785c1ab0f19 0x1d92244c489039e))) (q (q (w 0x1822788c7a30372 0x1d8c7884f138b76 0x2b8450f872a8ec7 0xe0450f8a1c95c3) (w 0x23b409381f0943f 0xba44fa4f118682 0x89c65183410686 0x3c5e086879e93eb)) (q (w 0x8278cc68f0311 0xaa401049c19382 0x3cb62dd89169e53 0x3cb2797c36f1885) (w 0x80c2dd8371170e 0xc9c22587c4970f 0x112e0e587ac864f 0x266a796c2d30041)))) (q (q (q (w 0x69c3b74f31872e 0x25a64b484d49e67 0x3cde3db83971085 0x2c9a79cc1d71355) (w 0xbc1184dbd9b7a 0x3cee4a08c40805f 0x3cf61b8836f1a05 0x2e261538b890551)) (q (w 0x3cfe0c488b31ce1 0x3d0e6a987510a91 0x24aa468c8d11221 0xc45b1492b805a) (w 0x3bbc1908e1e8063 0x140c36f4e1f9676 0xc841b944fd89fa 0x4ac09286e686e7))) (q (q (w 0x3d160e48ceb0332 0x30427a3c92f0aa9 0x385a7a4c8f91152 0x3a1c1d68343055e) (w 0x36243214e17875e 0x120c5494e8786ce 0x62a241ca9f1b6a 0x2a4e0a68cad1152)) (q (w 0x38d27a5c08f08b9 0x49c4e24f4d85f2 0x3d3e6c78874938b 0x31227a8cc13108d) (w 0x14143cf4c49825e 0x190c2dc8b769ea7 0x7840bd4b778c8a 0x3d5e160877c9eab))))) (q (q (q (q (w 0x1cfa32dc1050cb5 0x362475d4f598492 0x340994d8986ce 0x70c3cf4f5b800e) (w 0x2d641418ac69ebb 0x3d1e7a389de9ebf 0x6227b0c5e51a99 0x356082814301aa)) (q (w 0x1b9a7b1c1630dcd 0x1e7a048c0910116 0x3d96512877d0382 0x153c20f86a70e0d) (w 0x22544ed846108be 0x3b3473e454f8bd6 0x153c44e8f151e1e 0x52c3cf8bc91132))) (q (q (w 0x290473e454f832e 0x1a9e1d0839f02ee 0xb44520c5ed1039 0x14c4353854e9e1f) (w 0x1b9c0cb8027006a 0x3d7442c819d0122 0x3d943cf81c10efa 0x9c0758c38804f)) (q (w 0x9e3cf81c10efa 0x9c3dd81b70f3d 0x1f640d5879e804f 0x2440cc4027804e) (w 0x1df43dd819502c6 0x6ac0e081b70fb2 0x9e0ce80270f3e 0x2462b08e9b18cd)))) (q (q (q (w 0x12342a7c6610ac5 0x5e41e046a785c2 0x158c20c8f0f019e 0x29bc35388991b62) (w 0x2d9c0ce809114ee 0x11f444680271102 0x82048c0271102 0x102c2f680cf98e2)) (q (w 0x674446856318ce 0x69c3ec80271102 0x5e63cf80910efa 0x39b469f839f1bd5) (w 0x2a7448a84c5026e 0x11bc4ad80611e8a 0x843a588170152 0x9c440819d0bda))) (q (q (w 0x2443be81a70fb2 0x22340bc88a10f3e 0x5e4335889882f3 0x10660ce80271102) (w 0x1b9a335c2dd0cc1 0x39f45cb83eb15ca 0x155c633840b0cd6 0x5e444c89ab0832)) (q (w 0x9c440819d111a 0x2443be81a70fb2 0x35e403040918f3e 0x106666e856082f3) (w 0x22040ce888d0122 0x322c66c4091804e 0x1842f58895158a 0x115a2abc5f3111a)))))) (q (q (q (q (q (w 0x155c53b843b0892 0x16ac54e8915169e 0x223404c847d1d8e 0x1f640138881033a) (w 0x1eec0d9877d130a 0x146a224c79f0122 0x15943358e7d050a 0x123417f8bc91522)) (q (w 0x1df4224889905c2 0x1eec4c281b30fb2 0x22040ce879f0122 0x346e74091804e) (w 0x3ac69f86e68893 0x22040ce89031d56 0x1df40d487d9004e 0x2164157879f037e))) (q (q (w 0x19846ff44578122 0xadc44c848d05fe 0x22341578457103a 0x9c44081a90fb2) (w 0x6d43dd81bf0efa 0xade04888590f3e 0x34f4244840b15c5 0x2204446853f18ce)) (q (w 0x1df40d487d9004e 0x1e7c0da87bb037e 0x2bb222bc09110b2 0x6a43ec845705fe) (w 0x6fc3be80271102 0x146e04888590f3e 0x9541c78a131219 0x20cc019834b055a)))) (q (q (q (w 0x3764423814b0dce 0x25c4818eab01d6 0x67415b851b0042 0x6a43ec81bf0efa) (w 0x220404888590f3e 0x122463342b7804e 0x5940be44898ac2 0x34f426282b700e6)) (q (w 0x1eec24484570ac6 0x6fc0da87d90efa 0x24442c879f0352 0x22340ce80271102) (w 0x1ce085879e804f 0x7ca048c5310a45 0x4343c742b78142 0x146e0d3878e88af))) (q (q (w 0x216a2abc12f0fd5 0x25bc541466b87c6 0x112a353ce330c3e 0x112e298884f0a76) (w 0x2616379899f0a45 0x1faa509c2270b41 0x63a562c12b024a 0xbc46714c8b92d2)) (q (w 0x34f624a852899bb 0x292a37ec6fd0a51 0x2c6f44d798406 0x1d5e3ab800f801e) (w 0x116c064805d06bd 0xd7e53481da8193 0x291a6e7c34b0f39 0x11dc4f783df16b2))))) (q (q (q (q (w 0xabc4c38a4e9bd3 0x3a6e17888449bff 0x208a787c2ad0041 0xe0a7a2c78f0222) (w 0x295a139c27304d6 0xbc45144a57960e 0x3d9607587ea9ebb 0x183a7b3c2f10661)) (q (w 0x1bf447c4f698b72 0x12542924f6b82ba 0x39ac45d884e9edb 0x240948bf49edf) (w 0x42c0d489609ee3 0x380e0d48e029ee7 0x1bb621086ed04b5 0x14a413380550856))) (q (q (w 0x1c041c283811bc2 0x186c39d87390cca 0x9747504f7582ba 0x3dde0d48aae9d43) (w 0x1e4a7bcc47f0c19 0x3dee32f87b1036e 0xc94551805b0905 0xdac35e894b124e)) (q (w 0x21ac0308983119a 0x197c50287cd1ef6 0x1ec0ce886f0226 0x44c46680608907) (w 0x1e4c0ce81bf109a 0x371a32fc4830ee6 0x66432f8edd06d2 0x1ec43e6811317fa)))) (q (q (q (w 0x6fc0d981a7109a 0x1dcc0ce80070f26 0x146449343698906 0x1e4c0d987b11b92) (w 0x6741b484830ee6 0xda477387cc86d3 0xda608984830ee6 0x376a241c5b30c1d)) (q (w 0x2c0c795465f863a 0x18fc1b986448ee7 0x18fe10f82aa86e7 0xbe154802f054d) (w 0x2d4a3c9c5330a4d 0x8ec5d1486f8452 0xabc2d188c48477 0x3442462c60d0c12))) (q (q (w 0x18cc660492786a6 0x1aec08e8cef1c96 0x1bfc39b89670e06 0x1d0c5654633892a) (w 0x29bc524494b8d96 0x15544be8c16940b 0x17ac4174aa389e6 0xe3447d4b039062)) (q (w 0x1e4e0a9879291f7 0x5c136830f13f5 0xec406a81430472 0xd5a00bc18d028e) (w 0xebc1d682bb057a 0x8e6205898081ab 0x1592136c45b08ba 0x116c22e85630472)))))))) (q (q (q (q (q (q (q (w 0xd5e1c38ee2861f 0x90c05b80250085 0x191420e859f08ba 0x14542da83e90aca) (w 0x5e00b83ac804b 0x364c156808d05cd 0x2de45583ac8087 0x1bba20ec1a90f39)) (q (w 0x2cc2455c127025e 0x12544c24b31892a 0xd3441b49859856 0x2bac4194ba39092) (w 0x9c3a34aeb8fb2 0x21125fec8330fb2 0xc1c4274ddb82ba 0x280e50188829dbb))) (q (q (w 0x392a771c94512e9 0x3612773c4d312c6 0x2b6e0548adb00ca 0x2f8456d89070b49) (w 0x2b6e10180a906ce 0x2a47bdc5d508b5 0x3dfe2ea845e9efb 0x3df430382ab1b46)) (q (w 0x368c6384f7d8152 0x2b6c7be82ad1b0a 0x361610180a90b5e 0x1e3442381111545) (w 0x10442474f7d907a 0x16fe20b85be8823 0x3e066a486410406 0x37a27c1c34b0f3d)))) (q (q (q (w 0x2c345ef4f858bc6 0x21d2586c15d156a 0x40c0418f8791ca 0x3e2e1c481fa9f13) (w 0x2234081811d1f0d 0x1ce03981889f1b 0x1df2741ce830f3d 0xb7473e44338866)) (q (w 0x89c4194f8f85b2 0x334e0818cd29f23 0x3e4e1a5810b1385 0x1e7a5fec0a917f9) (w 0x22843304f95827e 0x21f40d5879a8cc3 0x3b727ccc7d51f2f 0x24ec2274f9b8352))) (q (q (w 0x754506493b875e 0x2132506cc6716ce 0x27427cec859182e 0x21fa7cfc45d0aba) (w 0x3b5c1d74fa18826 0x38b43214fa390ae 0x3e9e29887ce9f4b 0xfda7d4c42514c1)) (q (w 0xb4c6df4fab89b6 0x3ebe2f588889f5b 0x379a544c2271511 0x3bc27d8c4950a62) (w 0x1ecc3e78de3128a 0x21ae41e879510d6 0x378e0ce8e491bd9 0x134a724c2d10785))))) (q (q (q (q (w 0x3ed62798fb38222 0x2a449280eb0331 0x3ee66d1860e9f6f 0x4b46ec8a890b49) (w 0x130c4734fbb8152 0x2b6c0bc864119d2 0x2f8400389cd0152 0x24927dec06106d6)) (q (w 0x3efe0e682d10892 0x33b2717ce2f1f3d 0x38bc0bc8a810272 0xcc11382a305a2) (w 0x328c2534fc180c2 0x1841b5833f067a 0x372c1928d489f87 0xdac18083bd1e3e))) (q (q (w 0x4b47de4fc580c2 0x5e467488e69f7b 0x1841b589cd19da 0x3f1c71a8fc09f8f) (w 0xc9431588cd1f7a 0x372c14f82a31a92 0x27340198337044e 0x38026a4c06106d6)) (q (w 0x7c471788e303a2 0xab47cf803507de 0x372c01682b69b97 0xc6c3208f81082e) (w 0x365c07688cd1d0e 0xdac6a48d6f1e3e 0x3f0c7e282d100c2 0x117c21c845c856f)))) (q (q (q (w 0x19042ca8f9e8873 0x3526030836b16be 0x22644228d13134d 0x2d544d3c5ed0f72) (w 0x123c25e81d71a27 0x165422e843907be 0x187452581790b6a 0x9fc16b88cd1a92)) (q (w 0x1dc120857f1c3a 0x84030836b139a 0x344a16bc3370066 0x187421c83df097a) (w 0x5e45af85b50b2a 0xe842bf8021139a 0x5e6030836b077a 0x764289862f1a91))) (q (q (w 0x38740bc85e710fe 0x8400289cd0446 0xdac16b83c30066 0x91c721417980c2) (w 0x1841b58179164e 0x35245d74179866e 0x80c030836b079e 0x16ac1368ec6848f)) (q (w 0x17b443f81d908fa 0x5e4101822f048e 0x14030836b139a 0x2d520bcc0330042) (w 0x3e947ad894f1ab2 0x340318da71c5a 0x88c5d781910156 0x2294019836b139a)))))) (q (q (q (q (q (w 0x2332123c021000a 0x369a16bcbef0172 0x18be00283cf83b2 0x11544c085631b4d) (w 0x16543178a910176 0xc9432f8b5f082e 0xdac4e68203045e 0xb5c0198021000a)) (q (w 0x2ee0308179048e 0x36041e1827f1c39 0x91c16b80bb0c5e 0xdac4e6803302f2) (w 0x233205dc02100c2 0x141e7836b1e3e 0x3b8c567417980c2 0x371c01a88e6848f))) (q (q (w 0x27245af8fa50a26 0x2fbc7828d9685af 0x2ec0bc806106d6 0x273416b41798042) (w 0xb5e076806106d6 0x1841b58f1f02f1 0x143c6c540bb8176 0x9045d7417980c2)) (q (w 0x17b442243cf8786 0x2d7c30e89a68c5f 0xf3c4d781d70aba 0x8ac2bf81790042) (w 0xcf425381010b2a 0x1841b580bb067e 0x11f45a789b082f3 0x7440bc455d83b2)))) (q (q (q (w 0x16d42ca855d079e 0xcfc4e684a70202 0x1841b580bb067a 0x4060e68c208177) (w 0x8400280bb1b4d 0x12546f340bb856e 0x6447d5845c82f3 0x2cdc1df42b79ee2)) (q (w 0xb64661436586ca 0x37721b2c3650786 0x2fbc30382b705ae 0x16e41b28d95166e) (w 0x272475d8b5f0c82 0xdac6b7833f01da 0x2ec03080050c62 0x3aec303840e800b))) (q (q (w 0xcdc17c831b1566 0x136c4d742b786d6 0x27bc76584af0266 0x116a16bc36b139a) (w 0x3409180ab0b92 0x18ac4f78b5905ae 0x1dc01983611d76 0x273417082b7067a)) (q (w 0x3aec593407786d6 0x1dc5f78317064a 0x371470e407786d6 0xade19e8b270066) (w 0xadc6618dc51b79 0xdac4e6863117de 0xadc16c8ac2856f 0x18403b836b139a))))) (q (q (q (q (w 0x1605d8021000a 0x1de1178df31679 0x1415bcb8700c1 0x184c22740058176) (w 0x1d541c082d79bc2 0x5743438943133e 0x18218bc53111f2 0x26c22e433786d6)) (q (w 0x3eac6aa81dd06c3 0xcf42dc8adb16be 0x197c192839f044a 0xf0c4ca8b371416) (w 0x18416983370602 0xa1c4c38d5680c3 0x184681882704f2 0xcdc1e189951b7e))) (q (q (w 0x36da030c2b705a6 0x38ec6df85e31b6a 0x340c192847b0c1a 0x75c306828700f2) (w 0xf0c180806108f6 0xb4c6df8337132a 0x1c8a002c0bb000a 0x393451040618b2a)) (q (w 0x1c3b788fd0382 0xc1c7484079833a 0xade27885508177 0x63a110c22100ed) (w 0x1dba183c6f90d1e 0x1d8c3d687c90342 0x9623a80248343 0x2692192c3d719f9)))) (q (q (q (w 0x2dc4726433782c6 0xdae0d48f9286cb 0x29b21e7cdbf0cc1 0x15f4602440f95e2) (w 0x136e23d8b80894f 0x2f9a223c3d3088d 0x3d427141e983d2 0x15760d18a9281eb)) (q (w 0x122211dc5710475 0x15f45404489838e 0x9ee100827a8ae3 0x2f2a254c5750951) (w 0x26422d45958752 0x164c2eb45b988fa 0xf8e31883e28b27 0x111a1ebc3d7181d))) (q (q (w 0x3b407a444787b6 0x9ee163827a81db 0x82290c5af0a41 0x13c46884661930e) (w 0x1d8e51687c48e47 0x3b7a2c4c58907c9 0x110c22d48cd855e 0x75c2b044439146)) (q (w 0xb1451b83c0934b 0xa141438ef2934f 0x26be24a8c40850b 0x1f643be8bad0f3d) (w 0x18620680609417 0xace1598c610d25 0x10366af89530f29 0x37c2349c7fb0a49))))))) (q (q (q (q (w 0x21220bfc19d02fe 0x34423fdc78d06ba 0x31443e449538a0a 0x34ec4054a2d8f8e) (w 0x34ec744480b833a 0xba405c19d1016 0x39c40c54a4b84ba 0x9045974a6d91f2)) (q (w 0x2a4e08589649503 0x208256dc7630fb5 0x242c6f64b2f9746 0x2d7e1a68c10967b) (w 0x1f243eb82c10ec9 0x1eaa516ca2d16e3 0x260a5c0c38f073a 0xe3c57e4ba3838e))) (q (q (w 0x1c7634f871c95fb 0x3a7a38dc6990e35 0x213c7608baf89e6 0x43714bcb8f1e) (w 0x135427b86e907a2 0x267c4b38529182e 0x1a1c34485350a6e 0x60ae88b31bce)) (q (w 0x37243608ceb0fd5 0x16e46708ec687a3 0x238a360ca9f08fa 0x235c2a94be788f6) (w 0xcc2ea82ac91af 0x3edc5458ae50fd6 0x3cc25f7c0a90332 0x1eb4107885905e2)))) (q (w 0x1fac0b28b61106e 0x3eec4118bef006a 0x40c0cb814b1f6e 0x13525f7c0a90332) (w 0xf42602c33112c6 0x1eb447e819d00f2 0x1e6427876f0376 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,156546838469034337587949079568789551652886),(2,1581239),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(16,1425454),(18,136904701649097),(19,933921),(21,7674741838959682371724),(23,8486322025807343861928),(24,1040450275607961738),(32,14564114486),(33,594269253753459172555980325003),(35,13288743051),(41,703177750375228977241928114187),(43,126033247002113479417102347),(48,131957033328807),(54,16616688715103144019930474951534026758),(56,824241204979949703),(57,10552051050758101262362),(58,8892371089404491858087),(59,1035942275182821543),(60,8265006136765312401441),(61,14362869846),(72,190222021836874),(73,1040428282691068039),(91,19647258430245742634549270),(93,123158187483167),(100,71636529450420747830935688),(103,114362498146350),(106,7870367244415686452791706793541649),(107,963886329338454150),(108,7159938205905474400056364501303325),(112,52174511276858908223245567086349860904),(118,118761685672083),(122,972895729025728659),(123,8458230325794783707760594209972250),(128,106113543618705),(137,14362787926),(144,118477903405421912725274630),(154,117659959279767),(156,16711868617),(157,1085497268072161446),(160,1116992769656299574),(162,9187505488733838901446),(170,117570471193471488694116358),(172,16616688732437931716369072554770653190),(175,14942159969718018203654),(186,8302007727251003113627),(188,34760011906675756652290070),(191,66498004475292510776885281),(192,12618009843415447429145),(201,85222285762590),(208,864778000343892001),(242,80273610948643),(244,30225064158939170161885194),(245,2028404386284037923462673126735878),(246,3579064699505609007121),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(253,14905419600110310195234),(254,74962256293718157952106630),(255,99515601338502),(262,23757373539),(269,10847144907794660253719),(272,8486439123245879058567),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(284,1026942225639628999),(285,277330306866150144393750085666),(286,2129900615736198756450881027457048),(287,124523196595302106745061384),(291,2176940998273362272278),(297,15637487750),(300,299616552599018869327990562838),(301,1342097980676988938),(303,16108011567),(305,95669055742090),(310,1026942225639669902),(311,436897546729095197),(313,1414190210337841178),(315,1026919682966642856),(317,6457139636504540332166),(322,72845455328593169156931729),(324,86871888756769),(325,1117024664487215319),(330,292766414526480415),(334,1121502422235349149),(336,8707899145067970306223),(345,545876061361603767883299561442296241340448),(347,12987052816778924843040),(348,1080969473349263407),(353,2271877479334687806636249575604240),(363,7708172338655016640885229135224863),(367,132506654679185),(370,188030850195478),(378,1414215499172503594),(379,11289920813158069854226),(381,12416606359),(382,12081062034),(383,1085491220019667089),(384,1040432681274704047),(385,936857586359476391),(387,1544751716363321358),(389,1116992769119412278),(391,1026944424058552462),(392,63140763971218915807341201539184787522),(395,34760196252519303808802830),(401,3763581666092763922438),(402,1121528813467541680),(403,117659959279639),(409,127008022642834),(411,824246153520504977),(412,1080990366487117992),(419,9150454355355390705820),(427,57123921881760154756759566),(431,62871595969353842271944848),(432,114362498277521),(433,9150620989089882620001),(434,6752224488540732620824),(436,14362001441),(437,2398324453952106733582),(441,9187523502581048852648),(445,36574175444400737622622240),(446,132506721984657),(469,16926990841650492131713038),(474,9150666047630171045977),(482,8892199941622528737425),(487,132505983983792),(491,123708548309127),(497,1035928528602734689),(498,1468229558448218118),(501,132504641331335),(502,127008090284233),(506,1040455773166362759),(509,1080982122029228206),(515,128452205653182433972502536),(516,1116958680500396061),(518,1008893188418838559),(519,9150670557827942711496),(520,8855446081008154804368),(521,1080981565830078553),(522,53198934889708114599313542),(524,1026944424595423389),(525,96217066496030),(526,1080925487582421023),(528,181424519471114),(537,7121289985399637032976),(540,13758939278),(542,1121528813870309581),(545,1067478470241108110),(547,1117025214175879373),(548,96768768565387),(549,864779649812242496),(550,1062970472298815628),(551,208914994700348),(555,864738961506164759),(571,136905372827849),(576,75264524628598619060306077),(577,1085494517749383337),(578,127008761110697),(579,136355549855864),(580,8412728726285641293969),(581,1085494517279613073),(592,14429634695),(595,136904768725208),(596,104576400349151623639154698),(599,13959946379),(600,284757040223102351170800468000),(603,3579028655864109285398),(612,871614367673079923924296531994),(619,1026940026482221198),(621,9150670553429560754391),(638,123314123386405014953541657),(651,7932924198398517723281),(652,87971601817739),(653,864726315042070545),(654,74960116241692341310070841),(655,1117015867252219962),(656,1121528813870055600),(674,117654254460986),(675,12987016787981636993041),(679,8892344072755133939872),(683,64986847178252377344000064),(686,19647221500728248306376718),(693,12987016787981636984849),(694,1884387),(696,9187559539076260069576),(702,16711983320),(708,12027750053606685204486),(713,8707912668511236079783),(714,34711779049106740402409148945229455849622413369378),(722,126458199924875),(725,123709823656081),(726,13282160193960348811304),(732,123708615418001),(734,1117024664621465768),(735,1080992019110371496),(736,1117020816129196200),(737,34155733338193546119880718),(752,1639371844329504812),(755,1425521),(756,131957301805228),(760,4464580493531178008608),(765,9150449852303505703046),(766,4464630041923776381016),(768,96768768483467),(776,1085495068377850032),(780,1666395641519726642),(785,127558852821207),(788,1035914782559445025),(790,963856088674541596),(791,16106602543),(793,104878779481596708480540703),(798,131957033476281),(799,1040428282691264654),(808,14351864145614343323654),(809,1035945575596540038),(810,14499438098204019736582),(811,14315123789751604543522),(812,14942159955973048975366),(813,1012654900665982928595003195398),(814,15089887040847405711394),(815,136904768463029),(816,96768433053742),(817,1932097572630560800),(818,3547451),(819,486439342794424380),(820,783720904639381663),(821,74961887183172657987985472),(822,3481873),(824,3252501),(826,3350805),(827,8301760000130882355338),(828,3449113),(829,3514649),(830,3547417),(831,3416349),(832,3514653),(833,3547421),(834,1080925489058799639),(838,3514655),(839,3547423),(840,14647165183078376472610),(841,3394570222326268510222),(842,215511796072494),(843,3187043),(844,3187015),(845,788217906391629963),(847,3219811),(850,3350827),(851,4464630027627373207574),(852,118761685909639),(853,4464625529527720222780),(854,3252531),(855,1040449723436286099),(856,869298093920878737),(857,3383607),(859,136905573990457),(861,3547447),(862,828762947488833683),(863,3383611),(864,8412728695499315708049),(867,208923114831932),(868,80273610948675),(874,3547457),(875,3318097),(876,3579028670707583410198),(877,14942313105852063088706),(878,711649014735487006),(879,15052993570294320398402),(880,1035908187906162790),(881,1765467133854670854),(882,100067235995702),(883,80273610948722),(884,3689727158897085054986),(886,2804242894467625213962),(887,1080944184179867760),(888,190221014786077),(890,34760196396650438494257174),(891,3514711),(893,2842945),(894,157785422118938),(896,3514715),(898,1116972981198831736),(902,3984933619668022165536),(903,123708817064096),(905,72846340947973834312122568),(906,284744042757759830836367278102),(909,2957639),(910,2957667),(911,13318999627365622546498),(913,36574286124867380379582496),(914,1085463728873414798),(915,1819515829424324652),(917,172627285393437),(918,1026919683100868776),(919,1425511),(920,8301994203254759858316),(921,3121523),(922,3416435),(923,3449203),(926,13758505102),(927,101167352111273),(928,11806208973589243494429),(931,10551929453568162258958),(932,284754017539487811691310432281),(933,869290946961080477),(935,1035913683047768091),(936,132505983885488),(938,3416445),(939,8892357563210836279438),(943,3383667),(944,648554082684100624),(945,7084369466306188484638),(947,2454431560583041301546289728946210),(948,13960323214),(953,4280131067192860672032),(963,80273610948632),(969,1558298802350678045),(992,13872496542763148582935),(993,126455515430942),(1006,15237947416834676031575),(1007,4243165516503265624090),(1009,819735405792378934),(1011,80273610948666),(1013,864771402066083904),(1014,1950094376806252576),(1015,968365739173101703),(1016,963869287847886934),(1018,1008886590141939808),(1019,8523224525001301680266),(1021,136343804395577),(1023,4464634531228745654297),(1025,15089887047995372142626),(1027,59378594439197),(1028,1589867979603378208),(1029,9187487451792253632545),(1032,1711453628428812348),(1033,127008761110663),(1034,111612242813070),(1035,1121521666642092241),(1036,9530122315),(1037,1013397337870090382),(1039,123158188392481),(1043,869295894897729693),(1053,1080950782457413665),(1072,914318695957930123),(1077,554661820961073487430327615520),(1079,127005338452103),(1083,1059731987518848873676346228762),(1103,126453434687504),(1104,125359158403281),(1105,13557637262),(1106,16108011694),(1107,3383583),(1108,2629919),(1109,8855405529915917942896),(1110,1117019166458298457),(1111,11437373169657520209951),(1112,1117024664016519257),(1113,1288061931168718870),(1114,14497276105),(1115,13960323270),(1116,13758750865),(1117,123154966519841),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,1445722008624889912),(1122,596758433233301089616807788576),(1123,123151745015835),(1124,106113543676043),(1125,34759864332708323501744142),(1126,96218407903247),(1127,126450682552347),(1128,13023838195441448722446),(1129,9187505493131415617696),(1130,1418687215110324256),(1131,240188175866964210011030683674),(1132,8855473062466563088465),(1133,8855148803293056737310),(1134,123159664599129),(1135,100617260548153),(1136,127008090284182),(1137,13960044683),(1138,1040456872677785742),(1139,1026940026280788110),(1140,125358554357905),(1141,1035894441594331193),(1142,968374537145409671),(1143,1080949679992873053),(1144,720663362090983566),(1145,10551929455768729026591),(1146,8855301932278463569979),(1147,101167351095319),(1148,1288061931168718862),(1149,19647221500734295620403217),(1150,1008911880251637793),(1151,896295497529737232),(1152,123708346867854),(1153,1013406134097330321),(1154,282280554095039643588122443794),(1155,968374535870169230),(1156,11437526296992653131814),(1157,106114483200145),(1158,1441187618846343216),(1159,13423141001),(1160,10551974489564368805902),(1161,2629947),(1162,1013416029701980302),(1163,1121523865061171369),(1164,132506990739681),(1165,1044962122311065775),(1166,19647258394216945615552526),(1167,36574249231379233027620896),(1168,131956831944768),(1169,132506252411040),(1170,96218006151322),(1171,299616551934913580619228512281),(1172,819742552952848430),(1173,14429577351),(1174,3514721),(1175,2892097),(1176,1445708812874547232),(1177,123158187687969),(1178,1085491219751575712),(1179,3449143),(1180,436893146400661518),(1181,4280081510002625740832),(1182,3383643),(1183,194069976989770),(1184,2842939),(1185,3416379),(1186,2580767),(1187,63777177821213),(1188,111063963394187),(1189,1020135437826175646525613670425),(1190,157787167096892),(1191,127008023118026),(1192,1080994216724144288),(1193,36574286124867378299011097),(1194,29319845722916825407553568),(1195,8264857497636577525856),(1196,1008893737302753326),(1197,125359426797777),(1198,36574249190831991095230496),(1199,2629943),(1200,19647073926779507122053142),(1201,2810167),(1202,16926990787607296603275286),(1203,3449175),(1204,1292580927314640918),(1205,26599578080260235488083990),(1206,3383639),(1207,3088727),(1208,1292563883072307222),(1209,1292563332980850710),(1210,1414162721943052317),(1211,12987034802380146712608),(1212,1040432131183337622),(1213,9150593984536427307062),(1214,2892119),(1215,9150593972441799458873),(1216,1026942225639629000),(1217,824246703410520199),(1218,4243165516503265656902),(1219,96768768688287),(1220,14315123807345938333762),(1221,1621353595046060072),(1222,8855301946026721869968),(1223,15435964440),(1224,788217356300238987),(1225,96217939001494),(1226,1085473625686343855),(1227,11437526291494759424041),(1228,806240551238287507),(1229,18136064257745605194104854),(1230,87420771901464),(1231,3416411),(1232,2842967),(1233,188572418850842),(1234,1013430876934512797),(1235,869290946961080462),(1236,1013422627845570719),(1237,1085473624679514269),(1238,1044962120432017583),(1239,12765664863547531157533),(1240,68917073707744515891708064),(1241,1040432130981970062),(1242,26599578080260235488075790),(1243,96723216019022081887223840),(1244,1035913683047817277),(1245,85769557909565),(1246,105558955417664),(1247,9187473962985214902432),(1248,1085491216865607726),(1249,19647110820264355939139598),(1250,972895731307700371),(1251,131956831805579),(1252,16443138194),(1253,1414224295265525786),(1254,16711983288),(1255,132505715417264),(1256,8855446081007416115342),(1257,13960298511),(1258,15033663581),(1259,131957301846188),(1260,1080987070167130256),(1261,127007552839815),(1262,136351858475181),(1263,11806208971939372072977),(1264,455617245211614288446318968863),(1265,3039553),(1266,7084382987553988771984),(1267,4280131049598526881824),(1268,4280058992004488953888),(1269,284754017539487811691310432278),(1270,13288718417),(1271,132506453704913),(1272,4464634542775094444088),(1273,896312544523829383),(1274,4685689757393953241241532473016346),(1275,130872714015405558066536474),(1276,131956832206944),(1277,2028404384168011861222355525255174),(1278,9187505493132287672477),(1279,13872496542762679066649),(1280,1116979576859156510),(1281,1117015859333177401),(1282,8892357587952868188364),(1283,114359343890567),(1284,1666398390298755122),(1285,10552249258075476385818),(1286,9187505493130878361745),(1287,8486322025257252348046),(1288,136343804387383),(1289,1040455772025577647),(1290,8523422700977024843915),(1291,1085495066498539680),(1292,1085473625417785500),(1293,132505581207753),(1294,1711434386572542012),(1295,36574249208843640758485018),(1296,87971601760391),(1297,788217355763269766),(1298,87421711687819),(1299,96216797241383),(1300,18136064262251954405949466),(1301,1040455771153162409),(1302,594269253126143733122208104478),(1303,13651108582383788974135),(1304,1080990364205138054),(1305,1008859097451667511),(1306,34759015656393339046199318),(1307,103915594293390),(1308,96218677321870),(1309,2804242887868810346502),(1310,11585073225236054728730),(1311,16108011578),(1312,11677876337),(1313,1121528813870399654),(1314,1085497268072218825),(1315,126458200195277),(1316,132506252443864),(1317,8486322025807343886504),(1318,544998784414523480),(1319,1080959577744744497),(1320,1085463728873529489),(1321,1396207697464320022),(1322,1589806406348177440),(1323,136352328237113),(1324,91819892490375),(1325,8412728725739308417174),(1326,123709488177302),(1327,8412728725738905755798),(1328,127008023068814),(1329,864776894657568827),(1330,136355548954671),(1331,8412710711340798935190),(1332,114362766712991),(1333,1085495067505270953),(1334,1288115257482665998),(1335,1026944424662982860),(1336,114362834010251),(1337,1013430876397363357),(1338,132506990682288),(1339,1121521666642092236),(1340,136352328261805),(1341,111063963263111),(1342,1035926881885814831),(1343,68916926151810173283926151),(1344,100617193595030),(1345,13872496542762007986201),(1346,13872496542212252172313),(1347,9187577558973267247304),(1348,1040432130981740683),(1349,111063963394207),(1350,132506252296390),(1351,8486326530506415587462),(1352,106115020226720),(1353,16926990787607296603275289),(1354,9150454358654328406176),(1355,136904768684244),(1356,4624946527939928283333805902905488),(1357,123709555318944),(1358,1013416029701955726),(1359,123708548317340),(1360,9187505493131415257245),(1361,34760196374128038619848726),(1362,963886330949066886),(1363,1117024664419754081),(1364,522470888994996256),(1365,1292581477406097430),(1366,116010759012502),(1367,10551929440923711389721),(1368,15235342503),(1369,1121523862846480534),(1370,3394534208372723671062),(1371,1013430876196315281),(1372,693282995252667918627511648273),(1373,1288112510515544095),(1374,1292566082363932698),(1375,1121520016703504534),(1376,1441187618644819997),(1377,1026919682631073959),(1378,7932964730244871307328),(1379,1121528813870252208),(1380,132505110650929),(1381,7626978365443625745080110658355225),(1382,29319698112917294823981070),(1383,10551803340134145040406),(1384,66528104423481),(1385,16174424203),(1386,127008023134358),(1387,190222021771290),(1388,8412728725738905321619),(1389,9150449851754554531870),(1390,3579082729849385910298),(1391,1562812850090295378),(1392,544998780790259741),(1393,114362498146449),(1394,108862389870731),(1395,16926990841650492131721238),(1396,29319698112917294823981078),(1397,450657931076007211322122174490),(1398,16107061295),(1399,1085494518957400233),(1400,16175112400),(1401,87971601793169),(1402,240186967199489069562191888409),(1403,1035923581605855366),(1404,1085481872359006368),(1405,87421510402187),(1406,3984911086825068953632),(1407,32644576212312191175950361),(1408,1085497268072161425),(1409,131956831862838),(1410,869298093987979421),(1411,136351656190009),(1412,26106183779),(1413,118761685926023),(1414,59845407153638047259811862),(1415,1035945575999684808),(1416,3039579),(1417,111060809007239),(1418,132506252296327),(1419,1544764912113598486),(1420,74962256293718160435437736),(1421,1026942225236975816),(1422,109413756493959),(1423,1121528812863414441),(1424,616567892894588977933727752392),(1425,1121520017039089872),(1426,123709823778905),(1427,8486331036855090659496),(1428,2332729673507802039258933757231136),(1429,10551929453568162258970),(1430,130307229155533),(1431,1116998272918437945),(1432,10588976097091951779865),(1433,116010826260627),(1434,1121528813870416097),(1435,103916131229862),(1436,127008761045127),(1437,1121530463808970968),(1438,8265010634868321919009),(1439,30831298194872739230449698),(1440,8486529218330855375048),(1441,80274080784430),(1442,1558296053571608607),(1443,74961665925842512922607766),(1444,1035947225669828810),(1445,36573843362462369485094944),(1446,106114683740217),(1447,123709354016928),(1448,132506990280809),(1449,96218677297287),(1450,127008090284242),(1451,173180866756668),(1452,1121528814205984976),(1453,1711429986982436924),(1454,36574286084320138514137113),(1455,11806461178467112640544),(1456,96218408804491),(1457,1040450275607920774),(1458,616566985867583820107105140768),(1459,123708816728209),(1460,824254949747802259),(1461,596758433233301074223644999712),(1462,12987052816778589241376),(1463,10470252679),(1464,8855301933380122583070),(1465,104883207119021259148984352),(1466,1445719259778662482),(1467,75264524628593670587252920),(1468,11585253399457786454071),(1469,1026944424662982859),(1470,7017998475369454239003046335037446),(1471,36574249208858482286215193),(1472,10469515325),(1473,127007150432391),(1474,157786093273114),(1475,136905372475561),(1476,8597218666330316988586),(1477,4280162592940008030282),(1478,14021083914121372983325),(1479,127558852468871),(1480,4021727996733640753158),(1481,1040450275608453254),(1482,792729753094414482),(1483,7121258451406152687760),(1484,136903694680181),(1485,36573216146123571549315086),(1486,14020647011079904788537),(1487,33853944717761840547381292),(1488,7707602885330361681725441530462274),(1489,824246153520488583),(1490,916178996508921049908308009042),(1491,127008090284179),(1492,968361891486376071),(1493,36574286079816538886766617),(1494,10551929440373620023313),(1495,4243188033947955306518),(1496,69519064258371369843417120),(1497,702640713217318928),(1498,1044962120431968425),(1499,1666456664415027250),(1500,136354476007629),(1501,11806353092076122865689),(1502,127008022683795),(1503,118761685942470),(1504,8486322025257252274310),(1505,33853944681719847509622818),(1506,11806461178465904492561),(1507,67705712670180088998838368),(1508,1085473625686147217),(1509,67706930159775507133497366),(1510,132506990485703),(1511,1085463728604979342),(1512,188022327369750),(1513,1085473625417687185),(1514,4543804502870635771214118203326608),(1515,4464548965583463874585),(1516,8486322025255373201542),(1517,127008761258150),(1518,8523368657782637453447),(1519,29319845686869884500394006),(1520,828762948495466634),(1521,8892357587952868163744),(1522,8892357587952868188320),(1523,132506252042379),(1524,1040450275608092807),(1525,118761685508231),(1526,4243192538101029683222),(1527,864787346461286464),(1528,3984933613069542883357),(1529,8560329705972183711912),(1530,100616455241874),(1531,1040432129304051847),(1532,127005875232903),(1533,66498779238543056822231180),(1534,86444911505497373790625806),(1535,100067437764751),(1536,1121521666105204940),(1537,1040450275608289415),(1538,26297162157928486757777430),(1539,9187564043226448634072),(1540,136905372664009),(1541,136904701386921),(1542,16711819465),(1544,1441187618846343200),(1545,1441187618846277664),(1546,103916131229846),(1547,1540294300385599510),(1548,1121528813869989969),(1549,16443408573),(1550,1121523315305275561),(1551,7084346957107501006992),(1552,87971601760401),(1553,1121520016703463627),(1554,132504708784326),(1555,127008090284240),(1556,3579064702804949336096),(1557,1540294300385599558),(1558,106115489988641),(1559,132506721845329),(1560,616566985867583820107105132576),(1561,10551803352778595885081),(1562,819742003734659211),(1563,1117024664621359281),(1564,87421711761553),(1565,1117015867454546120),(1566,972895731307503763),(1567,3394592767815082098710),(1568,1558296054108479517),(1569,1121515068766748853),(1570,116009685147786),(1571,824246703410593939),(1572,118761685704839),(1573,819708464468779062),(1574,8265082702908995412124),(1575,132505111232683),(1576,3579028674007930372128),(1577,819708462119526429),(1578,819690869933482013),(1579,869290946491195534),(1580,1711427238203187229),(1581,96768164479022),(1582,1026938922607952007),(1583,1441218405574549536),(1584,14020966698481915174944),(1585,117269494144196338226946082),(1586,2398342468351354470426),(1587,1026944424931295389),(1588,8412728726288929980573),(1589,11806208973589042167833),(1590,1121528812326486185),(1591,123709823385745),(1592,114362498277535),(1593,1666398390298886226),(1594,3579082729849386254368),(1595,3579064712150798041117),(1596,62871485063661584923639834),(1597,8855306450176104865846),(1598,15435513903),(1599,96768768655505),(1600,7121294492848293650486),(1601,8597178146578054250641),(1602,1049465169229701254),(1603,869295894964723857),(1604,1040437628540108969),(1605,26297162157915291007500302),(1606,544755278406032920444406988938),(1607,10552249241579110531086),(1608,10552249264674559639599),(1609,118211459817607),(1610,36574249231377032460853280),(1611,85771571175457),(1612,1008859096780365847),(1613,67707778714526292569571424),(1614,98416425255046),(1615,72846045570359781772984464),(1616,1026938924285812871),(1617,1040432681274695830),(1618,788210208669253766),(1619,8523413684433464967302),(1620,8523364123945299263635),(1621,1040449722161291411),(1622,11806208973588706598929),(1623,74960522092585459152912544),(1624,8265082650124920168495),(1625,968361891486474387),(1626,127008157278374),(1627,968361341193633816),(1628,127008761372838),(1629,8523413693779313803398),(1630,8486326528305781686406),(1631,1121523862913589427),(1632,13651113095329600725047),(1634,11437499272096421175334),(1635,15369691238),(1636,1085497817962438868),(1637,127558852731046),(1638,72845492235592665281167528),(1639,1080926589241925649),(1640,11806208973588639514641),(1641,127008022142999),(1642,11806208971389213605905),(1643,828762947891486858),(1644,74962256293708263219937418),(1645,36574249231379231148539929),(1646,284752505349182113926925770778),(1647,127007552954503),(1649,26296202859679909463449626),(1650,1049465171377447046),(1651,75264044999732556740493496),(1652,1035947225669755014),(1654,70428415458692594754764934),(1655,12617969311018801094687),(1656,98967590600762),(1657,4280058992004421845024),(1658,1585320401054203933),(1659,711622073411887134),(1660,11031450212346624032774),(1661,797233348962942992),(1663,8412584591307564245127),(1664,824254949143756935),(1665,8412526042313250930856),(1666,34760196378635488349913117),(1667,810742502202261534),(1668,864790096045736000),(1669,815247750492995727),(1670,544998782333837341),(1671,544998782669381661),(1672,36574286124867380446691360),(1674,101716571013289),(1675,824250002012627091),(1676,96218878623886),(1677,1116978476005138460),(1678,824252750724522122),(1679,8301958174457740894356),(1680,968370137823658119),(1681,7932924197847889428614),(1682,100059450695703),(1683,436897547869749274),(1684,36574249208846389336080413),(1685,188030850367555),(1686,126456722620463),(1687,126456723521600),(1688,79172958330896),(1689,1013428677642551452),(1690,6715263390865646919705),(1691,8486150848332190588975),(1692,14832705692),(1693,1121502421899878560),(1694,1558308698827866138),(1695,96768768532615),(1696,96218677321867),(1697,8892141388779454971934),(1698,129757808771242),(1699,4280058992004220321821),(1701,711635268088307742),(1702,1121528814205984944),(1703,86444690144583328991543327),(1704,86867928686625),(1705,8892357587952868196564),(1709,1117024664621359272),(1710,8855405544759794778142),(1711,86871888371745),(1712,1121523315976298665),(1713,131951998918686),(1714,47757034509309081146548254),(1715,752189109372567687),(1716,914317595573796894),(1717,123708615549073),(1718,106115221553185),(1720,1085492868750590150),(1721,118761685573767),(1722,1117024664621293736),(1723,75264192533088968766881824),(1724,16443449513),(1725,7305734908138730094727),(1726,79171347234849),(1727,136354474958935),(1729,126454440779806),(1730,9187564044322805768351),(1731,136354475982937),(1732,9187564043223428407462),(1734,203967192465468),(1735,123152953450583),(1736,12987156408917612568608),(1737,96768768655499),(1739,101167352152230),(1740,7121294485151041167390),(1741,136904567161014),(1742,9187347845151808798750),(1743,1013430876934512799),(1744,128104850071694),(1745,128106460790951),(1746,10551785325185745502233),(1747,131956428505135),(1748,136904567423190),(1749,7121262966551994310710),(1750,8412728728488557338784),(1751,8412728725739174199456),(1752,9150598488137800417440),(1753,8855153307995283177584),(1756,1121496924677357718),(1757,87421510402183),(1759,16175112368),(1760,11585046203638290464813),(1761,118208171556999),(1762,1121528813870096557),(1763,101167351849095),(1764,824246703410618515),(1766,7084252339176946802713),(1767,1080925487582617655),(1768,9150666051479267508390),(1769,788217906391654539),(1770,869295895300268189),(1771,6789226074074862731402),(1772,6752296548333794738314),(1773,131948911779867),(1774,126458870366255),(1775,114360954577031),(1776,1558296054108479519),(1777,8892339555959554949153),(1778,58337459954917691727519774),(1779,3394570237169742635030),(1780,9187564045975227646164),(1781,8412584591307564245134),(1782,123155906691105),(1783,859185701154617269142688104474),(1784,105563720744993),(1786,85766269313055),(1787,126458199654539),(1788,12618581870388051640342),(1789,1558308698827513885),(1790,869283249439785056),(1791,8855202854738076377137),(1793,2398346975798534291481),(1794,819742004003135622),(1795,1085473625417834557),(1796,1121528811319795872),(1797,7674638264414590042248),(1798,1666395641519816791),(1799,711635267551420446),(1800,8412728729038313152669),(1801,75264524538501884481355806),(1802,963879732268687506),(1803,96722588789153246367678496),(1804,124806650757288),(1805,100616052662407),(1807,1121528813870317779),(1808,131949516464240),(1809,10469916765),(1810,1116992770998689846),(1811,1117010367546597430),(1812,136353803870266),(1813,12987016787981905428497),(1816,127007217729702),(1817,12618117945200002408470),(1818,968375087236792467),(1819,1040432681274720431),(1820,1670901989926207548),(1821,132506722246832),(1822,72844901894741361357668368),(1823,67706967134359789363265632),(1824,126454441320478),(1825,136904768422068),(1826,114860719424551013466398832),(1827,9187577554575019221164),(1828,869295894897623185),(1829,11437499272096421175318),(1831,98967590600728),(1832,1026919682631098536),(1833,828762948898177171),(1834,75264524642109965081100456),(1835,3039519),(1836,1292596872448065586),(1837,1035908187906162735),(1838,75264524610566624271114336),(1839,52178486817342868605389232924977979442),(1840,864744460742484032),(1841,117651435413527),(1842,15435423768),(1843,15435972655),(1844,1008905284121591904),(1845,85771571437601),(1846,544755279439118145865691332752),(1847,86871888060443),(1849,117658347847703),(1850,79169199546399),(1851,810742502202146832),(1852,10469744698),(1853,1035926881885814886),(1854,98967590600818),(1855,132506721845393),(1856,11437373169657520111647),(1857,10552051052958668021789),(1858,869298093987979409),(1859,1121515066753458342),(1861,11806208974138932191257),(1862,94911671369464737698267180),(1863,1121523315305357481),(1865,710595718614070529746301829142),(1866,9187577550176570228920),(1867,1585329197751205905),(1868,1026944424930943049),(1869,1080927140004159539),(1870,1013416029702013070),(1871,4243188034501402165270),(1872,96218878451854),(1873,8486150854381987700785),(1874,16106512408),(1875,1558357077674909727),(1876,1040432130646196270),(1877,788217906391629969),(1878,9187505493131415527581),(1879,193520556703776),(1880,96768768688267),(1881,70126220951324129169359015),(1882,100617126535303),(1883,67705601827569014437240891),(1884,824255500577480846),(1885,1121530463808970936),(1886,824254950418817166),(1887,1878051627114913823),(1888,123158188507169),(1889,1540340481685913687),(1890,9150404794861318774800),(1891,123709554950289),(1892,8412728726285708402833),(1893,828762946549137542),(1894,1121502422235340957),(1895,96217938968603),(1896,1418650926796947470),(1897,1026944424864317652),(1898,6936682921528617173085),(1899,1080949679992610877),(1900,9187564041576979857568),(1901,1080949679992332315),(1902,1008911873942495263),(1904,8265010643115799986209),(1906,11584821018158558404634),(1907,284752808613717738307371589654),(1908,11843327642267988451354),(1909,777520038599202472565867233302),(1910,75264524642039038728429600),(1911,1121528813870317752),(1912,11585266932796656934962),(1914,15386444716750913626141),(1915,11807033199941621514272),(1916,10604470407),(1917,100059182260251),(1918,13651108582384124518455),(1919,1396207703839670327),(1920,1080925486911315991),(1921,10551803340134145040398),(1923,1080944184179867695),(1924,75264487744115471537578184),(1925,53330206531615),(1926,136345952133178),(1927,93469629595694),(1928,64986515114354248252702858),(1929,1121528814205796521),(1930,1121502421430018193),(1931,62678001508375),(1932,1950076232918056982),(1933,1035883995898519639),(1934,1080949679992872993),(1935,103916198355110),(1936,75264672184532411711291573),(1937,869295894763380881),(1938,34759864332723166975877142),(1939,1085473625686122641),(1940,96768432914478),(1941,193520556769312),(1942,132504104607790),(1943,1121515068766822581),(1944,17833685206364762413416470),(1945,7084198277837396107289),(1946,10552186154348875866134),(1947,126454307012669),(1948,1085491218207842461),(1949,1418684465659994141),(1950,75264044855604722401665196),(1951,1288115257482666006),(1952,1022435325195247754),(1953,72846193360507696974266524),(1954,864791189852258327),(1955,240186966941167111731060932625),(1956,2398342472748729884686),(1957,114362498031755),(1958,968375087236817043),(1959,123159664541785),(1960,1441214557283811360),(1961,66528104685657),(1962,4543735177018403161154422807068812),(1963,648581026087968817),(1964,100617193644201),(1965,117658348609675),(1966,34758831188952601950732314),(1967,1121528813870252205),(1968,1121528813869990061),(1969,5866771765802547855474),(1970,7084247865269100265536),(1971,11437499272096353927190),(1972,1121528812326690992),(1973,3025599326898532638734),(1974,1558308699163516954),(1975,1008911880117420065),(1976,100616455315591),(1977,2398324453952576544793),(1978,34760233245086644238139423),(1979,10551929459065653248025),(1980,132506990280849),(1981,13960044686),(1982,8264533202173818232864),(1983,13288956046),(1985,62676525326391),(1986,9187564041576241594573),(1987,8523422665241755795542),(1988,8523422645446787653647),(1989,1000285777286429109445917474850),(1990,8523035335876753481751),(1991,1085473625149415538),(1992,1040427732398129206),(1994,62678135939095),(1995,1035951066442899487),(1996,1035951070201561121),(1997,1008911871862104089),(1998,12618536822296612962326),(1999,8855414545362181030030),(2000,1080987070233444441),(2001,96722920871102612439957536),(2002,616567892340979451651708567686),(2003,123155906273310),(2004,127008022577291),(2006,132506520658095),(2007,16108003431),(2008,34760196374116493747806230),(2009,12617969311017995788313),(2010,12618009843414642122777),(2011,96218006151315),(2012,8892267501664119160999),(2013,100617059295383),(2015,869290946021433483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186c0ddc2e912f1 0xb9a1e8c5690ada 0x2a451c8d450506 0x97454082e68adb) (w 0x2a40cc80c30ada 0xdc0f8456d800a 0x2a44c382ab0892 0x28e607981668893)) (q (w 0x3cc0e589d9093d 0x11240618a39093f 0x28c401a8a2107e2 0xdc1568f7b01e6) (w 0x28e607980a91462 0x16945e0812d0ad9 0x1c03284af084a 0x3cc05484491472))) (q (q (w 0x3e7c272849e8893 0x128a24fc199038e 0x28c40b3849f0256 0x11246388a8b084a) (w 0x127e45280a901e6 0x15b626088a10e25 0x1ee03d80050225 0x31b2389c4c11e11)) (q (w 0x178c7894a39859e 0x10e1308042981f 0x193c63082710cad 0x31b61d783ad046e) (w 0xdfc028826503d1 0xc0f44c718702 0xc342ba80e1120a 0x1e0c1ae87da8007)))) (q (q (q (w 0x24160968782861b 0xf9c4f78a711435 0x2d9c23e8dae9437 0x330e150802096cf) (w 0x2cb421d87510bde 0x291a21dc7d50abe 0x28ea21dc43b0a1e 0x149c24c842f0096)) (q (w 0x1c0439b861b02e6 0x1b0c2c682190d02 0xe5c3958a290d8a 0xd0c3e382f11cde) (w 0x31a426387a30c86 0x6743ec8c0907be 0x29dc2af89230a56 0x1efc3e987c50876))) (q (q (w 0x350c709404b8faa 0x116c7a6841a8433 0x108c673442f961e 0x1f4c10c8367085e) (w 0x12e3ea872f0096 0x12ec4ad8a71129d 0x2b0210cc3ef16aa 0x10be3e487a31be2)) (q (w 0x10ee2d7856d180d 0x37c470b87dd0d95 0x13a428788a10f9a 0x143e4839d0a56) (w 0x1f5c3ec8c670f46 0x3bd22afc7d30876 0x10bc36586cd0d7e 0x3a1c3e38d970686))))) (q (q (q (q (w 0x1e8c2f68021044e 0x157c3eb87d9000a 0x157e3e98c670876 0x1f243c1835d085d) (w 0xe7450e875d0daa 0x1e8c217c0050f92 0x14ac2af87d90fb6 0x12722afc7d318ce)) (q (w 0x12ec58d895b129e 0x1b0e2878b54893b 0x39bc62089411479 0x1f3424a87c7072e) (w 0x2b82361c7a30d86 0x1f6c3e38a2985e2 0x1e8c295849d0d86 0x157c3ec87c518ce))) (q (q (w 0x12546b2455f8fa6 0x168c2ec89f08d87 0x1ffa4f8c60f0c1a 0xb4c3974a71892a) (w 0x14ac2ad89f115c3 0x28043ed855f0faa 0x94471d455b8fb2 0x2b841e18a9106ea)) (q (w 0xd4c2af87d50ab6 0x156e3e287db0f06 0x1e8c3e48df11a8d 0x2b862f587d693e3) (w 0x1e0c1a989f10ab6 0x157c3ea8c670a56 0x1f643e98a010fb6 0x14ac3ed842f0f8a)))) (q (q (q (w 0x1f643e98c670f46 0x156e57087d4885f 0x11ec02549f18abe 0x12e4f8842f0abe) (w 0x3a8a217c50f1245 0x68c1d8455f8bd6 0x53c73787aa93e3 0x2cb65c281889637)) (q (w 0x28f2241c2dd0905 0x1a1c4a18e4b169a 0x1ee25a6c689126e 0xfb25c2c7d70346) (w 0x383c3ed43ed94de 0xf9434c866e980f 0x12ac182803f01f6 0x38c33c8143028e))) (q (q (w 0x13e40c68b9b0d12 0x6433c814681c7 0xeac0c680e30d12 0x661a984f90216) (w 0x1ea2071c4e91e55 0x28242b482f11236 0xfbc4d643058c2a 0x17ac2f687b70042)) (q (w 0x1ea400287ac8757 0x16821f2c35306ba 0x268462044ab8ba2 0x1dfa337c495182e) (w 0x1e0234cc883038a 0xf647c243e587ca 0xf7c4f78f689343 0x1e540de878e935b)))))) (q (q (q (q (q (w 0x6d43d94b9b8f02 0x20a467187ce9883 0x2d5e5ab838299c3 0x1f5a671cc6714e5) (w 0x339e42b877b035a 0x146e73a851b0edd 0x33ae24a86331bc1 0xfbc67ec4251291)) (q (w 0x187c6604d1396c6 0x1c44332837e9a87 0x1e3c7608aa29a8f 0x1442781870206) (w 0x35245fb89209a93 0x1174230847f08fa 0x1442c87eb012a 0x35265e7802097ef))) (q (q (w 0xdc42a89210bde 0x2545fb8d5587e6 0x2fde002884d0fd6 0x179a6aac0951aa9) (w 0x11fc05f88571af6 0x1f2470d8d5508ba 0x143f5809517ee 0x67470d8ec0812b)) (q (w 0x57429440bf800a 0x36ea6aac49517ef 0x5743e48d578252 0x1e3a6acc0050296) (w 0x143478d65975a 0x8942ea8b529adf 0x35926bdc0050fd6 0xba41c286c50d1a)))) (q (q (q (w 0x2d4c12a88370ede 0x359600287eb044a 0x213c29889bd1bc1 0x360600282e7162a) (w 0x9241678e371241 0xaac41b8d651b02 0x8945a9825d014e 0x35966bd80050fd6)) (q (w 0x13cc29887df10b1 0x59c0e5878f109e 0x386c545899307c2 0x360600287eb0252) (w 0x1f246b787031ac9 0x35ec002876f1b02 0x1441b87eb1ab2 0x35962f688569ab3))) (q (q (w 0x117a697c0051a5d 0x34bc11583f31c62 0x34bc01680709a5f 0x1c600287eb1ab2) (w 0x1c2697c4e91855 0x1c6002884d012a 0x1f544388f770f35 0x21d47bb879e812b)) (q (w 0x105c4914d598fb2 0x8220bc5bd0b82 0x383443645bd9d6a 0x21b62ba856f1116) (w 0x15826b7c4f1099d 0x2a846bdc9fd102e 0x1f6457488809b03 0x1e840d487da95d3))))) (q (q (q (q (w 0x34646d4800a9b17 0x21aa005c0a7044a 0x36564ea8b8112aa 0x8941558f590015) (w 0x32fc19d400b814e 0x32fe112800b06ce 0x2f606180bd02f5 0x174c74388130b7d)) (q (w 0x1417380bd08b2 0x80c05382ab16a6 0xcec18c8b1d166e 0x2f5205ec22506ce) (w 0x1405e8bcf1d2a 0xc6418d8b371a32 0x29c1128ef90676 0x2400583671bae))) (q (q (w 0x91c3c140bd800e 0x21ac31684f30a8a 0x32fc05e8b811b2a 0xaac157807b00e2) (w 0x40c0048dd7017e 0xd9c19d82e9067e 0x29c00382250016 0x376c7bb879c8017)) (q (w 0x16bc5c740bd8fae 0x17bc422884302f7 0xd0c7a443198bda 0x21fc57a879c8637) (w 0x4344e145bf8fae 0x1c7a084a090d7 0x376c2df48139026 0x1f5a2dfc7d71f42)))) (q (q (q (w 0x17b44228af5852a 0x3a1c0074b1d8042 0x8ac0538b5304ba 0x2f565c785790b6e) (w 0x8458e85ed19cd 0x1440b847d17aa 0x240388b8f0af2 0x204c1158f71000e)) (q (w 0x16fc03d4b1d82f6 0x2c76080210bda 0x3dc40028461163a 0x16fe0bd88130456) (w 0x2c76409800b0bcd 0x2f424a810d1555 0x3e8444c87d70f3a 0x1c0048071163a))) (q (q (w 0x204c03d822b1ee2 0x2a645a7417b82f6 0x22dc4ed83df14ee 0x15e47b885bf02f6) (w 0x8ac1f98b8f0b6a 0x22a4459417b800a 0x3c921f9cc110457 0x22340d4810d09d2)) (q (w 0x21043cc87d30afa 0x14542898b408afb 0x2c7c74387568a27 0x8444c80a7044a) (w 0x5ec44a85ef0bd6 0x117c05388a48a2b 0x135420f83e1162a 0x144c28a84951a7a))))))) (q (q (q (q (q (q (w 0x259c343899f00f6 0x2c52289c17b0d12 0x17ac69e879d083e 0x144c086879b0f3e) (w 0x5ec03d8687133e 0x14560048d008a27 0x2540c481030e5e 0x24038815d0a26)) (q (w 0x2c4a04ac17b000e 0x2d4c28a85138baa 0x1f522dac0a7044a 0x1ec2be817b012a) (w 0x17bc003800900e2 0x5ec63e85b50042 0x37c204ac5b50042 0x15f404a819d1b02))) (q (q (w 0x24003807100f6 0x143c6244095800a 0x386c33b8d568afb 0x15f40048007012a) (w 0x15f60168a06812b 0x5ec1b6807717e9 0x15f404a800b0012 0x1dc110833e80ef)) (q (w 0x254005817b0afa 0x31241f8814480ef 0x202203bcaf100ee 0x36fc05f85550686) (w 0x3004429887b139a 0x2540028c4909d2 0x51603b847108c2 0x377403d84f31cc9)))) (q (q (q (w 0x17bc66887788443 0x1c4436a847f0632 0x2fc1108ddd0aaa 0x24038800b0042) (w 0x5ec04a8145000e 0x117203bc07708c2 0xfc44e880390182 0xaac0058c49025e)) (q (w 0x1dc04a80a7044a 0x5ec03b88a50017 0x1de46e8b5c8073 0x25642c8dfb0f59) (w 0x1eda060cdf50f45 0x17b42f58021044e 0x5ee0e18364828b 0x88632785f70aa5))) (q (q (w 0x374218cc2031319 0x8c21b2c59b04a2 0xa6014824507c6 0x9162f58d130f6d) (w 0x1b2c266875f1411 0x363418245bf946a 0x1e9c30f85a30bea 0xc162f587b70bda)) (q (w 0x2dec284895b129d 0x91461b82a68cef 0x5141d585b50ba2 0x17cc14585ed0f4e) (w 0x18e20a2c5eb0f6e 0x1aec3a18e4b19a6 0xbc430b873b0ebe 0x15a40a287a90f56))))) (q (q (q (q (w 0x17cc3de828b07ca 0x1e020a2c5eb0f6e 0x1d7c3a183e5150a 0x9146a187b0848b) (w 0x52c49242458f62 0x385c1c08ef1033a 0x186439d86d50cca 0x3044618c108757)) (q (w 0x25e471b8fbb0686 0x125418283ab05d2 0x1edc2f687a70c3e 0x2e0400287ad0bd6) (w 0x9143d480050f5a 0x187c0a287b10f56 0x17fc38641458f7a 0x49438242458bf2))) (q (q (w 0x26447243058256 0xf964978c108757 0x4ac65b81c10025 0x386452145b5824a) (w 0x181c181470d9586 0xc0e1f786231972 0x1912303c43907bd 0x2bea2ddc5bb14d6)) (q (w 0x49456a47a782ca 0xfbc66386068f63 0xe7c1d080108c0f 0x204e78d887c9013) (w 0xd04540831504ed 0x72c6e448a99bae 0x24be0e581969187 0x22a24c6c1cf1d55)))) (q (q (q (w 0x4f426a429f853e 0x1bfc341896702e2 0x12543ef85250e06 0x66c0e48b6e827b) (w 0x32ca341c12b0332 0x14142f847df8392 0x44c2748ba68be3 0x1e7c30f87231a22)) (q (w 0x139a391c5310be2 0x21c0aa48a98322 0x2d9a0aac18d0312 0x362c42d4a0783aa) (w 0x164466485d69487 0x32d44d889810ada 0x11ec5a785631246 0x26c62e3859c8b23))) (q (q (w 0x2ffc2f785911129 0x11ec491856304da 0x3d5c42c4591911a 0x562535c1d703aa) (w 0x3e34419415998d6 0x28c04e86e69503 0x2aae1a9889c9533 0x42c6d2835312e1)) (q (w 0x2bc66c7855492e3 0x52c0ae8e9d0fb1 0xfc214846c95f7 0x2c405986d700ae) (w 0xa4c03681fb03d6 0xde41c982170422 0x3a4c19782ef05d6 0x2cd444e835312e2)))))) (q (q (q (q (q (w 0x24dc3368899112a 0x1a2434585ed0bde 0x39bc08580890d0e 0x1e7c3ec87bb1922) (w 0x20040ce81d103ae 0x20cc446888b10ce 0xfe3be854b000a 0xf3c1cb89cb0b21)) (q (w 0x226423d89230ac6 0x324434389430bda 0x1f640ae80050f76 0x6600c8aea80af) (w 0x2274013879f10ea 0x2cd42b184e91c22 0x226444a847b1246 0x20cc44685ed0bde))) (q (q (w 0x15c0b587d90112 0x1df400287d902ba 0x16442a74057807e 0x11ec4918af90cd2) (w 0xfc00285ed1132 0xfe40e884700ae 0x17b444c82e1079d 0xfc0ec8ec70b56)) (q (w 0xd4c391403f903a 0x168c373889d0f3e 0xdf423f89db158e 0x226444a82e115a6) (w 0x1441985ed0bde 0x220440e8057804e 0x363c0f6406d807e 0x14c458640899102)))) (q (q (q (w 0x42c044887507de 0x225400288330f3e 0x1df444081af0bde 0x211c40e87d900da) (w 0x18ac723406d807e 0x35346f482d91f1e 0x302c2d78e550b8a 0x16b2044c005111a)) (q (w 0x85c1ff85890e36 0x2ae47da832f0be2 0x19f4278811106a6 0x1c1c4b687110d76) (w 0x22743cf8531056e 0x226444a877d0112 0x132c2f685ef00ae 0x22040028833103a))) (q (q (w 0x1a0a01fc027007e 0x12e43d84057814a 0x35c404f80310dce 0x15c65d85cf14c2) (w 0x17bc44c889507de 0x1b401f88750bda 0xc6002881d111a 0x21d201fc0af028d)) (q (w 0x363c2578cdf16c6 0x30cc2a887d909d2 0x1b4c44a88a7125a 0x20741d885ef0d96) (w 0x1e7c1a581c30a96 0x3de2036c03110b2 0x1b41578aff0bb2 0xd2c2f6889908fe))))) (q (q (q (q (w 0x14c40188859103a 0x309c43a406d8f3e 0x2262a584e91b1e 0x3ea036c06d108d) (w 0x18940a3814901a6 0x19cc560823b080a 0xacc1ae85f10c72 0xac4563889d18c2)) (q (w 0x20744458801055e 0x19f436a857f0be6 0x22fc38487550e22 0x21640e185510e16) (w 0x187432440b18062 0x22745ac8ebb0bb2 0x2c41d8834306ba 0x1c4438486d50eaa))) (q (q (w 0xc442c81c30aa2 0x207423f8e670a62 0x2722058c81d15da 0x3bbc593864301da) (w 0x39f47af8e668167 0x11fc2dd80b306ce 0x21d444e8a411132 0x2c42748d8f0a0a)) (q (w 0x20cc3cf854b103a 0x35e4171406d80da 0x3d7c058cebb1dde 0xd0c1ae889d158e) (w 0x17bc44a803110b2 0x279405840b3903a 0x262a058cac71ebe 0x18e431d84b30e3e)))) (q (q (q (w 0x24b42a880b1113a 0x277c36786d3117e 0x119423480890166 0x70c445886708c2) (w 0x1df401888590f3e 0x2254520889900da 0x3d1a076c81d0bde 0x6be0e1835d0a0a)) (q (w 0xd0c75d84c31ddd 0x3abc38886d513be 0x6bc44e80b113de 0x22342f7889501da) (w 0x21643cf81c3103a 0x2264036877d0062 0x9bc07d40ed9482 0x12d406986df0cea))) (q (q (w 0x2242a881470292 0x219c230846508d2 0x19e401e81f91116 0x277c369892d0d9e) (w 0x70c3be85ef112a 0x1e7c03680ed06b2 0x3abc0188859103a 0xd644ef86d3125a)) (q (w 0x70c036877d01da 0x1e7c0188859103a 0xc40588e6680db 0x309c44a4089903a) (w 0x13e443a85ef0163 0x11ec3cf881d09d2 0x262a069c06d1102 0xe7439087bb1d32)))))))) (q (q (q (q (q (q (q (w 0x2004295864f1006 0x216440e888d1116 0xf847d940ed8062 0x1714577859d1066) (w 0x225407684db10ea 0x1b2c4b6888d0bde 0x2dac2ec86cd0eaa 0x38ec120823308f6)) (q (w 0x1b3c45f863b0b46 0x21643cf81bf13be 0x2274069881d0062 0x38ec171806d1102) (w 0x18ec5b585a30bca 0x22fc044889d01a6 0x6fc40e89df0d9e 0xc442c879f0efa))) (q (q (w 0x2cc036888108f6 0x1b4440879f08f6 0x248a044c81d15da 0x16e457182ff0472) (w 0x29b2059c48d039e 0x270c0868875140e 0x248c2b1826d0106 0xec436588a7091a)) (q (w 0x2cc3ec8859004e 0x2c46ac40d3911a 0x216440e814f0bde 0x15643ec88a70062) (w 0x1eec44680b3091a 0x224036888103aa 0x356459184da8163 0x7543dd80b1029e)))) (q (q (q (w 0x229c05987d901a6 0x9c44683b10d96 0x123401888590f3e 0x2ce03688810112) (w 0x292453b88111139 0x1b2c36680b10eaa 0x7543dd8ac1073a 0xc442c8027111a)) (q (w 0xabc30685e30bb2 0x1b4440848d0166 0x153c49140b18112 0x22424680b101a7) (w 0x2cc157806d1102 0x211a058c81d15da 0x2164013881d052a 0x21842dc40b38062))) (q (q (w 0x1af44c186e701db 0x20cc05987d9039e 0x22405883430696 0x21643cf806d1102) (w 0x14141bd40318062 0xaac5e78c9e80db 0x2c61d788588113 0x144a059c353065d)) (q (w 0xb407dc2ad005a 0x2d8437341498062 0x52601881490262 0x2a641308fa91781) (w 0xcc09886e7026e 0x3c0a0a4c0310292 0x3a0a0a7c975128a 0x9541c186c50d1a))))) (q (q (q (q (w 0xe5c0a680310552 0x7663ec87bb108e 0x39f41d682f911bd 0x89410e88590dce) (w 0x40c0ec8833000a 0x97434686cb159e 0xe0c36286bf04c2 0xc415482ab04aa)) (q (w 0x1f640a68397033a 0x3a9a0ecc8470f76 0x1b2c22d893d1c46 0x21640ef83af08f6) (w 0x17ac44c82d305aa 0xabc1cb8031112a 0x77e3dd87d9033a 0x229c4d98a81159d))) (q (q (w 0xebc63286cb04aa 0xabc0a683970062 0x1a1c71180f683d7 0xedc4198f8d159e) (w 0x21640028deb0772 0x22340ec81df03d6 0x1f640a6819d0062 0x1e7a07bc8470f76)) (q (w 0x17e40f480b5007a 0x193c13480490bee 0xa344458e2302e6 0xf63dd819d0062) (w 0x96c2f086a50e51 0x9a4024806f016b 0x388c0ecc1730c9e 0x26c3be803d03bf)))) (q (q (q (w 0x19b43aa867f051a 0x1a1c4a183830d16 0xc47818397029a 0x53c002883305d6) (w 0x1f640ce87bb0106 0x1df416081de807b 0xf442c83af0136 0x250c3aa86cb0706)) (q (w 0x3c0c34388a70cfe 0x1f640a680f70106 0xe5c0ce8031051a 0x76201ec8470f76) (w 0xebc366867f0eaa 0xa3412a82a9055e 0x154c53a888081ef 0x5cc32780ad0bb2))) (q (q (w 0xabc340892d0ea6 0xe0c47d86c50d7e 0x2264018839701ee 0x116c2e68f78815b) (w 0x2a439282d508fe 0x54c05640f78062 0x67471180f70efa 0xf405488470f76)) (q (w 0xcba056c8990062 0x176435d8d4d1556 0x3de2a98bf10e22 0x3e1a03ac07508b9) (w 0x118407b81030222 0x14419888d00ea 0xc416982ab041e 0x32140a58a5880eb)))))) (q (q (q (q (q (w 0x1764332860b0706 0xe5c2a98bf10e22 0x11847dc845c81ef 0x954711807501ee) (w 0xaa415588810f3e 0x216400282d303a2 0x1eec0ce8847015a 0x226401e80310152)) (q (w 0xabc16980b080eb 0x154c6fe8858815b 0x1b5438380b1875e 0x149c2fb8703127a) (w 0x107c7118153100e 0x2a41cb819d08b6 0x3de3dd82af0062 0x9a4024806f0dd9))) (q (q (w 0x267c0b983830a4e 0x2c2024c67f1286 0x1be0ce86cd0e12 0x54c0ce828d0092) (w 0x30c3be8e230062 0xe5c15780f708c2 0x54c63240b18f76 0x73c42c877d0582)) (q (w 0x1ba07bc19d03a2 0x1afc4a1875316b6 0x54c0ce8383048a 0x95407b88810a7a) (w 0x2a403a80b10552 0x211c3dd83970062 0x13e47d9403d807a 0x1d60ae884680df)))) (q (q (q (w 0x37417b86ad0d41 0x62c0c4804d04b6 0x1d41c1838104e6 0x72c3cf87d91866) (w 0x229c35f86ab1102 0x189c5688c110d96 0x6744238031051a 0x37467c40b1807a)) (q (w 0xe0c1c0827304b6 0x34413086e681ef 0x31b415786510552 0x3dc35f86cb075e) (w 0x62c0418085010e 0x40c43b85150d1a 0xa3444588671002 0x3463278031108e))) (q (q (w 0xeb41d782bd0005 0x250c365838104e6 0x3440c48687114e 0x19344238031051a) (w 0x574001c8330c9e 0x5947b140d1908e 0x2a40058fbb0336 0xc441980d10fb2)) (q (w 0x2c444e803d033a 0x2262005c64d0c9e 0x34644a80b18bd6 0x22044ff850512ed) (w 0xf0444e879f03ae 0x144ca88331e7a 0xe3c1cb88590f76 0x22fc3838383070e))))) (q (q (q (q (w 0x1a1c34488a71286 0xf207bc031111a 0x5240cc41df83ae 0x282c0548fb703d7) (w 0x158c2378a6f10ea 0xc444685ab0ac2 0x84c11f41f9800a 0x19c434880f9069e)) (q (w 0x12a43758a3b0076 0x14c21084970626 0x149c292817110ea 0x1df425287bb16aa) (w 0x256c4508c67093a 0x222c400847508fa 0x1f62029c52b111a 0xc404180a90316))) (q (q (w 0x5c6136856481f3 0x176c2fa80531129 0x22642f585dd0bf2 0x2d5c07c817108f6) (w 0x22340fc852b0c9e 0x1a040ef80051066 0x1d4c36287010d1a 0x1f62029c3830d7e)) (q (w 0x2a443a85eb0032 0x5c46d784e90106 0x39b463384750aca 0xdbc18f889d1a3e) (w 0x33ec44c8e7d0f3e 0x1eec16282d30596 0xe5c1e083bf0d62 0x20cc0ef8053070e)))) (q (q (q (w 0xc444683a7000a 0x385c5508a568033 0x193c44a847d1c46 0xb042fc85eb0efa) (w 0x14e42c83ad111a 0x14c44c847b061d 0x4144fd4053911a 0x31ac15d801b010a)) (q (w 0x1e7c3be818b0312 0xf40e581d50fb2 0x84644588671002 0x8dc10880f900a5) (w 0x1a343658753075a 0xe3c1c186c50d7e 0x6600c885918ca 0x14e07c8f8d0311))) (q (q (w 0x7ae5cb81c903d5 0x1a3c07c80530fb2 0x20cc29885530e22 0x14f446b4211800a) (w 0x225410887bb072e 0x226473e846b0bd6 0xb4c16582d119f6 0x644408031058a)) (q (w 0x1d4c1104211874e 0xe0c36286bf125a 0xc423584328427 0x14c58287d8842f) (w 0x85c2a987110d1e 0x84c1c383970f76 0x1441980191102 0x6444085310422))))))) (q (q (q (q (q (q (w 0x209c7b083748427 0x3e407b82070402 0x226410880050062 0x35341ba42178426) (w 0x14103882704fa 0x2a440e487d8843b 0x87407b8e7d00a6 0x85c15582a9043e)) (q (w 0x84400288330062 0x3e2109c2131132 0xe943628a370d1a 0xe5c1e08a910706) (w 0xc410987bb007a 0x9e401742138422 0xf0454883a50402 0xbe0028031007a))) (q (q (w 0xc410bc2011495 0x2a4c3cf421d800a 0x265458283430fb2 0x88600288330062) (w 0xf0c0e480730fb1 0x8841cf8e7d0486 0x3dc07c82ab041e 0x20cc018802f043a)) (q (w 0x2c41098211000a 0x912017c213112a 0x2f0a039c8990a62 0x154c327842904e2) (w 0x8dc56b853118c2 0x1d4c03985f3075a 0x1afc380892d0d96 0x31941c783830d8a)))) (q (q (q (w 0x64440802f10b2 0x2b4018402f9002 0x2b61ae889c80e7 0x333a07bcf1715d1) (w 0xc442c8cfb05a6 0x95400c88468423 0x3de0c380f68033 0x13f2109c31512f1)) (q (w 0x3044423421d8cb6 0x8e61a68221804e 0xc423583610ef9 0x89c1f1423b88c2) (w 0x368c22e423f844a 0x2ff212dc2ab0483 0x275a134c0310106 0x2ac42eb82830c0a))) (q (q (w 0xeba137ca8b14d2 0x1c1c2a982111376 0x14cc381893d0daa 0xab4137841f0f26) (w 0xabc01380310152 0x1bec56b421182d6 0x37aa13cc0271826 0x216400282d103d6)) (q (w 0xab4137841f04f2 0xabc018888d0152 0xbc12a82110f76 0x30a442c41eb804e) (w 0x24940a987bb0392 0x52c15780270062 0x21d46c7884703d6 0xc44c9854b024a))))) (q (q (q (q (w 0x84642381eb0296 0x34842308af110e9 0x2d8449686e71bbe 0x25841d8820f0da6) (w 0x1eec0e488590696 0x1e7c7dd81531066 0x2a640cd81970206 0x211c0f5814b0422)) (q (w 0x152c0138031055e 0x51c057855483d7 0x363c35c867b125a 0x25841a58875065e) (w 0x3eec3738833024a 0x152c01381031a7e 0x2a4155820f0f3e 0xc40f5898704c2))) (q (q (w 0x9c0a5802e815f 0xc44c3884704aa 0x1df40578858828f 0x264c4928c390392) (w 0x2be0f58031028e 0x2bc3dd8153005d 0x261c12a8027108e 0x183a057c1eb0062)) (q (w 0x574029414784b6 0x2bc3ec8847004e 0x57401740539066 0xaa412a802e83d7) (w 0x3642108c0270062 0xc40ae82110136 0x226405787d9004e 0x14c4538707108e)))) (q (q (q (w 0x154c60c889c8423 0x9c79585311ea6 0x14c45387070422 0x1f6401381ea80a7) (w 0xa9c4238255015e 0x14e0188053044e 0x1df434387550005 0x954154809b01f2)) (q (w 0x14c40ae802f071e 0xca40028859108e 0xc405787d9004e 0xaa412a81ea8007) (w 0x2bc3ec80270062 0x2e24617855283d7 0xbc45382550e0e 0x20c298815d11f2))) (q (q (w 0x1f64013884703d6 0x22542f58899015e 0xe001803100a6 0xabc1698f5110b1) (w 0x14e0018031004e 0x9c0c588a70d96 0x6220f5c0af0fb2 0x14c36588a71f2a)) (q (w 0x84605787d9004e 0x22742138b7709c5 0x1e7c6ac8505043a 0x223444588671002) (w 0x1df40f58085010e 0x62408184e905aa 0x8441d886cb114e 0xabc01882d310b2)))))) (q (q (q (q (q (w 0x2bc3ec80270006 0x20cc1b3889c83d7 0x2bc3ec810b0a0a 0x229c0c481eb0f3e) (w 0x9c10883b10d96 0x39f41698859055e 0xc01882c9059e 0x3caa001c0af0fb2)) (q (w 0x1b5402941eb804e 0xe00181eb0e22 0x2b3457480f71f11 0x1f642a58027111a) (w 0x22642f58895015e 0x3c5c4b540538006 0x8ec1f083ef10ea 0x2bc3ec802700a6))) (q (q (w 0xc44c85eb112a 0x1d7478b8f1880a7 0x1534613831110ea 0x11842fb846308ce) (w 0x1f64013888b10ce 0x14c7a984e9015e 0xc44c85eb112a 0x1f6401384b681ef)) (q (w 0x3d3a07bc0f7015e 0x13a407b810311c2 0x22642f5889500a6 0x1f62001c54b0006) (w 0xe00180af00ea 0xc0a029c3e91849 0x1d601888751426 0xc44085cf1519)))) (q (q (q (w 0x1d643a83ef00ea 0x22da057c24d1769 0x344c53780f788de 0xc64057827710de) (w 0x2204018888d07de 0x1d603a88750006 0x347c1f68c671cd9 0x39f41cf83bf063e)) (q (w 0x1d416281d70596 0x2204018888d140e 0x2d8a03ac8750006 0x29bc2b0821914fe) (w 0x2bc1f7870e815f 0x21d40018881111a 0x220403a803d153e 0x2f7468940758006))) (q (q (w 0x19dc018807510ea 0xc440888d10ea 0x20c4da87d880eb 0x22dc22d8a6907c2) (w 0x13a43cf895b0846 0xf640188027111a 0x2be03a80031102 0x2234634803d1535)) (q (w 0x256c1e980031102 0xc44083d9111a 0x229c5d640af815e 0x1e7c3ec86cb02ba) (w 0x7540e58c130efa 0x2204013803d14d6 0x1df20f5c8470006 0x88436680491d8e))))) (q (q (q (q (w 0x1eec32181530686 0x30341ef8c67098e 0x7ac2b085650a56 0x9c018828d071e) (w 0x22044468a77108e 0x11442c942118006 0x9744d382a70433 0x25441b78e7d058a)) (q (w 0x15842b284a7137e 0x84442c81df1d1e 0xc440888d14ee 0x226405780750062) (w 0x2a4400283748423 0x34542e88364843b 0x114c2cf423b8486 0x8ec6ba821d0546))) (q (q (w 0x22040ef85650062 0x245210ec2110006 0x25943ec8fb70292 0xab43cf820f0222) (w 0x9c10e8afb0032 0x20cc42380750062 0xc44081df000a 0x2a43ec41498686)) (q (w 0x294c156421d82ba 0x1e7c134811106a6 0x6402486870d6a 0x39f41cf87bb02a6) (w 0x33ec16282cb070e 0x14ac0a483c3077e 0xc4013828d0ac2 0x84444e884700ea)))) (q (q (q (w 0xc44081df074e 0x7e20a4c0051066 0xf7c26080490d0e 0x388c54f815303f3) (w 0xe1c73e839f0f76 0xefc67d82c50596 0x9c018828d0786 0xc440888d074e)) (q (w 0x2a7c1cb81f88477 0xa3444687bb1c46 0xc44080270062 0x1f6420f8ebe83f3) (w 0x3e405484550d0e 0x228463381710816 0x22340fc8e6d0a56 0xc44080270062))) (q (q (w 0xc7418f8cfb05a2 0x6468a8e7d1522 0x27741d38031004e 0x84442381df0476) (w 0xc44080af0292 0x87457d40af800a 0xc4408031015e 0x24943ec40af908e)) (q (w 0x526018814b02ba 0x1b2c45380f90559 0xc401382271c2e 0xab477f819883f3) (w 0x1acc47980f90fb2 0x8e41a686cb114e 0x52400c81f91066 0x2bc42c838f03d6))))))))) (q (q (q (q (q (q (q (q (w 0xc40018881004e 0x84444e884700ea 0x54c3dd40af9132 0x52c0018881125e) (w 0x211c0138255005e 0x526134807481f3 0x83c0a480f90559 0x1acc479832f0fb2)) (q (w 0xd2c1d686cb114e 0x9c419879f0222 0xe1c42380750062 0x371453c40f990b2) (w 0x89c78f8b370746 0x3e6057803101f2 0xe7c73e85b31c75 0xb4c00188811e72))) (q (q (w 0x7ae057803101f2 0xf454841f9874a 0x182c10c860c8423 0x9742f28a37054e) (w 0xb4c0f5821103f2 0x3e6057803101f2 0x1b343aa8e230c9d 0x29d42ec8f83075a)) (q (w 0x9c15382271066 0x21643dd8847072e 0x2204057803d0782 0x7ae01880f90006) (w 0x9c0f581530031 0x1eec42380031102 0x54c0ec802e83d7 0x1b3433f87551c46)))) (q (q (q (w 0x21643be89bb075e 0x7ac15782d305aa 0x9c018828d0f76 0x76642380af0be6) (w 0x9ac02a842d0169 0x1b2c49e8afd0a4e 0x1fc39840b59826 0x2d42958be307b2)) (q (w 0xa340178a0b1ba6 0xc440888d0be6 0x1b2c45382d50592 0xc416988591826) (w 0x522017c027055e 0x65c0ca8a990246 0xbc0a5815d0fb2 0x216460986cb114e))) (q (q (w 0x1d401382af05a6 0x2bc0ec80f9108e 0x24d4633402f8062 0x179453a4149879e) (w 0xf64262848d1cda 0x5245f185630ac2 0xc44080af111a 0xbe01781d901f2)) (q (w 0x211c013822b1825 0x1f6408681d710b2 0x1e7c03a802f0396 0x1d6001888103b2) (w 0x647018f91054d 0x72c3ec879f004e 0xc403a82af071e 0xbc0eb8859108e))))) (q (q (q (q (w 0x574001888103b2 0x76401781cb0fb2 0x660018881108e 0x11540ef8daf19c9) (w 0x29c5c485e30b9a 0xb4c0a38e3b0c1a 0x11ec1948031111a 0x17ac44c80031102)) (q (w 0xa82017c019112a 0xc42e5860d0baa 0x2264001888108f6 0x1d600c88950bd6) (w 0x323a057c2410559 0x229c05780830152 0x183430480730d96 0x11ec19480270062))) (q (q (w 0x17ac44c80031102 0x2e22057c019112a 0xdac3cf40f98c06 0xabc04180a90fb2) (w 0xc419480f90c1e 0x2264001888108f6 0x2bc00c88950bd6 0xbc42c838f00ea)) (q (w 0xdc5e0402f908e 0x1d401782ad08ba 0x220423d83290062 0x22542f588990006) (w 0x252c3cf402f8032 0x1442c802709d2 0x34203ac02f1066 0x6452340af8032)))) (q (q (q (w 0x223453b80d18a1e 0x2ba0a4c0031102 0x1d60a4889d00ea 0x4343ec81cb0079) (w 0x22fc31d858509a6 0x1e7c1ae82210d9e 0x1d44b684db10ea 0x158c0578149113a)) (q (w 0x22540018881111a 0x20cc00288590032 0x1f6203ac4e9005e 0x20c054835d10d6) (w 0x29bc0b8879f10ea 0x64013888d088e 0xbc419800510b2 0xabc00188810ab2))) (q (q (w 0x227403a8031079e 0x52406888d28293 0x220403a8559111a 0x6444a80b10006) (w 0x1d423d80ae80eb 0x211a03ac0031102 0x20cc0028859071e 0x26b405640af805e)) (q (w 0x884446853f0f3e 0x2bc039875110b2 0x9c0178833000a 0xc44080751492) (w 0x220403a8923007a 0x2c3be40278006 0x193c2ec860d05aa 0x2bc01386cd0eaa)))))) (q (q (q (q (q (w 0x11ec52489230a56 0x216400188810062 0x1d40178833000a 0xe00c88950162) (w 0x1faa005c05f1ec9 0x6600289b30142 0x378413f82811da9 0xd9c4cf8011012a)) (q (w 0x1a9c0c7885b0d0e 0x214c4de800302ba 0xc1a013c343000a 0x1e3a017cf9d02ba) (w 0x3943e4884d004e 0x2c00c8123024e 0x26cc1538d150106 0x38dc0028837044e))) (q (q (w 0x682005c9790206 0x13a45e5800118d2 0xbc04d8bdb08a6 0x26f42e884ab0006) (w 0x214442588530106 0x213408188370afe 0x34743e482271e22 0x25e400582610f1e)) (q (w 0x5fc4594001800a 0x1be45bf868f0a56 0x13e43e48f9d02ba 0x216c001884d0f1e) (w 0x9247288367166e 0x3ac07280010556 0x98478887eb1a3a 0x89c429800b04ba)))) (q (q (q (w 0x25e40818005106e 0x23b403840019c6e 0x600080070012 0xddc51585d11a29) (w 0x89c00282f91b2e 0x3d6c038400b8002 0x89c0c3800b17ea 0x26642fd400b8c62)) (q (w 0x1f245fc8b61193a 0x411386310016 0x434017400b800a 0x346404180a90f92) (w 0xbe46cb836d1a12 0x21340008837044e 0x66002800b10b6 0x81c6c4804300e1))) (q (q (w 0x216c00c82fd0406 0x1400082270016 0x1f2408680268017 0x346415380830152) (w 0x342407880e704ba 0x3a1c60e8d9705fa 0x2c27484f910b6 0x21340008837044e)) (q (w 0x14406878f000a 0xbec31e80f48017 0x81c1648d9705fa 0x18c30185d68033) (w 0x1cb417c81ff0086 0x214c48d83f50032 0x3d640008227000a 0x187c72c40199366))))) (q (q (q (q (w 0x1dbc0d3885b031a 0x10c046878f1b12 0x371c3e48103193a 0xbe418a8d0b17ea) (w 0xba411388530e5a 0x20c00280030002 0xbf417d86ae804f 0x15a401382071b2e)) (q (w 0x411389b30032 0x155c5fa40199eb2 0x64130827705f2 0x89c00288531eb2) (w 0x2ab456a40198002 0x6418082fb004f 0x203411380010016 0x49c3f54001800a))) (q (q (w 0xe8a005c005025e 0x449040199b8a 0x136a017c5f30bda 0x17ac3ce4031888e) (w 0x253c3cd8031007b 0x29bc287895b0846 0x149a018c5090f32 0x14ec403815316e6)) (q (w 0x295c6794073871e 0x28a43c081d70f1e 0x2924491852b033a 0xc3c587a10062) (w 0x187c00140758f1a 0x286a03ac7a100ea 0xabc71d408d87aa 0x1cfc1d788b50b82)))) (q (q (q (w 0x1d741a180210daa 0x187c50e89e90bde 0xc4491819d0006 0x1e3c1c787a10f36) (w 0x14ac3c68075000a 0x1e2203ac0311492 0x2e343c640958bde 0x1b3435f893d0eaa)) (q (w 0x2702056cac10d96 0x3cbc1188e4f0bde 0xd0c056878f000a 0x1aa43cd84c70c86) (w 0x16ec491819d1492 0xd7a056c03108f6 0x116c05c809505a6 0x2b41ef8f431846))) (q (q (w 0x302463387810006 0x1d4524892308f6 0x1d601887990f36 0x38da04ac47b184d) (w 0x25403a40ad85d2 0x344c01040758062 0x2be2f585ed0f36 0x1d43ce8031000e)) (q (w 0x1d44ce879c8163 0x2e60588cb70336 0x1122068c0751d49 0x138c079878717d2) (w 0x32dc068802109ca 0x1d405c80310162 0x15a41788f748163 0x300c1fa84910f16))))))) (q (q (q (q (q (q (w 0x2bc3cd80211616 0x1e7401885eb0bda 0xc058878300ea 0x2e7460840318f1a) (w 0x199472f4075871e 0x39fa057c2f10d76 0x58c61c40b185aa 0x11fc56989db0f0e)) (q (w 0x17b42f7879d0f36 0x3dfc15640b98f12 0x1e1c01980fa81a3 0x3aac04b819901d6) (w 0x35fa05cc0b91ba6 0x7c2073c4e906e6 0x262207ac16502c6 0x2e6a07dc52d0a5e))) (q (q (w 0x1e546a883a70172 0x1e1a05cc19d1176 0x49e5128ba91966 0x11cc21c807d0055) (w 0x3314147837e8057 0x2b4c3ce407d85e2 0xb445ca41498bda 0x65c03281490f12)) (q (w 0x5265d487870116 0x357c0a481251841 0x1e5405c878f033a 0x242c14e8e4e8293) (w 0x17bc417417f9e2a 0x1e74088883083b3 0x7ae2f6883083bf 0x7e62a38bb30aa1)))) (q (q (q (w 0x7fe3ca81111bf1 0xc2108c4e91245 0x11ec06942198216 0x8860028346843b) (w 0x622115c47b08b5 0x3acc2cd4239969a 0x2a740b38e9c8477 0x6741e28dec8483)) (q (w 0x96e1708f78849b 0x44a10cc2191cc5 0x9a6274850f182e 0x16ac1ed83dd0a91) (w 0x10243de42798d82 0xa3e08887a084fb 0x103214eca390041 0x61c0ce8edd0e96))) (q (q (w 0xa8e05c878e8543 0x6ac159cd9d1bc9 0x37b459e8f1502fe 0x5fe2a5819d1abe) (w 0x1f1a175c4e909a1 0x215a177c7c9121a 0x111473640bd817a 0x61618f831d030a)) (q (w 0x1e0a17bc7610ec9 0xbde17b81bf035a 0xbee0ae838f0701 0x8dc178834518e1) (w 0xbfe6a587da85fb 0xeba180cec50edd 0x23d4422430384ca 0x2640b18f6e860f))))) (q (q (q (q (w 0xc3e0ce8199032a 0x1482188c0a911c9 0xb4c4c3431385a6 0xc7e0928992862b) (w 0x1f8a1a3c34d1a51 0x3cec395434f9a46 0x2b14429831086bf 0xd964298a1486c3)) (q (w 0xdce41b872b0f59 0x213c79584e91a25 0xdce00383730396 0x374c0a58f310f59) (w 0x24b44a183730d36 0x40c19886b90d6a 0x83c41b82f106ca 0xd86001836116c2))) (q (q (w 0xd96003809d17b1 0x1c421b9c1651321 0x25542a882af13ee 0xe4e1a5878c86f3) (w 0x29845118069130d 0x1acc72543b78152 0x3f40c143c58d96 0xf4e1a18e06879f)) (q (w 0xc9a1edc97d1855 0x25cc0c743dd800a 0xfd60e180b887db 0x2aba1ffcba9178d) (w 0x34d43c544059662 0x102e62a88228813 0x3a12210c1d114ad 0x1f144118f151902)))) (q (q (q (w 0xaaa213c1ab0386 0xb3610f82cd012e 0x67e3e2819f0f15 0x10ce3d48c531051) (w 0x1024219819d04f1 0x102c3d4819f0f52 0x9fc1d1419f8f52 0x9fe416841884f3)) (q (w 0xe8e020819f033a 0x17ac41782cd0dc9 0x36ac2138a951902 0x6ac3e281c10ed6) (w 0x20a40e18823033a 0x10260cf878b0746 0x944204837d1061 0x109c54a83c31902))) (q (q (w 0x704411876b1b56 0x6741d188290386 0x2c12204c78b033e 0x6ac41187c5073e) (w 0x10243c5819f0386 0x1f14244876a8817 0x2a4441181a9037e 0x20b420588290082)) (q (w 0x10243c5819f033a 0x20a402084888817 0x6fc0e187c50ed6 0x1e2c0cf882d0352) (w 0x1dac71e8c7a884f 0x208c1d188290382 0x1e2c0cf840b084e 0x2a420cfc4090406)))))) (q (q (q (q (q (w 0x7547644203833a 0x26da1d1c82d0082 0x36b44d24409833e 0x11d46d7440b83ae) (w 0x75c2058c670a82 0x24f475388a28817 0x10247a486cb0106 0x15940e587c51042)) (q (w 0x20b42958c6708ea 0x295c4118041033e 0x40c47083268813 0x109c77d8188884f) (w 0x20bc36588a7084f 0x1f1416085eb1dee 0x292441181cb1062 0x1dac0cf89a50ac2))) (q (q (w 0x1592219c0410746 0x319c204847503ae 0x102641680410866 0x9fe02081cb04fd) (w 0x208415785d915f9 0x319c204832508ee 0x75c4118a490a56 0x2c0c020819f105a)) (q (w 0xc960208b031246 0x20b463480250811 0x102623d83250082 0x9fc3e2819f084d) (w 0x9fe45383250082 0x2082192c5f90c95 0x208c16083af071e 0xe8c20c876b03ae)))) (q (q (q (w 0x1024418827f0d96 0x9fe0cf882d0082 0xe8e0eb8d7b1d59 0x216a204c34313bd) (w 0x70c15144278d32 0x35341648e548867 0xb2401042018402 0x119e77487408893)) (q (w 0xcaa236c1530f79 0x1f3a10dc32d0436 0x20f2206c40d1abe 0x122c01044739afa) (w 0x28945d487ea88eb 0x49464d44899966 0x125e0e18c408917 0xa8c24b8dcd109d))) (q (q (w 0x3141278c86892f 0x93e2458100818b 0x127624a89a3182d 0x1ffa255cda1001d) (w 0x38e46a144b38c3e 0x1fd40e287ea896b 0x198c39c44b78026 0x211463b87b88983)) (q (w 0x305c1788b16898b 0xab2269c4e90082 0x1c32289c0a30452 0xb247778b3b0642) (w 0x15440ff4321859e 0x220a0ffc6f7125a 0xd341d645218a62 0x14fe25987948a5b))))) (q (q (q (q (w 0x15060b281631445 0x3db22a7cb8114c5 0x1d4c03a45578a76 0x24f471286d50ab3) (w 0x14ec2ab89470e06 0x17ac48c88888b13 0x39ec2c8c57b0af2 0x164e104820b040a)) (q (w 0x18246df848d05c5 0x15ec2bc8209040a 0xb8c2f6888885c7 0x15dc2c9891b0042) (w 0xbc400142e38af2 0x21041c7815d1336 0x82c10487f1023a 0x8146848623040a))) (q (q (w 0xb8c41682090416 0x15dc2bc859b041e 0xd0c4e6851c8b27 0x147610482050416) (w 0x164e2c885931109 0x15dc2c8859b1109 0xe3c7ae459d8af2 0xc49288410296)) (q (w 0x82c684851d033a 0x164c3e9882d0412 0x22145f9859d041e 0xb8c2bb85790b22) (w 0x257c2964591840a 0xc420838f198a 0x82c684851d105a 0x83c6cd88910412)))) (q (q (q (w 0x164410282e30b3a 0x1476088879885c7 0xb543bb81c518a1 0x18246df8461055e) (w 0x21ec684857b0af2 0x82c104820505c6 0x33346df45919082 0x15e410482050c12)) (q (w 0xdea2bdc5910af6 0x14522c8c34d09e2 0x4bc2504593825e 0x39ec2bd8fae8b3b) (w 0x167e1058209040a 0x15ee2bd85e71111 0x1ed43e985411325 0x30141af8103023a))) (q (q (w 0x14c466387f1092a 0x15ec48d882d05e2 0x1664107803707c2 0x21ec2bc85770b36) (w 0x824102884105c6 0xc2cf857f0416 0x845f98a7c85c7 0x82410285770416)) (q (w 0x150617180050af2 0x30122bdcfad05c5 0x83c1f084950a3a 0x188c2cd85990fe2) (w 0x15ec44485eb110a 0x8242bc85770a82 0xc17882050416 0x21041718005105a)))))))) (q (q (q (q (q (w 0x3bc20d87c2840b 0x35e01680d68413 0x842f68e1f0fad 0x1d9448281af0fb6) (w 0x1b74031894f08c2 0x35c26c80210f92 0x3bc20d8209005a 0xe460340d7800a)) (q (w 0x3e9c61f42098dba 0x161422e841f08f6 0x1d0c3eb863b08be 0x1f6c186896d0bd6) (w 0xe401a802d09a2 0x40c7ad81330412 0x143e480ef0922 0x18ea105c7cd0faa))) (q (q (w 0xc342d184d112de 0x82401c8b8f0fb6 0x12440818f5b0266 0x1f3400287c901de) (w 0x106c54441338416 0x2340258d528413 0x309c3ea8ae1040a 0x136462486dd12b6)) (q (w 0x23610280ef0266 0x156c2f682090041 0x23425d8a490fae 0x4cc26c8c490dba) (w 0x3ea4543408d81de 0x1b2105c08f0413 0x822036c7db061a 0x1f5c036820b01ae)))) (q (q (q (w 0x3b043e789050f92 0x2341ea84bd000a 0x13640778c490dba 0x24fc2a9406d8266) (w 0x5f43d185330413 0x107c02e806708c2 0x35c0f0845f08ba 0x312436e84dd0922)) (q (w 0x3b043e780ef09b2 0x12ec25f8005011a 0x11fc7a5405d8266 0x312436e84dd00ba) (w 0x1b4077813309b2 0x13646248d6880bb 0x117a036c13301de 0x1b404687cf01ae))) (q (q (w 0x1162046c13309ba 0x1b4046808f11d2 0x312426e86dd00ba 0x814077813309b2) (w 0x2d0c5b18e5a80bb 0x3124077845f011e 0x13645df406d89b2 0x213c5c0891c811b)) (q (w 0x7840be89d50aa6 0x6344538707000a 0x3e9444d40d788c2 0x215c4e1834306ba) (w 0x115406b8031151a 0x8400281030bda 0x213c49c87ac81af 0x312407780d68267))))) (q (q (q (w 0x20c02e806d09b2 0x23425d84bd097e 0x35e02c805f1292 0x6860ce817d0341) (w 0x32c415a8bb30aa5 0x784230817d0266 0xae43838a8d08aa 0x6840c680d7114e)) (q (w 0x252402f80590042 0x17403680050206 0x23425d84bf0106 0xd0c15789c280b3) (w 0xbdc02fcecb054e 0x31140f887eb0156 0x3bc081808300b2 0x1b426c8c49000a))) (q (w 0x1bf202cc45f00ba 0x1094370406d82ba 0x3ccc018408d8bde 0x23206bc8fd05ee) (w 0x136462480591726 0x13381de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1581239),(5,968374535333167168),(7,8412526041763293757582),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,9187564043224032452788),(16,1425454),(18,136904701649097),(19,1040449723704852630),(20,1035919732711039073),(21,923325895078453390),(23,105565398114368),(24,15101255704),(28,16711606407),(30,16106971160),(31,5679292590952196048860084468629521),(32,14564114486),(33,72542633514826559015665803),(35,13288743051),(36,8457992603826039293959897564266513),(37,1013431425616298014),(41,132506654949577),(43,118210453299335),(44,64987548240121412233445527),(46,950360137293553694),(47,2040756411571858826318815416796710891493179406),(48,131957033328807),(54,1292578177998610463),(55,12618117929805699014681),(56,963870935370252352),(57,72845454810618181462523933),(58,940931153109909556066077073440),(59,554661819595834264948295598105),(60,8265006136765312401441),(61,1753174),(62,6369444173129812637842476311650351),(68,72846045561347634715918478),(70,1035939524524425263),(72,190222021836874),(73,1040428282691068039),(74,1085494518890561751),(86,1040432681274695731),(87,1072109273214080734491128037431),(88,132506721837201),(89,11437526291493953937430),(90,2271857676223437098189169166123034),(91,19647258430245742634549270),(92,123149664657432),(93,123158187483167),(94,10552618579636152827991),(95,123157584338977),(96,711654507393851420),(98,477898054135939990069863104652),(100,71636529450420747830935688),(103,114362498146350),(104,108863396561038),(105,1085491219214500000),(106,7870367244415686452791706793541649),(107,7932964729694644871199),(108,7159938205905474400056364501303325),(112,52174511276858908223245567086349860904),(113,193528609906720),(115,70125962543784709300363351),(118,1013397887760081035),(122,770202957992124550),(123,15101173958),(124,72846525437937515333279914),(125,14315123814493904764994),(128,106113543618705),(137,14362787926),(144,118477903405421912725274630),(147,7932820615057198161944),(153,64987548222098765708976175),(154,117659959279767),(156,16711868617),(157,1085497268072161446),(158,2332704911683889999746590998478873),(160,1116992769656299574),(162,1116978477213294620),(163,8892267492317867663502),(164,8265109704713401802776),(167,2176940998273362272270),(170,7890565457472423925014783756255249),(172,29231147873723330936595397665455919958160799113222),(175,14942159969718018203654),(184,8412728729037708722318),(186,8302007727251003113627),(188,34760011906675756652290070),(189,453134114898949621847144275996),(191,1121502420691329057),(192,12618009843415447429145),(194,544756790485752738703819907216),(201,85222285762590),(207,12214255649),(215,36573585072016539659739153),(221,1040432130981806131),(236,126456051449903),(239,1080963973643952151),(242,80273610948643),(244,30225064158939170161885194),(245,131953609588783),(246,3579064699505609007121),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(252,106391228158818840012849184),(253,14905419600110310195234),(254,74962256293718157952106630),(255,1062220261448375538194988851232),(256,75264524664630714949877933),(257,106115020226593),(258,229),(260,3579082726550717153312),(262,23757373539),(264,132506251952217),(265,8523229028602338467990),(267,1035927981665935533),(268,123698749366295),(269,767611684168065468537604784168),(270,132506252083360),(272,1116998822272434332),(277,132506252296334),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(284,3914940843157395123115444261830678),(285,8560329705972183736494),(286,2129900615736198756450881027457048),(287,824254950284402785),(288,8301904115319025287306),(290,4169401060403775414304),(291,2176940998273362272278),(294,72846045642424524180013089),(295,67707778867653077879570528),(297,15637487750),(300,299616552599018869327990562838),(301,132506990420113),(303,16108011567),(305,95669055742090),(308,103372345069028727178813462),(310,1026942225639669902),(311,7453281839131380736159),(313,1414190210337841178),(315,1026919682966642856),(316,105565801316529),(317,6457139636504540332166),(318,1116978477548183583),(319,123707273224246),(322,72845455328593169156931729),(324,86871888756769),(325,1117024664487215319),(327,1116958684124471319),(330,292766414526480415),(334,1121528812326428718),(335,4624842529188383954416683218780298),(336,8264929570068720001055),(337,123158187483160),(345,616552476581352436822462144542),(347,12987052816778924843040),(348,1080969473349263407),(353,2271877479334687806636249575604240),(358,1040427732532715665),(363,7708172338655016640885229135224863),(367,132506654679185),(370,188030850195478),(373,1540350375411466262),(375,11806780985167745253406),(378,1414215499172503594),(379,86871082803233),(381,1414166021082071071),(382,52174531559270023069093006316749070382),(383,1116979575516766238),(384,9150449851753615007760),(385,11806208974138261200928),(386,9150553421901131235448),(387,1080969474155085885),(389,1116992769119412278),(390,1116979573369020446),(391,8265006123571576201249),(392,8523422700978098659478),(393,9187564043224099520687),(394,1085473624813813919),(395,34760196252519303808802830),(396,1080969475833340048),(397,6825588073686053937166),(399,968370137823658131),(400,75264524642111066874454191),(401,3763581666092763922438),(402,1711431637658992689),(403,117659959279639),(409,127008022642834),(411,824246153520504977),(412,1080990366487117992),(419,36574249208846389268971549),(423,7932816104309470052406),(427,57123921881760154756759566),(431,414376249654657053),(432,571993284996987914976263331872),(433,9150620989089882620001),(434,1035927981598695563),(436,14362001441),(437,2398324453952106733582),(441,788217356501565579),(444,29079742750146929419105613692732178458),(445,36574175444400737622622240),(446,132506721984657),(457,35738020683831),(465,1121521666641895581),(469,8523422700977024843921),(474,9150666047630171045977),(475,69823398975426282302619782),(482,11843327641718031310870),(487,66497856869814173953056908),(488,111834013960417611940257874),(489,1085473624812920889),(491,123708548309127),(493,1589833896286675014),(494,117660697477143),(497,1035928528602734689),(498,1589806406549569568),(501,132504641331335),(502,16624574865262352122691598),(505,2398342472748729884694),(506,123151812403233),(509,1080982122029228206),(511,554662123266328911722218397792),(514,36574249186310247579598873),(515,128452205653182433972502536),(516,11806749408842458857489),(517,1026944424528584861),(518,123155906789409),(519,9150670557827942711496),(520,8855446081008154804368),(521,1080981565830078553),(522,53198934889708114599313542),(523,9150634525732052992160),(524,1026944424595423389),(525,96217066496030),(526,1080925487582421023),(528,9150598470542459920441),(531,9150593972439249518625),(535,1121528813467656352),(537,1008911876157349921),(540,13758939278),(541,9187564043226448634056),(542,1121528813870309581),(545,1067478470241108110),(547,1117025214175879373),(548,132503030833198),(549,864779649812242496),(550,1062970472298815628),(551,208914994700348),(555,864738961506164759),(563,2332638054761113460441623981957146),(566,1116978477548396571),(569,123154966462497),(570,1085494517279367214),(571,136905372827849),(576,75264524628598619060306077),(577,1085494517749522601),(578,127008761110697),(579,136355549855864),(580,64986847074673984699244608),(581,8265109706363072757856),(587,123158188490785),(590,4243165516503265263638),(591,1080990368567386267),(592,14429634695),(595,136904768725208),(596,104576400349151623639154698),(597,8597209658031483486350),(599,13959946379),(600,284757040223102351170800468000),(601,4464630027629118283801),(602,36574249208858484232642615),(603,67706930105748257946779681),(608,1670888794243072032),(610,72541305065485238348169248),(612,871614367673079923924296531994),(617,65590940846898252867747862),(619,1026940026482221198),(621,9150670553429560754391),(638,123314123386405014953541657),(649,1040427732599824519),(650,100617059221639),(651,7932924198398517723281),(652,87971601817739),(653,105562780213279),(655,1117015867252219962),(656,136354475212893),(662,11806461178467179749408),(671,67704310528451811039920183),(674,117654254460986),(675,12987016787981636993041),(679,105563585749051),(683,1558308698827497498),(684,1020159315624173893659621023776),(685,131956831666206),(686,19647221500728248306376718),(687,1035907086716248113),(693,12987016787981636984849),(694,8892375604000712237256),(696,9187559539076260069576),(702,13959880839),(708,294034207289287470040619621924982757761050),(712,36574175444400187866800160),(713,118209782341767),(714,34711779049106740402409148945229455849622413369378),(718,14429905031),(722,126458199924875),(725,123709823656081),(726,13282160193960348811304),(730,64985629549024475609833505),(732,123708615418001),(734,100617126207534),(735,436942666032618717983020481557977889128480),(737,34155733338193546119880718),(755,1425521),(756,131957301805228),(765,9150449852303505703046),(766,4464630041923776381016),(768,96768768483467),(771,8523364152535352983654),(776,1085495068377850032),(780,1666395641519726642),(788,1035914782559445025),(790,963856088674541596),(791,16106602543),(793,104878779481596708480540703),(799,1040428282691264654),(808,14351864145614343323654),(809,1035945575596540038),(810,14499438098204019736582),(811,14315123789751604543522),(812,14942159955973048975366),(814,15089887040847405711394),(815,136904768463029),(816,96768433053742),(818,3547451),(819,486439342794424380),(821,74961887183172657987985472),(823,34760011911194751254372374),(829,3514649),(830,3547417),(831,3416349),(832,3514653),(834,1080925489058799639),(838,3514655),(839,3547423),(841,3394570222326268510222),(842,215511796072494),(843,3187043),(845,788217906391629963),(847,3219811),(851,4464630027627373207574),(852,118761685909639),(857,3383607),(859,136905573990457),(861,3547447),(863,3383611),(864,8412728695499315708049),(865,47757034509324474644881438),(867,208923114831932),(868,80273610948675),(874,3547457),(876,3579028670707583410198),(877,14942313105852063088706),(879,15052993570294320398402),(880,1035908187906162790),(881,1765467133854670854),(884,3689727158897085054986),(887,1080944184179867760),(888,190221014786077),(890,34760196396650438494257174),(891,3514711),(896,3514715),(898,1116972981198831736),(902,75264524642111064458494120),(905,9187559539076595622088),(906,284744042757759830836367278102),(910,2957667),(915,1819515829424324652),(917,172627285393437),(919,1425511),(920,8301994203254759858316),(921,3121523),(922,3416435),(923,3449203),(926,13758505102),(927,101167352111273),(928,11806208973589243494429),(931,10551929453568162258958),(932,284754017539487811691310432281),(933,869290946961080477),(935,1035913683047768091),(938,3416445),(939,8892357563210836279438),(943,3383667),(945,7084369466306188484638),(947,2454431560583041301546289728946210),(948,13960323214),(953,4280131067192860672032),(963,80273610948632),(969,1558298802350678045),(979,87421711728779),(992,13872496542763148582935),(1006,15237947416834676031575),(1007,968380033428332691),(1011,80273610948666),(1013,864771402066083904),(1014,1950094376806252576),(1015,968365739173101703),(1018,1008886590141939808),(1019,8523224525001301680266),(1021,136343804395577),(1023,4464634531228745654297),(1025,15089887047995372142626),(1027,59378594439197),(1028,8412584596254762442899),(1029,9187487451792253632545),(1033,1035951066443358295),(1034,111612242813070),(1035,1121521666642092241),(1036,9530122315),(1037,1013397337870090382),(1039,123158188392481),(1053,1080950782457413665),(1078,24832032869),(1083,1059731987518848873676346228762),(1103,126453434687504),(1104,125359158403281),(1106,16108011694),(1107,3383583),(1108,7933045816479311978639),(1109,8855405529915917942896),(1110,1117019166458298457),(1111,11437373169657520209951),(1112,1117024664016519257),(1113,1288061931168718870),(1115,13960323270),(1116,13758750865),(1117,123154966519841),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,1013410532143898771),(1122,596758433233301089616807788576),(1123,123151745015835),(1124,106113543676043),(1125,34759864332708323501744142),(1126,96218407903247),(1127,126450682552347),(1128,13023838195441448722446),(1129,9187505493131415617696),(1130,1418687215110324256),(1132,8855473062466563088465),(1133,8855148803293056737310),(1134,123159664599129),(1136,127008090284182),(1137,13960044683),(1138,1040456872677785742),(1139,1026940026280788110),(1140,125358554357905),(1141,1035894441594331193),(1143,1080949679992873053),(1144,720663362090983566),(1145,10551929455768729026591),(1146,8855301932278463569979),(1147,101167351095319),(1148,1288061931168718862),(1150,1008911880251637793),(1151,896295497529737232),(1152,123708346867854),(1153,1013406134097330321),(1155,968374535870169230),(1156,11437526296992653131814),(1157,106114483200145),(1158,1441187618846343216),(1159,13423141001),(1160,10551974489564368805902),(1161,2629947),(1163,1121523865061171369),(1167,36574249231379233027620896),(1168,131956831944768),(1169,132506252411040),(1170,96218006151322),(1171,299616551934913580619228512281),(1172,819742552952848430),(1173,14429577351),(1174,3514721),(1175,1013397337870123150),(1176,1445708812874547232),(1177,123158187687969),(1178,1085491219751575712),(1179,3449143),(1181,4280081510002625740832),(1182,3383643),(1184,2842939),(1185,3416379),(1190,157787167096892),(1191,127008023118026),(1193,36574286124867378299011097),(1194,29319845722916825407553568),(1195,8264857497636577525856),(1196,1008893737302753326),(1197,125359426797777),(1198,36574249190831991095230496),(1201,2810167),(1203,3449175),(1204,1292580927314640918),(1206,3383639),(1210,1414162721943052317),(1212,1040432131183337622),(1213,9150593984536427307062),(1214,2892119),(1215,9150593972441799458873),(1216,1026942225639629000),(1218,4243165516503265656902),(1219,96768768688287),(1222,1013406134097363089),(1223,15435964440),(1225,96217939001494),(1226,1085473625686343855),(1227,11437526291494759424041),(1229,18136064257745605194104854),(1231,3416411),(1232,1121528813668974797),(1235,869290946961080462),(1236,1013422627845570719),(1237,1085473624679514269),(1239,12765664863547531157533),(1240,8744801653059095150758),(1241,1040432130981970062),(1244,1035913683047817277),(1246,105558955417664),(1249,19647110820264355939139598),(1250,972895731307700371),(1251,131956831805579),(1255,132505715417264),(1256,8855446081007416115342),(1257,13960298511),(1258,15033663581),(1260,1080987070167130256),(1262,136351858475181),(1263,11806208971939372072977),(1264,455617245211614288446318968863),(1265,3039553),(1266,7084382987553988771984),(1267,4280131049598526881824),(1268,4280058992004488953888),(1269,284754017539487811691310432278),(1270,13288718417),(1271,132506453704913),(1272,11806208971939439173661),(1273,896312544523829383),(1274,4685689757393953241241532473016346),(1276,131956832206944),(1278,9187505493132287672477),(1280,1116979576859156510),(1281,1117015859333177401),(1282,8892357587952868188364),(1283,1026944424528289937),(1284,1666398390298755122),(1286,9187505493130878361745),(1287,8486322025257252348046),(1288,136343804387383),(1289,1040455772025577647),(1290,8523422700977024843915),(1291,1085495066498539680),(1292,1085473625417785500),(1294,1711434386572542012),(1295,36574249208843640758485018),(1296,87971601760391),(1297,788217355763269766),(1298,87421711687819),(1299,96216797241383),(1300,544998780790300701),(1302,594269253126143733122208104478),(1303,13651108582383788974135),(1304,1080990364205138054),(1305,1008859097451667511),(1306,34759015656393339046199318),(1308,1121528812326477993),(1309,2804242887868810346502),(1310,11585073225236054728730),(1311,16108011578),(1313,1116998271308333089),(1314,1085497268072218825),(1315,126458200195277),(1316,132506252443864),(1318,544998784414523480),(1319,1080959577744744497),(1320,1085463728873529489),(1322,1589806406348177440),(1323,136352328237113),(1324,91819892490375),(1325,8412728725739308417174),(1326,123709488177302),(1327,8412728725738905755798),(1328,127008023068814),(1330,136355548954671),(1331,8412710711340798935190),(1332,114362766712991),(1335,1026944424662982860),(1336,4464634546622243987481),(1337,1013430876397363357),(1339,1121521666642092236),(1340,136352328261805),(1341,111063963263111),(1345,13872496542762007986201),(1346,13872496542212252172313),(1347,9187577558973267247304),(1349,111063963394207),(1351,8486326530506415587462),(1352,106115020226720),(1355,136904768684244),(1359,123708548317340),(1360,9187505493131415257245),(1361,34760196374128038619848726),(1362,963886330949066886),(1363,1117024664419754081),(1364,522470888994996256),(1366,116010759012502),(1369,1121523862846480534),(1370,3394534208372723671062),(1371,1013430876196315281),(1373,1288112510515544095),(1374,1292566082363932698),(1375,1121520016703504534),(1376,1441187618644819997),(1377,1026919682631073959),(1380,132505110650929),(1381,7626978365443625745080110658355225),(1382,29319698112917294823981070),(1383,10551803340134145040406),(1385,16174424203),(1386,127008023134358),(1387,190222021771290),(1388,8412728725738905321619),(1389,9150449851754554531870),(1390,3579082729849385910298),(1391,1562812850090295378),(1393,114362498146449),(1394,108862389870731),(1395,16926990841650492131721238),(1401,87971601793169),(1402,72541378852443939053887520),(1403,1035923581605855366),(1404,1085481872359006368),(1406,3984911086825068953632),(1407,32644576212312191175950361),(1408,1085497268072161425),(1409,131956831862838),(1411,136351656190009),(1412,26106183779),(1415,1035945575999684808),(1416,3039579),(1420,74962256293718160435437736),(1421,86871887831067),(1423,1121528812863414441),(1424,616567892894588977933727752392),(1426,123709823778905),(1428,2332729673507802039258933757231136),(1429,10551929453568162258970),(1430,3394570222326268510230),(1431,1116998272918437945),(1433,116010826260627),(1434,1121528813870416097),(1436,127008761045127),(1437,1121530463808970968),(1439,30831298194872739230449698),(1441,80274080784430),(1442,1558296053571608607),(1443,74961665925842512922607766),(1444,1035947225669828810),(1445,36573843362462369485094944),(1446,710635919714376543991970873366),(1447,123709354016928),(1448,132506990280809),(1449,96218677297287),(1450,127008090284242),(1451,4280058989255642660890),(1452,1121528814205984976),(1455,11806461178467112640544),(1456,96218408804491),(1457,1040450275607920774),(1458,616566985867583820107105140768),(1460,824254949747802259),(1461,596758433233301074223644999712),(1462,12987052816778589241376),(1463,10470252679),(1464,8855301933380122583070),(1466,1445719259778662482),(1468,11585253399457786454071),(1469,1026944424662982859),(1470,7017998475369454239003046335037446),(1471,36574249208858482286215193),(1472,10469515325),(1473,127007150432391),(1474,8855148809891133005857),(1475,136905372475561),(1476,8597218666330316988586),(1477,4280162592940008030282),(1478,14021083914121372983325),(1480,4021727996733640753158),(1483,7121258451406152687760),(1484,136903694680181),(1487,33853944717761840547381292),(1488,7707602885330361681725441530462274),(1489,824246153520488583),(1490,916178996508921049908308009042),(1492,968361891486376071),(1493,36574286079816538886766617),(1494,10551929440373620023313),(1495,4243188033947955306518),(1496,69519064258371369843417120),(1499,1666456664415027250),(1500,136354476007629),(1501,11806353092076122865689),(1502,127008022683795),(1504,8486322025257252274310),(1505,33853944681719847509622818),(1506,11806461178465904492561),(1508,1085473625686147217),(1510,132506990485703),(1511,1085463728604979342),(1512,188022327369750),(1513,1085473625417687185),(1515,4464548965583463874585),(1519,29319845686869884500394006),(1520,828762948495466634),(1522,8892357587952868188320),(1523,132506252042379),(1525,118761685508231),(1526,4243192538101029683222),(1527,864787346461286464),(1529,8560329705972183711912),(1530,100616455241874),(1531,1558290556013469727),(1532,127005875232903),(1533,66498779238543056822231180),(1536,1121521666105204940),(1539,1116979574979878942),(1540,136905372664009),(1541,136904701386921),(1542,16711819465),(1543,1121528812326723753),(1544,1441187618846343200),(1545,1441187618846277664),(1546,103916131229846),(1547,1540294300385599510),(1549,16443408573),(1551,7084346957107501006992),(1552,87971601760401),(1554,132504708784326),(1556,3579064702804949336096),(1557,1540294300385599558),(1558,106115489988641),(1560,616566985867583820107105132576),(1561,10551803352778595885081),(1562,819742003734659211),(1564,87421711761553),(1565,1117015867454546120),(1566,972895731307503763),(1567,3394592767815082098710),(1569,1121515068766748853),(1570,116009685147786),(1571,824246703410593939),(1572,118761685704839),(1573,819708464468779062),(1574,8265082702908995412124),(1575,132505111232683),(1576,3579028674007930372128),(1579,869290946491195534),(1580,1711427238203187229),(1581,96768164479022),(1582,1026938922607952007),(1583,1441218405574549536),(1584,14020966698481915174944),(1585,117269494144196338226946082),(1587,1026944424931295389),(1588,8412728726288929980573),(1589,11806208973589042167833),(1591,123709823385745),(1592,6368924221690545833409223779008552),(1593,1666398390298886226),(1594,3579082729849386254368),(1596,62871485063661584923639834),(1598,15435513903),(1599,96768768655505),(1601,8597178146578054250641),(1602,1049465169229701254),(1604,1040437628540108969),(1605,26297162157915291007500302),(1606,544755278406032920444406988938),(1609,118211459817607),(1610,36574249231377032460853280),(1611,85771571175457),(1612,1008859096780365847),(1616,1026938924285812871),(1617,1040432681274695830),(1618,788210208669253766),(1619,8523413684433464967302),(1620,8523364123945299263635),(1621,1040449722161291411),(1622,11806208973588706598929),(1623,74960522092585459152912544),(1625,968361891486474387),(1628,127008761372838),(1629,8523413693779313803398),(1630,8486326528305781686406),(1632,13651113095329600725047),(1633,8707899145067970306094),(1634,11437499272096421175334),(1637,127558852731046),(1640,11806208973588639514641),(1642,11806208971389213605905),(1643,828762947891486858),(1644,74962256293708263219937418),(1645,36574249231379231148539929),(1646,284752505349182113926925770778),(1647,127007552954503),(1648,4543710409148386094868209466605594),(1649,8412728721890346262685),(1652,1035947225669755014),(1653,36574249208858484165500959),(1654,70428415458692594754764934),(1655,12617969311018801094687),(1656,98967590600762),(1658,1585320401054203933),(1659,711622073411887134),(1662,13288988811),(1663,8412584591307564245127),(1665,8412526042313250930856),(1666,34760196378635488349913117),(1667,810742502202261534),(1670,544998782333837341),(1671,544998782669381661),(1672,36574286124867380446691360),(1675,824250002012627091),(1676,96218878623886),(1677,1116978476005138460),(1682,100059450695703),(1683,436897547869749274),(1685,188030850367555),(1686,126456722620463),(1687,1540350377290555462),(1688,79172958330896),(1689,1013428677642551452),(1691,8486150848332190588975),(1692,14832705692),(1693,1121502421899878560),(1694,1558308698827866138),(1695,96768768532615),(1696,96218677321867),(1697,13651135613327737577527),(1698,129757808771242),(1699,1589803657770450986),(1700,1085458779393343534),(1702,1121528814205984944),(1703,86444690144583328991543327),(1706,12765664860797879672863),(1709,1117024664621359272),(1710,8855405544759794778142),(1711,86871888371745),(1712,1121523315976298665),(1713,131951998918686),(1714,131954280759343),(1715,752189109372567687),(1717,123708615549073),(1718,106115221553185),(1719,12618117935304398225478),(1720,1085492868750590150),(1721,118761685573767),(1723,75264192533088968766881824),(1727,136354474958935),(1729,126454440779806),(1730,9187564044322805768351),(1731,136354475982937),(1732,9187564043223428407462),(1737,96768768655499),(1739,101167352152230),(1740,7121294485151041167390),(1743,1013430876934512799),(1745,128106460790951),(1747,131956428505135),(1751,8412728725739174199456),(1752,9150598488137800417440),(1753,8855153307995283177584),(1756,1121496924677357718),(1757,87421510402183),(1760,11585046203638290464813),(1761,118208171556999),(1762,1121528813870096557),(1764,824246703410618515),(1767,1080925487582617655),(1769,788217906391654539),(1770,869295895300268189),(1772,6752296548333794738314),(1773,131948911779867),(1774,126458870366255),(1775,114360954577031),(1776,1558296054108479519),(1777,8892339555959554949153),(1779,3394570237169742635030),(1781,8412584591307564245134),(1782,123155906691105),(1783,859185701154617269142688104474),(1784,105563720744993),(1787,126458199654539),(1791,8855202854738076377137),(1794,819742004003135622),(1796,1121528811319795872),(1797,7674638264414590042248),(1800,8412728729038313152669),(1801,75264524538501884481355806),(1802,963879732268687506),(1805,100616052662407),(1808,131949516464240),(1810,1116992770998689846),(1811,1117010367546597430),(1812,136353803870266),(1813,12987016787981905428497),(1817,12618117945200002408470),(1818,968375087236792467),(1821,132506722246832),(1823,67706967134359789363265632),(1824,126454441320478),(1825,136904768422068),(1826,114860719424551013466398832),(1827,9187577554575019221164),(1828,869295894897623185),(1829,11437499272096421175318),(1831,98967590600728),(1832,1026919682631098536),(1833,828762948898177171),(1834,75264524642109965081100456),(1835,3039519),(1837,1035908187906162735),(1838,75264524610566624271114336),(1840,864744460742484032),(1842,15435423768),(1844,1008905284121591904),(1845,85771571437601),(1847,86871888060443),(1849,117658347847703),(1851,810742502202146832),(1852,10469744698),(1853,1035926881885814886),(1855,132506721845393),(1856,11437373169657520111647),(1861,11806208974138932191257),(1862,94911671369464737698267180),(1867,1585329197751205905),(1869,1080927140004159539),(1871,4243188034501402165270),(1872,96218878451854),(1876,1040432130646196270),(1877,788217906391629969),(1879,193520556703776),(1880,96768768688267),(1882,100617126535303),(1883,67705601827569014437240891),(1884,824255500577480846),(1885,1121530463808970936),(1886,824254950418817166),(1888,123158188507169),(1889,1540340481685913687),(1891,123709554950289),(1893,828762946549137542),(1894,1121502422235340957),(1895,96217938968603),(1896,1418650926796947470),(1897,1026944424864317652),(1899,1080949679992610877),(1900,9187564041576979857568),(1901,1080949679992332315),(1904,8265010643115799986209),(1906,11584821018158558404634),(1907,284752808613717738307371589654),(1908,11843327642267988451354),(1909,777520038599202472565867233302),(1910,75264524642039038728429600),(1911,1121528813870317752),(1917,100059182260251),(1918,13651108582384124518455),(1920,1080925486911315991),(1923,1080944184179867695),(1925,53330206531615),(1926,136345952133178),(1927,93469629595694),(1930,1121502421430018193),(1934,1080949679992872993),(1936,75264672184532411711291573),(1937,869295894763380881),(1938,34759864332723166975877142),(1939,1085473625686122641),(1940,96768432914478),(1941,193520556769312),(1942,132504104607790),(1946,10552186154348875866134),(1947,126454307012669),(1950,75264044855604722401665196),(1951,1288115257482666006),(1952,1022435325195247754),(1954,864791189852258327),(1956,2398342472748729884686),(1962,4543735177018403161154422807068812),(1966,34758831188952601950732314),(1967,1121528813870252205),(1968,1121528813869990061),(1971,11437499272096353927190),(1973,3025599326898532638734),(1974,1558308699163516954),(1977,2398324453952576544793),(1978,34760233245086644238139423),(1979,10551929459065653248025),(1980,132506990280849),(1982,8264533202173818232864),(1983,13288956046),(1989,1000285777286429109445917474850),(1995,1035951066442899487),(1996,1035951070201561121),(1997,1008911871862104089),(2000,1080987070233444441),(2001,96722920871102612439957536),(2003,123155906273310),(2004,127008022577291),(2008,34760196374116493747806230),(2011,96218006151315),(2013,100617059295383),(2015,869290946021433483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360860 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3292036c06d1165 0x1640998021084a 0x4ce07784d91892 0x7c43f5805f0155) (w 0x4cc0418063188a 0x14077810301ae 0x16426c8c4900ba 0x17e0468b4280bb)) (q (w 0x11fc01085ed1155 0x1364624845d194a 0x3bc5b1805f01de 0x17402c84d91892) (w 0x2a1c1b18da680bf 0x11e47d48021097a 0xab423e88e908fe 0xcd426c8c4908ba))) (q (q (w 0x17c033805d011e 0x17c034820500b2 0x109402c405d80b2 0x1364624805d1d96) (w 0x3bc251405981de 0x20f202cc05900bb 0x293c1d7405f80da 0x16426e8e1480c7)) (q (w 0x2e0441b405981de 0x107c10440698a9e 0xd42be845f08c2 0x16409a408f805a) (w 0x23e298808e81af 0x1f3a099c2d31029 0x23c02f4135811e 0xb422f841f0206)))) (q (q (q (w 0x4c46f6813509ba 0x124406b80ef00b2 0x2d4c65c88a4811f 0x1f1a09ac5cf0baa) (w 0x4d422f417d9e16 0x4c4649847f005a 0x311402c80ef011e 0x23c02380d709ba)) (q (w 0x4c2023c0d709ba 0x23e077802d00b2 0x34445285cf1971 0x23c22e845f08f6) (w 0x11c06b84dd188a 0x11e0778059186a 0x128a02cc5d51515 0x23e02380ef025a))) (q (q (w 0x82068c3430675 0x11fc40f40d79f76 0x2d8c5118af68263 0x17409584d9084a) (w 0x329a02ec04701de 0x4d6047845f005a 0x23c01a84dd1549 0xb404f81f4811f)) (q (w 0x2a2c077813508be 0xb6023805d011e 0x2a2c01080ef1cb5 0xb4023805d011e) (w 0x23c04f845e805b 0xb2077c04700ba 0x17402380ef14f6 0x1461a402d811e))))) (q (q (q (q (w 0x1761028a06808f 0xf7a047c61f0c6d 0x81452d40ef840a 0x6861028a5e826b) (w 0x29ba0f0c20512b5 0x8144734209840a 0xad61028b208417 0x42171c20514ed)) (q (w 0x8146004011840a 0xcee1028be4866b 0x31a21efc2051141 0x81440b4459840a) (w 0x128e1028ca088f3 0x239225fc20518b9 0x81467f44d1840a 0x135e10284d689b3))) (q (q (w 0x260226ec20513dd 0x814681451d840a 0x153e1028dea8a83 0x27f22bbc20514cd) (w 0x8145504579840a 0x16161028e508af7 0x35c22cdc2051429 0x81456c459f840a)) (q (w 0x136e10284da8b67 0x38422ddc20516f5 0x81463345c1840a 0x176e10287568b9b) (w 0x3cf2007c205001d 0x81413645dd840a 0x17861028dae84db 0x283213bc20504ed)))) (q (q (q (w 0x81456145f1840a 0x110e10284428bf3 0x1b022b6c2050ad9 0x81459a4603840a) (w 0x188e10289a08c0b 0x10ea0b8c20502e1 0x814386443b840a 0x189e1028ed28c4b)) (q (w 0x338a318c2051011 0x8141d5463d840a 0xa7e102829e8757 0x234a326c2051db1) (w 0x814240465b840a 0xc4610283108903 0x1062205c2050815 0x8141d14419840a))) (q (q (w 0x198e1028a048747 0xc82255c2050955 0x4440594205840a 0x1e0c35380028167) (w 0xbbc1c783248643 0x1f1c3ac86cf0f92 0x14193832085df 0x1f5c30f84cb05de)) (q (w 0x1f3420582ee8643 0x14ec7d387a30642 0xeba177c7d70c3e 0x2a8a190c7c916e2) (w 0xc963c187cd064e 0x19a642e811d05c9 0x19b61e583cd18e5 0x2382338c4f30f21)))))) (q (q (q (q (q (w 0xeda339cb55005a 0x19ca1dbc311024a 0x10f621e8675866a 0x1bdc5e881110f21) (w 0xf34178861b0e72 0xb5406946778796 0x1a0e60888388cf3 0xb4c1898f610bb9)) (q (w 0xf2c1e68a2e8627 0xf2c1e48bf68d17 0x1a2c39c87010d23 0x14c463a46998006) (w 0x1a6634c88388d43 0xcec2b084e91a55 0x14ac298885f0396 0x1c0439585230f5e))) (q (q (w 0x1cec39c86650dee 0xf2c1e482f10d16 0x1a6634c87cb0006 0x20e2352c4f90f21) (w 0xf2404846998d32 0x3b3c3e540918796 0xf2c1e486910a52 0x1ab628786728d57)) (q (w 0x1abe1e583c71add 0x1a6443285ed101d 0x21942f588628d63 0x1a2c00146bd8d32) (w 0xb92345c8390e72 0x1aac3e581030256 0xa341e583cd1eea 0x298433b885c8d57)))) (q (q (q (w 0x1aac36480a1084a 0x1af4358883905e2 0x19de34587010dee 0x1aae4c9814b0a51) (w 0x19a417287cb0206 0x1bdc35883cb0792 0x30ca334c68b0e02 0x217c41c87cb0356)) (q (w 0x13442dd81250f22 0x19cc345868d14c2 0x822360c6bd0cd2 0x15ac42f80f781ee) (w 0x2a404d87cb0ee2 0x1ac434c88650d82 0x13a41f7868b125a 0x19dc35e86690ce6))) (q (q (w 0x54c49787ae8cd3 0x1a4429487cb0296 0xa33bc3cb0792 0x19c426746698cd2) (w 0x1abc4be82b68ce3 0x1a2e16782aa856f 0x1dc203ac0e300e9 0x6b63e58f6b035a)) (q (w 0x1fbc36446998136 0x4b40b2816317ea 0x1a820b2c669104a 0x17bc431867309d2) (w 0xf2c1e480a9101e 0x241c0ca819d0d43 0x19a4412812d02ca 0x1dc451286c882cb))))) (q (q (q (q (w 0x6740e280bf1b92 0x209442f80051096 0x386c36446af8cd2 0x19a44128dc90a32) (w 0x14565884a8d63 0x203a35ec669104a 0x48c4c9833d0812 0x2094002884b02c6)) (q (w 0x1ac40e387710cd2 0x102425786c88813 0x219435e88690072 0x15542a382e908c2) (w 0x1cd438387430c36 0x1be4379896d0daa 0x1dc43c884f3099e 0xf1c35786b1038e))) (q (q (w 0x19a441283cb079a 0xc42f816510ba 0x4b435084d082cb 0x21a2204c669104a) (w 0x219429e8b65056e 0x212c0de880f0bda 0xade3348825000a 0x19434d8c4d11c5)) (q (w 0x89c4d98dd91b26 0x217415b80a912f2 0x5943d781bd0812 0x19a441280051096) (w 0x36e443442b790be 0x59442f8089047e 0x2a40cc85eb10ca 0x20942f7880f1f76)))) (q (q (q (w 0xb3c75c423f8cd2 0x203c054823f0bb6 0x20942f585ef10ca 0xe7415b423f8cd2) (w 0x5943d7823f10c6 0x19a441280051096 0xf1c338885c847f 0x1aaa15bc4090796)) (q (w 0x218c2f7880f1f76 0x1ce437b8701056e 0x6f411f82e90c36 0xf341e481650f5e) (w 0x2094002884b0796 0x59642f80030cd2 0x1b5443486b70d05 0x1c0c274861d0c3e))) (q (q (w 0x14c40488c751716 0xc1e583cd0792 0x212c0b287cb0362 0x19a4412885f000a) (w 0x19cc1ef894e8123 0x18ec1a18ca282cb 0x13a467e85a31e82 0x32e41f786731996)) (q (w 0x23340c6423f844e 0xade36a868f0762 0xfbc33985090415 0x1bfc39b866c8417) (w 0x29ca167c0030d22 0x34345c587af0a56 0xf2416787cb0c3e 0x11ec00183cb079a))))))) (q (q (q (q (q (q (w 0x24441c860510d2 0xe762dd894e859f 0x203c2f682cf10c9 0xb3c2f78862859f) (w 0x187c5c542cf901e 0xf341e484db0a56 0x24400188690796 0x1bdc35284ce87bf)) (q (w 0xf7c42e866d0e72 0xf2c1e385eb10ca 0xf1e431800310d2 0x1ebc36481cb1a2d) (w 0x34343e5809d0146 0x20941e586910cee 0x1c0416780910cd2 0x89c001866d0e72))) (q (q (w 0x20e43348825059e 0x1f2a04ec869078e 0x24434886770152 0x40c0dd40a3859e) (w 0x259c39b82e50c36 0x284c1f780a30dfe 0x19a441283cb079a 0x6b20ddc2cf0006)) (q (w 0xf2c1e48d6b0152 0x19a441280051096 0x26cc04182cf0122 0x20940dd85d10b9e) (w 0x6b641c82cf0cd2 0xf2404180a90d31 0x2094002884b0796 0x33b20ddc2cf0cd2)))) (q (q (q (w 0xd9c36486091c6a 0x176c21285c90baa 0x11ec51c81bb08b6 0x186c2f582e910ca) (w 0xe405186ff0e6e 0xb3c04883cb079a 0x20e43348825013a 0x24600181ad10c6)) (q (w 0x2761f4842301dd 0x1faa051c21f0d15 0x6b619b8ba3144a 0x6ee2db836d1c85) (w 0x3ba167c8bd0315 0x29425f42e58c56 0x24ac23f80aa878f 0x145a1e4ca61129e))) (q (q (w 0x15da1e5c1c71966 0x8e21e6c5430976 0x2af40c443df82ba 0x1dbc0d387c88813) (w 0x28b225fc2f70f1e 0x57420444cf91b6 0x142629887728813 0x7160e28a551c55)) (q (w 0x1d0228bcab70411 0x6fc4ef4547836a 0x226c5af88448b6f 0x213a2ddc8571062) (w 0x204c438463b9a4e 0x19b67298d968cd3 0x2e1476b894d0315 0x10dc5e146718fae))))) (q (q (q (q (w 0x1ff4338817318c2 0x1a1c3aa867f1dae 0x3e8c3dc8ac1046e 0x1f5c0c588a70d96) (w 0x3e8c3388271074e 0xe9c0c588a70d96 0x196439342718fae 0x6c216804f04ea)) (q (w 0x149c0b9864f01be 0x19fc3aa81890de2 0x1b2c36688a7127a 0x2a3a06fc0910a76) (w 0x8dc0704527851a 0x1b5433283af075a 0x42c0d48a3481c3 0xf143a042378696))) (q (q (w 0x19c624a835e878b 0x1dea33bc2551bfd 0x19fe3ce81c11872 0x1b5433e803f0761) (w 0x2a8c42b86f90696 0x40c41881c9182e 0x1e744c98b69124a 0x17bc258403f82c6)) (q (w 0x1ff43bd803f0042 0x58c33f88730826 0x58c61c80910006 0x12c61a585b6807f) (w 0xe8c44d8e210ffd 0x1be436a84b110ae 0x1e7420c84e9182e 0x311c0ef8831092a)))) (q (q (q (w 0x72c7db802102c6 0xfc43f80030ef6 0xfe0b18c3910e6 0x16e45718b4f0139) (w 0x263404ec8a508fa 0x240c04e44b1839e 0x2760e784b101d6 0x21fc7d08f1d0989)) (q (w 0xc4398495013a 0x3e84262409d807e 0x6cc439849510fe 0x3ae3dc879d0ef6) (w 0x18c365893d0aad 0x54c00288571326 0x140918845060e 0x1e743bd81b310e6))) (q (q (w 0xc01f809d0f72 0x12c61a583c480c7 0x14ac37b82eb0ac1 0x125472587490d72) (w 0x14942958d9e85d7 0x1b1437b870104d2 0xefc44d8387147a 0x744175834306a6)) (q (w 0x6cc0a984b110ae 0x9a624a88310ef6 0x1e7403181df108a 0x27407587b910e6) (w 0x9a2031c003007e 0xe0a0efc3290222 0x1b5433283af0cee 0x9a4381855684d3)))))) (q (q (q (q (q (w 0x20c40028857060e 0x18c0a5884503be 0x2743bd81b301d6 0x1e74439803f0f72) (w 0x2a41fd403f8006 0x4942d9846f0ed2 0x1b4c4968f2a80c7 0x2ccc27483430b6e)) (q (w 0x844528ad511c2 0x1e7404c80a90ef6 0x18c187887f10ae 0x276002803f024a) (w 0x138c0f188b90669 0x3cc0b188a5154e 0x2740cc819b09a2 0x14092806310fe))) (q (q (w 0x54c2334063807e 0x215c3dc83070696 0x21140ce81d10396 0x14c44988c10813b) (w 0x71c4c98a4e81d7 0x151c1d887b902c6 0xd2c0ce803f024a 0x66e3ce80631062)) (q (w 0x2b5465d8491176d 0xc1c51e41df914a 0x77c4c9814b02c6 0x66c36586bf0ebe) (w 0xfc092800910ae 0x18c418800305e2 0x24b407184e28337 0xd7c39584910d8a)))) (q (q (q (w 0x66c3ef87b911de 0x1e74178809d10fe 0x20c401f81250006 0x2292031c19d00c6) (w 0x21140318fb71952 0x1da201fc03f024a 0x22ac2d9806388de 0x1f5c47c8083001a)) (q (w 0x21dc3468845007e 0x1442b800d1156 0x211401f87d71bb6 0x21dc34680bc813b) (w 0xe3c01f87d71bb6 0x21cc0028857108a 0x215c422838f013a 0xc0c0f440bd800a))) (q (q (w 0x1541ac83550d96 0x2dc036879d114e 0x2f408181890812 0x221c04e8873092a) (w 0x376c1c782950006 0x215c422803f0fae 0x1442b841d000a 0x158a04ec03f0fae)) (q (w 0x106410485c108de 0x12cc2bc889a817b 0x12543ce809d1062 0x38e00180bd10e6) (w 0x7840a580ff1919 0x1a3c2b18bad08de 0x15842748c170df2 0x1dec05e887301c6))))) (q (q (q (q (w 0x8643ce8003001a 0x274418803f0fae 0xfc6ed87d6817b 0x12742958c6e81c7) (w 0x1f5c10c84e901c6 0x27441880bd007e 0x38e05e8ec70006 0x2f4071805d10e5)) (q (w 0x21146ed8714817b 0x75c42b834b01c7 0x86405e819d0f3a 0x1f5c001809d1062) (w 0x19f400b409d807e 0x1be404286d50d1e 0x5e0488c171196 0x1d544cf89431c89))) (q (q (w 0x27476d81890d0e 0x27441d803f0fae 0xfc3eb8219007e 0x108c4e98270817b) (w 0x1f5c76d85b308de 0xfc0028857170a 0x3445587b90a76 0x66e04e80bd1062)) (q (w 0x21cc24a86851659 0x3b6c3dc853b0336 0x1442b8b850fae 0xfc04e80bd1062) (w 0x1bc2c780b2813b 0x2f60d8829480df 0x1b6a0cdc0910cb1 0x24436f41b18122)))) (q (q (q (w 0x786048865083bf 0x2ca2134c0910ca9 0x2443b342718122 0xc1e0488b9e85d7) (w 0x2e821fdc0910b29 0x2440af441d8122 0x119e04884fc82bf 0x5520acc09102b1)) (q (w 0x24407d41558122 0x3ee453818a8123 0xba237c0a10ddd 0x61c58d402f800a) (w 0x11e00680468963 0x6b2262c54b07e9 0x81c0c241ad800a 0x81e240864c830b))) (q (q (w 0x7fa240c0050bf5 0x69c00b41ff8996 0x13f60178856802f 0x151e08e89691655) (w 0x158a2c7c2271b11 0x924007459582e2 0x2a1219fc2ab067e 0x212415b85b78e9a)) (q (w 0x1f1c3c680390ff6 0x1f6a15bc07b044a 0x1ec55d8783150a 0x1b3c45388bf0072) (w 0xabc15b83b10d96 0x40c094812f0556 0x17ee11280a70a2a 0x40c12a838f0811)))))))) (q (q (q (q (q (q (q (w 0xadc2fd8039061a 0x40c094812f055a 0x1c411280a70a2a 0x14540978009000e) (w 0x4bc48084be825f 0x145401a8129000a 0x1e72097c003014e 0xe2432b81e1020e)) (q (w 0x41e3fe8887108a 0x1461bf80510701 0x38a15bcee9075d 0x1ea071c34b0216) (w 0x1e721c0c10309a2 0x9cc32740e381c6 0x7043cd4389872a 0x2a442a045158ef2))) (q (q (w 0x183c12883748bf7 0x195a307c3c31522 0xb4c307464d83c2 0x80e10182a28c1f) (w 0x3edc28c8d671445 0x19460ce8e6b0152 0x195608080331445 0x6743d68fb71f7e)) (q (w 0x19520dbc1c3036e 0x6dc5f78fb70a32 0x6de0e1819d0ca2 0x25c15582d117dd) (w 0xd402c4651833a 0x1464511819900b3 0x67405482ad1f6e 0x70c0db86511cd6)))) (q (q (q (w 0x19461688c7e836f 0x8a410f827b0bf5 0x183a10fc2d10136 0x1f5c23f8a911c26) (w 0x194410f8f990bd6 0x3b046f6800505a2 0x6ac2a5819d036e 0x17946f18d06836f)) (q (w 0x3e641708f7905be 0x17b47608ded0fae 0xdd210fc0210bde 0x189213dc00505be) (w 0x2f4c548827b06e2 0x127213dc2e11356 0x104c00182df8a62 0x40c095814b0226))) (q (q (w 0x14640808c390dde 0x842f6827b007e 0x5dc065427b800a 0x3c9c04c8c3908fe) (w 0x9ee13d88a505c2 0x1cf406582850101 0x11fc1708bc915a6 0x67413d8f1d0132)) (q (w 0x6dc10f80210bda 0x1faa13dc54b0356 0x11fc5698cdf11e2 0x125c42b88550132) (w 0x17b40e1819d04f6 0x6dc10f80210bde 0xb7a0e1c54b0356 0x16d40a5811309e6))))) (q (q (q (q (w 0x140cc81970206 0x39ac2a5881f0a32 0x34c4538427b833a 0x39dc16e8d3b0efe) (w 0x4c3ef8b970226 0x26ac001827b014a 0x1dec002819f0a32 0x87c0e1881f1cd6)) (q (w 0x6ac0db80210bda 0x6de2a5819d0382 0x14c41c384b508e5 0xb7469d83c10f42) (w 0x26ac08980110006 0x1e1c3ce87df172e 0x140cf81b70a96 0x842f6819d0a32))) (q (q (w 0x13a47778d7e8383 0x11cc4f5849d0686 0x44c001814b0a62 0x1e743cd81970206) (w 0x7040528a210256 0x67401085ed0bde 0x140cf81b70a96 0xcc02c8b528383)) (q (w 0x2a47db81991446 0x1660ce85190382 0x37b20e0ca911c9d 0x166735854b00b2) (w 0x17b40e1cbef0041 0x164151421f90ae 0xa8a13dc1b70a96 0xe12142c54b036e)))) (q (q (q (w 0x25047b642a39da2 0x40c19842df8706 0x11ce74d883086eb 0x2b9a2c1c5830c2d) (w 0x19461a985b58216 0x328a32ac2f10f2a 0x289c1c242138426 0xbc432846599212)) (q (w 0x28f4489852c8cef 0xd0c107832a8cfb 0xe1c12a83bd054e 0x1ae43628a3d070a) (w 0x249c3c6432b85e2 0x20da1dec8491e1a 0x9a4090467f82ba 0xb1c16288fc8243))) (q (q (w 0x1a160db87828d07 0x932345ce490041 0x2e1c727836f073e 0xb4440581c0849b) (w 0x1e742f38ded033a 0x7066f6890b049a 0x93600289dd1e45 0x5741788531143d)) (q (w 0x30b4348c3870f1a 0x67c3c187a10006 0x93472782db000a 0x37b40db8d5f02fe) (w 0xb44101424d8a96 0x9346f685ed0042 0x1e72101c1b70a96 0x1a446f682031e4e)))))) (q (q (q (q (q (w 0x140cf8d5f0f06 0x152c0bf87a10006 0x524735417f836e 0x49c02c41498a96) (w 0x6740db817f0292 0x49e018879480b3 0x1fd20a4ccb307fd 0x32cc464848b1442)) (q (w 0x18020bfc059033a 0xb846d3420385a2 0x9340628414849b 0x65c02d82030042) (w 0x6cc3ba8ba90116 0x164093817f0f66 0x6cc3ba824f033a 0x164093817f0f66))) (q (q (w 0x17404c824080b7 0x16c0ce80ed00b6 0x31645b85e08117 0x1ee43db847b07de) (w 0x23fc23d80c481db 0x102c07681b30ef6 0x67426585ed0bde 0xb744a78416818b)) (q (w 0x1434287856d0a3a 0x11ec491833b01a6 0x164062812681db 0x288a045c08b00b6) (w 0x19cc02b8fb7138e 0x8402d819d01da 0x28a40a240c58116 0x3144d4820882ff)))) (q (q (q (w 0x22c010805b033a 0x8842878ec680b7 0x22e0ce805d05a2 0x16c045840b0511) (w 0x21f404d863e8117 0x1c742d640c58bd6 0x3142c0820d0806 0x1d0c30b86370c72)) (q (w 0x392c35a86b30e6a 0xd4c001861f05e2 0x49c1198f151106 0x2f4a062c2d1107a) (w 0x80e0028e5d195e 0x298414585d30551 0x21f404d802b0cea 0x314101887f0bd6))) (q (q (w 0x10343e782d10216 0x67c0ce808b1bda 0x16c02c8127000a 0x6744858e3e8057) (w 0x332c43e408b80b2 0x35b412882430bde 0xac01080590116 0x1746d3408b80ba)) (q (w 0x8402c808b05c2 0x145c2b040598056 0xae01585e68117 0x12342f08c830c21) (w 0x22c015883b05c2 0x16c0ce8059081a 0xa242058dec8057 0x1ee2015c05b0056))))) (q (q (q (q (w 0x26c7504059828a 0x2874399861680b7 0x1ee2045c7db1402 0x31643f87d7034a) (w 0x49e4cb8b3f0c2d 0x5162928b111411 0x4ae095819d1441 0x325c3b781b30f59)) (q (w 0x37c402e84be834b 0x3b04095802b00bb 0x3b02095c12b0056 0x9da02ec02b00ba) (w 0x6ce15582ad0492 0x19ca101c02b092d 0x6740a4422189d2 0xfd424441498406))) (q (q (w 0x524101802b033a 0x32c12580448293 0x52440f4045818e 0x69401840c78056) (w 0x6fc01841498056 0x4ac01587eb0026 0x67428c819d1966 0x82015c0c70292)) (q (w 0x10fc022414994a2 0x4ac0ce850d0412 0x67404c85b90aca 0xae01580c708fa) (w 0x172022c2a50041 0xb426f402b8056 0x82016ca5d07ce 0xb54010405d8136)))) (q (q (q (w 0x288c65d8af6818f 0x32cc5128ba903ea 0x139a095c3cb038e 0x820d2c4e509ae) (w 0xf8477342039f6e 0x826230854d08ba 0x35cc64289170461 0x5bc51e4233800a)) (q (w 0x19ec4a1814302da 0x50e72586b90d6a 0x304202dc05b0041 0x77c635865d06b2) (w 0x379c453842b0d96 0x5b6086806d1166 0xe2c36583030811 0x3b04459816d114e))) (q (q (w 0x43443c87f3109e 0x395c6a1410d8f9e 0x6c438b416d91e6 0x9061c7895c82df) (w 0x3caa124c67f0809 0x9243e4424b87ca 0x208473784048493 0x924002827f0f8a)) (q (w 0x187c5d282708493 0x1d7c4b68531092a 0x3bba126cf2b0e0e 0x85a127cebb1e42) (w 0x3c9441042518592 0x3a7c41e42a58f8a 0x141628216855b 0xb6e1d482fc8593))))))) (q (q (q (q (q (q (w 0x2cb217ec4851631 0x12540ae888f0122 0x25ec27884ef023a 0x16bc058409180f6) (w 0xc0e08e8f668163 0x934554838f0fd1 0x3ec21d4c4f10c3e 0x13c43ed83cb823a)) (q (w 0xdec3eb43e592f6 0xffe3e487db15b6 0x1b8a204c11d1e49 0x17342b3426984d2) (w 0x19f413f87a8881b 0x28fa20ac38f1a1a 0x6cc651425184a2 0x19f20d9c2270426))) (q (q (w 0xe3c51e4213871a 0x27d220bc85b106a 0xd0c056443f8206 0x1a1c4a183f305f6) (w 0xe3c33e40ad9166 0xe3c21f80ac890b 0x39e41a340ad82ba 0x10fe10c8ae6868f)) (q (w 0x19dc3c7448985e2 0xe7404a44d79046 0x88403d409588f6 0x259c76184548443) (w 0x2b34344841f08c2 0x12540ae88f91ed6 0xbc41a68ce0873b 0x117226fc97b09e2)))) (q (q (q (w 0xe2c7c544e598f2 0x7840cd80d5178a 0x1dac38880850daa 0x1394230847f16da) (w 0x45408d839d0106 0x3c94414882b0fc2 0x5740c384df0812 0x13c420440d5892a)) (q (w 0x14c43fd8d108237 0x19cc04a84e9107a 0x14c413841e19092 0x1f9441e851f09cf) (w 0x39cc353450d80f6 0x1ec3c687fb0a2f 0x212430f818703c2 0x2b401041e1906e))) (q (q (w 0x147642d80ad852a 0x1244569800b15a9 0x213c0f6863b0ede 0x13a40ae80ad0002) (w 0x1e3a005c0950ce6 0x2c03d8405015a 0x2e0f0851d02ba 0x22cc47980830701)) (q (w 0x105c362868d11f2 0x1e3a0f6c15d106a 0x19cc0208677090a 0x57420a80d48703) (w 0x5b441140d5892a 0x7b41c0807b01aa 0x2e00581e102ba 0x2da06ac1ef1971))))) (q (q (q (q (w 0xa0b6c4b100d2 0x230431a400b8016 0x182415785a31826 0x18d20f0c61f0c1a) (w 0x16643ac85a3117e 0x187c2ec85c70c96 0x304c56486348703 0x1d743ac86d5117e)) (q (w 0xe3c0f085d90c96 0xe0461241e18c3e 0x13a41c783e91602 0x3b044918a431b62) (w 0xac0ce81a90f1a 0x2c0c3851b08fe 0x18d41c4823c8703 0x1d4c17686650c72))) (q (q (w 0x1f740a287030e86 0x213c29884f11eda 0xac1b484951f36 0x8f630f88510fd2) (w 0x158c3c7852b16fd 0x19fc41b885b047a 0xac1b4819d0702 0x2c194851b08fe)) (q (w 0xf84645423d8006 0x107c22d84550106 0x20dc42d86331a7a 0x11fc24a83810cfe) (w 0x8f40cf811d0a36 0xc005802b06d2 0x2c07188308017 0x13a4339851e847b)))) (q (q (q (w 0xbb43fd837a85db 0xe064248845107a 0xbf404d85d31365 0x125403d44059ad6) (w 0x1d7c45f8615047e 0x1fec1d886cb0d9e 0x15a43b682c10c3e 0x17b401082fd080a)) (q (w 0x2c42488450702 0xe060418acc847f 0x20c4538abb0365 0x5741d882cf0d96) (w 0x13c4339807a882b 0x14761bd845589d2 0x31ba11fc0ad047d 0x8fc11e452583aa))) (q (q (w 0x2cbc1bd883c847b 0x2422a6c2ed1092 0x12542048f751612 0x20d4178888300f6) (w 0x8f40f6854c8123 0x24f45be41ed847e 0x21c04281150a5e 0xe7479282710e0e)) (q (w 0x19cc03d897b16da 0xc043f0804108d6 0x5742bf834d12fe 0x8841bd439d8a9a) (w 0x8863b587750b22 0x137c08e856b1051 0x22cc08184d100f6 0x1b4c04188a7125a)))))) (q (q (q (q (q (w 0xb041d882cf0d96 0x5740c3839d0442 0x40c38a42218a9a 0xb3e33984d10082) (w 0x137c204837b1051 0x26c58382cf00f6 0x15340ae81ed0442 0x61c11e85ed0042)) (q (w 0x295c21f41ed847e 0x212441a815d05e2 0x19cc1f780f68443 0x8c27a826881ef) (w 0x33bc0ad815709aa 0x1254595811d1d02 0x1acc4b680f700f6 0xb041d886cb114e))) (q (q (w 0x1492011c7e50afe 0x151c61f84b10a56 0xf8403d8495023a 0x35ac22e820b083e) (w 0x8c3b6847d0136 0x208459785ed0042 0x8fc0f6823d0442 0x14e408a8a3a8047)) (q (w 0x24f402488b31a7a 0x21436586cd114e 0xe342ae8cad010e 0xb0407b87a900f6) (w 0xd3418087e104fe 0x8862f6815d0442 0xb3e33984890081 0x12469e85391475)))) (q (q (q (w 0x1b2c3668115127a 0x27c405b8087010a 0x1ea4160838d0aba 0x5743f0827f0ed6) (w 0x884167807b19ba 0xc2a05bc15d0bda 0xf8424a84e50a8e 0x26c105890100f6)) (q (w 0x2dc23e85ed0042 0x8fc11e802302ba 0x2de05d802383da 0x117427483e90819) (w 0x12fc23e809b09ca 0x1e340ae85ed0042 0x61c24a879d0182 0x68c1b4819d0016))) (q (q (w 0x2dc011802b0352 0x19fc01784d68047 0x2c27e402f906e 0x35ac25f40b78046) (w 0x34f4010841f1d82 0x2dc0cf86330bda 0x215c017802b06d2 0x8c33f883710b6)) (q (w 0x2e001800b030e 0x11ba011c54d1089 0x19dc3ce402f814e 0x30617e8020816f) (w 0x3b2a08ac4610701 0x12fa0d1c2270cda 0xf8a0f6c19d18de 0x1afc32c420b8b26))))) (q (q (q (q (w 0xb040e242218d66 0x8f6456837a838b 0x3c416f8e3500f5 0xd8c12a806502d2) (w 0xd0c1578eb50552 0x1961c78c111826 0x24f43aa82d705f5 0xe3c36586cd0d7e)) (q (w 0x100421484a882d3 0x3cac2a9844f009e 0x1c044968753168a 0x19420b86c50d7e) (w 0x57418b808302d2 0xe3c00581870a62 0x225c2f780211092 0x147c12640658016))) (q (q (w 0x18da11fc7e500f6 0x154c38588bf16a2 0x17cc324841d0bb2 0x14c4688850109f6) (w 0xbac23282c28553 0x22fc2a986370b52 0xaa43ad8759125a 0x13ec2f785f3055e)) (q (w 0x154a154c5311a22 0x1b4c3aa892d083a 0x140415483b10d9a 0x34441cc839b09f6) (w 0x8fc1058b2f13d2 0x1f9441f85f30a62 0x210c2f780210c3e 0xb3e032800b0553)))) (q (q (q (w 0xf8c2ce83a900f5 0x317c1ad81e885af 0x27a4415804d04ca 0x24ec2428b5702d2) (w 0x187c0ae8531062e 0xb5c132c295071e 0x19616780650016 0x2d434782af1a9d)) (q (w 0x28745ab875d04aa 0x2d6010838f0c3e 0xc1a14ac0651405 0x192c31b82730b4e) (w 0x1b3c35f8755117e 0xa5460886cb0d9a 0x231c05a85370a6a 0xe3c441861f0be6))) (q (q (w 0x19443e85ef107a 0x2c55340658016 0x28fc005848704ca 0x1944fc80650016) (w 0x2140c540658016 0x42408281590336 0x7ec32b82c302aa 0x42610c8e4a820b)) (q (w 0x40c11584230341 0x2720aac08300f6 0x25d20acca31131e 0x229c35f8acf11ee) (w 0x94c04d80c884cb 0x87471d860d03b6 0x9943658c13055e 0x4bc23d81870f7a))))))))) (q (q (q (q (q (q (q (q (w 0x94e1c789e08193 0x7a430980550a51 0x1d5463883830c96 0x412132c943133e) (w 0xaec13286cd0d0e 0x18340ea85d90efe 0x57412982af043a 0xd0c1aa83590192)) (q (w 0xe3c402888f0be6 0x1e8411b883508f6 0x3ddc0aa40c98042 0x229c0ae8f4907e6) (w 0x1e840648c110d96 0x225c2f780651092 0x136c03d40c98016 0x22fc3248a830a56))) (q (q (w 0x41636686cf0eaa 0x14ac26d851700f5 0x18dc3a287550c92 0xec41578e3b0b46) (w 0x1e3446285d9020a 0x41623d861f0ff6 0x4120aac5d913cd 0x4160648065030e)) (q (w 0x29240ae852b0169 0x17bc23d81e109d2 0x2d62f9835d0f36 0x100c183815d04e5) (w 0x1afc45f863703ab 0x1b2c36784ad086a 0x90460889e913ce 0xe3c30f85f3016a)))) (q (q (q (w 0x99659281e0816b 0x2c06480b50209 0x271c0ac40b580ca 0xd341ae8b03025e) (w 0x752064c8a5090e 0x1afc45f86370bea 0x12b436586cf086a 0x90460889e913ce)) (q (w 0x187c51f838f0192 0x2c03280b5090e 0x2e4205ac67f00cb 0x2b5c3248119009a) (w 0x1d4c0c4818b070a 0x1d7c34786650e02 0x136298873b0e72 0x32602a835103d1))) (q (q (w 0x22fc1c28ad70c6e 0x1a1c3448943133e 0xe1412a8bc0820b 0x1d74270866507e2) (w 0x14c4284864909d2 0x1544200841c8233 0x32456b41598aa6 0x199449e8cc5070a)) (q (w 0xe4438887070d76 0x14c41788a1f072a 0x75620083068193 0x3242a985510862) (w 0x62c08180830232 0x16342c081050312 0x1264249804d0c2e 0x5141c883950922))))) (q (q (q (q (w 0x82c41182f1143e 0x1fa429883a900f6 0x17ac30f883710a2 0x2d442a85ef0042) (w 0x136005806510b6 0x136c2e685c10059 0x18543d6849500f6 0x267c39a8755171a)) (q (w 0x216c30f88371286 0x1ec2bb84da805b 0x14a205ac491092a 0x107c21180b515be) (w 0x62c08180830456 0x187c01686870312 0x134427867f10b6 0xb6032800b1242))) (q (q (w 0x2d141c4842d060d 0x14ac1fc84ff0c92 0x13a452484590f1e 0x22fc5c686350f5a) (w 0x1a244a1899f0eaa 0x32623d861f0d0e 0x1bfc45f87c10f1d 0x107c21180b50a52)) (q (w 0x62c08180830456 0xb42c080c90312 0x17ac42d861f106e 0x134427867f10aa) (w 0xb6032800b1242 0x192a026c25516ad 0x3ea032c5750ae6 0x1eac1d686cb01be)))) (q (q (q (w 0x132205ac7e500d2 0x1a1c453899f0e0e 0xb400140c98a62 0x37e16a8f78805b) (w 0x3ee47a85eb1371 0x14c436c88191569 0x2ee05d802c820b 0x19e208cc1870c51)) (q (w 0x67425f879d08fa 0x4642f585ef0042 0x6a400581870176 0xa442740bb805a) (w 0xb545e780d3019a 0x146c23f80210136 0x216c42a89210bde 0x2c016819d0176))) (q (q (w 0xd2415f83b08053 0x3a8475e800e805b 0x3362888c088177 0x3532069c36d0e7d) (w 0xe3c1a1861d02aa 0x1047778b3b040a 0x3560fa80d48233 0x15fc339850b0c0d)) (q (w 0x6a60c383dc82ab 0x144bd83271e49 0x226a102c54b030e 0x13c4048411b8236) (w 0x81408d85ed0812 0x2462a5800500f6 0x376c05bc0b71135 0x2b542488f748237)))))) (q (q (q (q (q (w 0x26c20842058bda 0x9ce3398a61129e 0xcc435c868d1165 0x32246ad8ccb041e) (w 0x40c5dc82730ba6 0x46c2f68021040a 0xa2c020856905e2 0x15fc00280910ce6)) (q (w 0x293442240918a96 0x152c048884905da 0xc9c15240918006 0x152c0c3800512f6) (w 0xf94204411b80f6 0x46c2a58187000a 0xbb474f420580f6 0x1ec08d811d040a))) (q (q (w 0x171c12d411b8a96 0x3465d80ab0b3e 0x2b5419984a10972 0xfbc339800509a2) (w 0x2ae30f8258801b 0xf2420f85311569 0x61c0068103008e 0x2b52023c11b0122)) (q (w 0x81633989cf1876 0xb4c102810307bd 0x104048854b008e 0x11e002811b0ce6) (w 0x187c048c5310779 0x1408d86730082 0x11e00180471092 0xef208dc2990709)))) (q (q (q (w 0x2dc42242058c3e 0x17b400288311bb6 0x2dfc3c540b78042 0x19cc524807b0a56) (w 0x10441a88291df6 0x191c6604259800a 0x1a1c4a18735147a 0x57424a88f31bce)) (q (w 0x11c05b8259023a 0x231c32a888284b7 0x96c139c07b01ee 0x96e02380b704b2) (w 0xa5624a84b30f19 0x20f414cc0f700f6 0x96412d82a59092 0x2de0018047016e))) (q (q (w 0x19cc03d82490f15 0xe9c02088351052 0x1aec2db4249800a 0x12b40b742599c96) (w 0xff42b7820d0856 0x151c7ba806d1bce 0x4740ae84950812 0x15fc139825b85e2)) (q (w 0x11c12480b7051a 0x11c12482a5030e 0x22da023c003030e 0x4e40aa84e9022a) (w 0x1ec33983ef0cea 0x20c46ed88450796 0x2de01085ed10fe 0x19cc03d83271f61))))) (q (q (q (q (w 0x140c380411052 0xff40b7820c822b 0x3dd421584ad02df 0x102402f8de70a8e) (w 0xf2c4638879092a 0xbc4146807b023a 0x9260ae8acc80bf 0xb1431883cf0021)) (q (w 0x53c0858b4d0f66 0x924463879511f2 0x29c23080d5177a 0x22dc22284410106) (w 0x4e40aa84e919fa 0x17c33983ef0cea 0x302c2bf811505e2 0x17e0238005016e))) (q (q (w 0x29e08e85450559 0x20f4002882100f6 0x3cac468878c816f 0x4e40aa84e90106) (w 0x208441e80b70ce6 0x17e023800500be 0x1ec3dc811d048d 0x211423980f70746)) (q (w 0x1401085ed1062 0x379a05bc05f008e 0x12543d4853b064e 0x96c0c3800504fe) (w 0x1ec05b828d0afe 0x2de023805f0d5a 0x12c43d5853b1659 0x20841d18495023a)))) (q (q (q (w 0x17c356807b016e 0x20a202fc047000a 0x5741c240b79f62 0x2dc1788303052e) (w 0x1a1c3448943126e 0x1403d83271e6a 0x3a7a08ac37d030e 0x45441e8545064e)) (q (w 0x1814010843d00f6 0x16bc0c380050626 0x11e001804700be 0x21fa02fc17d1079) (w 0x69c3ce41158a62 0x14ac08a85ab0ef6 0x17b4422889b19d6 0xac1b48005033e))) (q (q (w 0xc0a0a7c021008e 0x6ac0e042478d76 0x61c2f6887f018a 0x3160a78021008e) (w 0x12540e0c53b06bd 0x11cc152c7b904e7 0x3141d185ed108a 0xac1b48021029e)) (q (w 0x37b2062c005008e 0x53e0ce83c305a2 0x361c4578963182d 0x4740c3814f0686) (w 0x67c178802b06d2 0x11c0c3805f000a 0xecc2a042bf818a 0xdc41b78ee10542))))))) (q (q (q (q (q (q (w 0x61c1d382bf029e 0x5c2150c0c5008e 0x5c604d85ab08fa 0x8d4184826703d1) (w 0x28f41c28d55009e 0x19944cf818f1c96 0x1bcc2b7868f0d76 0x134c60b8bed0df2)) (q (w 0xac1b4811d09d2 0x13e0ae819f05e2 0x9f20f4c19d0831 0x15840f4852b19d6) (w 0xac1b4819d009e 0x99e1468005033e 0x69e3b681a70f19 0xa2213ec3a30961))) (q (q (w 0x5c40d3804f03d2 0x61c062828d0542 0x3160238005033a 0x1a344a1811b031d) (w 0xeea08dc6b90d6a 0xd0c14b829b06ae 0x67408d8e4b0606 0xbc40158369023a)) (q (w 0xb840ae8005033e 0x5c602380c50042 0x5c402381871bd9 0x168c04787bc82e3) (w 0x150450b8dc50742 0xdfc0a682551912 0x1ad43a68943147a 0xd0c1c38e4b015e)))) (q (q (q (w 0xb4c0a783c11522 0x6740c382f102e2 0xda4002819f023a 0x17c06280470056) (w 0x127202fc047030e 0x158c274852b02ba 0x4740ce847b1246 0x140cf802b06d2)) (q (w 0xa5c14d82a2811f 0xbc408e811b0606 0x3140478046815f 0xb8410e414d80be) (w 0x5c60ce81a7029f 0x11c062805f029a 0x27cc5e040478006 0x6ac01e405f88be))) (q (q (w 0x11ac44f40c59f2e 0x1e6c085810517be 0x2c0a0a6c5eb0a62 0x119a0c7c0051e02) (w 0x1e7411a83910cba 0xc5c1f683890aa2 0x10a44a187550e0e 0x2ad434388a70106)) (q (w 0x6240828ae717be 0x1ff44438531031e 0x2c0c17889f9029a 0xc023815d000a) (w 0x53402380c4829b 0x51a062c04713f2 0x3aba0a6c47f0136 0x62c041814708c2))))) (q (q (q (q (w 0x14195868d125a 0xc0ae80c505a6 0x63c0028efa831f 0x265425e8c1a834f) (w 0xb4c2ee864309c6 0x4820d5c0050082 0x6c04280dd0a0a 0x12440c5814515ba)) (q (w 0x40c26584e30192 0xf4c688401b8a62 0x1f8400d40c9923e 0x40c0d588350082) (w 0x184c1c2401b800a 0x250c3aa8055083a 0x119434384930dd2 0x6246f38ab508d2))) (q (q (w 0x1dac00d85310db2 0x31416985f3029a 0x69c0c7882b0592 0x2da00dc047000a) (w 0x63c00d807b0352 0x233a00dc003000a 0x399205bc0210bde 0x11c00d80210216)) (q (w 0xcc44a18ee481bb 0x3740c4811b0d0e 0x6c01082f1016e 0x840ec8003008e) (w 0x6e02380050036 0x326411c40b7918e 0x6c002882905a6 0x21f439780b7018a)))) (q (q (q (w 0x6e00180470036 0x61c169814d1bd9 0x17bc7cc40b7800a 0x11c0c380b70042) (w 0x349200dc01b018a 0x28fa05bc01b000a 0x37600d80c5808e 0x187c4ca85dd1091)) (q (w 0x17643278649070e 0x14c42a984610c1a 0x1a1c45387550e0e 0x3741698003107a) (w 0x210c2f7802104a2 0x46e00280470036 0xd4c42483350465 0x154c38886bb065e))) (q (q (w 0x1e347be853100f6 0xaac2308471041e 0x46c0c68083028e 0x17bc01082d3016e) (w 0x1441080471086 0x5f406e801b107a 0x6e00d883d030e 0x11c0028b030432)) (q (w 0x3763288486816f 0x46e00d840b0961 0x143c19c862b0ae1 0x3741658139056a) (w 0x6c018811b0472 0x11c16480b705e2 0x37401e4031818a 0xbc4023825b02ba)))))) (q (q (q (q (q (w 0x12b41fe86e8807b 0xe14436842b00aa 0x1cd40368de70a8e 0x1a1c20484951286) (w 0x1ec01e827d0312 0x31400d82f10062 0x1458180b7051a 0xc602388a5008e)) (q (w 0xf62f5806f0f39 0x2e22018c0310005 0x141698e3b189e 0x1b6397805588f6) (w 0x11c018801b1086 0x38940268b8880df 0xb240d583971c76 0x14ac2f7802105a6))) (q (q (w 0x102c331882f0f52 0x40c19382190236 0x1bc0238005030e 0x82026c01b0062) (w 0xe1c1a18297132a 0x28f408483850662 0x2e343d440b785e2 0x3db2062c0050816)) (q (w 0x10403d8a490a56 0x1d5449b80b7018a 0x1a1c3448943133e 0x1400d804d0312) (w 0x136018806f02ba 0x351416c8be704c5 0x178c21180550c1a 0x6c23d8047009a)))) (q (q (q (w 0x183c39740318062 0x11ec00281d70746 0xc60188002809b 0x156023815d147d) (w 0x15841338a9f0e25 0x229402781e91a66 0x11c51f8055015e 0xac1b4819d0036)) (q (w 0x11e0028031033e 0xc400d808f02e1 0x3bf200dc003008e 0x3a018c11f0646) (w 0x3a843458a910486 0xa3404d82d10556 0x1d9474b87d6808f 0x3edc1b28a22809f))) (q (q (w 0x1f6c60582b280ab 0xc9433984e90bfa 0x1d545c687a30e96 0x1c1c3848665127a) (w 0x11c46d804f0e22 0x17ac2f687d50042 0x1be00280030fae 0xe1c3ed8cdb0f05)) (q (w 0xf0c1e083430bba 0x17bc01082c905a6 0x834045408f8faa 0x1a541e0869f070e) (w 0x17cc146831305a6 0x2ac3c1408b8afe 0x932006c00d0206 0x2ae03d809b89e2))))) (q (q (q (q (w 0x6c3e387bf001a 0x1ec67b8270801b 0x22c00687db087a 0x1efc178808f0afe) (w 0x1f6400d87c700de 0x3600d87cf1f4e 0x153c2a181851ba9 0xd469f89d90872)) (q (w 0x1540cc81671bbe 0x2a47db804706ca 0x1be00288a5124a 0x22e14585cf14c1) (w 0x4dc28985d11671 0x6647db80050116 0x984137408b8152 0x3b340b38b61084a))) (q (q (w 0x22c605800f1522 0x24940548fb7134e 0x15c57286ee801f 0x104c138408b87de) (w 0x1ff4298808b00f6 0x842f6803f10fe 0xc037857f001e 0xb4c69f819880df)) (q (w 0x22e00280a900aa 0x23e28c87df0dc1 0x316421b827503a9 0x1d4c0b985510aa6) (w 0x1afc2498681125a 0x1d3c395835f0d8a 0x14c442187b71e6e 0x23e02b808e815f)))) (q (q (q (w 0x1ec05bc66904e1 0x1fe417880af011e 0xc43e85311086 0x17cc04580210bde) (w 0x28c2fd408f80de 0x28e05482d3134e 0xfbc5728cab01a9 0x1c140f2809a818b)) (q (w 0x361c0818e9e81ab 0x146406a8163032a 0x1e9404d40d580f6 0x1434178835f0f7a) (w 0x1ec06a89d5092a 0x4ec17286248137 0x8b450b8e470b8a 0x302c2d78e550c46))) (q (q (w 0x15fc04d40d5800a 0x14fa04dc00d018a 0x26c06ec883092a 0xc062807b01aa) (w 0x34037808f0146 0x1aec3328eea8137 0x3143818d3c818b 0x52c20f8f7d05e2)) (q (w 0x40c0cb845f08c2 0x29401a857d00f6 0x8404d80571442 0x1bc04780030146) (w 0x1bc3e2400d801a 0x1cba037c0050036 0x6c3e2808f8116 0x34002882f00de)))))))) (q (q (q (q (q (q (w 0x14c4625827080df 0x26e2bf88290fc2 0x34020867300f6 0x34419806f000a) (w 0x25c62b400d800a 0xdbc32f83be80df 0x38242d78a170c4a 0x1f6c17f85fc818b)) (q (w 0x3940748d5c81ab 0x106c0b28bbd0306 0x274421188b7088a 0xc9433983ef0cea) (w 0x140e98d9911b6 0x1f542f680210f9e 0x19d2072c7d70bd6 0x24b403d804f1172))) (q (q (w 0x1cac1af86c5092a 0x35460580e50f46 0x17ac01087d50a62 0x1f3c3eb82f10bda) (w 0x13e006801b0f8e 0x2114424853d0bf9 0x19cc45640d59e1a 0x19945c640e589d2)) (q (w 0x1d54383893d0e22 0x3940fc80e98e12 0x26ba084c5eb00b2 0x361c0fc8707127a) (w 0x354298810900f6 0x28a444d410980b2 0x35602c80d50212 0x1ec084c13902a9)))) (q (q (q (w 0x28fc3b6846b1efa 0x1edc07485528237 0x18b2074c53111b2 0x9c2090c5310ce2) (w 0x24f44d781378f4a 0x1ec09081f90e0e 0x46c17880e90212 0x17b42f580210152)) (q (w 0x140c37440e98a62 0x33d462c843700d6 0x24b43a981730f26 0x1b1435f86810e02) (w 0xd7c0a9872b0926 0x1e743bd87b9072e 0x3a4422888708e6 0x734002853101aa))) (q (q (w 0x1ae006804f0392 0x17b403d89590211 0xd7c441849513f2 0x1ecc17889d51452) (w 0x724035883d10fe 0x82027c00d009e 0x13c001406b94d2 0xbfc7d380c8809f)) (q (w 0x3662064c7db1402 0x3242ee8995170e 0x84164804f05a6 0x77400d87d50bde) (w 0x84169814d001a 0x6c3ea85ef009e 0x3442064c003000a 0x280417f83531f4e))))) (q (q (q (q (w 0x3563c187d90fb6 0x1ec074c4f304e1 0x1e0c06a843d0a62 0x1f642bf87bf009e) (w 0x2352064c01b0192 0x9540a3837f08c2 0x8416989870152 0xbc42f7853d072e)) (q (w 0x1478688ad1a36 0x35600681c9009e 0x1eac424853d0409 0x7c40a5831e8237) (w 0xb4c1b289870656 0x24b405785ef0042 0x46c17885f3000a 0x30aa09dcf2b00ae))) (q (q (w 0x25b40578efd0b16 0x15440ff87070e72 0x4ec03d81458a62 0xbc402785f301aa) (w 0x3406481c90236 0x9ac18340d58006 0x22605480888277 0x8cc2f781558042)) (q (w 0x13a40e485451086 0x842f780ae82cb 0x7242f982330112 0x5c4090807a82e3) (w 0x13c274816505e2 0x35400680c90392 0x210c17880ae8243 0x8c404480210bde)))) (q (q (q (w 0x17cc0028b8700ae 0x3406481c9009e 0x44474f40af81aa 0xbc40a240d58f1a) (w 0x484057807b01aa 0x3240e4804f0be6 0xeda057c003001a 0x124445440d585a6)) (q (w 0x15a42e7861b14c2 0x1c1c3af80d51976 0x39402b85310aa2 0xc2bf800507de) (w 0x361c682813680af 0x46c178805700f6 0x2bc29880030afe 0x13c064800d0392))) (q (q (w 0xb64127862480af 0x17140298d4d0772 0x302c21e8bf30b9e 0x1402b85af0626) (w 0x15e02780af001a 0x20f2057c0e51b0d 0x220c00187b31452 0x8c45b78a588193)) (q (w 0xb2404485dd1432 0x3242f7802105a6 0x1f3c0e4887d000a 0x160c31b40898036) (w 0x326178861f198a 0xc41e8a291105 0x125421e807a81ab 0xbc406a89d506be)))))) (q (q (q (w 0x7243d980890006 0x13c02b87cf107a 0x156a027c01b001a 0x2dbc49240578036) (w 0xe7c398408980aa 0x34fc26c807f01de 0x26a404483d71442 0x11c02a82c906ca)) (q (w 0x35645281d1000a 0x212202bc04f00ae 0xb4401040e5971a 0x291c02685488237) (w 0x11ec0768b4f0ac6 0x1e8c5148002809b 0x15c027804d03ae 0x6c3ed87d50f8e))) (w 0x243 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1581239),(5,136354945564703),(6,123158255632416),(7,8855477593009124802719),(8,98967590600851),(9,657604719695413264),(11,156546505918646470976857027695468439846929),(12,9187564043224032452788),(13,1581087),(16,1425454),(17,5030631862748202336551914992779296),(18,136904701649097),(19,1040449723704852630),(20,16644571167),(21,1761313),(22,11806425149669825126432),(23,1080960127635415152),(24,61479127534722843391657542106308821002),(28,16711606407),(30,103374595639306932294705207),(31,131952066846832),(32,14564114486),(33,72542633514826559015665803),(34,792727004046802990),(35,106114617442449),(36,8457992603826039293959897564266513),(37,1013431425616298014),(38,8892366595150310539367),(39,123158254772256),(40,1414163272303001611),(41,132506654949577),(42,8486322025256581324934),(43,1080990367358574624),(44,1117024659453141020),(45,11611021358),(46,9731956782),(47,8486412101098426155150),(48,131957033328807),(49,15101173902),(50,25502195772),(52,12886179901),(53,114362766581806),(54,1085493969134559335),(55,869290946491310225),(56,963870935370252352),(57,72845454810618181462523933),(58,7708187255898544153432271557713952),(59,554661819595834264948295598105),(60,8265006136765312401441),(61,1753174),(62,6369444173129812637842476311650351),(68,8486322025256581324956),(69,8892366577556916535455),(70,1035939524524425263),(71,8892366577555909894247),(72,9150107531446919290912),(73,1040428282691068039),(74,132506655138007),(77,69823731043808216657346592),(78,1080987615492989040),(81,8892371081156543905951),(83,4543789624314984691837786648739871),(85,7895751462331028357152),(86,8523219956523709235231),(87,136354475065433),(88,1121528813869981841),(89,11437526309087280939033),(90,3894608915045699047222406767960090),(91,38219848668440646515188786196923039776),(92,123149664657432),(93,824257699600539790),(94,436884901942648863),(95,123157584338977),(96,9150666051479267631150),(98,1121528813870129312),(99,132503030603822),(100,7627102180298314910977776543006775),(102,136905372655817),(103,114362498146350),(104,100617260679225),(105,136901480013993),(106,1080990369507188895),(107,100615985487918),(108,7159938205905474400056364501303325),(110,9150593930104830353463),(111,132506990272657),(112,71946777714161043026866710741162213408),(113,72539792432453599763890207),(114,114860719424555409096990749),(115,70125962543784709300363351),(116,284757040223120365567162449945),(117,3579028674007930437664),(118,1085491219684401312),(119,14228750536),(122,770202957992124550),(123,15503990999),(124,72846525437937515333279914),(125,72544035543928551600791611),(128,106113543618705),(130,5239312198535108354070),(131,39879111664373728429390281215785910278),(132,136904701567118),(134,37222278495839615405990729807382929433),(137,14362787926),(138,131956428636253),(140,5050916748230382974608704941768736),(141,106114751537198),(144,9150620994587708547104),(147,33800682143498843958449921802457903283449052364834),(149,118208171581585),(151,123707340480647),(152,1085490669525925921),(153,1085479123579953294),(154,1013428127752880278),(156,16711868617),(157,4132561611054912176171),(158,2332704911683889999746590998478873),(160,1116992769656299574),(161,19109538921396585914690949577579896854),(163,8892267492317867663502),(164,1085460979356147758),(166,1085467577567010961),(167,1085491218207735953),(170,72846045520812489156296750),(172,7708187194238272958723536703881248),(175,1823990286959992838),(180,97020540212110690219417631),(182,58034195018417962018398230),(183,30831298194893082880213063),(186,8302007727251003113627),(188,34760011906675756652290070),(189,453134114898949621847144275996),(191,74959156745256790626099255),(192,12618009843415447429145),(201,85222285762590),(205,1823976541990764550),(207,12214255649),(208,1013428127350218902),(209,8523224525002308141190),(210,118210788769934),(214,824246153520488512),(215,36573585072016539659739153),(216,1824012830304206920),(217,1040432130981806222),(219,6509830169),(221,1121523313090658473),(224,45083936571421),(225,864779100056191022),(226,4169401060404111015953),(234,33853944740284237334806572),(236,126456051449903),(239,1837523629186318408),(240,596749967542803281396195876896),(245,131953609588783),(246,1013430875323613217),(247,91819019944070),(249,98416089710726),(250,124804368777350),(253,14905419600110310195234),(254,74962256293718157952106630),(255,129665558709393550934990880),(256,75264524664630714949877933),(257,87971601735726),(259,1121528813467205789),(260,23596129642475155042909435547246583830),(261,8486470648443337384033),(262,23757373539),(264,132506251952217),(265,299616248522718419313334919194),(267,1035927981665935533),(268,123698749366295),(269,767611684168065468537604784168),(270,132506252083360),(271,1080969474423906368),(272,8377068488243220769338017951662106),(277,132506252296334),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(283,4243043903368260214809),(285,8560329705972183736494),(286,41210733378174943719532813574855917600),(287,614085967227198497914777714720),(288,36574249190831991028121632),(290,4169401060403775414304),(291,130870463116266168224366623),(292,29319698112932138298105870),(293,3579064702804949401632),(296,1035927981598810170),(297,55617339503370334325964831),(300,299616249334375159107854475286),(303,16108011567),(306,4888617853996325462633041141129248),(308,30830265051093924579459078),(310,121510599196814),(311,7453281839131380736159),(312,284757040223120366120475050016),(313,517961789863247901),(315,98967926169768),(316,105565801316529),(317,9664471073),(319,123707273224246),(322,12885696545),(327,1116958684124471319),(330,544998782669373495),(332,8523409138498142683191),(334,1121528812326428718),(335,453139555803097756709925568650),(338,72541305079004283500191794),(340,337600155644452840356726857166353536073760),(342,67704089045920786837405718),(347,284745856294081232413839851546),(348,1080969473349263407),(358,1040427732532715665),(365,6368961371981203983421693099384878),(369,136904298930380),(374,1117019716214005818),(375,1039942174378612434741037039646),(378,1414215499172503594),(379,86871082803233),(381,1414166021082071071),(383,1116979575516766238),(386,9150553421901131235448),(387,4132561611054912176172),(390,1116979573369020446),(391,8265006123571576201249),(392,1040449723167924374),(393,1121528813870129327),(394,1085473624813813919),(395,34760196252519303808802830),(396,1080969475833340048),(397,6825588073686053937166),(400,792354167776081625900378226718),(403,117659959279639),(409,127008022642834),(410,136903762043084),(411,824246153520504977),(413,1085491220020125856),(415,55314997863460324112515214),(419,386273866506125891119566028829),(423,7932816104309470052406),(432,571993284996987914976263331872),(434,1035927981598695563),(436,14362001441),(437,2398324453952106733582),(441,788217356501565579),(442,1396198901304148006),(444,29079742750146929419105613692732178458),(457,35738020683831),(465,136904298733725),(468,58032903971535327397896224),(469,1040449722094108817),(474,9150666047630171045977),(482,284745856257174233466464870422),(483,118208171524231),(486,1008927826995937430),(487,66497856869814173953056908),(488,111834013960417611940257874),(493,1589833896286675014),(497,1035928528602734689),(501,132504641331335),(506,123151812403233),(509,4237277715955412646778460527673687015415996450),(511,5030631850959625915637973905571870),(514,74962256293717610679623825),(515,128452205653182433972502536),(516,34759864332723168519389215),(517,123709488111773),(519,9150670557827942711496),(522,4685689757390817267725204323565599),(523,777501305156404365060546715674),(524,123709554950301),(525,96217066496030),(528,9150598470542459920441),(531,9150593972439249518625),(535,1121528813467656352),(537,1008911876157349921),(541,1121528813870358728),(542,136905372786903),(545,130306356625550),(547,1117025214175879373),(548,132503030833198),(549,864779649812242496),(550,1062970472298815628),(551,208914994700348),(554,127001713975385),(555,864738961506164759),(556,1013428677374443677),(566,1116978477548396571),(570,1085494517279367214),(571,136905372827849),(572,136904298930385),(576,1116993322700849286),(577,1085494517749522601),(578,36574249087245900795084826),(579,136355549855864),(581,8265109706363072757856),(587,123158188490785),(590,4243165516503265263638),(591,1080990368567386267),(593,118209245339783),(595,136904768725208),(597,1049437680969285774),(599,13959946379),(600,10469236763),(602,36574249208858484232642615),(603,67706930105748257946779681),(608,1670888794243072032),(610,6510092321),(615,72542633438249967421751326),(622,16174973137),(627,34760380886609173726642208),(638,131954281734208),(649,1040427732599824519),(650,1035907085978312737),(652,87971601817739),(654,69819930703770761120120864),(656,136354475212893),(659,8486326530504804843567),(662,11806461178467179749408),(674,117654254460986),(675,26297162157928485549760538),(683,1558308698827497498),(684,1020159315624173893659621023776),(685,131956831666206),(687,1035907086716248113),(696,9187559539076260069576),(700,1121520017105748125),(701,1121520016233332893),(702,13959880839),(706,98967590625448),(708,294034207289287470040619621924982757761050),(711,9187564043223428407471),(714,123709018079374),(717,1040449722094108811),(718,14429905031),(722,126458199924875),(729,1013428127349784723),(730,16926990841650492131721241),(733,96723216235200369814011936),(734,100617126207534),(735,436942666032618717983020481557977889128480),(736,1013431426757615773),(737,34155733338193546119880718),(742,123709890822301),(749,1085466477988216974),(756,131957301805228),(760,1121520015696437393),(764,98967590600871),(769,1013397887760171153),(770,136905372786913),(780,1666395641519726642),(785,136905372647629),(786,9187564043223227007144),(787,123709823844564),(791,16106602543),(798,1013424278790725789),(806,247603725516224686323537100806),(809,1035945575596540038),(813,1121520016233693344),(814,15089887040847405711394),(816,96768433053742),(818,3547451),(819,486439342794424380),(821,74961887183172657987985472),(823,34760011911194751254372374),(825,15503917271),(826,136904701567180),(830,299616248522722925113529073690),(831,105557411487771),(833,8264938578374802260001),(834,86867928424478),(838,3514655),(839,3547423),(841,3394570222326268510222),(842,215511796072494),(843,3187043),(847,3219811),(851,4464630027627373207574),(852,118761685909639),(854,136904701649111),(857,3383607),(861,3547447),(863,3383611),(865,47757034509324474644881438),(867,208923114831932),(874,3547457),(880,1035908187906162790),(884,3689727158897085054986),(887,1080944184179867760),(890,34760196396650438494257174),(891,3514711),(898,1116972981198831736),(917,172627285393437),(919,1425511),(923,3449203),(931,10551929453568162258958),(935,1035913683047768091),(938,3416445),(943,3383667),(945,7084369466306188484638),(979,87421711728779),(1006,15237947416834676031575),(1011,80273610948666),(1013,864771402066083904),(1014,1950094376806252576),(1018,1008886590141939808),(1019,8523224525001301680266),(1021,136343804395577),(1025,15089887047995372142626),(1027,59378594439197),(1034,111612242813070),(1037,1013397337870090382),(1039,123158188392481),(1107,3383583),(1112,1117024664016519257),(1115,13960323270),(1116,13758750865),(1117,123154966519841),(1119,3449209),(1121,1013410532143898771),(1123,123151745015835),(1125,34759864332708323501744142),(1127,126450682552347),(1134,123159664599129),(1141,1035894441594331193),(1145,10551929455768729026591),(1148,1288061931168718862),(1150,1008911880251637793),(1153,1013406134097330321),(1155,968374535870169230),(1156,11437526296992653131814),(1158,1441187618846343216),(1159,13423141001),(1160,10551974489564368805902),(1167,36574249231379233027620896),(1168,131956831944768),(1169,132506252411040),(1170,96218006151322),(1172,819742552952848430),(1174,3514721),(1177,123158187687969),(1178,1085491219751575712),(1181,4280081510002625740832),(1182,3383643),(1185,3416379),(1191,127008023118026),(1193,36574286124867378299011097),(1194,29319845722916825407553568),(1195,8264857497636577525856),(1196,1008893737302753326),(1198,36574249190831991095230496),(1206,3383639),(1218,4243165516503265656902),(1222,1013406134097363089),(1225,96217939001494),(1229,18136064257745605194104854),(1235,869290946961080462),(1236,1013422627845570719),(1240,8744801653059095150758),(1246,105558955417664),(1249,19647110820264355939139598),(1250,972895731307700371),(1251,131956831805579),(1256,8855446081007416115342),(1258,15033663581),(1265,3039553),(1266,7084382987553988771984),(1267,4280131049598526881824),(1268,4280058992004488953888),(1270,13288718417),(1276,131956832206944),(1280,1116979576859156510),(1284,1666398390298755122),(1287,8486322025257252348046),(1288,136343804387383),(1294,1711434386572542012),(1297,788217355763269766),(1304,1080990364205138054),(1305,1008859097451667511),(1306,34759015656393339046199318),(1309,2804242887868810346502),(1310,11585073225236054728730),(1311,16108011578),(1314,1085497268072218825),(1315,126458200195277),(1316,132506252443864),(1323,136352328237113),(1328,127008023068814),(1330,136355548954671),(1336,4464634546622243987481),(1340,136352328261805),(1349,111063963394207),(1352,106115020226720),(1355,136904768684244),(1361,34760196374128038619848726),(1363,1117024664419754081),(1364,522470888994996256),(1366,116010759012502),(1369,1121523862846480534),(1375,1121520016703504534),(1385,16174424203),(1386,127008023134358),(1389,9150449851754554531870),(1390,3579082729849385910298),(1393,114362498146449),(1395,16926990841650492131721238),(1401,87971601793169),(1402,72541378852443939053887520),(1404,1085481872359006368),(1406,3984911086825068953632),(1407,32644576212312191175950361),(1409,131956831862838),(1415,1035945575999684808),(1423,1121528812863414441),(1430,3394570222326268510230),(1431,1116998272918437945),(1433,116010826260627),(1436,127008761045127),(1443,74961665925842512922607766),(1444,1035947225669828810),(1445,36573843362462369485094944),(1447,123709354016928),(1449,96218677297287),(1452,1121528814205984976),(1455,11806461178467112640544),(1456,96218408804491),(1461,596758433233301074223644999712),(1462,12987052816778589241376),(1463,10470252679),(1466,1445719259778662482),(1468,11585253399457786454071),(1472,10469515325),(1473,127007150432391),(1476,8597218666330316988586),(1478,14021083914121372983325),(1480,4021727996733640753158),(1483,7121258451406152687760),(1484,136903694680181),(1489,824246153520488583),(1493,36574286079816538886766617),(1495,4243188033947955306518),(1496,69519064258371369843417120),(1501,11806353092076122865689),(1504,8486322025257252274310),(1508,1085473625686147217),(1510,132506990485703),(1515,4464548965583463874585),(1519,29319845686869884500394006),(1520,828762948495466634),(1525,118761685508231),(1532,127005875232903),(1533,66498779238543056822231180),(1539,1116979574979878942),(1540,136905372664009),(1542,16711819465),(1543,1121528812326723753),(1544,1441187618846343200),(1545,1441187618846277664),(1546,103916131229846),(1551,7084346957107501006992),(1552,87971601760401),(1556,3579064702804949336096),(1560,616566985867583820107105132576),(1561,10551803352778595885081),(1564,87421711761553),(1566,972895731307503763),(1569,1121515068766748853),(1576,3579028674007930372128),(1581,96768164479022),(1584,14020966698481915174944),(1585,117269494144196338226946082),(1594,3579082729849386254368),(1598,15435513903),(1610,36574249231377032460853280),(1611,85771571175457),(1618,788210208669253766),(1630,8486326528305781686406),(1632,13651113095329600725047),(1633,8707899145067970306094),(1634,11437499272096421175334),(1640,11806208973588639514641),(1642,11806208971389213605905),(1643,828762947891486858),(1644,74962256293708263219937418),(1647,127007552954503),(1652,1035947225669755014),(1654,70428415458692594754764934),(1656,98967590600762),(1662,13288988811),(1667,810742502202261534),(1670,544998782333837341),(1671,544998782669381661),(1672,36574286124867380446691360),(1676,96218878623886),(1686,126456722620463),(1687,1540350377290555462),(1691,8486150848332190588975),(1692,14832705692),(1694,1558308698827866138),(1696,96218677321867),(1697,13651135613327737577527),(1698,129757808771242),(1699,1589803657770450986),(1700,1085458779393343534),(1706,12765664860797879672863),(1712,1121523315976298665),(1713,131951998918686),(1714,131954280759343),(1723,75264192533088968766881824),(1727,136354474958935),(1729,126454440779806),(1730,9187564044322805768351),(1745,128106460790951),(1747,131956428505135),(1752,9150598488137800417440),(1753,8855153307995283177584),(1757,87421510402183),(1760,11585046203638290464813),(1761,118208171556999),(1764,824246703410618515),(1767,1080925487582617655),(1769,788217906391654539),(1774,126458870366255),(1776,1558296054108479519),(1783,859185701154617269142688104474),(1784,105563720744993),(1787,126458199654539),(1794,819742004003135622),(1797,7674638264414590042248),(1805,100616052662407),(1808,131949516464240),(1811,1117010367546597430),(1812,136353803870266),(1817,12618117945200002408470),(1824,126454441320478),(1825,136904768422068),(1829,11437499272096421175318),(1840,864744460742484032),(1844,1008905284121591904),(1847,86871888060443),(1849,117658347847703),(1852,10469744698),(1853,1035926881885814886),(1855,132506721845393),(1861,11806208974138932191257),(1862,94911671369464737698267180),(1871,4243188034501402165270),(1876,1040432130646196270),(1877,788217906391629969),(1880,96768768688267),(1883,67705601827569014437240891),(1888,123158188507169),(1910,75264524642039038728429600),(1917,100059182260251),(1918,13651108582384124518455),(1923,1080944184179867695),(1927,93469629595694),(1940,96768432914478),(1941,193520556769312),(1942,132504104607790),(1951,1288115257482666006),(1954,864791189852258327),(1956,2398342472748729884686),(1962,4543735177018403161154422807068812),(1966,34758831188952601950732314),(1967,1121528813870252205),(1968,1121528813869990061),(1974,1558308699163516954),(1977,2398324453952576544793),(1978,34760233245086644238139423),(1983,13288956046),(2000,1080987070233444441),(2003,123155906273310),(2008,34760196374116493747806230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2360860 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29473d8b970dc1 0x9b416e804d0a92 0x12bc5a78563148e 0x3b4491821d15f2) (w 0x3b60e8814f08f6 0x22e39781d10115 0x15c02780ed0241 0x170449a85cc8243)) (q (w 0x1b43ea41378676 0x188c32d406d8036 0x744217814588f6 0x15c090806d80da) (w 0x29c403d4057809e 0x28040bf840b0f06 0x1f643ed87d70f8e 0x29c43ce41218036))) (q (q (w 0x842f6889b1c42 0x74407b807b001e 0x7d40fe414f8006 0x5c6146822c82cb) (w 0x820b9c2610041 0x894010417d84ba 0x616114802082ff 0x820c3c2a70041)) (q (w 0x25c010418b844e 0x2860508020812f 0x82054c0a90041 0xa34117418f858e) (w 0x69e5078020832f 0x820d4c28d13c9 0x2d8401041ab9516 0x74e45c8020839b)))) (q (q (q (w 0x32f20ebcbc10041 0x128c01041dd851a 0x7a6652802083cb 0x820f8cd190041) (w 0x264c01041f58836 0x7f65f0802083f3 0x82102ce0b0041 0x33b401042259206)) (q (w 0x8a66a08020844f 0x82116cb530041 0x2054010422f938e 0x8d62d280208467) (w 0x8211ccd610041 0xa3460f40938126 0x9362ed80208487 0x82127cb890041))) (q (q (w 0x2494010425b9d56 0x9866c2802084bb 0x82131ceb10041 0xf440104267934e) (w 0x10e021802084d7 0x82136c29f0041 0x263401042759ba6 0x3e607c802084fb)) (q (w 0x8211dc28d0475 0x51c010426f84de 0xa262558020828f 0x82099c1330041) (w 0xc44010428b86f2 0xa5e59c8020851b 0x8214dc2cd0041 0xd84010429f99fa))))) (q (q (q (q (w 0xa8e1b280208543 0x82153c5130041 0xdcc01042ab9446 0xad618980208567) (w 0x8210bc2170041 0x2c401042bf8b1e 0xb0e19f80208163 0x82162c6830041)) (q (w 0x4bc01042c79352 0x9461288020825f 0x82051c0a30041 0xbc010414d829a) (w 0x2ee05d8020805f 0x82069c0d30041 0x1bc01042c9862a 0x6ce0d9802080df))) (q (q (w 0x820d1c1a30041 0x2e0c010405580aa 0x17e02f80208597 0x82166c4050041) (w 0x464010420b8416 0x11e02380208233 0x82007c00f0041 0x88401040df81be)) (q (w 0xb3e20a80208443 0xda2010c0890041 0x11c13d40898056 0x11e3ea819d0bde) (w 0x13a168ca011981 0x11e00d87cf008e 0xcc01a8f7f1e1d 0x2a402a81990067)))) (q (q (q (w 0x11c027819d000a 0xb4e04f8df6806b 0x21f201ac25f0069 0x5dc1d242d58a2a) (w 0x2a44065860d050e 0x2bcc23f82e11792 0x23c01a40cb8132 0xb54023804f033a)) (q (w 0x11c027819d0196 0x1a143e74035806a 0x17e2023c04f0036 0x25c0378a9104ce) (w 0x372037c29b0236 0x1bc001808904f6 0x13c023819d006a 0x1bc15a800e80df))) (q (q (w 0xd4027819d008e 0x40c08a849c80df 0x9ec57981010296 0xac0ce887f076a) (w 0x11c001804f0112 0x9ea047c06f0bda 0x22406e819d0196 0x11c001808f009e)) (q (w 0x12540c0878c808f 0x21fc0db879c811f 0x67402380c50bda 0xd60378035009e) (w 0x11e2b48efd0005 0x117c2e58da30c15 0x5541648f2d0266 0x20bc58185ef1252)))))) (q (q (q (q (q (w 0x44a027c1c9000a 0x15fc001867301d2 0x1e2c3f08041009e 0x7243d488290a66) (w 0x6c3e2819f001a 0x484006c035000a 0x12540e087a2806b 0xd407b83a30226)) (q (w 0xc2f582f10faa 0x6c00287c70fae 0x17b40074035801a 0x74451f8845009f) (w 0x32037c00d006a 0x83c4cd40cb81aa 0x32c0a7800c81ab 0x74400740dd806a))) (q (q (w 0xa94089400f801a 0x3c2f686ad0746 0x340658003000a 0x1bc00182f101ba) (w 0x674026400f806a 0x3400d80570faa 0x1b0c0894035801e 0x3400d800501ee)) (q (w 0x6c3ed8a01006a 0x3201ac01b0fb2 0x13601a800f01da 0x14c52283e91361) (w 0x120c0b88db10b62 0x3dc23d80a319be 0x14e00681d1000a 0xd601a800f009a)))) (q (q (q (w 0x3c01a860500d9 0x14581800f801a 0x6c04587c4806b 0x14007882f001a) (w 0x13c4184035806a 0x1f1401a81d1009b 0x34002801b001e 0xd400d87c500a6)) (q (w 0x132027c00f000a 0xd402781d1018a 0x14006801b0f8a 0xa42ad4005801e) (w 0x7ea007c005001b 0x2f5c3c1401b82be 0xe3c3ed87cf1f4e 0x1401487c90f8e))) (q (q (w 0x1360028920806b 0x1acc4b6803d0225 0xeb40a586cb1b86 0xf61a683290cfa) (w 0xdc4f688b10aa9 0x1c1c1d882af18b6 0x854083404f8d96 0x8844848e4b02c2)) (q (w 0xf41c5804f0d66 0x17ac01f8a31002a 0x2a44fc82f1069a 0x8f4449401584be) (w 0x97c4fc82a3002a 0xd3401a8329147e 0xf626289f8802b 0x132027c0051a59))))) (q (q (q (q (w 0x13200ac003002a 0x121c00a803d807a 0x1e3c52b8952802b 0xc29883290c3e) (w 0xaa2029c005109e 0x14c00a8003000a 0xc30f844e80af 0x2d7c1c786cd0eaa)) (q (w 0xbd202bc05300ae 0x122c0eb81f904aa 0x161c5a5406d83ca 0x44c3ca88dd0166) (w 0x17bc151895900da 0xe3c36586b30d7e 0x15c41e887d16be 0xd41948053069a))) (q (q (w 0x17bc0ce81c280a7 0x14c01a800510aa 0x2b8a02bc05307ea 0x316c07a847f006e) (w 0x524063809704b6 0x213c0ce88bb092e 0x14c02b887d0bde 0x5600a8035000a)) (q (w 0x7e4001814b082d 0xe3c1d686cb0d7e 0x2844151830510b6 0x220c1fa88490226) (w 0xca401a801510b6 0x35fc7954037800a 0x220c1d686d3125a 0xfd401b8a11071e)))) (q (q (q (w 0x5442d88491106 0x5444b85ef000a 0xde0648002802b 0x1b3c359875f117e) (w 0x1f543e38b5f0d96 0x140148adb0f92 0x31c17b40538652 0x39043eb8057843a)) (q (w 0x54029819d0f92 0x1f542f780050052 0x44a029c0050052 0x1b60e581371e8a) (w 0x72c40d803300a9 0xce12f80a90652 0x1edc3a7853b0091 0x840e780370ef2))) (q (q (w 0x1b3c359875f117e 0x2e0429686cb0d9a 0x28fc490834d0066 0xde194800504be) (w 0x201c2ec8bcd081d 0x33c0e5841f0f5a 0x11ec0e180a90456 0xa024c005106e)) (q (w 0x72c5c08e79143a 0xec436687550b2a 0x11ec0548147055e 0x165202ac34d0652) (w 0x72c037c47b0152 0x1214064874e8117 0x1d7c359834d0006 0x14b436788bf0d96))))))) (q (q (q (q (q (q (w 0x12402a808b1702 0x12600a8053006e 0x13a429586c716d5 0x11ec0e584190ac6) (w 0x2d3c223854880ab 0x1212045c47b0ac6 0x17bc42a88430e9e 0x1d5402a8003000a)) (q (w 0xd341c78b5f0d9a 0x1242f7884310aa 0x14c00a8005006e 0xca40198020806f) (w 0x14c01b819d002a 0x1560ce806e8093 0x5402980370092 0x122051c25f0093))) (q (q (w 0x17bc02440b3809e 0x1e6c0df87788093 0x12423d85950132 0xdc0ce80530166) (w 0x121c01bc0150146 0x107c03987bc8093 0x11ec037806b0396 0x212400a805510b6)) (q (w 0xdc00280290fb6 0xdc44b85ef0092 0xde3a782b6802b 0xada024cf451c95) (w 0x17ac4678531048a 0x38c0028921071e 0x144fc89210ab6 0x17dc6284053947e)))) (q (q (q (w 0x14c41228afd00df 0x2de40fc40a3871e 0x28d436581030d7e 0x373c059c38f1822) (w 0x14c4fc89210146 0x14e12f8005147e 0x14a051c0051265 0x250c17d403d807a)) (q (w 0xbc40c480538d0e 0xf42ad821902ba 0x16ca062ca3f009a 0xaac2b8812507b2) (w 0x3262878beb0272 0xde2f5855f006d 0x73c01b81c10f71 0xcc0348021092a))) (q (q (w 0xf400280c90226 0xca4151804d002a 0xce51f82f1018a 0x67401bc57903d9) (w 0x1401b8df0809b 0xcc0ce8015007a 0x841718418806f 0xcc0ce8037058e)) (q (w 0x8601e80150652 0x72c20c84790af5 0x8612f80208067 0x37c201bc0051d81) (w 0x180c64b403d809a 0x860108002809b 0x1932062c5c708b5 0x2444630839b010e))))) (q (q (q (q (w 0x1a3c3aa8e8b19aa 0x1c240ad81570daa 0x14c42a98bdf0e22 0x5cc02f40878216) (w 0x1db202fc4250142 0x1f94230847f010e 0x21e0028837107e 0x3d52064c05d1a91)) (q (w 0xc7470280c900fe 0x18ac24d864309c6 0x8c467887e701fa 0x5b4043829d0d52) (w 0x3bc3c6834b0216 0x20dc41e8329066a 0x1832043c7c7000a 0x178c23884231986))) (q (q (w 0x94402f80868193 0x17bc0648329019a 0x21e00a80211086 0x20c1f0841f08bd) (w 0x24f40c684d50a46 0x1c44383868f12da 0x21c05381128197 0x21e194883d0f8e)) (q (w 0x1562053c34b0b69 0xbec35f85310d96 0x370206ec2370f2a 0x562071c3070d7e) (w 0x1d5438383431732 0x42c34388a715ce 0x19fc3c785311866 0x3740028851109e)))) (q (q (q (w 0x10c407140dd85e2 0x92c57f86cb0a06 0xe3c1a58bbb01d6 0x1f243e785310f06) (w 0xcd407784a501ba 0xbc42f98005019a 0x5401080c9010e 0x3a67d8884e81bb)) (q (w 0x3a2029c05311e5 0x85a075c7c9023a 0xbc402940ed8892 0x1b2c3a9807481fb) (w 0x1d636286bf125a 0x2bf423484650275 0x37c157876518a2 0x9542f980f9049e))) (q (q (w 0x13a419386f481bf 0x129406f40f98226 0x3e46048d7701de 0x1f3c7d3807506fe) (w 0x44c075838f01fa 0xca400280c901ba 0x21c17880150042 0x17bc5d8885481bb)) (q (w 0x1404380dd01bf 0x151408882ac810f 0x20f419481130f1a 0x3d1427986f481bb) (w 0x28cc05940f98f1e 0x30f40774101909e 0x79406683350556 0x7e2085c0dd020f)))))) (q (q (q (q (q (w 0xdfc0a58255034e 0x3e403a838f147a 0xbc405483290a62 0x41c089810b0202) (w 0xca400282a30192 0x21e04380150042 0x2bf4218862103a9 0x95c628893b12aa)) (q (w 0x14c403a837f0522 0x215443e82f1071e 0x1404385ef1086 0xc00a80210be6) (w 0x21e063814c80eb 0x2e442a4101903e 0x8408085ef036e 0x377403a80050652))) (q (q (w 0xca401080750202 0x4740bc4075800a 0x1a3479f40b98f92 0x28f402586c5023a) (w 0x20da080ce6f1a72 0x2d62588005016a 0x2b9c0898103157d 0xd0c05a82f10202)) (q (w 0x12c426384bb0c86 0x12c22c80ef00d2 0x29242f983291812 0x32432d819d05c6) (w 0x54010807508f6 0x2dbc6dd40b5800a 0x41c1fb41018afa 0xcc0678d390202)))) (q (q (q (w 0x11ec194805f016a 0x5406482e31492 0x17e001802100ea 0x2d600280df18f9) (w 0xac0a240df80be 0xa4c7ae4107833a 0x1d3c3cd82b70696 0x1a463e85ef10aa)) (q (w 0x17c00280df0066 0x540108075020e 0x44451a40158006 0x40c0ca40218696) (w 0x14011883680bf 0x1f3c27883fe8047 0xffc3e740758fb6 0xa3409281e881bf))) (q (q (w 0xa7c06f80a903ca 0x37e33983ef09d2 0x1e3c7a282091545 0x213c278827114ae) (w 0x2a419487e910b6 0x42c52b80b28217 0x8c2bf811300ea 0x1419480150016)) (q (w 0x54005832901be 0x3dc00a4023800a 0x278c5af40758046 0x1f6c194811305a2) (w 0x5400587c70f92 0x1eaa06fc075000a 0xa54089410b868e 0xca44248075022b))))) (q (q (q (q (w 0x13e40a1866e8237 0x10843c78f450f5a 0x44c42d821f0396 0x175411641218652) (w 0x80c15582cb030a 0x4ce0e58275024b 0x7e43c0814b0425 0x38ca088c1030222)) (q (w 0xf1435c87810dee 0xf12088c1111c96 0x4cc08887bd051e 0x37c08d81211422) (w 0x44c0118005002a 0xbba011c32900ea 0xb441c784b50e6e 0x1f6c3b180890fb6))) (q (q (w 0x2c3e387c90652 0x1d60118005002a 0x5cc0e6826f04c5 0x974092806780ce) (w 0x8c0ce801500ea 0x1d8c17f82408047 0x1f3c3e483290fb6 0x38a03ac7cf050a)) (q (w 0x1b2c2568507086a 0xe3c12089e713d2 0x17cc3c18a0116be 0x3a3206fc2f10fb6) (w 0x1a74351821b03ee 0x11d46d840e38336 0xac0ce82f7091a 0x1f2403a80df0223)))) (q (q (q (w 0xca43ed87630f8e 0x8c00280150016 0x187c048883c80eb 0x1aec02440919092) (w 0x187c27886390e9a 0x295c19482a10226 0x54427885b0652 0x12603a8091000a)) (q (w 0x38a06fc5bf0481 0x1440f3801f01b6 0x1acc35f8cc51c96 0x7e296867d0d96) (w 0x2440248a110165 0x24c07a404980ea 0x207c063814904b6 0x140248497033a))) (q (q (w 0x12603a8023002a 0xca40e581370229 0x212402480750046 0x1442488370216) (w 0x1b4353878e8123 0x17a036ca5710b6 0x72c2428a350296 0x24e01087a080bf)) (q (w 0x295c089806d00be 0x17e19481cb026e 0x295c3c78f4504b1 0x1b619482a10226) (w 0x1a4036834d003d 0x17c17880150afe 0x8c03a80490122 0x1d54072401f800a)))))))) (q (q (q (q (q (q (q (w 0x1b2c36686bf127a 0x17c3de838d075a 0x124048801f10b6 0x2844002802300ea) (w 0x154002801f10b6 0x7e01180750092 0x359400f40238c5e 0x27c66c4049800a)) (q (w 0x24b42aa89d108c2 0x1b4c22a867307de 0xfc00282b90762 0x40c1d5405590fe) (w 0x15409587b9078a 0x1400a800b1ac6 0x12401185ed069a 0xed4120400b803e))) (q (q (w 0x7c1a685ed0016 0x7c53280490046 0x44c06f85ba8017 0xca41a685ed01ee) (w 0xbc40028015003e 0x2994024800b0046 0xa146d3400b803e 0x199403e890c80ab)) (q (w 0x17e1c786d50d76 0x388402f873b0c31 0xd3401182f10bda 0x1240058089003e) (w 0x49a005c01f14ca 0x1c4438386bb0ebe 0x2aa47958391072a 0x21443f4857f0c3e)))) (q (q (q (w 0x7c427845505e2 0x1400a885b106e 0x187c538878e8047 0x8c07b81130093) (w 0x1400a832910b6 0x187c2988d108047 0x2124597883d05da 0x13a4120406d800a)) (q (w 0x282203ac34d0ce6 0x28d402f84cd0e76 0xd3403a81130482 0x7c17880150652) (w 0x3cac1488d4680eb 0xe3c33984e91852 0x1afc028803080fb 0x17c36581170e76))) (q (q (w 0xe3c1788c11146a 0x318c2ef8afc8063 0x1c6434b81b10cba 0xfec2a940518e2e) (w 0x1b5449687531826 0x3bf439d87390ebe 0xd241a28051041a 0x9c427584ef0062)) (q (w 0x1f408985210063 0x1d4402888f1106 0x15fc194806d05e2 0x14600f8023002a) (w 0x1b602882990029 0xe3c132852b13d1 0xd34036847b0c3e 0x1b602880230016))))) (q (q (q (q (w 0x212407b80930225 0xca4011805100da 0xa144274023802a 0x17c39d8d4280a3) (w 0x28c0288089069a 0x1460028023003e 0x1402882851105 0x1f743a140518046)) (q (w 0x13a4295861f0c72 0x2cbc23d89230ac6 0x67400283291092 0x2c02880230112) (w 0x1d34108863880db 0x1241a6861f00be 0x2432024c19d0112 0x14ac3ee86cb14ae))) (q (q (w 0x248c2b182af09d2 0x12442d847b043a 0x674044805100da 0x14194800b0046) (w 0x1e52005c003003e 0x1442788c7014e 0x20da00fc83d05e2 0xaaa011c005008e)) (q (w 0x200c1d740478406 0x13ac23185ff03be 0xb4138855309de 0x1c1c142802d8a62) (w 0x148c381893d0daa 0x211441e8531092a 0x143f2883f106e 0x117a024c0150afe)))) (q (q (q (w 0x1354041805187c2 0x1c1c347896d0e8e 0x1ba423185530e22 0x17e08e8b2d02b6) (w 0x20f433a808f0225 0x1b600a800b0652 0xa7c02185970bad 0x10e0b98229084a)) (q (w 0x1b5438380a30059 0x20f403686f912da 0x1f9441f8837108a 0x19d4089857f000a) (w 0xb619480150016 0x3e9c333824500dd 0x125402987cf0fae 0xbc400280eb071e))) (q (q (w 0x184073898480db 0x71c22e89d507c2 0x198410182e70186 0x1be05482ab1e1e) (w 0xa5c0378ec100d9 0x107c2e785d50472 0xca400586750226 0x1400a85e90086)) (q (w 0x14c3c1406d805a 0x44c075806f8042 0x1d617883290cea 0xdfc07381ff0d89) (w 0x3ca462d825500c2 0x71c061806913aa 0xfa424782030536 0x6ac054806b0556)))))) (q (q (q (q (q (w 0x2c33a811300ea 0x142f480430652 0x1b4165802d05e2 0x11c760402d802a) (w 0x1b4165802d033a 0x17a400a80050086 0x14c41c981c4805b 0x20dc422883d0eda)) (q (w 0x133c3e74047800a 0x11841244061800a 0x253c00f84e90106 0x2c00a86730212) (w 0x44c02980ea803f 0xca40028061003e 0x74c02382f10846 0x112c07c4053805a))) (q (q (w 0x1bdc697406b909e 0xdfc6d186c5152e 0x175c173825518b6 0x3c3a036c3e10472) (w 0xe3c03685d10b2e 0x10c155820300d6 0x6ac08484430226 0x11c17880530152)) (q (w 0xf640058329000a 0xb421182cb03a6 0x140e9881f002a 0x2bd442b402d805a) (w 0x1431780438bda 0xc6298803080a7 0x44c08480a51b65 0x221c42b803f0062)))) (q (q (q (w 0x14c31785ed0ffa 0x15fc19480051b4e 0x1402a800b002a 0x372016c02d00ab) (w 0x2c016806d887a 0x3e9c6184075802a 0x3ac07e87cf00fb 0x2c21e8113000a)) (q (w 0x1d41948015005a 0x1ae03581c2811f 0xe3c609806505b5 0x19943a9806b0166) (w 0x3bf439d875f0daa 0x23c34a869f041a 0x17cc2bf800500ea 0xb4005843d0226))) (q (q (w 0x2c440f8329002a 0x2c0168015000a 0x1e3c7a28bae80cb 0x1e14018406b909e) (w 0x1ac01087950f2e 0x1421e80750226 0x2c016857f0652 0x2d62018c065002a)) (q (w 0x11fc04c823b018a 0x16bc760881f1cfe 0x1401680650062 0xb600580150652) (w 0x108c00fc01f00c1 0x5433a82a103a6 0xc600288370016 0x14c401880f90225))))) (q (q (q (q (w 0xc61948005109e 0x13bc275841f00bd 0x44c24a82710092 0x74c33086750f8e) (w 0x20f40238531031e 0xca43f2883f108a 0x5f400580150afe 0x114400f4047805a)) (q (w 0x19d445b80a900ba 0x2c00a83ef0212 0x3f4089401f808e 0x16c26740498652) (w 0x11c018802d0092 0x1f3a02dc005003e 0x11c018805b0092 0xdd40fc401f803e))) (q (q (w 0xadc365814b0d66 0xe3c157820f1826 0x7c05486611e1e 0x5f4018804705e2) (w 0x1b400fc055005a 0x1302018c0150016 0x1442780230a62 0x1b2c3af8efc8047)) (q (w 0x15a401880231826 0x118410082af0226 0x3d7c2f28f61087a 0x540058329003e) (w 0x83c123401f805a 0x1746f080450e06 0x125447e82c50f92 0x20dc42781c30a62)))) (q (q (q (w 0x7c044819d000a 0x112011c02d02fa 0x17408e88c701aa 0x1447e82c50f9e) (w 0xc6051817d0112 0xa9c101827503d1 0x7043d9803112b2 0xbc4219838f092a)) (q (w 0x140be80230146 0x2240ce802d002a 0x4c47af4023803e 0x2c002802300aa) (w 0x7e00f802d002a 0x8e0028393106d 0x62426a815704d1 0x21436588a712da))) (q (q (w 0x13dc1b583b1003a 0x1e3416080171ee6 0x8c0b685f10eda 0x1f94012857f023a) (w 0x12540028837107e 0x2c00f86ad0226 0x2e4200bc329002a 0x193c08b811f02a2)) (q (w 0x1d541968f6d0a46 0x1b2c36686b3127a 0x1e3200ec495075a 0xf8401d840709ee) (w 0x117c51d86e90eda 0x10b42fa85f704fa 0x193c0a58151083e 0x24f43aa8f6d0a46))))))) (q (q (q (q (q (q (w 0x1b34368862105e6 0xeb44f4801d0d96 0x1a473c87ab0046 0x5c3e380330152) (w 0x20fc41b8845092a 0x1ab408980050fca 0xca400a800b003e 0x14dc0b78546802f)) (q (w 0x102433f8f750a6a 0x21443e480b9092a 0x1ab4089857f000a 0xca400a800b003e) (w 0x1ab4089806f05e2 0xca400a800b003e 0x1eb200ec01705e2 0x1e02011c9bd0382))) (q (q (w 0xcc011802104e6 0x1400b82f1003a 0x2c00f86ad0226 0x18bc00bc329002a) (w 0x5c0028042803b 0x17b41524021803a 0x7417880210066 0x7c3568113002e)) (q (w 0x5e19480150016 0x129a00ec0050079 0x158414f81cd1b46 0x97401982e302ce) (w 0x1dea010c2c70406 0x17b430187b90372 0x7410f80210066 0x7c0028017033a)))) (q (q (q (w 0x5430283290016 0x2e001801f0016 0x5600280291401 0x207a00bc38f0641) (w 0x2a4084401f812e 0x8e0e582068043 0x144278b6f0cd5 0xc655389f8805b)) (q (w 0xb0a01dc00b1605 0x5fc2de81f10632 0x140e381630556 0x10e0fc80a90332) (w 0x8b2018c0310075 0x240bf85bd04da 0xacc0214045800e 0x1f3c186851c8087))) (q (q (w 0xa43eb87db0f92 0x44a023c031000a 0x20d402086730752 0x2c00288211052) (w 0x15606b81b28093 0xc402380a90092 0xbe42c240318006 0x40c794833d02fa)) (q (w 0x304408282af0686 0xc5c0b480831826 0x2484518838f0a62 0xe4002855b147e) (w 0xec018822f01a6 0x2ec0f1404793f2 0x10c11781fd06ce 0x2a401d80d70332))))) (q (q (q (q (w 0xc0188005008e 0x1fd42e180128087 0x28402e8083005e 0x9140b48c128027) (w 0x20a43e2838f0a62 0x1441188211062 0xd9c0d1402f8016 0x3aa462d817304ee)) (q (w 0x39ca023c18b01a6 0xb044e18103004e 0x9e42287c70eda 0x5f40c382af059d) (w 0x40c580130022 0xd0c1b3802700c2 0x20c02e80a10346 0x34c0008039008e))) (q (q (w 0xc4021802f0316 0x1ec005809a8023 0x10c01880110042 0x4c01c80468027) (w 0xc402180110152 0x35c0cc40118006 0x7e760801f0027 0x440cf819d000a)) (q (w 0x67400f40118016 0x4e44e285708043 0x24f46aa402f8a1e 0x24841d8855b0d96) (w 0xabc11386450686 0x108c11985d505c6 0xbc03d8653083e 0x4bc00281e9147e)))) (q (q (q (w 0xec0078011045e 0x157c18d8252801f 0x27402e80051242 0x3c0418a3f1462) (w 0x4401d812f045e 0x4d2007c0030ab6 0x1fb4381402f80c6 0x107c04e8d3d0abe)) (q (w 0x1ec11a86530556 0x248407d849f005e 0x206c0978005147e 0x52c00882250152) (w 0x3c01d80d703f2 0xf4006400f8006 0x4e0548012801b 0x3c0ce819f001a))) (q (q (w 0x36008800b000a 0x1622007c0d11e91 0xc020849502a6 0x208c00680f700f6) (w 0x9fc3d48821000a 0x2dd2017c00b0022 0xb342b48017092a 0xc06080150f8e)) (q (w 0x1ec00080050052 0x34017801101ee 0x60c0c9826a802f 0x189c22980ff0b42) (w 0xc60fa818b08b2 0xc417184790899 0x61c13c82810506 0x12545c6817d0f46)))))) (q (q (q (q (q (w 0x1d5447c804b1a0e 0x229c35f893d0ebe 0x9c60886cb0d9a 0x2840d1834306ce) (w 0x11c069808300ba 0x1400b80250006 0x3dc03d812f0002 0x34017818b0022)) (q (w 0x960548054802f 0x5e017800d002e 0xbda013c1db0ac9 0x14009803d059a) (w 0x67c000819d0022 0x36006800b002e 0xa2c3c5813f1821 0x3bec082853102d2))) (q (q (w 0x208c41087c5071e 0x460058829000a 0xe3c0088083062d 0x1441188210f8a) (w 0x46001800b1052 0x11ec13f82e3004d 0xa406480870022 0x2c00680050f8a)) (q (w 0x20d40a0891e8023 0x144118821071e 0xa2200bc5310016 0x14c400b8d7704c2) (w 0xe3c02080a9001a 0x2c00288231042 0x4042ea81d6804f 0x20a423d827f0456)))) (q (q (q (w 0x2a400180ed004e 0x46006800b0022 0x1441181190019 0x9e008800b1042) (w 0x19cc23d8e2703c1 0x20d400180410092 0x208c0068011004e 0x460058821000a)) (q (w 0x1f6c008820b0155 0x9e00280290f7e 0x994295830d13d1 0x1f3c23d8015071e) (w 0x1f6c3e487c7004e 0x9e00680050052 0x33419a8c4301dd 0x107c2a28c74805f))) (q (q (w 0x1ec32984950063 0xe41268367005e 0x3429880d30192 0x2714077403b8022) (w 0x32a01ec0cd066a 0x1f1c23085531ce6 0x14c4018404380f6 0x2d246048b0e8063)) (q (w 0x1ec24a80430062 0xec05087e7007a 0x32401c883d0a62 0xc6008800d004e) (w 0x190432284c301dd 0x17542e4822708ee 0x9341b3802f0ca6 0x3a017c0c90072))))) (q (q (q (q (w 0x7d43f581f303de 0x2840418039007a 0x3e008800d000a 0x57424a85310d25) (w 0x43c1aa801a8077 0x92c56e82bd0576 0x1e0c2798c290dea 0x1f447d38765092a)) (q (w 0x1ec01d87c90f7e 0x20c0648005001e 0x9c069802f00ba 0x6e018800d0022) (w 0x232c27b84ed0219 0x3c03d8795092a 0x14018801b0f9e 0x34c01780830192))) (q (q (w 0x3e0068011004e 0x196c604845903b5 0x174007847b05c6 0x9c06480d3005e) (w 0x3e008800d000a 0x204063847f0409 0xd044878a7903c6 0x7f415580f102c6)) (q (w 0x6941f381f90026 0x19c2ce80a901ae 0x20f200dc0d703f2 0x1ef2013c849047e) (w 0x154c447880501b2 0x220a018c3e30516 0x1184039403b9d6e 0xec1f180310f7a)))) (q (q (q (w 0x107c03489d5005a 0x14155865302c6 0x19c0a580a9001a 0x9c03d80d703f2) (w 0x35c0228011001e 0x2d1a016c011001e 0x6c1f380f307b2 0xb42ce81a5069e)) (q (w 0x2a4006800b000a 0x3c06b81f900ce 0xf540ba401b8022 0x108c0d08ce907ee) (w 0x11ec097822b019e 0x3406b81f90036 0x6e00780a90022 0x2a400d80d3005d))) (q (q (w 0xc008800d001e 0x14ac5248fa6801f 0xe3c12089e909d2 0x1f6c3e38015061a) (w 0x3400280290002 0x440128011001e 0x11247b04015801e 0x5415f80d30c4a)) (q (w 0xc008800f001a 0x4623d8594801f 0x15c05f83e30f9d 0x67400987db0f92) (w 0x2c007819f001a 0x44200ac0050052 0x40ce80210026 0x67c0068005002a))))))))) (q (q (q (q (q (q (w 0x7a000c00b001e 0x34002819d020e 0x2c007819f0002 0x772006c25f0003) (w 0x4b4483852701e2 0x400581ea801f 0x566c180008027 0x76200dc0050052)) (q (w 0x200fc0010016 0x23ac4f44021809e 0xe3c30f82650a56 0xf8c43e847b0006) (w 0x42f78843112e 0x96010801f001a 0x2016c129078d 0x18f45b7402f98fa))) (q (q (w 0x1e6a018c3eb08f6 0x118423f8779035e 0x24003802d00e2 0x42f7887d112e) (w 0x7c0948dbb0062 0xee006801b004a 0x4045d18d371851 0x225c43e84f10076)) (q (w 0x1ec000802f0bde 0x24003802d00e2 0x7c0948dbb0062 0x1e006801b004a) (w 0x109c38283370f79 0x152c33583e3037a 0x1fd4091830e8013 0x232012c19d1c36)))) (q (q (q (w 0x248c5a4808b1b92 0x386c004802508f6 0x4002801b05a6 0x67c015819d001a) (w 0x1f62003c00b000e 0x1f243e78455192a 0xa400387db0f8e 0x301c0f04009800a)) (q (w 0x1f5c23d809500f6 0x1f1c3e487d90bda 0xa400080070fb6 0x2004c009000a) (w 0x1d4c50e401b8bda 0x13a4295838f0fba 0xd423d89230ac6 0x1f6c3ec801b0fae))) (q (q (w 0x1401487c90f8e 0x260048089033a 0x13f2014c62f0001 0xf6c5b6402b800a) (w 0x117c230807b07c2 0x1094257809f14c2 0x11542f6803f0dde 0x369c00480070002)) (q (w 0x24003800117f2 0xc0008a650026 0xa440708710805b 0xe3c6148f2b0562) (w 0x144118001002e 0x1c22a882b1042 0x2c414800b106a 0x1fc60a83ce802f))))) (q (q (q (q (w 0xf340f18a7906ee 0x13741118195116e 0xccc5568b3301e6 0x2b5425c859b0756) (w 0x141f78673025a 0xea2017c009000e 0xbc013807b000a 0x1e52018c02d002e)) (q (w 0x213c1c7861f00ee 0xbc01380050062 0x9c2013c017005a 0x20144418531015e) (w 0x15fc017807b004e 0xc0038017005a 0x10847138240802f 0x1042f688311246))) (q (q (w 0x1441180090002 0x1c00b80f71042 0x2eaa013c0030016 0x17b4710879d071e) (w 0x3dc03d862f0056 0x9c00380170002 0x38a43fd895c805b 0x1eb2017c005106e)) (q (w 0x1e02018c9bd1a1a 0x13e40f040359a1e 0x1a40178031006a 0x12bc03d84811186) (w 0x2fe4016847b012a 0x9c00b8009000a 0x155a013c003000e 0x230c3de846d1bde)))) (q (q (q (w 0x2fe425787050246 0xe3c44d800308f6 0x407b807b0bda 0x1442d8849002e) (w 0x2c0138835000e 0x6b424b40178012 0x14640b2402780f2 0x1202016ce1b1b92)) (q (w 0x386c24b8dc90a32 0x6d401a402f833a 0x224000862f0056 0x674016800300b2) (w 0x2c00b819f0012 0xb60008a65000e 0x2643fb8a790351 0x11ec008821d095e))) (q (q (w 0xbc0ce8001005a 0x2400b800b033e 0x2003c005000e 0x20840028823017a) (w 0x18140ec40098016 0x2441480070002 0x2c3e280130016 0x21fa008c02b0013)) (q (w 0x44000801b017a 0x460008d630052 0x4200bc0530001 0x460038017003a) (w 0x3a7a00bc0b50001 0x1ec41e8e730a8a 0x2b422b80e88037 0x5c21e807b0036)))))) (q (q (q (q (q (w 0x1400380090022 0x5600a80098006 0x543e7807d0f91 0x1c00280090f8e) (w 0x181400b40098022 0x260088009000e 0x1c004801d006e 0x14c47d082708013)) (q (w 0x298403d85ed0ffa 0x15fc7838425013e 0x4c0008da70072 0x4600680070012) (w 0x400885ed007d 0x762008c0030012 0x208c00380011dda 0x20a40058821000a))) (q (q (w 0x34b200ac0110016 0x440008005087a 0x39841384017800e 0x14c400b807b0bde) (w 0xc00080050fd2 0x18341218d44802f 0x108c2f18471181e 0x3c0ee8099007a)) (q (w 0x4002843d025a 0x3e00380090072 0x17bc3fc8531016d 0xc007807b0002) (w 0x139a00dc011002a 0x3bb403d87e50a8a 0x3c00b801b0afe 0x1c00880150006)))) (q (q (q (w 0x40c3d387b2802f 0x24f43aa84d5171a 0x1b2c36686bf12da 0x117c3ba83e119a2) (w 0x255c3fa842515a6 0x58c5fd401b892a 0x24f43aa8b8d0f66 0x1b2c366843b0d7e)) (q (w 0x304460684dd0502 0x39a41a18f5f1ec2 0x2acc00c81bb1c86 0x37742d7801b0246) (w 0x1ec00b883d109e 0x40028003001e 0x5401c80090022 0x1cac3db4011800e))) (q (q (w 0x1b2c2f782e90d7e 0x64463e83ad0a4e 0xfdc66b845d0686 0xb8c58f8c09032e) (w 0x3c0348623028a 0x11ec0008005095e 0x2401080390046 0x440068007003e)) (q (w 0x1094028813c801b 0x1bbc0a9853b013e 0x17b401f879d0f72 0xe4000800500d2) (w 0x1ab403d80130052 0x1c0048011001a 0x2400380110066 0x181400840018006))))) (q (q (w 0x60008007001a 0x94610817b1871 0x5ac6e48519096e 0x67470d8497004e) (w 0x674019804c8007 0x2c0cf800309fa 0x1400380090002 0x40cf8003020e)) (w 0x2c00280070012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h45 h55 h59 h61 h62 h76 h95 h97 h103 h117 h125 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4011 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),(R u34 Z1810 34),Z2897⟩,⟨⟨(R Z298 u66 66),(R Z4138 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),Z2051,Z3456⟩,⟨(R (R Z509 u66 66) u76 76),(R u18 Z1290 18),Z2240,Z3739⟩,⟨Z721,(R (R Z1470 u31 31) u61 61),(R u55 Z2595 55),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4034 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R (R Z1875 u39 39) u53 53),(R u62 Z2971 62)⟩,⟨(R u103 Z342 103),Z1158,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3521⟩,⟨Z536,(R u82 Z1329 82),(R u45 Z2283 45),Z3800⟩,⟨Z779,Z1540,(R (R Z2646 u119 119) u123 123),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4058 u93 93),Z161,Z161⟩,(R u82 Z997 82),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z398,Z1202,(R u98 Z2154 98),Z3591⟩,⟨Z581,(R (R Z1393 u95 95) u123 123),Z2370,Z3854⟩,⟨Z795,(R (R Z1656 u95 95) u128 128),Z2697,Z3962⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1065 117),Z2011,Z3333⟩,⟨(R u1 Z423 1),Z1228,(R Z2218 u111 111),Z3642⟩,⟨(R u45 Z638 45),Z1415,(R (R Z2484 u111 111) u128 128),(R Z3895 u76 76)⟩,⟨(R Z828 u76 76),Z1746,(R Z2776 u53 53),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z308,Z4146,Z308,Z308⟩,(R u82 Z1121 82),Z2055,Z3463⟩,⟨Z517,(R u18 Z1299 18),Z2250,Z3759⟩,⟨(R (R Z747 u31 31) u47 47),Z1501,Z2604,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u34 Z1906 34),Z2989⟩,⟨(R u103 Z346 103),(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3546⟩,⟨Z555,Z1341,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3817⟩,⟨Z783,Z1617,Z2656,Z3944⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4063 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1007 82),(R u98 Z1949 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z402,Z1212,Z2166,Z3613⟩,⟨Z591,Z1399,(R (R Z2380 u109 109) u126 126),Z3861⟩,⟨Z806,(R u34 (R u1 Z1666 1) 34),(R u125 (R u117 Z2734 117) 125),Z3966⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),Z2029,Z3363⟩,⟨(R u65 Z441 65),Z1235,Z2223,Z3661⟩,⟨(R (R Z670 u93 93) u109 109),Z1425,Z2488,Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1778 103),(R Z2805 u126 126),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u98 Z1836 98),(R Z2911 u128 128)⟩,⟨⟨Z331,Z4150,Z331,Z331⟩,(R u55 Z1133 55),Z2064,Z3488⟩,⟨Z522,(R u18 Z1306 18),Z2257,Z3764⟩,⟨Z755,(R u62 Z1507 62),Z2623,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,(R u34 Z1917 34),Z3071⟩,⟨Z374,Z1184,(R u34 Z2132 34),Z3561⟩,⟨(R Z559 u76 76),(R (R Z1367 u31 31) u59 59),(R u62 (R u45 Z2332 45) 62),Z3830⟩,⟨Z787,(R (R Z1631 u31 31) u64 64),Z2679,Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4071,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R u103 Z1988 103),Z3317⟩,⟨Z406,Z1216,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨(R u45 Z627 45),Z1403,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z813,(R u34 (R Z1729 u2 2) 34),(R u125 (R u117 Z2744 117) 125),Z3973⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4118,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),(R u103 Z2040 103),Z3415⟩,⟨(R u65 Z449 65),Z1248,Z2229,Z3716⟩,⟨Z694,Z1438,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1790 103),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,Z937,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z335 103),(R Z4162 u121 121),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u55 Z1145 55),(R u45 Z2083 45),Z3495⟩,⟨Z529,(R u82 Z1322 82),(R Z2272 u76 76),Z3774⟩,⟨(R (R Z775 u95 95) u111 111),(R u62 Z1513 62),(R (R Z2641 u119 119) u123 123),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4051 u93 93),Z139,Z139⟩,(R u18 Z982 18),(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z387,Z1192,(R u98 Z2145 98),Z3578⟩,⟨(R Z563 u76 76),(R Z1388 u95 95),(R u45 Z2338 45),Z3840⟩,⟨Z791,Z1649,Z2690,Z3957⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4076 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1037,(R (R u103 Z2007 103) u119 119),Z3325⟩,⟨(R u1 Z415 1),Z1223,Z2200,Z3632⟩,⟨Z632,Z1411,Z2474,Z3876⟩,⟨Z823,(R u98 Z1739 98),Z2753,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z281,Z4133,Z281,Z281⟩,(R u82 Z1107 82),(R u103 Z2044 103),Z3434⟩,⟨(R Z483 u2 2),Z1264,Z2233,Z3724⟩,⟨Z717,Z1452,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u18 Z891 18),Z1799,(R u55 Z2863 55),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4012 u121 121),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z907 82),(R u34 Z1813 34),Z2898⟩,⟨⟨Z300,Z4139,Z300,Z300⟩,(R u82 Z1115 82),Z2052,Z3458⟩,⟨Z512,(R u18 Z1293 18),Z2241,Z3741⟩,⟨Z722,(R (R Z1471 u31 31) u61 61),Z2598,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u117 (R u103 Z1881 103) 117),(R u62 Z2972 62)⟩,⟨Z343,Z1161,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3524⟩,⟨Z550,(R u82 Z1331 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3810⟩,⟨Z780,(R (R Z1548 u93 93) u126 126),Z2647,Z3940⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4059 u93 93),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z399,Z1205,(R u98 Z2157 98),Z3593⟩,⟨Z588,Z1394,(R (R Z2376 u109 109) u126 126),Z3858⟩,⟨Z796,(R (R Z1657 u95 95) u128 128),Z2699,Z3963⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1070 u93 93),Z2025,Z3337⟩,⟨(R u1 Z426 1),Z1229,(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z645,Z1418,(R (R Z2485 u111 111) u128 128),Z3896⟩,⟨(R Z829 u76 76),Z1754,(R u117 Z2782 117),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z328,(R Z4147 u121 121),Z328,Z328⟩,Z1126,Z2056,Z3464⟩,⟨Z518,(R u18 Z1302 18),Z2252,Z3760⟩,⟨(R (R Z748 u31 31) u47 47),Z1502,(R u55 Z2606 55),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u34 Z1910 34),Z3007⟩,⟨Z347,(R (R Z1180 u95 95) u119 119),(R u34 Z2126 34),Z3553⟩,⟨Z556,(R (R Z1363 u31 31) u59 59),Z2329,Z3818⟩,⟨Z784,(R (R Z1628 u31 31) u64 64),Z2665,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4065,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z403,Z1213,Z2170,Z3614⟩,⟨Z618,Z1400,Z2435,Z3863⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),(R u125 (R u117 Z2735 117) 125),Z3967⟩⟩,⟨⟨⟨Z249,Z4115,Z249,Z249⟩,(R u18 Z1083 18),Z2031,Z3375⟩,⟨(R u65 Z443 65),Z1236,Z2224,Z3665⟩,⟨Z671,Z1427,(R Z2511 u53 53),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1779 103),(R u63 (R u55 Z2811 55) 63),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4025,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z925,(R u98 Z1837 98),Z2922⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,(R u55 Z1136 55),(R u45 Z2070 45),Z3489⟩,⟨Z524,(R u18 Z1308 18),Z2261,Z3765⟩,⟨Z761,Z1508,Z2624,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u34 Z1918 34),Z3087⟩,⟨Z377,Z1187,(R u34 Z2134 34),Z3572⟩,⟨(R Z560 u76 76),Z1370,(R u45 Z2333 45),Z3833⟩,⟨Z788,Z1643,Z2680,Z3952⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R u103 Z1991 103),Z3318⟩,⟨(R u1 Z408 1),Z1217,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨(R u45 Z628 45),Z1404,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨Z817,(R u98 Z1735 98),(R u117 Z2745 117),Z3974⟩⟩,⟨⟨⟨Z275,Z4120,Z275,Z275⟩,(R u18 Z1094 18),(R u103 Z2041 103),Z3417⟩,⟨(R u65 Z450 65),Z1251,Z2230,Z3718⟩,⟨Z695,(R Z1441 u76 76),(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1791 103),Z2859,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,Z940,(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u103 Z336 103),Z4163,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u55 Z1148 55),Z2094,Z3496⟩,⟨Z530,(R u82 Z1323 82),(R Z2273 u76 76),Z3793⟩,⟨(R (R Z776 u95 95) u111 111),(R u62 Z1515 62),(R (R Z2642 u119 119) u123 123),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z148,(R Z4054 u93 93),Z148,Z148⟩,(R u18 Z983 18),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z389,Z1196,(R u98 Z2148 98),Z3579⟩,⟨Z568,(R (R Z1389 u95 95) u123 123),(R u62 (R u45 Z2339 45) 62),Z3841⟩,⟨Z792,(R Z1653 u95 95),Z2691,(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4077,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1046 u53 53),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3327⟩,⟨(R u1 Z417 1),Z1225,Z2205,Z3633⟩,⟨(R u45 Z633 45),Z1412,Z2476,Z3878⟩,⟨(R Z824 u76 76),(R u98 Z1740 98),(R u62 Z2767 62),Z3979⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R u82 Z1108 82),(R u103 Z2045 103),Z3437⟩,⟨(R Z484 u2 2),(R Z1282 u93 93),Z2235,Z3733⟩,⟨Z718,Z1453,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R u55 Z2865 55),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u34 Z1815 34),Z2901⟩,⟨⟨Z302,Z4142,Z302,Z302⟩,(R u82 Z1119 82),Z2053,Z3460⟩,⟨Z513,(R u18 Z1296 18),Z2242,Z3756⟩,⟨Z723,(R (R Z1473 u31 31) u61 61),(R u55 Z2600 55),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,Z960,(R u117 (R u103 Z1894 103) 117),(R u62 Z2977 62)⟩,⟨(R u103 Z344 103),(R Z1176 u95 95),Z2117,Z3525⟩,⟨Z551,(R u82 Z1332 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3813⟩,⟨Z781,(R (R Z1551 u93 93) u126 126),Z2652,Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4061 u93 93),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z999 82),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z400,Z1210,(R u98 Z2158 98),Z3595⟩,⟨Z589,Z1395,(R (R Z2378 u109 109) u126 126),Z3859⟩,⟨Z797,(R Z1658 u128 128),(R u125 (R u117 Z2731 117) 125),Z3964⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4095,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2026,Z3339⟩,⟨(R u65 Z434 65),Z1231,(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z646,Z1421,(R (R Z2486 u111 111) u128 128),Z3897⟩,⟨Z830,(R Z1769 u39 39),(R u117 Z2783 117),(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z329,(R Z4148 u121 121),Z329,Z329⟩,Z1129,Z2057,Z3465⟩,⟨Z519,(R u18 Z1303 18),Z2254,Z3762⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,(R u55 Z2607 55),(R (R Z3924 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u34 Z1911 34),(R (R Z3013 u121 121) u126 126)⟩,⟨Z369,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3557⟩,⟨Z557,(R (R Z1364 u31 31) u59 59),(R u45 Z2330 45),Z3820⟩,⟨Z785,(R (R Z1629 u31 31) u64 64),Z2670,Z3946⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4068,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),Z1955,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z404,Z1214,Z2174,Z3615⟩,⟨Z621,Z1401,Z2446,Z3864⟩,⟨Z811,(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),Z3970⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R u18 Z1087 18),(R Z2032 u39 39),Z3395⟩,⟨(R u65 Z446 65),Z1242,Z2227,Z3670⟩,⟨Z678,Z1429,(R (R Z2538 u97 97) u121 121),(R Z3902 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R u63 (R u55 Z2815 55) 63),Z3991⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z926,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u103 Z333 103),(R Z4155 u121 121),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u55 Z1139 55),(R u45 Z2076 45),Z3491⟩,⟨Z525,(R u82 Z1316 82),Z2266,Z3767⟩,⟨(R (R Z773 u95 95) u111 111),(R u62 Z1509 62),Z2630,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z378,Z1190,(R u34 Z2135 34),Z3574⟩,⟨(R Z561 u76 76),Z1375,(R u62 (R u45 Z2335 45) 62),Z3835⟩,⟨Z789,Z1644,Z2681,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3319⟩,⟨(R u1 Z411 1),Z1218,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z630,Z1406,(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z818,(R u98 Z1736 98),(R u125 (R u117 Z2746 117) 125),Z3975⟩⟩,⟨⟨⟨Z276,(R Z4121 u121 121),Z276,Z276⟩,(R u18 Z1095 18),(R u103 Z2042 103),Z3420⟩,⟨(R u65 Z452 65),Z1256,Z2231,Z3719⟩,⟨Z701,(R Z1444 u76 76),(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R u55 Z2860 55),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4031 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,Z948,Z1850,Z2965⟩,⟨⟨Z340,(R Z4165 u121 121),Z340,Z340⟩,(R Z1150 u31 31),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3505⟩,⟨Z531,(R u82 Z1325 82),(R Z2274 u76 76),Z3794⟩,⟨Z777,(R u62 Z1516 62),(R Z2643 u119 119),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4056 u93 93),Z158,Z158⟩,(R u18 Z985 18),(R u98 Z1937 98),Z3117⟩,⟨Z395,Z1199,(R u98 Z2151 98),Z3582⟩,⟨Z569,(R (R Z1390 u95 95) u123 123),(R u62 Z2345 62),Z3848⟩,⟨Z793,(R (R Z1654 u95 95) u128 128),Z2695,Z3959⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1053 117),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3328⟩,⟨(R u1 Z420 1),Z1226,Z2211,Z3639⟩,⟨(R u45 Z634 45),Z1413,Z2479,Z3879⟩,⟨(R Z825 u76 76),(R u98 Z1742 98),(R u62 Z2768 62),Z3981⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R u82 Z1109 82),(R u103 Z2046 103),Z3439⟩,⟨Z491,(R (R Z1286 u93 93) u121 121),Z2236,Z3735⟩,⟨Z719,Z1455,(R u98 (R u82 Z2587 82) 98),(R Z3915 u121 121)⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),(R u55 Z2866 55),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),Z1824,Z2904⟩,⟨⟨Z305,Z4145,Z305,Z305⟩,(R u82 Z1120 82),Z2054,Z3462⟩,⟨Z515,(R u18 Z1297 18),Z2243,Z3758⟩,⟨Z724,Z1500,(R u55 Z2601 55),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z961,Z1905,(R u62 Z2978 62)⟩,⟨(R u103 Z345 103),(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3539⟩,⟨Z554,Z1337,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3816⟩,⟨Z782,Z1606,Z2655,Z3943⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4062 u93 93) u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R u62 Z3196 62)⟩,⟨Z401,Z1211,(R u98 Z2160 98),Z3596⟩,⟨Z590,Z1398,(R (R Z2379 u109 109) u126 126),Z3860⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),(R u117 Z2732 117),(R Z3965 u93 93)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4097 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2028,Z3341⟩,⟨(R u65 Z440 65),Z1234,(R (R Z2222 u111 111) u123 123),Z3656⟩,⟨(R (R Z669 u93 93) u109 109),Z1424,(R Z2487 u128 128),Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1777 103),(R u117 Z2789 117),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u103 Z330 103),Z4149,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1130,Z2063,Z3467⟩,⟨Z521,(R u18 Z1305 18),Z2255,Z3763⟩,⟨(R (R Z750 u31 31) u47 47),(R u62 Z1504 62),(R u55 Z2613 55),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z966,(R u34 Z1912 34),(R (R Z3016 u121 121) u126 126)⟩,⟨Z372,Z1182,(R u34 Z2131 34),Z3560⟩,⟨Z558,(R (R Z1366 u31 31) u59 59),(R u45 Z2331 45),Z3823⟩,⟨Z786,(R (R Z1630 u31 31) u64 64),Z2678,Z3947⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4070,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u103 Z1985 103),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z405,Z1215,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨(R u45 Z622 45),Z1402,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z812,(R u34 Z1719 34),(R u125 (R u117 Z2743 117) 125),Z3972⟩⟩,⟨⟨⟨Z262,Z4117,Z262,Z262⟩,(R u18 Z1088 18),(R u103 Z2039 103),Z3412⟩,⟨(R u65 Z447 65),Z1247,Z2228,Z3694⟩,⟨Z690,Z1433,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1789 103),(R u63 (R u55 Z2824 55) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4027,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z334,Z4156,Z334,Z334⟩,(R u55 Z1142 55),(R u45 Z2077 45),Z3493⟩,⟨Z528,(R u82 Z1319 82),(R Z2271 u76 76),Z3773⟩,⟨(R (R Z774 u95 95) u111 111),(R u62 Z1510 62),Z2636,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4050 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u34 Z1924 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z384,Z1191,(R u34 Z2137 34),Z3575⟩,⟨(R Z562 u76 76),Z1381,(R u62 (R u45 Z2337 45) 62),Z3837⟩,⟨Z790,Z1646,Z2682,Z3955⟩⟩,⟨⟨⟨Z218,Z4075,Z218,Z218⟩,Z1025,(R (R u103 Z2006 103) u111 111),Z3321⟩,⟨(R u1 Z414 1),Z1222,Z2198,Z3620⟩,⟨(R u45 Z631 45),Z1407,Z2472,Z3875⟩,⟨Z819,(R u98 Z1737 98),(R (R u117 Z2749 117) u119 119),Z3977⟩⟩,⟨⟨⟨Z277,Z4122,Z277,Z277⟩,(R u82 Z1103 82),(R u103 Z2043 103),Z3424⟩,⟨Z459,Z1259,Z2232,Z3722⟩,⟨Z705,(R Z1446 u76 76),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),(R u55 Z2862 55),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,Z1852,(R u62 Z2966 62)⟩,⟨(R u103 Z341 103),Z1156,(R (R Z2112 u97 97) u109 109),Z3508⟩,⟨Z532,(R u82 Z1328 82),(R Z2275 u76 76),Z3799⟩,⟨Z778,Z1538,(R (R Z2645 u119 119) u123 123),(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨Z159,(R Z4057 u93 93),Z159,Z159⟩,Z995,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z397,Z1200,(R u98 Z2152 98),Z3589⟩,⟨Z575,(R (R Z1392 u95 95) u123 123),Z2368,Z3849⟩,⟨Z794,(R (R Z1655 u95 95) u128 128),Z2696,Z3961⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4085,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u117 Z1059 117),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3331⟩,⟨(R u1 Z421 1),Z1227,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨(R u45 Z637 45),Z1414,(R (R Z2482 u111 111) u128 128),Z3881⟩,⟨Z827,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2773 62),Z3982⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4137,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R u103 Z2047 103),Z3452⟩,⟨Z492,Z1288,Z2239,Z3737⟩,⟨Z720,(R (R Z1469 u31 31) u61 61),Z2594,Z3916⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R u55 Z2869 55),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
