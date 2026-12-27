import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 138553095848026) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 102266796671155) (lf 136904298930391) (lf 3244337)) (node (lf 14429659287) (lf 103916399648923) (lf 12986944728738600517664) (lf 3457383)) (node (lf 15100813465) (lf 98531217785703672605851654) (lf 129758144512202) (lf 85772107743256)) (node (lf 15772016811) (lf 63227757764691) (lf 16712114393) (lf 12214362166))) (node (node (node (lf 1400987) (lf 16242221170) (lf 1400987) (lf 1400987)) (lf 12685090997) (lf 120960977617050) (lf 3375425)) (node (lf 1270064574820999186) (lf 4094074909) (lf 860261) (lf 3482023)) (node (lf 1876141) (lf 15638012103) (lf 9298226494919463764140) (lf 136349643374616)) (node (lf 15906349229) (lf 6241820755) (lf 16980484317) (lf 119859250413626))) (node (node (node (lf 11745239183) (lf 136355683172466) (lf 11745239183) (lf 11745239183)) (lf 101167352135830) (lf 68725718491165) (lf 3440975)) (node (lf 103914654638221) (lf 4228341807) (lf 127008828350631) (lf 3187075)) (node (lf 126455515512999) (lf 14698537163) (lf 134156727894194) (lf 133051376877596)) (node (lf 96218677297294) (lf 48934106587159) (lf 3227907) (lf 1966147))) (node (node (lf 3422740499) (lf 136901614297269) (lf 8265136760400524181660) (lf 3473755)) (node (lf 10738647182) (lf 811075) (lf 128108608430249) (lf 9663963152)) (node (lf 12416524425) (lf 14832738445) (lf 136905641320661) (lf 100067235512366)) (node (lf 1080961228892078224) (lf 53332287348761) (lf 3490077) (lf 14362124374)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 3825639475) (lf 136903762043033) (lf 3408183)) (node (lf 1253401) (lf 103366643826842) (lf 123709823844512) (lf 3309929)) (node (lf 319523) (lf 127008023109831) (lf 129207784521898) (lf 102264782405656)) (node (lf 3288703019) (lf 63227757748243) (lf 1121530463204868280) (lf 123157516910646))) (node (node (node (lf 10537279629) (lf 16913309820) (lf 10537279629) (lf 10537279629)) (lf 16443220149) (lf 53332555817045) (lf 3506497)) (node (lf 12550643867) (lf 8389107741) (lf 1908965) (lf 3473779)) (node (lf 30239724216359) (lf 1044953874296258696) (lf 132506990739632) (lf 100066027552796)) (node (lf 26941189316623) (lf 7852499029) (lf 778303) (lf 126456320278586))) (node (node (lf 113811198713999) (lf 3825655861) (lf 123709890977949) (lf 3277139)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 127558852591782) (lf 3416479)) (node (lf 3825541159) (lf 1679437) (lf 2007157) (lf 12214255651)) (node (lf 3288719377) (lf 12617996332616565440534) (lf 3350935) (lf 117661569302606))) (node (node (lf 5570453523) (lf 833265998702641304) (lf 9298167940976408625308) (lf 3375457)) (node (lf 53328528777241) (lf 1745097) (lf 1925227) (lf 9664225296)) (node (lf 32438747504683) (lf 13893189830) (lf 134706483601589) (lf 117659421818926)) (node (lf 63225878454323) (lf 66526963769429) (lf 3227941) (lf 16107880534)))) (node (node (node (node (lf 109962438312073) (lf 138553498501216) (lf 109962438312073) (lf 109962438312073)) (lf 3825639445) (lf 51133398212635) (lf 3522871)) (node (lf 7969714099905612644488) (lf 1548349) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 368681) (lf 1646665) (lf 68726792233005) (lf 119856968712216)) (node (lf 7315267629) (lf 120410953392339) (lf 68727329235005) (lf 128655075131446))) (node (node (node (lf 13758603405) (lf 138553901154406) (lf 13758603405) (lf 13758603405)) (lf 11437260579666835947542) (lf 68725718605909) (lf 3195205)) (node (lf 1794203) (lf 139100906021037) (lf 57731273482279) (lf 3309941)) (node (lf 56628540203047) (lf 58829979623499) (lf 63228563054643) (lf 117658213859356)) (node (lf 11142112670088899641358) (lf 16443416787) (lf 2072801) (lf 136351925076026))) (node (node (lf 13892968591) (lf 66524279136297) (lf 121510733389981) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1441185969646010416) (lf 66527500754985) (lf 3383707)) (node (lf 7046897705) (lf 761933) (lf 68727329415253) (lf 14630469667)) (node (lf 97318524526737) (lf 118761685926086) (lf 3547567) (lf 126457662455886))) (node (node (lf 1237015) (lf 33539064487979) (lf 6376087639) (lf 3514795)) (node (lf 53328528744465) (lf 1876181) (lf 58830516477995) (lf 123154966773776)) (node (lf 10994736874783114616866) (lf 6510207053) (lf 66528306077785) (lf 15369355310)) (node (lf 63225610002451) (lf 53332287234073) (lf 3162407) (lf 123159932829786)))) (node (node (node (node (lf 1663117) (lf 15705350250) (lf 1663117) (lf 1663117)) (lf 12416622771) (lf 12765570287405265141786) (lf 3473723)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 133056343867619) (lf 3244397)) (node (lf 1417385) (lf 729161) (lf 132507057873101) (lf 126454038577176)) (node (lf 12684992683) (lf 119861130461395) (lf 1711436585126035516) (lf 138550679928886))) (node (node (node (lf 43433863553039) (lf 138554169589866) (lf 43433863553039) (lf 43433863553039)) (lf 101717107957911) (lf 53332555767837) (lf 3342661)) (node (lf 33537319477275) (lf 516155) (lf 1612345298024710182) (lf 3408249)) (node (lf 127005338443943) (lf 13893214411) (lf 1666395090623021106) (lf 15369207836)) (node (lf 792729753094504590) (lf 16443482325) (lf 138555110064352) (lf 14630469699))) (node (node (lf 792713258540826760) (lf 3825541145) (lf 139103322218653) (lf 3211609)) (node (lf 87971266216078) (lf 1441184869865881632) (lf 132506789404873) (lf 3506559)) (node (lf 15637749927) (lf 7315496973) (lf 112434528969722038816768052) (lf 1966115)) (node (lf 132503030849681) (lf 1777753) (lf 3162395) (lf 136353267253326))) (node (node (lf 47832447000599) (lf 11584834534455804051482) (lf 6510321753) (lf 3309923)) (node (lf 10805813401) (lf 56630687899719) (lf 1630361895557480490) (lf 16107307024)) (node (lf 12550774955) (lf 6510190609) (lf 1693419988130267224) (lf 133052584837166)) (node (lf 102816619602099) (lf 123709622509781) (lf 3408175) (lf 128657491050586))))) (node (node (node (node (node (lf 1543626759) (lf 15033213024) (lf 1543626759) (lf 1543626759)) (lf 133053122248883) (lf 123709622509721) (lf 3162419)) (node (lf 118209782161559) (lf 102816351084699) (lf 15101305049) (lf 3506535)) (node (lf 15100813457) (lf 118211393167559) (lf 129758144512170) (lf 10200834072)) (node (lf 15772115115) (lf 63227623530515) (lf 136905641107641) (lf 113261912113206))) (node (node (node (lf 1663131) (lf 16643981413) (lf 1663131) (lf 1663131)) (lf 12416622741) (lf 120960977551514) (lf 3408193)) (node (lf 1286299) (lf 8389107765) (lf 893029) (lf 3359091)) (node (lf 1876149) (lf 13490512009) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 1433647) (lf 7852433491) (lf 16980484285) (lf 123157785346106))) (node (node (node (lf 13892722831) (lf 138554706460786) (lf 13892722831) (lf 13892722831)) (lf 101167352037526) (lf 123709890978005) (lf 3457359)) (node (lf 121506840682637) (lf 4228309039) (lf 127558852821190) (lf 3219847)) (node (lf 126456052383911) (lf 15772278987) (lf 134156727763122) (lf 136349911810076)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3285391) (lf 16241279043))) (node (node (lf 5570224147) (lf 101717107875993) (lf 9298167940976811344028) (lf 3490139)) (node (lf 10335993998) (lf 696393) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 15637881001) (lf 1695823) (lf 136905641320629) (lf 102266258800686)) (node (lf 1466419) (lf 66526426882121) (lf 3244321) (lf 15369683030)))) (node (node (node (node (lf 4764917767) (lf 16107962464) (lf 4764917767) (lf 4764917767)) (lf 4094074931) (lf 9150593986187843240136) (lf 3424567)) (node (lf 31338296188951) (lf 103366643761306) (lf 1859683) (lf 3342697)) (node (lf 352291) (lf 117661570236615) (lf 1941613) (lf 10201096216)) (node (lf 4094009387) (lf 102157552558725185994768402) (lf 2072701) (lf 12214640694))) (node (node (node (lf 11611021453) (lf 16108011622) (lf 11611021453) (lf 11611021453)) (lf 1499191) (lf 53332555817037) (lf 3522881)) (node (lf 14698127515) (lf 103916399665309) (lf 1941733) (lf 3506547)) (node (lf 56628003282983) (lf 1663051) (lf 1990771) (lf 102265050841116)) (node (lf 25841409253391) (lf 7852433429) (lf 25636356158) (lf 128655343566906))) (node (node (lf 1433743) (lf 3825655849) (lf 139103053766869) (lf 3293523)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 127008761233574) (lf 3441021)) (node (lf 7046766631) (lf 630859) (lf 68727597867123) (lf 12482723875)) (node (lf 3288702993) (lf 119311441748119) (lf 3449251) (lf 119860592590926))) (node (node (lf 117108525703317) (lf 1116994424628740264) (lf 6510338139) (lf 3408225)) (node (lf 2214830097) (lf 1876169) (lf 59930565173323) (lf 113259361976336)) (node (lf 58827026571307) (lf 13893189774) (lf 9298262528114529304756) (lf 119858445107246)) (node (lf 63225475784723) (lf 53332287332377) (lf 3260709) (lf 133055269191766)))) (node (node (node (node (lf 1171597) (lf 15435874405) (lf 1171597) (lf 1171597)) (lf 7852204085) (lf 12765570287955625001034) (lf 3359035)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 434217) (lf 598087) (lf 13429720636300764741676) (lf 123155503644696)) (node (lf 7315365933) (lf 133605092925651) (lf 1711436585663037532) (lf 16107618358))) (node (node (node (lf 918828892453732493) (lf 16108044394) (lf 918828892453732493) (lf 918828892453732493)) (lf 11437260579666835849238) (lf 68725718605901) (lf 3227973)) (node (lf 14698373275) (lf 139100906021021) (lf 1612345848116297798) (lf 3342709)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 11142112669538808283150) (lf 14295916693) (lf 2040049) (lf 138550948364346))) (node (node (lf 2214731791) (lf 66524279136281) (lf 139103053766813) (lf 3473751)) (node (lf 10805797015) (lf 1441185969646010400) (lf 13282128667113555558440) (lf 3408255)) (node (lf 11879653543) (lf 893005) (lf 68727329415221) (lf 15033172003)) (node (lf 132503030849709) (lf 118761685926038) (lf 3383707) (lf 128656685744206))) (node (node (lf 30238247673875) (lf 33539064422427) (lf 6376087631) (lf 3539297)) (node (lf 6509830169) (lf 125358554317000) (lf 1630362445917470794) (lf 9664503824)) (node (lf 102816082665643) (lf 5302231057) (lf 66528306077753) (lf 126455514972206)) (node (lf 92484965266054652776169490) (lf 66526963769369) (lf 3326247) (lf 14630559834)))) (node (node (node (node (lf 1269903) (lf 1966181) (lf 1269903) (lf 1269903)) (lf 12685058227) (lf 121510733439179) (lf 3506491)) (node (lf 1269787) (lf 68723570860085) (lf 133056612303075) (lf 3309933)) (node (lf 1482921) (lf 860233) (lf 132507057873069) (lf 128653061865496)) (node (lf 15906218155) (lf 133055269994707) (lf 16980549869) (lf 12482797626))) (node (node (node (lf 43433863536647) (lf 16242311282) (lf 43433863536647) (lf 43433863536647)) (lf 101717107859607) (lf 68725987057741) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 516151) (lf 128108608643271) (lf 3424633)) (node (lf 127005875314855) (lf 129207314784459) (lf 134706483716275) (lf 126454307012636)) (node (lf 96768768688294) (lf 14832803989) (lf 3162371) (lf 15033172035))) (node (node (lf 792721505079378060) (lf 8120639529) (lf 139103053717661) (lf 3359067)) (node (lf 87971266216078) (lf 581699) (lf 132506789404841) (lf 3539327)) (node (lf 12416589993) (lf 14832738507) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 132503030833297) (lf 53332287348821) (lf 3244315) (lf 138552290541646))) (node (node (lf 47832446984211) (lf 11584834534455803985946) (lf 53332555800609) (lf 3342691)) (node (lf 10805813393) (lf 56630687948871) (lf 130307900334283) (lf 133050571571216)) (node (lf 129205167038635) (lf 6510157841) (lf 1693419988130267192) (lf 136351119769646)) (node (lf 133602945179827) (lf 136903762043093) (lf 3457327) (lf 16107913306))))) (node (node (node (node (node (lf 2617368583) (lf 15369764960) (lf 2617368583) (lf 2617368583)) (lf 133053390684339) (lf 136903762043081) (lf 3277107)) (node (lf 14429905047) (lf 846779546229620890) (lf 15101304993) (lf 3211625)) (node (lf 88521223381137) (lf 127007486189767) (lf 129758144315562) (lf 95667712540696)) (node (lf 1053944579064430763) (lf 63228026216531) (lf 16712016057) (lf 117659958689846))) (node (node (node (lf 1663147) (lf 16644874360) (lf 1663147) (lf 1663147)) (lf 16443187381) (lf 120410617757850) (lf 3440961)) (node (lf 12550643867) (lf 4094009373) (lf 958565) (lf 3391859)) (node (lf 125356406571176) (lf 15638143177) (lf 16175177905) (lf 10469269532)) (node (lf 26941189349415) (lf 7852466261) (lf 16980353213) (lf 12483076154))) (node (node (node (lf 11745239183) (lf 138555109113976) (lf 11745239183) (lf 11745239183)) (lf 100617260679318) (lf 123709890977997) (lf 3490127)) (node (lf 121508719763613) (lf 4228358201) (lf 127558852821158) (lf 3375485)) (node (lf 1384489) (lf 15772377291) (lf 1099011914909499570) (lf 138548935098396)) (node (lf 3288719405) (lf 12617996333166656897046) (lf 3293443) (lf 16643981379))) (node (node (lf 3422773267) (lf 136901614297257) (lf 9298167940976811278492) (lf 3539291)) (node (lf 1318945) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 15637749897) (lf 5302214727) (lf 139104664576213) (lf 11677491246)) (node (lf 32439284441139) (lf 48934106505241) (lf 3178789) (lf 126458199326806)))) (node (node (node (node (lf 110511187435657) (lf 133055940280416) (lf 110511187435657) (lf 110511187435657)) (lf 7852171315) (lf 9150593986187708924056) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 846779546229620890) (lf 63229100089443) (lf 3391851)) (node (lf 417827) (lf 126457663258823) (lf 68726792478797) (lf 113259898847256)) (node (lf 4094042157) (lf 102158438002440724053245970) (lf 68727329366109) (lf 15369420854))) (node (node (node (lf 13758505101) (lf 133056342933606) (lf 13758505101) (lf 13758505101)) (lf 31339772796967) (lf 68725987057755) (lf 3547567)) (node (lf 120409073885339) (lf 139100906021045) (lf 2007269) (lf 3539315)) (node (lf 56628540153895) (lf 50033081294923) (lf 64329148555315) (lf 10469531676)) (node (lf 11142112670088899674150) (lf 14564368595) (lf 2072825) (lf 16107651130))) (node (node (lf 1695887) (lf 3825655833) (lf 121510733455517) (lf 3359063)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 1908841) (lf 3506557)) (node (lf 3825606697) (lf 6241755211) (lf 66528306159701) (lf 13825064995)) (node (lf 3288670225) (lf 119311441649815) (lf 3482023) (lf 123159127523406))) (node (node (lf 116560313385109) (lf 1116994424494424216) (lf 6510338135) (lf 3440993)) (node (lf 6509830173) (lf 1745101) (lf 59930565173291) (lf 117657408552976)) (node (lf 58827831877675) (lf 13893157006) (lf 9298276040562678857908) (lf 123156980039726)) (node (lf 32439284424723) (lf 66526426865689) (lf 3309861) (lf 136353804124246)))) (node (node (node (node (lf 1269901) (lf 15436914790) (lf 1269901) (lf 1269901)) (lf 4094074901) (lf 12765570287955625000986) (lf 3391803)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 133606435250403) (lf 3539307)) (node (lf 434221) (lf 5973286983) (lf 13429788191944442740780) (lf 10201374744)) (node (lf 7315234829) (lf 133605361361107) (lf 1711436585663037500) (lf 133053121708086))) (node (node (node (lf 1171471) (lf 133056611369066) (lf 1171471) (lf 1171471)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3260741)) (node (lf 14698373275) (lf 1135011022429913260) (lf 1612345848116297766) (lf 3252619)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 97318524477583) (lf 14832836821) (lf 2040033) (lf 13825065027))) (node (node (lf 3288473613) (lf 3825639449) (lf 123709890928797) (lf 3490135)) (node (lf 10805797007) (lf 1441185969645944864) (lf 13282196222757233557544) (lf 3441023)) (node (lf 12416524455) (lf 630797) (lf 68727597867093) (lf 1876003)) (node (lf 97318524493969) (lf 118761685827734) (lf 3211535) (lf 16107814990))) (node (node (lf 47830433718291) (lf 32439015923739) (lf 6376054863) (lf 3162467)) (node (lf 6509830161) (lf 1630279) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 11745468587) (lf 6510207049) (lf 66528305946681) (lf 128654538260526)) (node (lf 92487031301390908245950482) (lf 66526426767385) (lf 3244331) (lf 15369715802)))) (node (node (node (node (lf 1400975) (lf 1966309) (lf 1400975) (lf 1400975)) (lf 12148170901) (lf 121510733439131) (lf 3522875)) (node (lf 50031738724379) (lf 68723570860077) (lf 1876069) (lf 3342701)) (node (lf 1876137) (lf 7047159881) (lf 139104127639757) (lf 16107372568)) (node (lf 12685025453) (lf 133055538430163) (lf 16980549853) (lf 113262180548666))) (node (node (node (lf 1216014781417381894) (lf 16644964472) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 100617327796375) (lf 53332555702301) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 516143) (lf 128108608643239) (lf 3449251)) (node (lf 127005875364007) (lf 14698520779) (lf 133605898215603) (lf 128653330300956)) (node (lf 96768768688270) (lf 16443416725) (lf 3187075) (lf 1876035))) (node (node (lf 5570207763) (lf 8120639513) (lf 139103053652125) (lf 3391835)) (node (lf 10738679958) (lf 614467) (lf 136904835915977) (lf 83572547584016)) (node (lf 11879653513) (lf 15906480331) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 132503030800529) (lf 53332287348809) (lf 3375389) (lf 119861129461846))) (node (node (lf 47832446984199) (lf 11584834533905444192282) (lf 6510321697) (lf 3408231)) (node (lf 15100813469) (lf 47834057990151) (lf 130307900137643) (lf 136349106503696)) (node (lf 12550791339) (lf 1728595) (lf 1693419988130136120) (lf 138550143057966)) (node (lf 133603213615283) (lf 119311441764505) (lf 3522863) (lf 133055537627226))))) (node (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 1482805) (lf 119311441666201) (lf 3359031)) (node (lf 117659959230615) (lf 103366643826858) (lf 15101272225) (lf 3228009)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 1417261) (lf 50033618214931) (lf 16711884985) (lf 119858981978166))) (node (node (node (lf 909820593553129612) (lf 16912449637) (lf 909820593553129612) (lf 909820593553129612)) (lf 12685058197) (lf 1810525) (lf 3473729)) (node (lf 14698127515) (lf 8389107757) (lf 1876195) (lf 3424627)) (node (lf 1368103) (lf 15638012041) (lf 16175145137) (lf 95667980976156)) (node (lf 26941189349391) (lf 5973385237) (lf 139104664395965) (lf 15369453626))) (node (node (lf 13892722831) (lf 1515577) (lf 139103322218715) (lf 3162451)) (node (lf 121508719730837) (lf 4228325409) (lf 1044962122311188646) (lf 3391869)) (node (lf 3288670247) (lf 1053962173398221003) (lf 133605831098546) (lf 11677319203)) (node (lf 3288719401) (lf 12617996333166656798742) (lf 3326211) (lf 16912449603))) (node (node (lf 5570256915) (lf 136901614297241) (lf 9298154428528259072156) (lf 3318163)) (node (lf 2214830105) (lf 1679561) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 1400875) (lf 12322848423038629232654) (lf 139104664576181) (lf 113261375242286)) (node (lf 63225610018867) (lf 66526426882073) (lf 3195173) (lf 128657222615126)))) (node (node (node (node (lf 109962438246537) (lf 136354475212896) (lf 109962438246537) (lf 109962438246537)) (lf 4094107701) (lf 1794139) (lf 3506487)) (node (lf 101715631349911) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 811043) (lf 126458200129735) (lf 68726792478765) (lf 117657945423896)) (node (lf 3288702989) (lf 102158438020455122562727954) (lf 68727329366077) (lf 126456051843126))) (node (node (node (lf 11611119757) (lf 136354877866086) (lf 11611119757) (lf 11611119757)) (lf 11437260579666835947558) (lf 53332555816989) (lf 3178821)) (node (lf 1532059) (lf 103916399599773) (lf 1892455) (lf 3277173)) (node (lf 30239724199943) (lf 58829174317131) (lf 64329148424243) (lf 113260167282716)) (node (lf 11142112670088899674126) (lf 14832804051) (lf 2072817) (lf 133053390143546))) (node (node (lf 13892968591) (lf 8120639543) (lf 139103053766861) (lf 3408215)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 66527500755017) (lf 3359103)) (node (lf 7046832169) (lf 7315497035) (lf 66528306159669) (lf 14362001443)) (node (lf 11215841098488869093392) (lf 118211661586583) (lf 3514795) (lf 15369617486))) (node (node (lf 116560313417877) (lf 1531963) (lf 6510338127) (lf 3490145)) (node (lf 2214797329) (lf 1876173) (lf 59930564976683) (lf 119856431841296)) (node (lf 58827831894059) (lf 113813011087502) (lf 2039929) (lf 11677769774)) (node (lf 63225878470707) (lf 66526963769417) (lf 3326245) (lf 138552827412566)))) (node (node (node (node (lf 1400973) (lf 15704342629) (lf 1400973) (lf 1400973)) (lf 7852236853) (lf 12765570287955624935450) (lf 3440955)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 128658297356515) (lf 3178861)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 139104396091627) (lf 15369175064)) (node (lf 11879686315) (lf 133605361377491) (lf 1711436585662906428) (lf 136351656640566))) (node (node (node (lf 43431850270727) (lf 136355146301546) (lf 43431850270727) (lf 43431850270727)) (lf 101717107957927) (lf 68725987057749) (lf 3293509)) (node (lf 1286173) (lf 1135011022027194524) (lf 1612345848116068390) (lf 3375481)) (node (lf 100617059377319) (lf 129206509478091) (lf 1666395641519685682) (lf 10469810204)) (node (lf 96218744414351) (lf 16443449557) (lf 1974497) (lf 14362001475))) (node (node (lf 720655664502898824) (lf 8120639541) (lf 123709890863261) (lf 3539287)) (node (lf 10805764239) (lf 1441185969377509408) (lf 136905372803303) (lf 3473791)) (node (lf 11342766217) (lf 7315628109) (lf 68727597867061) (lf 15435874339)) (node (lf 132503030849705) (lf 118211594469526) (lf 3375385) (lf 133054732320846))) (node (node (lf 47830433718279) (lf 11584834534455804051498) (lf 1843297) (lf 3260771)) (node (lf 10625756950164750401552) (lf 47834058006599) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 129204361732267) (lf 6510206993) (lf 66527500640313) (lf 16107552814)) (node (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3359023) (lf 126458467762266)))) (node (node (node (node (lf 1663119) (lf 16241279077) (lf 1663119) (lf 1663119)) (lf 16443154611) (lf 120960977617098) (lf 3350935)) (node (lf 1270046982634954770) (lf 68723570860061) (lf 827491) (lf 3285391)) (node (lf 1482925) (lf 14564270279) (lf 139104127639725) (lf 133051108442136)) (node (lf 15906250925) (lf 1744981) (lf 16980549821) (lf 117660227125306))) (node (node (node (lf 1187983) (lf 16913399932) (lf 1187983) (lf 1187983)) (lf 101167352135846) (lf 68725987057693) (lf 3408207)) (node (lf 121506840682651) (lf 4228341815) (lf 128108608413863) (lf 3539321)) (node (lf 100067236446375) (lf 129207314800843) (lf 134156727894226) (lf 16107405340)) (node (lf 96768768655502) (lf 1761367) (lf 3195139) (lf 15704342595))) (node (node (lf 1812127763) (lf 101717107974297) (lf 9298167940976811344076) (lf 3440987)) (node (lf 10738679950) (lf 680003) (lf 136904835915945) (lf 85771570872336)) (node (lf 15637815465) (lf 15906611405) (lf 139104933028083) (lf 16912449571)) (node (lf 1080961229026328744) (lf 66526963769431) (lf 3391773) (lf 123159664394326))) (node (node (lf 12282175639) (lf 103916399648939) (lf 6510288929) (lf 3424615)) (node (lf 10805780625) (lf 56630687883271) (lf 129207851638955) (lf 138548129792016)) (node (lf 129205167055019) (lf 50033618231379) (lf 1693419987324829752) (lf 102266795671606)) (node (lf 133603213631667) (lf 123709622509769) (lf 3211569) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa423c39707a1 0x212e2828849803a 0xfcc38c484d866e 0x21463688620909f) (w 0x20f440583f30e39 0x18ae2e8862a90a7 0x213e417884f100d 0x189442ac6bd0d75)) (q (w 0x216624a84c290af 0x17da42dc40705e5 0xaec3b0485d8da2 0x1af4336485f857a) (w 0x16aa431c6bb10c3 0x219e2e788658db2 0x174c434c6cf0b55 0x1ada436c6b710d7))) (q (q (w 0x1b44367486f8da2 0x184a438c5ab0cd2 0x199c2f646138da2 0xb94439c1170c6e) (w 0x21de436857c90eb 0x12e443cc5cd0d01 0x17de42885f690f7 0x107a437c86f0c0d)) (q (w 0x21b42bd487d867e 0x21fe17a836890db 0xda2440c2470481 0x56427348838612) (w 0x221e1cb841e910b 0x22261b4801f06d9 0x8c06f488b8612 0x174c15c8868911b)))) (q (q (q (w 0x223e00d836a90d3 0x224e1a088918846 0x6b244ac17f0381 0x7fc14348978262) (w 0x1fec217873e9133 0x227614b873e9137 0xdb244fc2f506d9 0x228617a86e7008e)) (q (w 0x228e15c82bb0efd 0x2296235846d0fb9 0x22943ef84710fe1 0x13240b1823e914b) (w 0x5bc0d748a78276 0xaf415c87629153 0x22b608180e09157 0x1794301c6c10c05))) (q (q (w 0x38a0fac11703ea 0x93c11748af810a 0xc8425f84e49163 0x22ce14c82d089cb) (w 0x802112c2250ad9 0x184c31048b58432 0x22e609e84c4916f 0x22ee36386c90cd5)) (q (w 0x37245ec08101c1 0x23063b488bf8102 0x37403f80810f09 0x231602880de9187) (w 0x1b12463c04b0ec1 0xae416a48c98ba6 0x2336338866e9197 0x1a8432148cf8c52))))) (q (q (q (q (w 0x1916338864491a3 0x188a305c5cb0c15 0x196a469c6c70d92 0x235e33488d58da2) (w 0x185246cc5cf0c35 0x236433148db8d92 0x237646a86c491b3 0x216a46fc6d50b55)) (q (w 0x1443e5485b87fa 0x11d43ee48e18ed6 0x1343e548e388e6 0x239e2e685fa91cb) (w 0x1f32313c6270362 0x11d43ef48e9809a 0x11ac40048eb88de 0x1b4430348ed9022))) (q (q (w 0x215e42b857c8c0f 0x8cc477c6070c41 0x173e2e7860e91e3 0x1932479c6bd0ca1) (w 0x23de35b88f58da2 0x16ac2fd86a10dad 0x17f247cc1b10bf7 0x23cc32045fd8ba2)) (q (w 0x1e1412787ec91f7 0x23fe09e824491fb 0x1e5a227c44f05e5 0x24063c4878507be) (w 0x1b1a481c8f50cd1 0x93c40749058d92 0x13406f49078f12 0x242e02881bc9213)))) (q (q (q (w 0x17ac0fb85c30c09 0x170e3f1812483ef 0x492302c62f05c9 0x17242f7490d9052) (w 0x84443945c9822e 0xd0421145ef85ca 0x243e02580de90e7 0x129c488c4ad0a81)) (q (w 0x10941e7836e9227 0xa240108286922b 0x246600e828e922f 0xb5248dc0af01be) (w 0x2cc071491d919e 0x24860be876c923f 0x248e026804b0ecd 0x2bc492c04b01c5))) (q (q (w 0x24a60bf8504924f 0x140a495c05101c5 0x189c16a492d892a 0x24c6364865c925f) (w 0x24d620a89338c9e 0x89c1dd80c700dd 0x24de09e81c0818f 0xdac1878939804a)) (q (w 0x1fda49dc04f06da 0x1d1249ec82d070a 0x1b3a49fc299052e 0x21462d582d510a2) (w 0xa5c3d749418552 0x5f40e049438e82 0x1c9c154877c928b 0x25262468808928f)))))) (q (q (q (q (q (w 0x14fa037c21d00dd 0x6f24a5c4a7095a 0x19c436c494d82fa 0x1da41ef877a8db3) (w 0x204421a87f0929f 0x68428249518e6a 0x152c2be49538332 0xa7c0b7827a92ab)) (q (w 0x25660e482d692af 0x16a40e4862705ad 0x256e1be84248c4f 0x1a8a353c6bd0d4d) (w 0x3e406e495d8da2 0x9aa4b0c08112bf 0x1ab2135c119023e 0x189c37746ad8ba2))) (q (q (w 0x1f2c47080470262 0x238601a846f08d6 0xb4a4b1c0c5056d 0x25962cb88d391a6) (w 0xbca313c1310c4d 0x1b2430449678722 0x165c46486a292d3 0x232635b857e8d47)) (q (w 0x1aec2cb85cb0d95 0x148625585208b97 0x25ae10c82210511 0xb4a4b6c9050d71) (w 0x22dc13c496f8c42 0x11cc3f848b785a6 0x1b042dd49718f9a 0x45c00085e512e7)))) (q (q (q (w 0x15ea4bbc16b12eb 0xfcc2be4979899a 0x25f636486a492f7 0x19f24bfc16f0365) (w 0x14e425c86a50d92 0x6bc2fb82d48cfb 0x16f42dd80008bef 0x16f61a0836a8b77)) (q (w 0x15fa352c54b0a6d 0x17e2437c23310de 0x11a22fcc6150d92 0x93c3904981875e) (w 0x5bc3bd4983849a 0x93c3b049858f62 0x203423787d6930f 0x1e2423787829313))) (q (q (w 0x203c23787d89317 0x1f6c2378810931b 0x26460598420931f 0x25c4235846f0f95) (w 0x264e098823292e3 0x18724cac1310365 0x94c4bd45d18ba2 0x25ee03880e28c3b)) (q (w 0x12624cbc1310971 0x17343064499894e 0x7bc14787a28b9b 0x8c284499983c6) (w 0x142c281499b8042 0x267e19f836a933b 0x744d0c01f0a11 0x1f3423687c89347))))) (q (q (q (q (w 0x269e12782d6934b 0x140a4d4c8630afd 0xa5c45b49ab8a2e 0x113a45bc1ef0b52) (w 0x2c4212444b8896 0x23ae47589a4889f 0x8c24cac5a91329 0x26b616989a591de)) (q (w 0x6f24d7c6a10d21 0x6f24d8c199033a 0x173434049b382a6 0x1a060f782788b9b) (w 0x13e2346c6c90d19 0x174413b49b5891a 0x26e60238106936f 0x1e8a4ddc04d1315))) (q (q (w 0x23924dec79d08de 0x25c41b188e908d6 0x1e8423587a291cb 0x201c23587f6937f) (w 0x201c23787d09383 0x2716127898c9387 0x18bc323c6c10c8d 0x18f6360863c938f)) (q (w 0x10924e4c54b0fb5 0x72437c49cb867e 0x10924e7c777139b 0x1af433f49d1872e) (w 0x5040aa824093a7 0x275e222842293ab 0x107a4ecc44505e5 0x8406f49db888a)))) (q (q (q (w 0xed417949dd837a 0x2786028836a93bf 0x123430886ad0a71 0xffc17946ad846a) (w 0x25a432e49e387f2 0x27960f1824492d3 0x27624f3c11904d9 0x1b2432749e98886)) (q (w 0x27b61f3857c93d7 0x37a4f7c1e3051d 0x1a8c29b49f1890a 0x27ce011836a8d47) (w 0x6040e049f593e2 0x27e6028836e93ef 0x16624fdc9d50489 0x18ba2e9c5d30d8a))) (q (q (w 0x25ce172800112e6 0x27f60f281ed12e9 0x27fe2d382290ad9 0x1502500c03f01bd) (w 0x7fc1224a038916 0x1f2c23887c8940b 0x7fc14748e391c6 0x1d9c23a8768940f)) (q (w 0x1fa423a87d49413 0x1da4238876a9417 0x1fa423887fa941b 0xfc08180de941f) (w 0x169c11482b69423 0x125e25384969427 0x28563e9846f1011 0x285e3b3846f0ed9))))))) (q (q (q (q (q (q (w 0x119248ec91d0901 0x382231c46305da 0x5540924465809a 0x904122822102f6) (w 0x28660ff8289051e 0x14fa50dc39707a5 0xe542108a1d8772 0x8c447782d6943f)) (q (w 0x7de0fb81169443 0x288e0e181bd139d 0xeac1ac819510e9 0x165c2cc825704b6) (w 0x1b1416980bb017a 0x10820cac6210bba 0x151a1acc42506b6 0x130424c43ab83fe))) (q (q (w 0x289e2a58876944b 0x1b4a514c8710901 0x16ac2098a2b9262 0x28be235842d145b) (w 0x7bc20a89690461 0x25ca4b4c2bf070a 0x8c20f4a31865a 0xb4a51ac4211467)) (q (w 0x215c1694a378552 0x28e6059828890af 0x28ee27c82750a71 0x174e20985d30cb5) (w 0x196e0b083230021 0x28f61c3837f12e5 0x28fe24082cb0af9 0x104c34886a10cc1)))) (q (q (q (w 0x2906199869189f2 0x290e10f8229050d 0x291640885ad101d 0x702523c42d082d) (w 0x16c415b49b39366 0x223e011888e9493 0x235e20a88d70901 0x382007c161001d)) (q (w 0x27cc06f4a4b81fe 0x293602380ff13e7 0x37a527c1ff0a81 0x294602380fb014a) (w 0x139a529c0a701bd 0x15a42b081250a36 0xfc07f80d894ab 0x173e2e7865494af))) (q (q (w 0xa2a52cc3770dc5 0x21842404a5b8522 0x145c3bb48618ca2 0x10bc5144a5d8efa) (w 0x2986051872694bf 0x1312531c183140d 0xb92532c13b09b6 0x1202533c63906ea)) (q (w 0x10b452e4a6987e6 0x1952535ca2914bb 0xf1c36cc5ab0db2 0x29be36985aa94db) (w 0x1c9a538c43f1451 0x10b4217877d0566 0x29d62168a2894e7 0x29de36386c90da5))))) (q (q (q (q (w 0x29ee2c98a798b56 0x1c1231cc63905c9 0x91c04580e50126 0x193c2be8481078e) (w 0x1b1c36486b90cd6 0xef43be842d0b26 0x22e2a483b70aca 0xf1a52eca5d0901)) (q (w 0x164c03886c713d6 0x15943be842d0116 0x16dc3bb408b8a92 0xf4a53ec76d13d7) (w 0x219c3314a7f810a 0x2a06026836a90cf 0x1c12541c0830e09 0x38a542c61d0102))) (q (q (w 0x1b5c2d54a87809a 0x2a2e14c87629513 0x29aa546c30f06d1 0x1c14239885f01e6) (w 0x278c1fe876d010a 0x1dc41eb83d107b2 0x39406e43fd85da 0x2a462d98776951f)) (q (w 0x1952549c5b50ed9 0x26c5234a958ce2 0x1f41ba80dd1462 0x198c1e3807100f6) (w 0x29ac33880e50caa 0x1d943b0885f10ca 0x1df4239876f0e8e 0x195617d87770a2e)))) (q (q (q (w 0xa642d58a770b31 0x19540ff87631156 0x1ddc28b877d085a 0xbec045839f0a86) (w 0x253c32ac50b08e6 0x2a4453e877b0ed2 0x2a043b3830d07fa 0x1b6a1fec7730ed6)) (q (w 0x9f62d5827d0ba2 0xc321fec44f07f9 0x1d9a535c3d10686 0x1dec32a8a778686) (w 0x195627d853f0ac2 0x3f44a3885f10ad 0x2a5e06f898701ca 0x133c21980031479))) (q (q (w 0x164c1e383c306ce 0x1b1432886430af2 0x1b4435e86a10d6e 0xbec36786d50dae) (w 0x190c45585aa8c87 0x7c0118a9703fe 0x19543b683430ece 0x142c3b787470eca)) (q (w 0x1dec2a485470656 0x1df43b587730ac2 0x190e27d853f0aca 0x1c1432ac1010911) (w 0x190c4a783e70eda 0x1dec1dc83b7141a 0x1da427d853f0ac2 0x14fc1db8a6b068a)))))) (q (q (q (q (q (w 0x28da1fec3fd09f6 0x1842321c6730c56 0x8c436d86118c5a 0x7c06f462d8b56) (w 0x1e4129862c8d43 0x2a5e0798a288daf 0x16aa54cc5b50ef5 0x19ac2be8481058e)) (q (w 0x1b1c36486b90da6 0x1dec2a4842d0b26 0xb1e2b2877d0ac2 0x19bc33886cd0b31) (w 0xa7c13c466f8902 0x4ec54287609537 0x146c09284db098a 0x1b1c36486b90eee))) (q (q (w 0x142c3b8842d0b26 0x131411e813e950b 0x148a54ec49514aa 0x1db454e81190b6e) (w 0x1dc417683d3150a 0x151c1db85690a92 0x15943be85610ef6 0x2a161fe84950a7e)) (q (w 0x142426183430615 0x125408c819b14aa 0x1db44a7808a94ab 0x136c26182f50b6e) (w 0x283452a8523024a 0x142c3b58a850ed2 0x1dec2b4877105da 0x125429f85650ac2)))) (q (q (q (w 0x28cc50f408b87fa 0x125429f83b90116 0xc341e8408b87fa 0x28ce02386e287fb) (w 0x295617985190eed 0x8fa045c7710116 0x46c0a04a858282 0x3343934a9d847e)) (q (w 0x394148809b0172 0x29742cc84150173 0x1af433486c50cbe 0xf0c32686510da2) (w 0x253c546876705f6 0xecc1d787690b66 0x1df4179842d0726 0x1dc43bb85170a32))) (q (q (w 0x1dcc045837d0a16 0x22aa066c76d08d6 0xbec53b464d83fe 0x193c2d9894f0786) (w 0x10b4209865d0d92 0x1da43bb85170efa 0xcac1ae82f30726 0xdf43b8846b019a)) (q (w 0x3363b687730116 0x3343b5839514a9 0xf52066c7710116 0x29760428a55861a) (w 0xb9433a86c10c5d 0x29de1a18a8c8c5f 0xf12066c9eb0199 0x131254fc66d11e6))))) (q (q (q (q (w 0x1502550c4df0276 0xb92551c56303f6 0xc2c26146338c66 0x130c44284ca954b) (w 0x18543648a6e910b 0xa22553c27b0c2b 0x21242844aa98452 0x1254555c3431093)) (q (w 0xc2c09f84ca955b 0x2a9426d812503f6 0xec42a08aad092a 0x146c28c82f30726) (w 0x125404587710eee 0xcac546408b819a 0x2136045884c819b 0x105a2c1c5830481))) (q (q (w 0x2ab651880dd0136 0x138a4edc33b13b5 0x7ec2a14aaf82b2 0x841ac4ab18ac6) (w 0x2ad631b82e49567 0x14fc2a3821f0ad9 0x89454e856c956f 0x217c45581ff0a86)) (q (w 0x2aee2d8876c9573 0x12cc25c814b09a9 0x28ce07a8a32957b 0xbca50cc0af1431) (w 0x2302426c771109a 0xefc07280ed14c2 0x22ac03f8a189183 0x10344608a2910be)))) (q (q (q (w 0x1db43b883fd07b2 0x1c40048aac9433 0x12e41ba838706fe 0x194433f83c3078e) (w 0x39436486bd0cba 0x16ac51486d30daa 0x11ac3b787470eca 0x253c55c865d85f6)) (q (w 0x21343b38a190ed2 0x1dcc3b6846b085a 0x162c5488ab70916 0x1b4e3bb85b70ee2) (w 0x1b4c426c5af0ef9 0x2acc28246d38eee 0x1dc4179833b0116 0xb92369c6d30ed6))) (q (q (w 0x28661c789c7938e 0xff4530ca6b1095 0x2ab6118876094d7 0x217a331c6710cc5) (w 0x2d4212464d8c9a 0xa0c13e87629567 0x28241fc83fc8507 0x193432e4a09942e)) (q (w 0x27ac3b6842d129e 0x120232ec7690ee6 0x29dc3b346438c86 0x2ae60798a7494ef) (w 0x150c548865d14ed 0x1dda32ec53f0916 0x2afe3be8a778b5e 0x94280465d8cba)))))))) (q (q (q (q (q (q (q (w 0x372561c5031583 0x2b1e03f8ac5815e 0x1b2426686b90af1 0x165c0ee86c70a52) (w 0x144c0c38193024a 0x1b8c31b86670d36 0xdd41b8837705ca 0x1dbc3b287670eee)) (q (w 0x18de21684e90ee2 0x120452380b90b2d 0x10b4336865f0d96 0x14ee29d8ac28173) (w 0x1c1205cc0cd0171 0x261c12e824100fe 0x1af435d857d048e 0xb1c31b853b0172))) (q (q (w 0x1df44f5876d129e 0x15a42b283bd0772 0xe7c045865d0a92 0x2e6548877b0da6) (w 0x217a066c61504f1 0x22c53542c7810a 0x1c143268ab8877b 0x150c1de83d910b6)) (q (w 0x1db436982ed0ee2 0x2a0a29dc0b913d6 0x29aa2b4c98704ba 0x1b4c045853b076e) (w 0x2a3205ccabf0172 0x286229dc767067e 0x12cc03184cf06e2 0x194433f83c70786)))) (q (q (q (w 0x16ac17d86d50d7a 0xe7c295876f0eca 0x253c326853b073f 0x150c24589eb0eda) (w 0x2a443bd86d30a7e 0x1da405c876b0ee6 0x185605988aa8a77 0x2a443bd839f0da5)) (q (w 0x2e43b586150ee6 0x78c0b38282873f 0xe7c24585470a06 0x27ac3b6894f0c2a) (w 0x108443e809b0ece 0x1b4c045853b0772 0x1da405c876b1522 0xe7e43e83fc8507))) (q (q (w 0xb4a29dc3f90886 0x1c9c31080ad1516 0x28a4367843f0da2 0x1c1412e80f30b56) (w 0xf641da885b0842 0x1df4176877107fa 0xed41de46158c9a 0x1ddc2d7861510fa)) (q (w 0x1db4548877b0a86 0x2e43b582830a76 0xee41cf43bd8da6 0x1dac14183bd076e) (w 0x1db205cc6d30172 0x2834236887d0886 0xfe453042838ed2 0x113a141ca090506))))) (q (q (q (q (w 0x1db4235876b067e 0x22c05c8a090506 0x28ac20a40b98da6 0x125456042838b56) (w 0x22c05c839f925a 0x253c26685788173 0x3821dec77b154a 0x97442b444f8036)) (q (w 0x15ae256856a8a77 0x892272c4a909c9 0x12b42b64225895a 0x138e25484e28adb) (w 0x148a273c4a909cd 0xee44ff45238956 0x5c608581708c2b 0x156a269c4a109a5))) (q (q (w 0xb7419a455b894a 0x135625084d4866b 0x15622aec4a50ab9 0x4340f94559894a) (w 0x1456251851483e7 0xe3a289c4a30a25 0xb7c1c5438f85be 0xe3616f838c8717)) (q (w 0x4ca09ac1090269 0xb6c18041338212 0x124608784908603 0x124a247c10f091d) (w 0x12c4fb4493821e 0x19462358a468c6f 0x22c232ec2b91165 0x4340fa465f8576)))) (q (q (q (w 0x19fe02689f483eb 0x28c235cc10b12ed 0x11ac53a46bb85ba 0x1b1e16f8a3c8d7b) (w 0x2365c46b11ad 0x171c00045c58b8a 0x16fe2df80008b8f 0x45a000c5c10001)) (q (w 0x179c08b45c18bca 0x179e2f481168bcb 0x45a2f4c5eb022d 0x18c417241178bda) (w 0xb9631a82e48bd7 0x177a2d5c6db0b55 0x19c42f045df8d92 0x17b636086748bc3))) (q (q (w 0x1762318c6c10c75 0x1b042f845d98d82 0x16fe36185be8be3 0x17aa2f2c6c30bc9) (w 0x1ad434345eb8d86 0x635a80008c6b 0x18ca2f3c6b50bcd 0x1a7c33b46338d6a)) (q (w 0x17a634f85e88c77 0x192a172c69f05c9 0x199c2e2464b8cce 0x199e3338ab48b8b) (w 0x171a2f9c61f0be5 0xb8424845c78c3e 0x123e170848e8923 0x1242249c2e10925)))))) (q (q (q (q (q (w 0x127c2474491893e 0x124e24f8492891f 0x139224dc4a70935 0x12b430a44e582b2) (w 0xb0616089568c2b 0x18fa30fc47112d1 0x27454d463f9262 0x19d614b82d28ce3)) (q (w 0x21d233bc31910e9 0x1882343c4cf09a2 0x49c121469f90d6 0x1b0619e84228d6b) (w 0x2872361c8fb06cd 0xec42a346c9875e 0x24cc20c43b18a82 0x1b4604d80de8d9f))) (q (q (w 0xa22369ca350ed5 0xa9c2e446d5814a 0x21f6195836a8db7 0x22c617e82f712e5) (w 0x1b2459c69f05ad 0x32e06580cf044e 0x7d2113c37d0a85 0x1c406d48d784b6)) (q (w 0x255e0f18a0291f7 0x1d8a440c1e31101 0xb4c3938299015a 0xdf42104969946e) (w 0x18fc20949778136 0x27d631582d28c7f 0xb4a46ec8dd0829 0x23742cb49f78d3e)))) (q (q (q (w 0xd9a46ec29f013a 0x14bc20a49ff91a2 0x148a297c5970ce2 0x280e28486718336) (w 0x15f2504c0790789 0x10d415485cb8b96 0xbdc35d4a0d8a96 0x286633386888d77)) (q (w 0x1a6e28986670d35 0x1a142694a1d8326 0x1a842114a2b8bca 0x28c603f82408d43) (w 0x18844b48247130e 0x40445e496990d6 0x16f602685bc947b 0x38246ec43511b9))) (q (q (w 0x152c3be4a4780e2 0x26c03880dc94c3 0x29d61be83d294d7 0x14be21a809d0a5d) (w 0x28b2541c7710249 0xd942094a2d8666 0x29bc47989310786 0x5442694a9b91be)) (q (w 0xf4a55ac8770af2 0x11741794ab98102 0xcac2094ac188b6 0x2e424a837d0a02) (w 0x1a762e4869c9593 0x29ea565c0f305a5 0x23043824acd8a96 0x2b3e1be83d09183))))) (q (q (q (q (w 0x144a568c39d07a1 0xdc450e45138d32 0x1df42a585930b2e 0x1ddc3b2876f0b5e) (w 0xfa41f78a6f120a 0x13642614ad38ef6 0xdf455c4ad5860e 0x2b4c56cca2d15af)) (q (w 0xf644a783f30e0a 0x28fc2cb4ad38ef6 0x28fe2d7877d0a96 0x233442a890515a6) (w 0x1dec43288df14de 0x3cc4604ad38eee 0x2b4c216884c9183 0xc1c2614ad38eee))) (q (q (w 0x2b5624a8ad495b7 0x1944033c0670719 0x124c2598365145e 0xb9433386490cf2) (w 0x24142c9857106e2 0x237c53789d31262 0x2b7e04083d495bb 0x19e2570cad50115)) (q (w 0x19c2094ae38c96 0x2b743b940678ca2 0x1d943b7850b15c2 0x1c1456c87750ef2) (w 0xfbc1ef83e907e6 0x70c16b465187b2 0x12cc26685770a52 0x2b243b98add86ca)))) (q (q (q (w 0x28bc31589d31262 0xdf42d588df14de 0x199c33c84930172 0x2e41c982f30692) (w 0x1de43b2876f0ee2 0xfcc3828ad90eea 0x19441ec83ef07d2 0x192456e80669593)) (q (w 0x274c498837105ca 0x16ac46f8a6f0c56 0x2b5456187730916 0x2b643ba86511592) (w 0xf643bc87650ede 0x1c141f483df07de 0x16bc3be88c107e6 0x2b4c3bd894f0eee))) (q (q (w 0x19464608a2880cf 0x125455b4ac980ce 0x12e400485ba95b3 0x181433c8493078e) (w 0x23cc4e983710cce 0x2a6c1bf838711be 0x2b643b98add85f6 0x145c04582e90622)) (q (w 0x1d943b7877109d2 0x1ddc56987790e8e 0x2b243b48a9b06fa 0xc1b34ae180ce) (w 0x1b1c572c2fd078e 0x23cc322837506e2 0x1dd419988df10ca 0x2a6c3a3876f15c2))))))) (q (q (q (q (q (q (w 0x2b860338ac90ed2 0x2b0c56e84950ee5 0x1dbc27480b90622 0xdf43bc87470eca) (w 0x2b942dd4add9536 0x19141ba83710c0a 0xccc46f886511e6 0xdfc5708add0eea)) (q (w 0x2b243b48a9b070e 0x2b4c3a387650ede 0x1254280406780ce 0x15fc109855a86ff) (w 0x15941c9853e9537 0x2a6e54d85789593 0x19e033842d157d 0x1b4a2b3c5670a81))) (q (q (w 0x23cc1e1837d084e 0x1da403382fb11be 0x156c43b46d3929e 0x2a6c269811302a2) (w 0x17ac33386850d62 0xe3a089c8df10aa 0x18e1e183c700c6 0x2a6e04584d910b1)) (q (w 0xd9454d84f30ee9 0x191c248806305ea 0xdd433386050cf2 0x142c3b987650ede) (w 0xdd43334abf8ef2 0x96c12b82a7022e 0x2afc2a58a270b2a 0x16bc3be843b086e)))) (q (q (q (w 0x1d1c3b2876f0a16 0x253c3b480670ef6 0x1a3446f88f30da6 0x108255fca6f120a) (w 0x2ad2569c37d014e 0x2a0a55ac8df10aa 0x90426d818703f6 0x91c4c38529022e)) (q (w 0xb5416981c3029a 0x1c455a85570b22 0x1dbc23e8ad3078a 0x16ac31584270e8e) (w 0x1c9c3b988df11e6 0x199c0898685087e 0x1dac3bc876f0bd6 0x44e1a8876506ea))) (q (q (w 0x261e2f586851569 0x1df421d854b06ea 0x1d943b781130b5e 0x253c3b480670ef6) (w 0x2132089cabf0da6 0x108a089c113086e 0x2afe05586d3868a 0xb924e3c9c700c5)) (q (w 0xdf432480b90622 0x1d943b783c300c6 0xe5405c42e58ef2 0x108a569c77105e6) (w 0x44c3bb4add803e 0x14cc034838a8227 0xcec280438b8a6a 0x64416a4ae18a32))))) (q (q (q (q (w 0x95c08b82a70b2a 0x199c3a3876f08fa 0x152c2bc84d1099e 0x18ac3b2876f144e) (w 0x241446f88550b56 0x11f621b843b14de 0x109c572c3971469 0xdd423e898695cf)) (q (w 0x10dc21d87650ede 0x1dec57387790a96 0x213408980670ed6 0xd3427941138eee) (w 0x11e4089434d86ae 0x24144668a3e8227 0x237c537886510aa 0x11e608987770ef6))) (q (q (w 0x28aa23ec5c90d15 0x64c10781510622 0x165c2bc857d077a 0x1dec3a3876f0b26) (w 0xcec56943bd8ee6 0x216454d84d906fe 0xbd42aa82e4930f 0x1dec24a8987077a)) (q (w 0x1dcc3bc87690ed6 0x83c2e442e58eee 0x15e40a8868b0a1e 0x21dc55a85930b2e) (w 0x29bc48288df10aa 0x15fc0a782d0877b 0x163c287811704b6 0x1244031836509e6)))) (q (q (q (w 0x199c30286790c8e 0x1dd41de85570aaa 0x1d1c3b2876f05ca 0x1da4033877b06c6) (w 0x23cc2d5862b08f2 0x241434688df10aa 0x44c1b8837514de 0x21dc165859685cb)) (q (w 0x271a1deca6f120a 0xb9417d83bd0aaa 0x19c3bd87650ede 0x23cc51484790ed2) (w 0x44c1b8837511be 0xf42172c777109a 0x44c3284479860e 0x22ec24042e585ca))) (q (q (w 0x12024c3c5970ca3 0x2ae2467c2d3119e 0xfcc38289c787b2 0x25a41448a8a947f) (w 0x28fc1be853703c6 0x1a9c2a583f30e0a 0x165c23f829111be 0x152c3b58a6f120a)) (q (w 0x78c316447f8ef2 0x11fc1cb8a3e92d3 0x19c3b5894f0226 0x1ddc426877b05ca) (w 0x44e037809480cf 0xb9626583210989 0x11fe2a185a70511 0x80a426ca9f0901)))))) (q (q (q (q (q (w 0xa3c51fc28b0436 0x2a6e0f182309517 0xa2a54fc0250515 0xb5a55ac1830152) (w 0x29e42cb4ad38c42 0x19c2db876c95cf 0x2ba614c859480cf 0xa64575c69f1195)) (q (w 0x2bbe17d83c295db 0x165a578c37d0785 0xbec5364af38aea 0x19e033877694db) (w 0x2b46174830715a1 0x28d257ac1ff122d 0x7fc11f4af78736 0x2bee2e486b295f3))) (q (q (w 0x18e2033c5b300cd 0x19c3bb4afd8876 0x114422682f280cf 0x14241af867088a3) (w 0x17d40b846718a02 0x4fc26241718bce 0x90c10c82048beb 0xfec1794aff848a)) (q (w 0x137456d43fb880a 0x2b6e14c82d2880b 0x14ca580c2991195 0x15aa581c8df0d4e) (w 0xa6448e456b8452 0x2bbe1c28aee960b 0x2bba583c09b01b9 0x160c2a04b098db2)))) (q (q (q (w 0x2c2e0ff82888b07 0x14fa586c62f0925 0x7fc5424b0f8732 0x101624a8404950b) (w 0x2c4624985ed0b81 0x37a297c29f0a5d 0x1052589c04701f6 0x2a5433183c514d6)) (q (w 0xc242614b1581ca 0x2c6602380de962f 0xe144328b151451 0x2c6e0a38874962b) (w 0x17fe0e785e50bfd 0x37a504c3e11411 0x3b43938b1d8146 0xc0258fc0e51466))) (q (q (w 0xc061e283c30016 0x2c86033888b0ecd 0x12640338aab0ecd 0x12645554b219642) (w 0x224619f88909647 0x261a45dc8bb0b2d 0x1df42a58a33128e 0xc14448844b08a2)) (q (w 0x1dac19f836906d6 0x1d9c3bc8771162a 0xf0a182c76900ce 0xc14591436991ea) (w 0x19c3b38b21129e 0xc16548877b0eda 0x165a448c3411105 0x2c7c5144a338a96))))) (q (q (q (q (w 0x120258ac0670ece 0x253c58a486390c6 0x19c3b3888b162b 0x1d8a590ca910eda) (w 0xa4414c81e3122e 0x1df42a585970a6a 0x21ac36287770b5e 0x1dcc24688df0d4e)) (q (w 0x1dec18287751642 0x1182182c7791522 0x4b425a4b2185d2 0x8240fa412d89a2) (w 0x2c8e0a082428413 0xdaa592c2f50965 0x1ac42ac4b278686 0xd6c4ef46b18cce))) (q (q (w 0x2cae26684c89653 0x156243fc33f10fd 0xe943584afb95f6 0x10c5934b2d842e) (w 0x166459685928087 0x2a0619c8a80965b 0x1dea045c08b1095 0xe4c05c484b9522)) (q (w 0x102a05cc77105e6 0xdba205c2e705da 0x142c294436f911a 0xf64514876c911b) (w 0x2a4458f876c9523 0x2222548c0670ece 0xcdc05c4b1f8606 0x2ab2045cb1f0116)))) (q (q (q (w 0x1c4041856903c6 0xbca05cc3d30a8e 0x1c1405c83931502 0x125c3b8848107e6) (w 0x21ac33488df0c16 0x19c3b3888b0116 0x19c3b38b1f1182 0x22c2b78b148117)) (q (w 0x212c182876d1522 0x2e60f185408117 0x21ca182c1ef1359 0x1dac21f87270156) (w 0x109c3b6877d085a 0x19e03387670116 0x2212045c3ad0739 0x1aaa2b4c4c3064a))) (q (q (w 0x54c09f484b952a 0x19e53b80669183 0x2b7a540c3850789 0xe141e14a9190b6) (w 0x19e4f58066955b 0xf224f5c54b10ad 0x9ea499c4131266 0xf9c3bd48d991b2)) (q (w 0x19be21f866e95bf 0x38258ac43f130d 0x152c2e54b2f80fe 0x2cce02380e09663) (w 0x1da259ac09d0829 0x12544424b3787c2 0x15b408f85229673 0xddc3c1459b8b36))))))))) (q (q (q (q (q (q (q (q (w 0x2cf62138a289677 0x1ca44518a5f0f0d 0x297e05180af0162 0x26c410d81530249) (w 0xa2c14781c1037a 0x2cfe42f88a302fa 0x16bc394843f0f31 0xddc372879301f6)) (q (w 0x7c1a080df0f06 0x2d0652f84270846 0x297c3c68b3f1451 0xaf45144b439682) (w 0x2d065a08b43118e 0x1e3415e88c7167d 0x2d0e2d78792967f 0x1e1c59f86bd0f32))) (q (q (w 0x38a52fca5f1682 0x2c448ac341122a 0x11ac23687870f0a 0x26ee23b89bb1316) (w 0x2cfe28285250379 0x297a582c42d1609 0x5f41454a5f9376 0x1c1c56b84149683)) (q (w 0x24040ca83f311aa 0x16bc2d987990f2e 0x297c1ec83190f26 0x228c3c38297085e) (w 0x2bc05887290efe 0x1d243c0809b0146 0x6564dd84770f16 0x63c1aa83a70bdd)))) (q (q (q (w 0x63e05e80bb029a 0x2c721aac5af0f31 0x1b9439483a7807e 0x17be07280f501da) (w 0x1e224ddc5b70f25 0xa5c5754ad786ee 0x190e21f864295d7 0x2476154843f1239)) (q (w 0x1e4a5a2c25d0f2d 0x2043834b478b66 0x13459d86e49693 0x2cee4dd8789007e) (w 0x2d225a5c17f051d 0x11dc3cb890107e6 0x6562f781949203 0x1e222f7c4950a11))) (q (q (w 0x19720cac1951376 0xa7c2cc4b498d3e 0x2d3e04380e2969b 0x24025a8c183051d) (w 0x3940718a5f168e 0x1e2459d819501be 0xfcc5144a5f9376 0x2d1e03281f49677)) (q (w 0x233e1f9825d119d 0x2d4e12b82a305a5 0xa8c16982130b2d 0x7140e385c096ab) (w 0x115c22a82f296af 0xa4c12a82d296b3 0x7140e3811696b7 0x2d7e10d828e96bb))))) (q (q (q (q (w 0x1e340924b618516 0x2d962a5853296c7 0x1b2a0dac1b51181 0xeb429f48c1885e) (w 0xacc14543b7876e 0xede24a83b696cf 0xe625b4c1d30379 0x50c0e04b6b875a)) (q (w 0xe1449a41439366 0x1a40fa4935955a 0x2db612e857c83eb 0x22ea4ecc3b513b1) (w 0x3f406f48bb8a96 0xdb25b8c0a516df 0x2b5c3724b7380a2 0xbec3618aee95af))) (q (q (w 0xe143678aee8d87 0xdfc24a8a028d9f 0x2dd619784f69407 0xb025bbc1390375) (w 0x49c0e042c1813a 0x2dee225842096f3 0x2db64ae86b716d9 0x132c266812710dd)) (q (w 0x16bc408486f8986 0x17362e684b896fb 0x25c25bfc24d0e25 0xa7c4c74b818162) (w 0x2014228844b0e6a 0x9344d64b8392e2 0x86c15b49ad8b52 0x202a5c3c19d170b)))) (q (q (q (w 0xa644c78b898b5e 0x37c0728071135a 0x20438980851316 0x23ac0258b8101c6) (w 0x93414c89649717 0x15242ce8427131e 0x20341cb85430842 0x16a45c581e303de)) (q (w 0x2144c580df01ca 0x38c040871312e2 0x2e2e475804b1702 0xa445c6c1e31359) (w 0x24845c7c28b051e 0x262c3898b8b0f46 0x1c4042808101ca 0x23ac5c080e301be))) (q (q (w 0x27825c5c04b0346 0x2e4e5c58b918682 0x7045cac23d051d 0x1c4c5c6828e972f) (w 0x21404087891242 0x3940d1807101a6 0x2e6605780e2971b 0x12c5c988a5171a)) (q (w 0x2e643d14b8d8f46 0x34c490828a9737 0x1e8c02581a31736 0x28861268a209243) (w 0x24865c682911241 0x37a5c6c8f105ad 0x2e763d18b9b815e 0x802490c04b1242)))))) (q (q (q (q (q (w 0x2e7e2a3853f043e 0x38a5d0c0210285 0x12c5c58ba3911e 0x2e9e01081c0974b) (w 0x2e2c0e0802513c1 0x143c2ca4ba98096 0x202c14c8b7c9757 0x8cc303862105a6)) (q (w 0x28c06f80e5049a 0x20438980710b52 0x2e4c45280850f12 0x49c0258921174a) (w 0x23c41694bad9752 0x16a414b824d11e3 0x1c4c03880e5175f 0x2e9404287890102))) (q (q (w 0x1cd45d48127114a 0x24864908b93175a 0x844fc83090285 0x21449080df0046) (w 0x2e2c5c988a5174a 0x2c406f49218096 0x12c5c5c97113f3 0xf4c18f830c9727)) (q (w 0x87c2a34ba587ae 0x151a5d4c3970a7e 0x2ea61cb8ba90402 0x28825d6c17d1515) (w 0x2043868a218b52 0x70c01080e300e2 0x11bc3e481bf0382 0x2e4c072892108da)))) (q (q (q (w 0x2ec64c481ef0096 0x2ec43ce80b31759 0x8ac4b8892108de 0x7c01281c09763) (w 0x1f244b88bb113a2 0x2ec6490846d08de 0x25564c689c512a9 0x70c11988ef1601)) (q (w 0x941fd81bd138a 0x16a41e5842506b2 0x11b423787c90f9e 0x2e4c07289711242) (w 0x38c0388bb1024e 0x125a477cb810096 0x2ece5d488470982 0x16a42d989c515b5))) (q (q (w 0xfcc4aa4bb581ca 0x18845da4955931a 0x26240f782350c0e 0x25c42d488ef1766) (w 0x2ec4093822b1726 0x2e0402580e300e2 0x11bc3ce846d0f92 0x248423787d51242)) (q (w 0x3ec5d7872e91df 0x70c0de4bb381ca 0x181c012862105ae 0x93422982330846) (w 0x2e4c07285a9020e 0x1c340388bb1024e 0x2e0402580e30102 0x2484237846d0f92))))) (q (q (q (q (w 0x2ecc47787db12e2 0x1f24040870d0f3a 0x12c071807108da 0x2e4c5c08bb1024e) (w 0xca477c92108de 0x9c1af819f0186 0x60428281bd0846 0x1e745d988ef068a)) (q (w 0x2ec40938b9312e2 0x38c040870d00e2 0x11b43e48b810096 0x2e3a019c92108de) (w 0x204386803302fa 0x2e0402580e300e2 0x2484236846f0f92 0x22ba019cb9301ca))) (q (q (w 0x262c5c088ef8096 0x11b423787c90066 0x4f412140339242 0x16a44c188f09727) (w 0x2ec65c8803291e3 0xcc028802301c5 0x50a5d9c03313c2 0xdb41b58309004a)) (q (w 0x1f745d98085176b 0x2ec4019805108da 0x8d2019c92108d6 0xdba2e6c48d0b9a) (w 0x22944b88309009a 0x132c0ac813e86df 0x239407049218986 0x93438880811763)))) (q (q (q (w 0x2ebc3994bb3914a 0x2bc38880a30f42 0x38406f80710102 0x3cc38848e191c2) (w 0x2ec404088e1176f 0x1fc445281311766 0xdbc4e080330ed6 0x22940428bb091c3)) (q (w 0x2ec447087869763 0x1cd40738bae91c3 0x1c4c3c480a30262 0x2e740388081010a) (w 0x229447280e101be 0xcc470846b0eda 0x23a21b7c36f1382 0x122c27c48e186c6))) (q (q (w 0x238647080de91cb 0x238647080b106dd 0x3bc4c489991441 0x7437889d10392) (w 0x262c389803f003e 0x37403880850102 0x23844758b8b1702 0x2386019876d06de)) (q (w 0x1e722fcc5f904ed 0x26660f181ef051e 0x28825c5cb8101b9 0x3c44c489990392) (w 0x7c00e86eb13a2 0x20452f870d007e 0x2e045c58071010a 0xdbc01987c90ece))))))) (q (q (q (q (q (q (w 0x3c6470846f08da 0x3c2470c3090995 0x27e41b740f1809a 0xc1c17940f181e2) (w 0x2666184892086df 0x46c0aa82050481 0x14ca510caff0282 0x142c2824b8b891a)) (q (w 0x2ebe2858506973b 0x6b25d8c97d0a6d 0x11ac3b54bb38bfa 0x7bc1174bb98eda) (w 0x12a458b88149777 0x3945c74bbd894e 0x1e242358786971f 0x2ee60198bb8977f))) (q (q (w 0x2f06405846b0ff5 0x25d6170849f12e9 0xdb25e1c3090991 0xa2c4df43cd879a) (w 0x4c447882910532 0xdac18480251382 0x16bc2d988ed06da 0x2f045d180710102)) (q (w 0x3c40728bbf1772 0x223c48a888f115e 0x1f3c237880491db 0x23b45c080e291e3) (w 0xf641838846922b 0x15241dc857d05e6 0x271411881e30a86 0x1c447885a9131a)))) (q (q (q (w 0xd6421080851316 0x245406988ed12e2 0x22d42c449bf81e2 0xc1c17983b90a86) (w 0x26fc1fd88470976 0x1a54347861110aa 0x2ea4245849709f2 0xd64210808511e2)) (q (w 0x285c0b7826f0656 0x10941a28a150066 0x25c448a80f101a6 0x11bc389468f91da) (w 0xa7c39f48b58e1a 0x8c430488db04ee 0x11444c785b3049a 0x25c42d4830716f6))) (q (q (w 0x22d407880d300e2 0xcc50b816f0102 0x2144c5898903de 0x23c41fd83d1122a) (w 0x4c42e6445191da 0xf4417a84511386 0xcc50b85a907f6 0x26240f7807111e2)) (q (w 0x23b448a80851316 0x2e0c4aa898e88a3 0x1736478897116f6 0x17344aac3071241) (w 0x13e413b848d1386 0x181c4d788db0d6e 0x2714118860d0c12 0x262424d81ef08a2))))) (q (q (q (q (w 0x285c2d4816f0d1e 0x2144c580710066 0xd642108081116a 0x10941a28a150656) (w 0x25c448a80f101a6 0x2e3c4de445191da 0x25c4212802508a2 0x262c07880d300e2)) (q (w 0x245404088b5010a 0x4c4356445191da 0x24844e145cd8b52 0x173650a849b0b9a) (w 0x80c10d828b0306 0x1c40198a1703c6 0x2144c580f101a6 0x262448a83cf06fa))) (q (q (w 0x23b44b88451072e 0x16a4303896e8407 0x1a3e14880f101ca 0x112c15684e10249) (w 0x28cc4b6857a89c3 0x1334270898f0a96 0x1a3c1198127098e 0x25c42d4898d138a)) (q (w 0x131e213829111e2 0x270a270c5a70ad5 0x2714263868f1326 0x131e0198a170b52) (w 0x46c11084e30b11 0x131c2d98921056e 0x13842d2846905ce 0x5e424d8423018a)))) (q (q (q (w 0xa3c1448183004a 0x34c03880330406 0xf2c042898b01e2 0x26241c88915079e) (w 0x23b44b88451072e 0x108c1a285cc8407 0x34c0388033142e 0x7bc1e7837d01e2)) (q (w 0xe5c4c48203137a 0x2144c5897108a2 0x2852263c8ed122a 0x248428089c3091a) (w 0x152c245898f0b42 0x18244be85370a72 0x16a44c689c50462 0xf3c1be80710066))) (q (q (w 0x262410189bd03de 0x2454042898b072e 0x25c422884c70836 0xa644d644c791da) (w 0x3c407285ad131e 0x80c4de81ef098e 0x25c422883971312 0x22d4042898b00e2)) (q (w 0x80e47689150102 0x1146405846f0fa9 0x90c1e985871319 0x14d4093837d0a96) (w 0x239c35381b30a72 0x16a413b86190c2e 0x3c410180d7006a 0xa640198a1702de)))))) (q (q (q (q (q (w 0x131c0f189fa898f 0x3c410180d70066 0x17e2263c9c3091a 0x131c4c5899503de) (w 0xd42d4816f0532 0x270c0198a170406 0x26342d98450898f 0x7c21184271466)) (q (w 0x263c10180f101aa 0x354145829112e2 0x1b144c784c7137a 0x2e941be853912ba) (w 0x123410180f101ae 0x80c00e89891386 0x138e0f1891889c3 0x262426389bd09c2))) (q (q (w 0x263c078820301aa 0x13863388422898f 0x80c07880d509c5 0x15ae18984b689c7) (w 0x16522c3c01d0405 0x14dc4ae86c5133a 0x12644c4837d0a96 0xa2c14884e3131e)) (q (w 0xe5c2638a150b0e 0x3544b880d7174a 0x141a271c0f10406 0x173619d842306be) (w 0x173428181a10a45 0xa2c271898d0b66 0x285424c80d50b0e 0x35c5d28397098e)))) (q (q (q (w 0x138e4b8820301e2 0x126426389a11429 0x35c4b88ba5072e 0x6ca263c0f10406) (w 0x7bc26381670bf2 0xa64510898b0262 0x16a44c784e3137a 0x270c0198a17006a)) (q (w 0x35c5d283971312 0x131e4b8820301e2 0x131e26385af08a1 0x11be378846f0dd5) (w 0xa44580828b1379 0x35407285a905aa 0x11bc0e4801d01e2 0x138e0198a17007e))) (q (q (w 0x26341be81e30d49 0x26f426b8ab3051e 0x6bc093816f098a 0x188442e895d0362) (w 0x126c23781c909c6 0x7c00e89d11312 0x35401a85a9007e 0x16bc4c78033142e)) (q (w 0x3c41018971098e 0x152c2c94033942a 0x2624213850b120a 0x274421185050c46) (w 0x263400f801d09c6 0x16bc4c780330b66 0x25c4078820301aa 0xf641ea403388a2))))) (q (q (q (q (w 0x72414c82d481e3 0x80c026803288a3 0x29c22984228067 0xe6c1d784228407) (w 0xebc1cd44539566 0x131e098880688df 0xcc47585bd1149 0x79414d82768067)) (q (w 0x16dc50742bf857e 0x161e2d8803289c7 0x27922e6c54b1001 0xc8418745f9824e) (w 0x138e27180328c13 0x14d2187c31f061d 0xd742844617891a 0x131c3c4435d8a06))) (q (q (w 0x186656b8782898f 0x275a347c2a90e69 0x10fc24046ad8676 0x22d628d8502914b) (w 0xa64475c9b70b55 0x23c63d3812491db 0x6f248ac0b3051d 0xddc373496d8036)) (q (w 0xa2a4c4c79d12e3 0x25b4145498b815e 0x10741d7839c931b 0x264e0e9896c931f) (w 0x8962a083b10449 0x26560e981750375 0xc2a431c8630af9 0x1254265499d85ca)))) (q (q (q (w 0x26b624a84c49343 0x6ea4dbc221050d 0xe624dec15b02aa 0xddc3ce49bf875e) (w 0x1f524e0c6e70f46 0xddc3eb49c386ee 0xda617d8368938b 0x275e0bb851f0a05)) (q (w 0xa2a4f2c3770f45 0x1daa4d8c1731362 0x283e213842f0846 0x40437183770ed9) (w 0x1343b380dd01fe 0x1d9a50ac925057a 0x28540714a1794b2 0x23c46380de942b))) (q (q (w 0xaec15e8a1500fe 0x231e10c89b6811f 0x65615d8195011d 0x26de0ad81550371) (w 0x2856216842f0e89 0x1e8a56bc0af1311 0x4040704b7b815e 0x2bc15c87ac9703)) (q (w 0x2e0e04781bd03a6 0x2c3256bc2b915ad 0x12c5c14b0d899e 0x2e3e05788aa9707) (w 0x23c25c1c08f1706 0x23c15c8b83015e 0x840ca826304be 0x984478408f811e)))))))) (q (q (q (q (q (q (q (w 0xfcc02c87b103a2 0x39423b88c1020e 0x656395808f0e12 0x47c4b685b703c1) (w 0x2dec08185b504da 0x23c1ea865b032a 0x5405180210136 0xdf40aa801b01c2)) (q (w 0x214455813d174a 0x65605882b90f42 0xf64460848716f5 0xae439587a1032a) (w 0x28c04d8ba506fa 0x6c07080e50162 0x223c455813d010a 0x1d0c1f98700832b))) (q (q (w 0x1ffc1f987108cb7 0x6540e088aa96f7 0x1eb20cac01b0042 0x2e8e3d18b838b6e) (w 0x1b9c028879d06ee 0xae40ca88af008a 0xae447841959156 0x2efe2d981e09773)) (q (w 0x2f063d1842f0e55 0x2f162e4867b0921 0xa120cac1951145 0x26dc13482190442) (w 0xbd44ff8660936f 0x5f40ca46618826 0x12c45789b693ff 0x23c0ca89ff015e)))) (q (q (q (w 0x27fe15e8a82936f 0x8dc541c0af051d 0x2f1e4db885f032a 0x27fc15785b5020d) (w 0x2f2642f808f04ca 0x1db41f98a731661 0x1c143be876b0ef2 0xa4404782470ef6)) (q (w 0x23c08382b3057a 0x2cc407e8a489663 0xfc5e4826d0232 0x38c06e8219140a) (w 0x23c12281950502 0x2cc64db885f010a 0x16d413681191491 0x23c122821901fa))) (q (q (w 0x31456e426d90be 0x374598826d020e 0x91414080e3007e 0x217c0ca808f010a) (w 0x2cc145426d936e 0x2f1c136898a8503 0x257429b426d832a 0x21400e80e29663)) (q (w 0x26dc42f826d178f 0xd9a0cac195015e 0x1bda136c5a90c7e 0xddc377463f86ee) (w 0xddc37e49b78f96 0x10fc4004bc98fb2 0x1f2a50aca150e66 0x27243eb4bcb86ee))))) (q (q (q (q (w 0x1d7c34388309393 0x2f36250854b0a9e 0xa2a5e7c5a910c5 0x2f4605780df003a) (w 0x2132430c8611501 0x7c4e84bd38b52 0x2f5e04380dc97ab 0x1ca25ecc2bb16c5)) (q (w 0xaec52f4bdb8576 0x2f7e0bf850897bb 0x1bb2113c549044d 0x270c37c4be186ee) (w 0x119a5f2c80b17c7 0x25425f3c2e705d2 0x1040de4951942a 0x6fa5f5c17d17d3))) (q (q (w 0x56c0aa89bd003a 0x2c6e1a58b1a97db 0x11dc01982bb152d 0x2fc6199841697df) (w 0x2c125f9c0ad0841 0x13d2582c4770066 0xc7c42c4bf582de 0x4ec1004bf7864a)) (q (w 0x137e26f84c497f3 0x17d25fdc1270cbd 0x90c1004bfd89ce 0x146426c82f297ff) (w 0x180e30185c09803 0x2482601c6b30ab5 0x9344594c058346 0x21ec5444c0781e6)))) (q (q (q (w 0xe14499487b891a 0x253e4a7876c9813 0x1c22605c08f0125 0x1c4a606c7b107ce) (w 0x203a607c3df07ce 0x3046607872107c2 0x304e3ef83f30e1d 0x1f22608cc110fda)) (q (w 0xff260ac70d07c2 0x1c6a60bc3d10642 0x203260cc80907c2 0x6ea60dc71f07c2) (w 0x13c5da4c1d803a 0x307660e81be976b 0xe14540884b0a71 0x57c0ac81be9097))) (q (q (w 0x308605788ae983f 0x2532304c60906d9 0xaec3c2494d8096 0x109c21089509847) (w 0x10b41de86bc984b 0x27661ff89d8877b 0x2daa613c3bf09c5 0x12a45574c298796)) (q (w 0x303e6078c12955f 0x2bba540c4711501 0xae45ad4aef88e6 0x25d6087897496b7) (w 0x2ada600c4ab1801 0x12943584ab79296 0x2c262398b088d63 0x2472228c2bd08a1)))))) (q (q (q (q (q (w 0x11cc520491d81da 0x1b3e23986ce9483 0x17da499c4711265 0xae457645f7857a) (w 0x23b615c88ec95db 0x301a343c4a10d0d 0x15345e64c078576 0x28262368a088a9b)) (q (w 0x28b2556c4711559 0x3cc4674a2d88e6 0x24d62388934919f 0x302223ac4750d85) (w 0x15b42a046c388e2 0xd44bd456d8762 0x2f36213842092f7 0x12d2604c30b10b1))) (q (q (w 0x16a43374c13891a 0x1f6c1bb86fe8cdf 0x1b7c1bb872e9857 0x30be2558ac2985b) (w 0x30c63ed82fb1061 0x2c5210dc21b0481 0x941b54b158b52 0x25b6010896c9867)) (q (w 0x30d626282e509cd 0x277261bc3770fb1 0x14f424c49dd8096 0x30ee03f80dc9873) (w 0x1b1a61ec0851441 0x22b261fc2ff05f2 0xd742914c41808a 0x20940924c438a06)))) (q (q (q (w 0x26764ce84ca988b 0x311e24d853d0849 0x31263f88a810fbd 0x312e3f5854b0fdd) (w 0x902626c33309f1 0xfcc5e74c4f832a 0x314e193801098a3 0x13960df84e506d9)) (q (w 0x89262ac0830481 0xe142994c5783fe 0x316e22b89e298b3 0x2094410854b1051) (w 0x49262fc12518bb 0x7e40924c61894e 0x20fc2a5883a98c7 0x319e011828a98cb))) (q (q (w 0x14fa634c17f1319 0x7640de4c6b872e 0xa2c1578c6298db 0x7e41424c6f851e) (w 0x172457e4c718556 0xf5c18f89de95fb 0xf9c54049df87a6 0x31c60548c7098e7)) (q (w 0x67e621819f0a05 0x8fa0afc15f1869 0xdf45e64c75827a 0x31de00e8c32979b) (w 0x904121813b18c5 0x31ee53c8a3298f3 0x1b1420a82270b2d 0x89e432886b0cc6))))) (q (q (q (q (w 0x2e4a45dc8bb0901 0x7bc1184c7d810a 0x231c4de8c6098ff 0x9841328c609903) (w 0x321615682889907 0xca554caa9149d 0x19141b34c878b6e 0x944e84c8990ca)) (q (w 0x19fc0194c8b8042 0x323e2db871c991b 0x16a45c64c918066 0x324e02884e4971b) (w 0x2f264ac7170249 0x1f3c092405580aa 0x325e4558066817b 0x1fc250cca1909a9))) (q (q (w 0x6ea64cc7cd0666 0xf4a64dc12702ce 0x2cec3844c9d80e2 0x2eea59dc0330f46) (w 0x20140924bbb8572 0x328640a8124993f 0x20ba5d9cbb30b55 0x1082651c7970262)) (q (w 0x32961cb835913be 0xc961908325108d 0x211c25d8341182d 0xc941798b290d92) (w 0xe5c210835913a2 0x33615c80cc864b 0x60c2848c39051d 0x255a594cab3016a)))) (q (q (q (w 0x15ec32f84b50a92 0x255e42a860b13a6 0x305e14581670359 0x141261cc1c30a51) (w 0x14940cf4ca78676 0x7b411a419f8a06 0x22ce12788b28a4b 0x31b2654c1ff0a85)) (q (w 0x47c4f34cab808a 0x236646c841693cf 0x21aa656c5b70fd1 0x25d2657ccad0066) (w 0x71c0e2856d040e 0x6cc030800303c6 0x4c4119865f035a 0x15bc245878511fa))) (q (q (w 0x89454e856c9963 0x7fc476879e953b 0x18446588a9d03c6 0x32b401985ab0bfa) (w 0x122c3f7856f057a 0x1fac25781a309e2 0x184432f44f1891a 0x32c60f186bf153b)) (q (w 0x81c2ab856d0af6 0x14ac249867b0b92 0x312c4364cb38916 0x1fb43a787e11966) (w 0x21b62d787ef190e 0x321c294850b14f5 0x2d4a659c5af0fde 0x10ec23d86870d3e))))))) (q (q (q (q (q (q (w 0x1edc2b88cb307d2 0x1f7c64387ed0e9e 0x13342d787ef0b6e 0x15b4658857c9967) (w 0x19ec2e482070aae 0x32cc51387eb0926 0x1e1447e813110da 0x1fb4245874f0fc2)) (q (w 0xaf42d787ef190e 0x1fc01f80e090db 0x163c2ba89f69963 0x124c1a98acc996b) (w 0x170408b85ed0cce 0xfa42d5862b16a6 0x3946584acd87de 0x2d4c57e8acc996f))) (q (q (w 0xfa41f78c11196e 0x1fb43a787e10f6e 0x18ac3f785b70fbe 0x32e664385af0b56) (w 0x28a454b8cb70e1d 0x32ee2db87df190e 0x17b42bc854b0925 0x21da65ec5c10d0e)) (q (w 0x10dc65e82570aae 0x215465c8cbb0876 0x724376886d11be 0x1edc15e81c7038a) (w 0x321c3f6874f0fc2 0x16bc3f785b70fbe 0x13f4294486d8386 0x1240de836b09ca)))) (q (q (q (w 0x312c527879e8093 0xb4c2bd82990a92 0x16ac46f862b10aa 0x13962d787ef190e) (w 0x78c2a485411895 0x184442a865f0af6 0x321c2d785ab11be 0x277407284e49973)) (q (w 0x51c12d8cb90f0a 0x32ee0e187ed09a2 0x2c462a585571621 0xa4414c8c690f3d) (w 0x2c42634c5af0fde 0x32fe2cb85990322 0x15d4660c1910b29 0x199c5a982d3022e))) (q (q (w 0x241465f843b08f6 0xfa42d58a6f0c56 0x1f843db8cbb07de 0x1f7c64387ed0e9e) (w 0x21b43b48c690fde 0x122c3f385af0386 0x1e7a661c7e90b6e 0x330c662c2b9129a)) (q (w 0x1fa443687690386 0x331e21b86669987 0x2c32664c25d1595 0x18ba586c57f144e) (w 0x152c3e4849306ea 0x64437685950092 0x2c3412b8cbd0396 0x215465f843b086e))))) (q (q (q (q (w 0x32ec53788df120a 0x1fb43a787e10f6e 0x1fbc2db87df190e 0x70c436876918d2) (w 0x331424587e70b5e 0x70c43687691986 0x14442cc40498fd2 0x124c33c86670876)) (q (w 0xfbc1f4854b1622 0x144423d85968a23 0x3d4576447b85aa 0x7640bf86ed0f3e) (w 0x3944ee4511833e 0x31a42d5862b05aa 0x1f9c2458511190e 0x1fbc2db87df190e))) (q (q (w 0x144602487e90b5e 0x59c14888991895 0x1e7c0d682d10af6 0x239c31588550f0a) (w 0x16ac46f8cb91692 0x16bc3f78c871512 0x122c09584d104b6 0x1da402487e90fda)) (q (w 0x32cc2bd412b8a22 0x199c21d8acd0596 0xa8c1538b11022e 0x18ac482885508f6) (w 0x1edc2d58a6f11be 0x1fbc643874f0fc2 0xfa409580490b5e 0x1fa42db87df07de)))) (q (q (q (w 0xa8c36d462f8fda 0x10ec1658acc8db7 0x45c25886670af6 0xa8c15381ad1622) (w 0x18bc0cf847b02ce 0x1f843db83e907de 0x1f9c3f6848b0e9e 0x16bc3f785b70fbe)) (q (w 0x2a24473812b0092 0x29bc48285ab0c56 0x1fa464388df10aa 0x1bb223dc5110ed2) (w 0x23f407a870f196e 0x1fb416882d51992 0x305a317c5b70fbe 0x15e43ee84b1015a))) (q (q (w 0xa9c3cf8b11077a 0x1cc431782910532 0x18ac42a847b123a 0x2a242d588df11ce) (w 0x1f8428887690256 0x1f7c64387ed0e9e 0x1fa42d787ef0b6e 0x67c4a640498092)) (q (w 0x1e7c3b4817f0257 0x16bc02482b9057a 0x1263f3848b0fd2 0x1bb439880451639) (w 0xef607280f501da 0x11ee07a8cb10dd9 0xa441548ab50e61 0x21b62c7857a8a23)))))) (q (q (q (q (q (w 0x263223dc0e508f5 0x140c621819f0342 0x293c62549dd82fe 0xaf43b44acd8a92) (w 0x305e0be898c961b 0x2f42621c22f0f09 0xb4416b829101ca 0x18ba659c65d0f3e)) (q (w 0x18be2d787ef0532 0xec465bc0b50731 0x7fc1d5856d1552 0x23f43178cbb8f3e) (w 0x18be2d787ef1966 0x9ec0988a6b0465 0x1da423d816f0f0a 0xb4c38780e5077a))) (q (q (w 0x32e223dc2991992 0x32d43c284f71636 0x15ec27283e907de 0x1d3c3f087b70afe) (w 0x2a244d785b70fbe 0x6345a988df10aa 0x1fbc2d5862b05a6 0x2a32272cc870b5e)) (q (w 0x14a43e4852105ce 0x223427b832b06ee 0x13442f38601039e 0x59c0b984e5099a) (w 0xb4c148818d131a 0x1f840d183bd16a6 0x26bc27484af0e9e 0x11ec3cf81c31512)))) (q (q (q (w 0x16ac31586110ba2 0x1f7c2d787ef190e 0x32e20b9c7e90b6e 0x15ec56687850262) (w 0x321c46f88550b5e 0x1cc40528a0089cb 0xb4c07280ed0a43 0x22640f18c4294d7)) (q (w 0x13c427b8167050e 0x12c45358291111a 0x72437684e5099a 0x11ec3cf81730ed2) (w 0x26bc2db87df0fda 0x70c2e886111512 0x1fbc2d5862b0c5e 0x1fac3f48c870b5e))) (q (q (w 0x5ce2458049091a 0x6444768b4704f5 0x7c0de447b89da 0x5bc1bd81ce8963) (w 0x179c08b86010cce 0x15040f188ed0312 0x16642a485550876 0x1744245847b0b2a)) (q (w 0x93c53789050b56 0x32ec12b82c904b6 0x18ac317817311fa 0x321c3ef87ef0b56) (w 0x1edc3f485b70b5e 0x1fb4245874f0fc2 0x5ce024848d0fd6 0x15b20e7ccb70511))))) (q (q (q (w 0xec40e7859f0452 0x308c52781ff0756 0x290a0e7c2b90f3e 0x293c0ff856d02fa) (w 0x1fac0e781728757 0x1262458049091a 0x2b0a0b9c0330d3d 0x10dc31c447b8a16)) (q (w 0x16cc3f444e58876 0x2e2024c04909e3 0x11ec2ca40b98a92 0x15b40c18a428c03) (w 0x1f72317ca4f03fe 0x10ec6634a6b885a 0x172412588c29637 0x23b406681690136))) (q (w 0x14b614c85530a5a 0x156421b847b0b31 0x1b1430082130a5a 0x1d3c3f0856f10d6) (w 0x1abc33d87e70916 0xcc024848f0c76 0x109c2990fbe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(7,109963579097225),(25,1835103),(33,15772278929),(36,117654657196118),(42,703177749821777115434740563985),(49,6937420966373282454330931436748870),(51,95663820357678),(55,116560246309013),(69,133055538471123),(71,12416393279),(92,133605830336563),(94,927840490828922958),(99,14832607381),(101,66498742218954119836795020),(102,423371354281492506),(120,118210788769881),(137,534854176828931903333271257224),(139,14905419600110310195234),(149,9298217483319410811050),(150,13208413748962376736809),(153,10847144907794660253702),(154,10847144912192706764806),(161,1035927981598785678),(175,74962256302728111354945702),(184,262473513392659557448776220706),(185,21543780414),(199,25942769225122153478127861994331950864809295323162),(202,14429921343),(207,1135036313881682090),(218,100067437764751),(231,9150679559528564572223),(249,11289668611578937106450),(250,282280555164959807612756787240),(251,2312442300355490579888528234397714),(257,139102919409821),(260,282280554205729115229634494482),(265,22747117205732705842093906660414413603261938868271),(269,851281496925184150),(274,9298276039463032791218),(275,4929066278123741773621262914387994),(309,136351858475181),(310,227808473316528056540720521230),(318,3468267141473241481242),(320,120409141239978),(321,3468402267056396288026),(351,11585118260682304167978),(352,94905289007702009469853725),(355,118209178165311),(370,127008761258150),(384,6937391252185562137352696987500616),(386,284744949599716521992184397846),(391,126458401571015),(402,8966167083895043580058),(410,1486237360290627659),(422,1630361895557636173),(426,132503365976118),(428,120410617782426),(430,129207784546474),(436,124825391327876395779637327),(439,8523422700980582056135),(447,1094504467595583690),(453,916177787583101432530488442964),(454,12470512451469814947858),(455,12470512453668838203410),(463,133606502392039),(467,10738704529),(469,76171477315281164759916719),(472,133605831123122),(475,1094503917571219669),(478,963866534034980897),(486,977399330532155534),(509,1121521666105204940),(510,8486475169637500305608),(514,9187573052624927908041),(517,1117015867454570701),(549,1139536064883155144),(551,10738688150),(552,11806479189566281744401),(553,8929210537655118815386),(561,1135030266232520860),(562,13892845718),(567,133055739773139),(570,284757342233196325944452268046),(572,1040450275608510665),(573,15772434541),(574,13318999609771288756258),(575,76473524203656097062863002),(583,194620672491619),(584,194621209362531),(585,194621209395299),(587,15705358563),(588,16242229475),(589,16242262243),(600,111612242813098),(611,8486511180284925698087),(617,1621353597059530792),(618,1621361843598065704),(623,1121523315976249510),(624,76171182131347190535766170),(625,14631485535),(626,123315045737123898500644930),(627,1117024664621220008),(632,16711860310),(648,8670933587776473055293),(649,1783485382936592428),(650,1639378441399271468),(656,7896048724648668086300),(657,1135039063399170220),(658,93694038682141518159069203),(663,63145348290970495287153816260730904605),(669,36574286084318489246695449),(678,5111736709112615321188628100038700),(684,13724918087124272185396),(685,13724936101522781667380),(686,13724936103172250435636),(691,1139544311555596466),(692,74962256293719262833090758),(693,1612345848116092966),(694,9298276039463032750258),(705,75264598406563314047271062),(707,2072671),(717,9150688574425945243852),(725,28991799358),(733,1751936541212688390),(734,1794255),(735,1769950939722170374),(736,14315123789751604543522),(737,963869287847886934),(738,1823994135250616326),(739,1842008533760098310),(740,15089887040847405711394),(741,37783396497491139636985912),(742,9298140864396686942298),(743,2810167),(744,3547451),(745,309517654286876930768894509116),(748,3186971),(751,3416349),(752,3514653),(754,14499591230488700059682),(755,14647165183078376472610),(756,14794739135668052885538),(757,14499591248083033849922),(758,3187043),(759,1094503917571096746),(760,3186983),(761,3350823),(762,8560329705972183711912),(763,2213825487468602064910),(764,100615380688935),(765,20334755902),(766,3547439),(767,247603725700719154157431570448),(768,14020583966184894791740),(769,11326751249810657181730),(770,14315123807345938333762),(771,3383607),(772,1049465171377512590),(773,3449143),(776,3547447),(777,3383611),(778,136355885326525),(779,13651113095330943262770),(780,1008919578443644982),(782,13872496542762679066649),(783,2332704912893443004169322554933270),(787,255044362147287244147764895758),(789,3547457),(790,3468267139824309649430),(791,76171477315286115179520183),(792,3187015),(793,14647165200672710262850),(794,3252585),(795,15772016806),(796,15052993570294320398402),(798,3187019),(799,1053921484756230223),(801,309514329740854960195490807837),(802,3514703),(803,3187027),(805,3318099),(806,133602676686911),(808,14056855885013754511392),(810,123709823844505),(813,9150287705671201398812),(814,1441220604195176496),(815,1396182408629731366),(816,492728548786953075409384194062),(817,3514715),(819,14942313105852063088706),(823,309517654397539365418002808861),(824,9298240006267967611082),(826,11806195462790361382941),(827,2028461339082406254356239355281442),(830,34760417784597621097512998),(831,15101305039),(832,94904919870141509616984090),(835,2454431560583041301546289728946210),(838,3416427),(839,1008892086827352125),(840,264948790558054204299589271594),(845,269902968788159846498022473772),(846,13466573562360965169186),(847,21542715454),(848,120960977207450),(849,37783212025546802511446066),(850,13651153631026661179442),(851,3449203),(854,1058469622188712090),(856,297140974714950986839901093940),(858,101167351906343),(860,2170465435547780508135207559380998),(861,16617195862012337906097615151594356742),(862,4612122917624927993888),(864,120960977576090),(865,34760011924705551143452694),(867,247615514129579597174357114886),(868,133605831188693),(869,29319845736440270149648410),(871,284757342233196325944452268058),(872,10738581531),(873,129207382007962),(874,103366643826845),(875,36573474423075646063656985),(876,23019110462),(877,15089999657227509891106),(1059,1094495120471548102),(1060,129207784562890),(1061,284755831186615783449415794710),(1062,240188780772721991280060792854),(1063,9150621011629736509529),(1064,423372453860212768),(1065,1117024664016846937),(1066,3449209),(1067,36574286084318489246892064),(1068,1094503917638443206),(1069,1026940026482163865),(1070,3383599),(1071,12215238719),(1072,2332717293200714834256562932154390),(1073,299616551934922590019721297952),(1074,28723363902),(1075,23287545918),(1076,27716730939),(1077,27716730942),(1078,113643639274789055085649976),(1079,4685796227187585439156907138277398),(1080,23690199102),(1081,120960977592474),(1082,2028448957264014187371642338213922),(1083,4464634535077439062072),(1084,3481959),(1085,34760565381074805980643366),(1086,13892698187),(1087,129207314800711),(1088,100615380738099),(1089,127008023109834),(1090,74962256293719262832951494),(1091,1094495670428688586),(1092,1695942),(1093,15503909071),(1094,132506721845357),(1095,1695899),(1096,127008291610831),(1097,14765744335),(1098,1058448728514674830),(1099,91277699689437103546294314),(1100,1094478076094898346),(1101,1080983767806124125),(1102,131951864815675),(1103,13892698183),(1104,932347382212280336),(1105,12483739711),(1106,106390084249006641569333277),(1107,1040440377856114857),(1108,91277847263391892245962766),(1109,12483674175),(1110,123705125642382),(1111,118209782169742),(1112,2028456387322359838346025126608914),(1113,4464535438291236159520),(1114,1085496717980573866),(1115,284754923200821343185275166746),(1116,1044962122311065775),(1117,2535600816706162270679768838406176),(1118,118208238657678),(1119,118208238665881),(1120,29319808829438021958082586),(1121,720660613042978870),(1122,113811198836890),(1123,102816753819818),(1124,1855549573910167608),(1125,1441184870067208224),(1126,3514721),(1127,36573585135081778856820761),(1128,3481935),(1129,1715905546915610656),(1130,3383643),(1131,2454453842596057850413397265711122),(1132,1906774311216278323433512003518490),(1133,3416379),(1134,37783211930970660580843549),(1135,28186492990),(1136,1040455773166624934),(1137,119861130412127),(1138,1630427866859126826),(1139,3481903),(1140,123154899664974),(1141,3468267142023601340458),(1142,563001634427650090),(1143,118209782341786),(1144,837768498281513018),(1145,3449175),(1146,3383639),(1147,3088727),(1148,3468267135425726169102),(1149,87971266150423),(1150,1117010367546572857),(1151,1040432131183337622),(1152,9150404798711757217846),(1153,2892119),(1154,3416445),(1155,1117015865104793657),(1156,13892845722),(1157,113811266068650),(1158,1135006073687965820),(1159,11745362074),(1160,133606032556210),(1161,16309330098),(1162,120409074057386),(1163,12617998514),(1164,102816283836559),(1165,12550815904),(1166,37782510954694209008173085),(1167,120409073827982),(1168,1040455772025569454),(1169,9597206574),(1170,11745312918),(1171,12550791318),(1172,1062978718233223343),(1173,113811198787734),(1174,1094504467595583658),(1175,18740564029514220541575182),(1176,3416411),(1177,27808651550416138681237526),(1178,34760011924706101771681818),(1179,1040432130981970062),(1180,1040443126635159694),(1181,963884133134033071),(1182,8929260079443331440723),(1183,138548934582331),(1184,4612109390880442679325),(1185,1089973374874959933),(1186,102816082608270),(1187,1135002774078464046),(1188,8634085096041432768608),(1189,16309330130),(1190,12550799535),(1191,9150593984535890436142),(1192,1135030266030686301),(1193,129206173802669),(1194,8523413693780588937390),(1195,1042418959786412277014991396902),(1196,11806195461140489961489),(1197,120410080493651),(1198,3383667),(1199,86321998798998),(1200,118208037339289),(1201,9298154412583192723617),(1202,37783211921947516931080224),(1203,8412701704141611303112),(1204,6604357750841611313174),(1205,102816753819802),(1206,11812593819),(1207,1855517135364096032),(1208,837748702038319162),(1209,247613398103517356855681761286),(1210,3652689537967054798854),(1211,120960976576539),(1212,1693481561117065272),(1213,10334953487),(1214,3416435),(1215,91277847263391892178780174),(1216,9298167940976341516444),(1217,136349642858551),(1218,9150422825756194070571),(1219,309520072249205632218914324512),(1220,927843787484176442),(1221,12617998506),(1222,846779546095444138),(1223,133055739748507),(1224,120960977617083),(1225,1085463729074946203),(1226,132502896615590),(1227,13208332681418425950255),(1228,8523413693780991590574),(1229,15772434587),(1230,1040455773099507878),(1231,129207314800782),(1232,1094503917571063974),(1233,15772434575),(1234,11843088949288446083094),(1235,11806461176817576706080),(1236,1589837195895308344),(1237,1139543212648317098),(1238,1094503917638443174),(1239,3481963),(1240,842269349196808334),(1241,96218677321870),(1242,13355960682153647882282),(1243,981897978128900186),(1244,8265073678665901080719),(1245,15100985398),(1246,101716571013289),(1247,121510666354899),(1248,1008919578712080442),(1249,131955220553745),(1250,1089984367172526097),(1251,118211594100825),(1252,9298248997517256466510),(1253,1058466323049865370),(1254,131951059410991),(1255,131953073455153),(1256,1094495120404332698),(1257,3449191),(1258,8486326530506415726742),(1259,1139539913509036205),(1260,8412728729038447386839),(1261,1058469622188753101),(1262,9298240006267967332527),(1263,8412710711340798935190),(1264,13893189807),(1265,1026944424662982860),(1266,1008908576414449681),(1267,136351858401432),(1268,1026944424931451080),(1269,309521584070535899066608844832),(1270,13872496542762007986201),(1271,102815746965555),(1272,123709890445454),(1273,13892845710),(1274,1950092727538876448),(1275,423372453860278304),(1276,14698152078),(1277,1035928531555958934),(1278,2028404386284037923462673126932486),(1279,810743601982406719),(1280,10738679953),(1281,76171292834334579537576138),(1282,1094477526070509718),(1283,1094477526070542490),(1284,12618009843415447429145),(1285,131955758317663),(1286,37783396492986990253768733),(1287,61057174051084099417128989),(1288,15100756113),(1289,1103503417425625244),(1290,1135026963334570077),(1291,927837190414409774),(1292,297137347420983308888509530152),(1293,1094495120471548054),(1294,269902968788159846498022473789),(1295,1094498968963555482),(1296,8929260061856581927062),(1297,1080957378722119729),(1298,133056142303399),(1299,37783396492988639521259576),(1300,3579091739248066805792),(1301,259998239548003133278107533346),(1302,3948017612972844769342),(1303,4612122917624525439038),(1304,101167352135833),(1305,14020088512500852293692),(1306,14765744338),(1307,11806479191216153165853),(1308,120409141239986),(1309,7505387856700126030729720984199195),(1310,123709487784078),(1311,8929066404873313271962),(1312,32342381650910976496230442),(1313,134702725243050),(1314,123153624793184),(1315,10738581527),(1316,1013413832088191132),(1317,84122707042446),(1318,13892788369),(1319,1099011914909311159),(1320,113812004118673),(1321,120407261945998),(1322,8486475169637231820950),(1323,84672664223889),(1324,783705506509873198),(1325,102815746965565),(1326,8486475169637231820983),(1327,1490998),(1328,9297942706013082640430),(1329,1094503914618151066),(1330,1085494518957400233),(1331,123314123386402266375880770),(1332,106389936675054052161355801),(1333,8043744255183608848470),(1334,31133308239327159910907926),(1335,27918057534),(1336,37782510954694209008042013),(1337,57128644842754463595454510),(1338,118761685434451),(1339,16979968046),(1340,25569247294),(1341,4612208495364099768382),(1342,11677728814),(1343,118761685926071),(1344,12618090910408166268950),(1345,12550815914),(1346,73450729886136926427529384),(1347,13892796566),(1348,28454928446),(1349,1089973926376063130),(1350,1035945575932575944),(1351,10335993889),(1352,1026938926232289433),(1353,136900875386926),(1354,3514711),(1355,3579091739248066805785),(1356,123706736050222),(1357,11437787504121840328726),(1358,1950125162796302374),(1359,111613048217754),(1360,1121523315976364201),(1361,1121529913046130869),(1362,8560329705974331457736),(1363,3468267142023601274906),(1364,73450582312183786861117594),(1365,15772434639),(1366,12618090910408166268998),(1367,1080992019110232231),(1368,1121529911972389045),(1369,120410617757883),(1370,129205234262173),(1371,9298276039463033012434),(1372,118761685926041),(1373,139099898642478),(1374,891425031574011810672575840326),(1375,129207382007965),(1376,1139536064882999453),(1377,15839617250),(1378,12550668438),(1379,102816619430041),(1380,1139544311555875029),(1381,11806353090426855424025),(1382,623990092004688622388970954838),(1383,118761685827667),(1384,8929264583050610270409),(1385,1855517135095595040),(1386,8966203116541158547657),(1387,927826745053945919),(1388,623996742166823858302160109778),(1389,11806479191216354689056),(1390,120960977158287),(1391,9150368735829206351897),(1392,1085496717980950733),(1393,2908499),(1394,133605428519127),(1395,4612208487667383910460),(1396,1711436585663037499),(1397,3468267141473107181597),(1398,563001634427633696),(1399,103367400792108542938767439),(1400,12618523257621661278278),(1401,114852565094394337404878905),(1402,133603280773303),(1403,1089992070801309908),(1404,1094477526137757862),(1405,2434178864865468816020628893401122),(1406,170157800778040556971716553478144728039458),(1407,1089973376687325334),(1408,1441220604195110944),(1409,4280162592940142247998),(1410,309514329630174495753434955808),(1411,10738647067),(1412,34760417753075723381891134),(1413,1094478076094898330),(1414,117659421818943),(1415,9003105606939157643476),(1416,2535600817310957248905853299654690),(1417,113809990828177),(1418,309520072249178594676352221213),(1419,1044962122311327951),(1420,113810192154769),(1421,122408351372412926619615298),(1422,10738704526),(1423,14430101705),(1424,8265136760399987286172),(1425,8486331036854822174870),(1426,1612398074985767010),(1427,15772278926),(1428,1058472370967756987),(1429,127006881923177),(1430,517249969341432039186687935647780430217282),(1431,100616052613262),(1432,1860050425496617010),(1433,113810192122001),(1434,104575551798932480008347677),(1435,7895990143215137570841),(1436,614091710584585833374241325254),(1437,554653358258817627955743113248),(1438,8153897781426429345824),(1439,8892389100502855794830),(1440,103366643802266),(1441,16980033590),(1442,1116992766971658265),(1444,4612109390881181073456),(1445,1058448728716075162),(1446,14020088505352482938909),(1447,963870386151424142),(1448,129205167079578),(1449,11806479223652149010464),(1450,114859759342597480827494432),(1451,14315123789751940145186),(1452,1026944424931295389),(1453,1441184319908610073),(1454,14905419600110645796898),(1455,851283146058317978),(1456,102816485294234),(1457,819754099772031030),(1458,13651153631026661310546),(1459,1139513521471725722),(1460,1085463729074946190),(1461,119861331804371),(1462,1670901989993283609),(1463,123705595478158),(1464,123707608768654),(1465,13893157039),(1466,13355929156954645700650),(1467,1040428282691272873),(1468,96218677100583),(1469,9150566928848098377817),(1470,132506184548448),(1471,1008889885857620023),(1472,123705327009934),(1473,15101018170),(1474,1135011021960085660),(1475,1135011021960126620),(1476,16980377696),(1477,13651113095330943262802),(1478,28714054498908068703895574),(1479,11678212159),(1480,14698537135),(1481,1040432681274695830),(1482,6899906535768877908119),(1483,56524034363538295227605134),(1484,12550586510),(1485,12550668430),(1486,129206173646957),(1487,1094498968359354550),(1488,1035927981598662798),(1489,12483035194),(1490,1035946125889749142),(1491,96218408771726),(1492,8966135553749580988598),(1493,14020088509751536091181),(1494,1089973926376104090),(1495,1058470170803388525),(1496,1878064824006098994),(1497,3468267135425726201894),(1498,118211393011887),(1499,981868288160776225),(1500,837768498281513023),(1501,11437499272096421175334),(1502,125908511481958),(1503,1121493625538412688),(1504,8264979100320718872634),(1505,1044962121573064870),(1506,282281160255261575416230772770),(1507,118209782309018),(1508,1117005966950203489),(1509,981897974974726161),(1510,120406858768467),(1511,299616551934913580619765579808),(1512,12617998496),(1513,240188176162233725026115518486),(1514,1094495120403939471),(1515,963870386554093720),(1516,819754099772031039),(1517,100066027626524),(1518,1491007),(1519,1058470170803527855),(1520,963849491604750415),(1521,131955220938849),(1522,131956429406352),(1523,1135028616763613340),(1524,96768768688273),(1525,102816149790865),(1526,12416573609),(1527,436899747295846425),(1528,104576031423286146071388186),(1529,990912328639144093),(1530,13355929156955920621615),(1531,1094503917571219657),(1532,8523233530552564129959),(1533,1396207701826396210),(1534,614090803558139179633424580776),(1535,6863017556719449718934),(1536,8892398125847945208020),(1537,15053101674829869383732),(1538,1040455772025569327),(1539,436900844592824345),(1540,73450914556265487358607560),(1541,7969714099905612644415),(1542,9150422813659485626426),(1543,1008923974476701785),(1544,1117015867252736089),(1545,13208386729564038815782),(1546,7896134288640320413774),(1547,103366643810479),(1548,8634085116382599127127),(1549,8929233021562488823895),(1550,11812593830),(1551,128104850071694),(1552,118210050842766),(1553,117659958689855),(1554,9298167934925336166493),(1555,14630510679),(1556,119861331779735),(1557,1135020365459718241),(1558,927827294809759772),(1559,15772459234),(1560,9298194954321929101383),(1561,13892935822),(1562,9150666051479267508390),(1563,1117005965339402257),(1564,132506990739505),(1565,100616052621465),(1566,8929260077799701930158),(1567,255045874595977982576140279842),(1568,123706803404945),(1570,1116991675178483832),(1571,8634098664021563957402),(1572,846818694760842776950768074774),(1573,9298249001915302977622),(1574,13355924648408021327914),(1575,968374537145204799),(1576,299616551934913566875400273945),(1577,128104380170377),(1578,968375087236792473),(1579,76171477315281164759933111),(1580,13651113095330339184727),(1581,8412728729038313152669),(1582,1135043461781430389),(1583,76171477310752275358351477),(1584,124806650757288),(1585,8412557571359201657000),(1586,1135040163111444597),(1587,111613048217770),(1588,72846451565363140290592829),(1589,1099011914909573335),(1590,1085463728873414798),(1591,68915671624569631903293594),(1592,842273747780321437),(1593,103367622207080622914215958),(1594,1040432681274720431),(1595,1695915),(1596,69823878640316744065187990),(1597,37783396492988639789695036),(1598,1040449723772100783),(1599,93695994050526330485137430),(1600,8375664084311025746090),(1601,1121521114201645228),(1602,1139513522210095258),(1603,1974367),(1604,3468343710914586329102),(1605,133605361377451),(1606,14832754783),(1607,15100739608),(1608,10201325592),(1609,1117020814585495727),(1610,810742502202212376),(1611,102266259095598),(1612,8265123242997524987979),(1613,96768767647783),(1614,118761685925911),(1615,1008905284121591904),(1616,1035926881885814886),(1617,9150620988537844391975),(1618,8966144560948835467414),(1619,1062978719374221482),(1620,1099011913835569335),(1621,132502896590993),(1622,15101247574),(1623,227063513137214),(1624,100616052613265),(1625,96721961338631118247100464),(1632,14020088509748381884461),(1636,11806461196059500052505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c296c0a31185 0x1da439882130fda 0x3cc1de80ed0e1e 0x5cc6598b0101ca) (w 0x5ce3cf8cad0fbe 0x1bb2109ccaf0c41 0x39407a80ed0a42 0x148428882d48a43)) (q (w 0x32b43ef81730426 0xfbc26941738fce 0x4f460e463b8af6 0xef416988fd168f) (w 0x1da43f485b70fbe 0x13c414c81c30fca 0x310e02481730426 0x2c446438a790c01))) (q (q (w 0x310c0e381c50fd2 0x1f8414c84f10fda 0x5cc3f3848b0e9e 0xb4c09e88fc8c03) (w 0x1da40bf8c690376 0x1fb42908b5316ae 0x1fa42db85b30fbe 0x1f8410986010f3e)) (q (w 0x17b43f387e50e9e 0x5cc0e18049091e 0x1245a387e482e7 0x14b629687308c03) (w 0x2c462a585571789 0x93c07280ed0a59 0xb4a5e2c65d1602 0x1da41de860111fa)))) (q (q (q (w 0x155c24885ed16ae 0x1243a787e10a96 0x23f2300c1c30fda 0xef4169824718ea) (w 0xfbc18d85789887 0x7a45ae8c699636 0x32be3a787e10f6e 0x15b433d82070b91)) (q (w 0x71c65787eb0922 0x1adc0f18c430ed2 0x13b40c8886b11da 0x1d3c3f085950b2e) (w 0x162c02487e50916 0x2f143008c8702e6 0x1f7c3f68cc90e1e 0xa643f485b30b6e))) (q (q (w 0x321c53c82130f3e 0x223c50042078fd2 0x1b14634859694f3 0x1da45ae886b0d6e) (w 0x70c30088fd168e 0x148416a8b5305a6 0x1fa42db8c870fbe 0x1f843db84f10fda)) (q (w 0x84c02487e50e9e 0x4f40af4601840e 0x2d1a0afcb471172 0x1f9424588b90a4e) (w 0x1409a4bc58092 0x29aa621c1ad035e 0x13b41458a7b015a 0x16ac2fe8c4302ce))))) (q (q (q (q (w 0x17042f88bc50ed2 0x23f4127825b159a 0x16dc64387df1966 0x122c3a787e10fd2) (w 0x1cc427887ed0b16 0xa4415182a70552 0x5cc10982070c02 0x1a2c31d41738092)) (q (w 0x2c442e486b710ee 0x305c3b481c710d6 0x1fa42db8c870fbe 0x1fb40b981c30592) (w 0xa4415182a709e2 0x1d3c3f082070c02 0x2409941738092 0x4ce296870e8013))) (q (q (w 0x1fbc103c5af0fd1 0x3cc099417382e6 0x30d2099c0e501da 0x26c2278c4c5183e) (w 0x8fc631804b015e 0x1da445c813d0b0a 0x1f8c61182bd1542 0x1e7c02487e50916)) (q (w 0x2672296c1730572 0x22e409e85271926 0x1fa461182bd0ed2 0x1243f281730a5a) (w 0x3f45e840498916 0x149e17282f282e7 0x14b62e085f11885 0x245a0f9c60303e5)))) (q (q (q (w 0x16160ff82d50522 0x18064f3817d1901 0x37a021c0430dd9 0x6040de4603808a) (w 0x2be2535c9a30c77 0x2b3612388fd027a 0x242a588c9af09e9 0xd145944bc58302)) (q (w 0x2d2412781329653 0x16dc3ef8c8715da 0x16cc3f685af0fde 0x1a40f941338fd2) (w 0x2d4c29a825b054e 0x18844be8cb305aa 0x2c0c4358a6f1166 0x321c024874f0fc2))) (q (q (w 0x4ce099879e83e7 0x22cc31085850f09 0x16cc3f68c8710d6 0x16dc3ef81330a42) (w 0x7cc3f745858fd2 0x1f7c099852104de 0x161462587eb0b6e 0x1fa42d785b30fda)) (q (w 0x15cc44685948267 0x307409384b5099a 0xb4c47e8b470fca 0x2a2431086c510f2) (w 0x1fb4643804910d6 0xa6409981c30b66 0xef42d787ef0f3e 0x7ce3f485b70fbe)))))) (q (q (q (q (q (w 0x21ac3628af31451 0x1f9c0e48042877b 0x10e09981f30ed2 0xdd42e484e50779) (w 0x1cc22c2cb5305a6 0x1f7c07280ed074e 0xcd427c4af38b6e 0x10b421d804302de)) (q (w 0x2d5c1de87c90c7a 0x2bcc5a982d30b0a 0x1edc1098a89135e 0x321c024874f0fc2) (w 0x16cc3f685b70fbe 0x16bc3f7879f0532 0x72437681c5038e 0x1fa409981f30ed2))) (q (q (w 0x4cc0e18bc48087 0x1f245f58be083e7 0x10c09981c303e6 0x7ce3f485b70fbe) (w 0x2b3447e84970755 0x7cc435862105a6 0x14842d785b3190e 0x1fa42db87df0086)) (q (w 0x21ac1de896e83e7 0x21ac31085848427 0x1cc40568872866b 0x10b421f87c90fba) (w 0x7141098335084e 0x1edc0f98769038e 0x1fbc643874f0fc2 0x4cc2d987ed0b5e)))) (q (q (q (w 0x16dc3ef80430a42 0x14443f741f38fd2 0x1fa40f980430b5e 0x25e444642138fce) (w 0x321c43586b70b1e 0x78c0d2822e8757 0x226414387690f0a 0xeac27a8167131a)) (q (w 0x16ac5448611135e 0x7cc14882c90426 0x16bc3f78c870092 0x4cc0e185b30fda) (w 0x1cc20f9c7e90086 0x10fc1be87dd17e6 0x2c0c63d8427085a 0x1f7c0218c870092))) (q (q (w 0x16cc3f68c4b0b6e 0x16bc3f781f30fd6 0x53c08b40438fd2 0x1adc53d8b1b0af6) (w 0x21dc43583ab07de 0x10c15182a70592 0x4cc0e181f31896 0x321c3a787e10f6e)) (q (w 0x16bc3f785b70fbe 0x10e3f485b30fda 0x1e7c0ff80af1695 0xaf43b48c230572) (w 0x4f431b41338086 0xaf43b48c2303e7 0x126409542138086 0x1e7c0bf81330426))))) (q (q (q (q (w 0x10c15e87690572 0x2be403f86008257 0x73c24b813d140a 0x1da461182b90f3e) (w 0x28c2099c043057a 0x78c60881cf811e 0x257446685350902 0x16a451986c50d9a)) (q (w 0x75c258421388ee 0x26bc27c816718de 0xdf419585330d52 0x1cc40568bf30846) (w 0x109c216843f0fba 0x4cc3f58c4b0426 0x1243f185b30fda 0x1f9c15e87691846))) (q (q (w 0x1e7c290858b0256 0xa3a024c0430572 0x1243f4412b82fa 0x12465687de8093) (w 0x4ce0db8b988093 0x7020dbc17d1505 0x2945a042138096 0x1e7c1548731077b)) (q (w 0x12414880430572 0x10c58682070fde 0x12609c84de8087 0x1972103c5e70a25) (w 0x146465344b18386 0x1446028899e89bf 0xe62289c09b01c5 0x105a290c5470762)))) (q (q (q (w 0x2cd2277c59909de 0xe8c2ae4585885e 0x163e2f885c08abb 0x1a022f8c0350379) (w 0xcfc424463d8572 0x12dc1ba84d4867f 0x12e418b84d48d03 0x5bc47546a9896a)) (q (w 0xd447d46cd8572 0x1f7631082d08f0b 0x157629a855d0a71 0x17242f686b3091e) (w 0x5a40d647e38b82 0x12542b285269093 0x89611282408a4f 0x2d722b2c4951339))) (q (q (w 0x19641fb48739636 0x5bc13b43f78bd6 0x454106869b0bd7 0x165c1a983a50d62) (w 0xc6430989050b32 0x232c58286210c46 0x45621682990572 0x9ec13b80650411)) (q (w 0x123429c40658572 0x159e0fd85668413 0x156a28ec51d0a4d 0x149e2bd857f074a) (w 0x13e2309c69d0a29 0x19662468a6f0d1a 0x1d1234ec07f1701 0x1ca244cc7410a96))))))) (q (q (q (q (q (q (w 0xf7c61b48eb849e 0x211421687fe91f7 0x25be0e489a691fb 0x12024bcc0a918dd) (w 0x66415b48fb91f6 0x16624d3c289051e 0x9245ae866706a6 0xb6c16f83c894f7)) (q (w 0x2b360e682d69507 0x265a579c42d0b2d 0xf7c37e4b0d85f6 0x30aa47dc8fb0902) (w 0x23ec5a4cc2d087e 0x2d2e0e1885091f7 0x2e66240842d1795 0x1c1a573c42d15cd))) (q (q (w 0x1c12383c983168a 0x4dc0df4b45857a 0xab464f4bc583aa 0x4c447c42ad8562) (w 0x76c0ee812491f3 0x7764a5882083b7 0x17de0e480390bed 0x72437e824f0dc9)) (q (w 0x14125e5c2d505a6 0xaf43b64beb868a 0x1de45778772982f 0x1bba577c76b0ece) (w 0x20fa60fc6ff085a 0x18e2611c73f0552 0x1efa61bc43d0872 0x310e16f87b9145a)))) (q (q (q (w 0x332634c25b0db5 0xc4c0314c8183c6 0x12942508578990f 0x96c14a81169927) (w 0x2564428866704ae 0x91c1214ca786f6 0x32b60d882d7024e 0x2872657c1670365)) (q (w 0x28762c9859706a6 0x29bc498834b082d 0x308c1694cb38856 0x32de0fc828e996b) (w 0x32160928c631909 0x49265cc6db09c9 0x261441b421f843e 0x97c0fd8c54930b))) (q (q (w 0x32f61ba84e49977 0x27a65fc1ef0199 0x18b2000c0010bb6 0x176e0f1809f80e2) (w 0x330e07680f50dbd 0x15fa662c48b0971 0x12e2663c24f07be 0x23ac3a14ccb85f6)) (q (w 0x2d8c1278c4491d7 0x3336127884496c7 0x24ba667ca57139d 0x28c52b492f857a) (w 0x7bc1c2853899a3 0x33560768aea99a7 0x1fcc3a887b910e9 0x206c3e0887499af))))) (q (q (q (q (w 0x55c0a048758eb2 0x20e421687f899b3 0xbec246867c8ff3 0x336e0d085028cfb) (w 0x49266ec38112e5 0x4c46094197832e 0x18fe31f87d299bf 0x33863d8816f106d)) (q (w 0x21143a182c10ffd 0x20ca160c7b1106e 0x3152671c7ad02de 0x1c72089c0830226) (w 0x20740924ce581e6 0x33a617d882a99cf 0x33ae38683f30fb1 0x1ec2676c7f50249))) (q (q (w 0xfcc36e4cef87e6 0x120467583770dfa 0x1c8c1f9884499e3 0x33be677870899e7) (w 0x1f6a67ac43f0e85 0x30aa67bc72f087e 0x33ca67cc481085a 0x1fba67dccf1085a)) (q (w 0x211267ec72307c2 0x33ec67c4cf599ea 0x11dc429848099f7 0x1c74074873e99ff) (w 0x33c1dd806c81d3 0x125431740c98192 0x20045bd8b98819f 0xeee6788cfb183e)))) (q (q (q (w 0x20ea014c02900b5 0x20e2317c83f144e 0x2b425ccc7b302de 0x2ef42b488851122) (w 0x20f22b4c4af0612 0x60c284462f8c5e 0x224643588c8910b 0x2a02464cbc10f41)) (q (w 0xf140214ad1952a 0x20cc6328616977b 0x260421246179076 0x2d2451449818846) (w 0x33cc21f865a9783 0x1c741f087e899f7 0x306660c87e69a03 0x1e7a484c0a31211))) (q (q (w 0x372681c70907c2 0x1345f14d058146 0x34260268b269a0f 0x382685c03f13f1) (w 0x1ec2686c03f010a 0x252c6524d0f9676 0x1af2688c3970162 0x113c06e4d138572)) (q (w 0x1f6268ac085089f 0x314a68bc6fd0072 0x2146274c5382ca 0xc962548324989f) (w 0x9ea13cc2b904f1 0xae413b427b8572 0x22a615c88a884ef 0xe9a2c2c46b0b09)))))) (q (q (q (q (q (w 0x7e455443a781f6 0x256615e89589553 0x86a582c2b91609 0x128c34d421b8442) (w 0x236615c88d88d37 0x1472103c4a3040d 0xaf44b7451d895a 0x23e616188f892df)) (q (w 0x9f2309c4a30c25 0xaec459427d8572 0x27f608689fc9167 0x2182553c2b9154d) (w 0xae4297486188d6 0x2bae15c8aea8a5f 0x23ea644c4731911 0xae463f446d88da))) (q (q (w 0x2fc62398bf091f7 0x212a2f5c2b90bd5 0x11ac573447188e2 0x190e076864288d7) (w 0x20aa425c01f08a5 0x308230bc83d0c2e 0x66c09240d581aa 0x230604e88c08337)) (q (w 0x11c2573c2fb0fb1 0x78c1424c7f891a 0x3036606879e9a33 0x1caa68dc09d0e89) (w 0x219268ec7a1086a 0x254463d4ad195a2 0x347e407880d1022 0xf1c54082fb0fed)))) (q (q (q (w 0x348e54187b69a43 0x1f9e3f383e70e35 0x1e8a692c42d10c1 0x1c723cfc79f07be) (w 0xf9c38c4d2787ce 0x30c443d4d298fca 0x210c3f788391062 0x34b60278b269a57)) (q (w 0x34be40883df0fdd 0x1cd2698c04b1841 0x17f4454465b8cb6 0x11e623c82f29a67) (w 0x2ada53ac3d914e9 0x34d61cb8a350d92 0x327a69bc16f04f9 0x31162e18c4507be))) (q (q (w 0x20f43f483df1015 0x34e63cf87b0993f 0xbd429c85f90971 0x17e61e983d506fa) (w 0x17e269dc09d17e1 0xd1424b45f9891a 0x34fe09b8c1c9a7b 0x1c226a0c0410c75)) (q (w 0x2aa42b64d4381e6 0x7fc53184971553 0x7fc4ea8a049a8b 0x1c7414c8cc893ab) (w 0x249a6a3c83f0f5a 0x12c0704d4980fe 0x38a6a5c0e500fe 0x1dda683ca571a0e))))) (q (q (q (q (w 0x2d744284d4d857a 0x28a42728b1b0db6 0x17e604185f89a9f 0x292a6a8c0a91a89) (w 0xf1c0214d53808a 0x10b43288af29aab 0xb4c14c87ae8ca3 0xa26abc5750a96)) (q (w 0x16e2014c1050082 0x169c2114d5988ee 0x125c0128a4f0a42 0x169e5318289051e) (w 0x356e14582b11909 0x30426aec04b172d 0x357e69884771a92 0x8f408381d50371))) (q (q (w 0xa3c06f8d5b0566 0x5f4057804b1682 0x1ddc6a48927103a 0x11dc15c87ad057a) (w 0x7fc2d34d619ab2 0x358e01f80e28b4f 0x32166ad81791909 0xfc00e8b67020d)) (q (w 0x1bba5b3c0e301ba 0x2b4637d86ed15a2 0x2b2a36cc6d918e5 0xa2c43582910c42) (w 0x1b643fd8453004a 0x9743f485a71076 0x1c745b38071010a 0x1b666ac8d6108ee)))) (q (q (q (w 0x2bc36c807f1a0d 0xdf4213884c8db3 0x10a426c4250846 0x341e1ec83df07a6) (w 0x3566051807f0e01 0xe9c37c89cd194d 0x28a41a8889b0852 0x188440d87c10eb2)) (q (w 0x1cfa653c7fb10d6 0x1fc66780f919aa 0x8ac1ef88531186 0x1c45de48c388ee) (w 0x7c1be80e3115e 0x329c21384230842 0x1eb403388c31452 0x1b646b08865152a))) (q (q (w 0xb4c1088b5c9187 0xa5c66a80bb0cce 0x1cfc44d83e907de 0x1f043ac80a3194e) (w 0x21ac2ee86211036 0x19c04d87fb1966 0x358446180b10f5a 0xe9c37c46d98db2)) (q (w 0x3b407a873f1187 0xacc1de46d98db2 0xbec5b987d4977b 0x1fa464f83c705ea) (w 0x38c4578a9500e2 0x20ac23b804b10ca 0x152653c6d91ac2 0xa5c4358cd50bba)))))))) (q (q (q (q (q (q (q (w 0x1c7403f8d530df2 0x1cfc44d8297119e 0x2bc05180b10f5a 0x1b646b08ca70136) (w 0x224414a868680ab 0x188412e8cc916b6 0x3402b4ca790d6 0x352c672400d820a)) (q (w 0x15641e86d900aa 0x198c5148a750829 0x169c6a246d990ca 0x23d417a8d548b4f) (w 0x3044240866906da 0x134071807100fe 0x240c5774a7588ee 0x11dc4a787690902))) (q (q (w 0x1fc52b8be09967 0x28a41ef8c110f92 0x11dc53a8cb3057a 0x32ac03f810694af) (w 0x29d60be8927121e 0x169c52b85af1429 0x346252bc47714ea 0x1234430847114e6)) (q (w 0x1dcc3bc87750ed2 0x1c7c556870e94eb 0x25641b6825d05ea 0x237c568862b11e6) (w 0x304453a82bd0b56 0x38c01280f900e2 0x11dc026836b163a 0xaf450b4a75874e)))) (q (q (q (w 0x19a42d78cf8942f 0x3e461d4ad190d6 0x38c0128b9697c3 0x1341b58a75172f) (w 0x29d602a85a714ae 0x249a50bca1715a1 0x29d450b817d1aba 0x295c5f08c11074e)) (q (w 0x1f5a50bc47700aa 0x2a0449e8a7585f6 0x10c47a83c5078e 0x38c1dd80710cd2) (w 0x60c4d18aab1356 0x30441d38499142e 0x1542d38a5717c2 0x1a7c4ac4a1788ee))) (q (q (w 0x74c6764959857a 0x12c4a689b318e2 0x25643b54ad182fa 0x1c44377825d15a2) (w 0x295c1d38be1142e 0xeb452a4a1780aa 0x295e5d2839d05d2 0x23bc042804d13aa)) (q (w 0x285e50b8ad1915e 0x20c2659c5af1001 0x74c0924ccf8b5e 0x35562d78d449a97) (w 0x67e4d1819f0379 0xb4a6adc3850411 0x1f1c2a682d7031a 0x21dc310842b1086))))) (q (q (q (q (w 0x21ac51486bd1122 0x125c2d78aa88a9b 0x2aa60ff828f02fe 0x15e412d84cf1a9d) (w 0x21542a58a2716a6 0x3576435862111be 0x10b46b0c5af0f65 0x38c1c2807117a6)) (q (w 0x23bc02580431a72 0x11dc15c88ab0f5e 0xf1c53a882c9acb 0x10445534a759502) (w 0x2fd427c86130326 0x20c412b825b091a 0x210c2a687f90ebe 0x29bc34687b31732))) (q (q (w 0x64e514842b0d7a 0xf1c1e2875b187d 0x1046540882d1502 0x10442a6c0711441) (w 0x2a5442a842b1926 0xf7c43288df1452 0x285c6b28c3d0086 0x1c44924c3f80aa)) (q (w 0x21542158c930822 0x219446f8a29152a 0x2f8438d441187be 0x104620880429acf) (w 0x1042566c25b1599 0x15450b8d6511de 0x21c467c4411987e 0x43413e874a90e3)))) (q (q (q (w 0x2f843914c3f8216 0x1f1c653c951194e 0x11dc3d98cf98ebe 0x16bc215842907be) (w 0xf7c4558a290d7a 0xf7c35e8ccf0086 0x2d726b2c8ab0086 0x358402a4d6984ae)) (q (w 0x33e26b5c8ab0d7a 0x16bc215842908ee 0x15435e8a291ad6 0xb5a67cca171156) (w 0x199c5ae885118d2 0x2d4c51783310c72 0x1eac6b0886b0c42 0xfa43d2879b0e96))) (q (q (w 0x2f84679433187de 0x5bc36688ed127e 0x35ac6b3873c9ad7 0x16bc43286630b0a) (w 0x27ec1be81e30662 0x35941f980851a0e 0x285c4558c9700aa 0x1af467c8cce8663)) (q (w 0x285c45580550662 0x26540eb81248663 0x15140fd823d037e 0x974628837d0a92) (w 0x34e4038870917a6 0x12c492807f0086 0x31463d3847711de 0x28b419589e10f39)))))) (q (q (q (q (q (w 0x20c1e9837d145e 0x1af459d83d91a72 0x1eac3d9842d18a2 0x333e2d7849708ee) (w 0x28a4214842b194d 0x20c43af87c7194f 0xae423b83df1a26 0x3596477804299f3)) (q (w 0xcc42d78ccf19f2 0xcc62088a1700aa 0xb5a667c6bd1ac1 0x2874333857516ba) (w 0x10b45a98a2f0696 0xfa443586c50c42 0x341c1be8d6107de 0x1d2c6678d39010a))) (q (q (w 0x13a423b87a50f36 0x28764558c9700aa 0x23b2667c1c700c9 0x78c29e850902ce) (w 0xdf4517832b13f6 0xf7c02180851a0e 0x22ac1988a1d0d7a 0x329a208ca170822)) (q (w 0x329e3e3875f08ee 0xdf42c28be10e89 0x34bc67980851a0e 0x20c44328663194e) (w 0xcc450e88ab08ee 0x1542d78411142e 0x287665589888823 0x21c2653cd2d0302)))) (q (q (q (w 0x75c69f4cf98572 0x67e0c0819e9ac3 0x33e46b2c3df1ac9 0x34b40c08cab194e) (w 0x15419884110b5e 0x30f40214331942e 0xb145e7441187be 0x152c2168651058b)) (q (w 0x194615c87af0f66 0x1a1a5e7c5af00a9 0x2d4c2bc85950322 0x10dc2a5829915da) (w 0x21ac36286b70c42 0x329e15c8a2906a2 0x1fdc3a887b91966 0x10c1ef87fd0f42))) (q (q (w 0xfbc4394cf980aa 0x35745768b5318f6 0xae443586210532 0x10ec12d8cd69acf) (w 0x16540c883e907de 0x329c5a98c7b05a6 0x1ee42a5829915da 0x21ac36286210ea2)) (q (w 0x1fdc02a8cb30572 0x285c19887a10ffa 0x353c3258c86994f 0x10dc5a981c716ba) (w 0x18841ef8a2915da 0xae44328a9510d6 0x1fcc3dc8cb3190f 0x35ae29587a10ea2))))) (q (q (q (q (w 0x1ee4343856b19ad 0xa43774cd78ea2 0x30740938cd70396 0x332412d87110386) (w 0x10ec21b8b5305a6 0x2bb431089d312a2 0x11dc43588df1452 0x16bc40082990572)) (q (w 0x10c1ef8d6b192e 0x335a014c7a10fee 0x7140e38065034a 0x2bb45a9843705a6) (w 0x21ac31087f30532 0x16ac2e888df13a6 0x32cc15c8a2906a2 0x32ce3fb852b0456))) (q (q (w 0x2d742ba8b1b0b2d 0xa645768b5305a6 0xae443586c50c42 0x2f3c4004cd787de) (w 0x1ee464b8cb319ae 0x1543d087510fe6 0x329c01488ef0ea3 0xcc602a8a170662)) (q (w 0x285e140802508a5 0x14ca5e7c34508a5 0x2f841be8b4516da 0x261c393842717e6) (w 0x1dcc246854b162a 0xaf43bc87750efa 0x114c00f8b96930f 0x285c1488987162b)))) (q (q (q (w 0x35743f74b978662 0x348c3f2874f0fd6 0x1d6c19a47e5878a 0x1fae2a589c90f86) (w 0xc6c3e1875b1a9d 0x1a9c3f585790a6e 0x71435b8c9311be 0xb4c12b8851038e)) (q (w 0xf0a3f5c86b0c42 0x78c3f587ef1862 0x94145828f0522 0xdf44328a950682) (w 0x28a421384210846 0x2d2c0de49c980ce 0x114c00f80251697 0x1654266888c994f))) (q (q (w 0xa44653488d8af2 0xcc45cb89c91682 0x296a4e4c331179e 0x34c44578987003a) (w 0x20e24c3c9c90662 0x1fac41888430412 0xa2c147829103c6 0x108c1be8341004a)) (q (w 0x237c21386a70842 0x261c19880671452 0x5f400f8b4a8413 0xa4451484270846) (w 0xcc44c382091682 0x44a104c3311652 0x2ae4121839119b2 0x253c0ca808517c2))))))) (q (q (q (q (q (q (w 0xf6423b82bd168a 0x165c43988508227 0x1f846258b530522 0x34bc50b874f0f6e) (w 0x18841f783df08ee 0xa2a3f5c86b0d8a 0xcc410487eb178e 0x1d6c19a87d6929f)) (q (w 0xa3c0f185370f86 0x108c1be8341004a 0x165421384a30842 0x237c35386c50b2e) (w 0x17e4679498790d6 0x261c41888431072 0xb4c0e281c70aea 0x1fac4a7829110a2))) (q (q (w 0x237c31089d30d4e 0xcc4089806710d6 0x44e10483f307b2 0x44a2fcc54b0d45) (w 0xcc459482091abe 0x1f92089c0550b5e 0x324c4328a950a9a 0xdf464b886b0d6e)) (q (w 0x44c455801f115e 0x2c045a988728413 0x15363ab87a91062 0x109c21082090845) (w 0xcc408988ab1452 0x1a8e59e86d28413 0x1ea43d78b8b0f55 0x1f966ab85970532)))) (q (q (q (w 0x2c0c1ea85711649 0x20e4391848d0106 0x109c3f288311086 0xf64212842306fa) (w 0x274c43586c50c42 0x1eaa3f5c8df0d4e 0xb8424f848d1ace 0x21ce3528533021a)) (q (w 0x207c3e1875b19ad 0x127c2a6494f8f5e 0x253c299887305c2 0x18841f78d570fca) (w 0x237c353886b0d8a 0x2e644da88388fcb 0x33ba439c8311086 0x109c0418c7b0532))) (q (q (w 0x1f941be84211a0e 0x1fac1958873129e 0x10c1f98a6f0d1a 0xd1421247e587be) (w 0x18846ab85928fd7 0x3461548738d8a 0xdac17988730e46 0x12ac285842708d2)) (q (w 0x140421189a3002e 0x2b841f984770a12 0x1fac1c8834510d6 0x8241ef80430fca) (w 0x44c4558c970932 0x22ea006c0550662 0x1c22104c54b058a 0xdf45f0853316da))))) (q (q (q (q (w 0x109c21f84210e56 0x1eac2a5848d0412 0xae43d487af0f66 0x17246608850858b) (w 0x43c17084e50db6 0x108418d837d1606 0x95c12d85791926 0x289c35b86c5084e)) (q (w 0xb142a5886b1452 0x49c2b58b1a89cb 0x59c0b681bb022e 0x16342b9832b09ee) (w 0xb4c446842304b6 0x274c346842716a6 0x70c31086b70d8a 0x21ac46f8a6f1452))) (q (q (w 0x1d6c41a829915da 0x1ebc416881f0f86 0x184a272c2c509ca 0x9c40b682d304b6) (w 0x14e427c84f30a9e 0x108c1be832b1606 0x1a3421383510842 0x28a424686210d4e)) (q (w 0x20e443588df14de 0x20c43af88430f66 0x1b4a162c2c509ca 0x1ebc3d98209084e) (w 0x3416286a30572 0x44e02a83310226 0x6f40e18aed1311 0x7c012834118da)))) (q (q (q (w 0x346b281128413 0x1e72006c0550b5e 0x12044f0866906d2 0xdf43d484270836) (w 0xc7c19180948227 0x10c17d854c812b 0x321c3ce42c585b6 0xd0416d8c310e9a)) (q (w 0x324c1e18313058a 0x28a431086b7152a 0xf7c207886b10ca 0xc7e4558c970086) (w 0xae401283411439 0xd041048c308647 0x219454a83c30086 0x1546a280430646))) (q (q (w 0x351402183df063e 0x1084211837d072e 0x826198800d0a56 0xf7c021839714fd) (w 0xcc40068a2907b2 0x22ac18fc209084e 0x31421b4c00d1a8a 0xae421384251a7a)) (q (w 0x44c02144e59a8a 0xae427283971a72 0xcc46a2805508ee 0x341048369063e) (w 0x2bc006c0550b5e 0x341c04280428227 0x3574400420987be 0x324c3dc87f70ffa)))))) (q (q (q (q (q (w 0x104443586b70326 0x44c4558c97187e 0x34aa0c9c00d0136 0x33e41b586510d7a) (w 0x70409380230226 0x3401081930036 0x64e0428a568227 0x34089831f911e)) (q (w 0xf7c18f80428227 0x2f02089c00d0226 0x2c4089431f911e 0x266c0064113801a) (w 0x1542d781130932 0x290c2d7856c8227 0x1540ff8a4f0042 0xcc624b8113001a))) (q (q (w 0x1cf21b4c0a31429 0xda2208c8c91a6e 0xf7c4558a290b5e 0x223c56b44e58086) (w 0x21c22a6c0211956 0x15340108cab111e 0x10c1ef84e50b5e 0x44c00680550052)) (q (w 0x78c20840298662 0x26c04289fb0146 0x21436c842f192e 0x11dc014800d0136) (w 0xcc408987511156 0x2ee40fd8c4e8823 0xc7e051831e89cb 0x15364868cbb19e5)))) (q (q (q (w 0x1e822b5c42d0db1 0x1534042856b15da 0x264c0e184e5063e 0x846b08cab037a) (w 0xa4006809b0036 0x15408984110b5e 0xa600680b10662 0xadc08d88c71509)) (q (w 0x84054891712a6 0xcc60ff85af0046 0x141428b83691451 0x10c1ef80230042) (w 0x15400683311156 0x34321b4c1130052 0xc7c50a841181f6 0x14f44fd431f9452))) (q (q (w 0xc7c4cd8209010a 0x8c01085050a2e 0x1541b483311156 0x82600681130052) (w 0x8c00d8021167d 0x1540068209063f 0xb1457842098052 0x33dc649841f06ea)) (q (w 0x2154479862b084e 0xf7c46f85ab1452 0xff2162cb270086 0x11a417483b5133e) (w 0x14641628397083e 0x8405585050a2e 0x22ac64b80230036 0x15400684770662))))) (q (q (q (q (w 0xc7c10481130052 0x3602a800d0052 0xa607a80f30db9 0x374072807f1402) (w 0x44e00680ab81ca 0x38407680f31ab1 0x44c00680e50036 0x44e364845e801b)) (q (w 0x1c403f8c111501 0x1fb45e4804d01c6 0x2b4461e420988ee 0x210446f88f30412) (w 0x343bd82bd0ffe 0xb1656885a68413 0x454198c5af1089 0x82429582c50f62))) (q (q (w 0x1f1402a86fd0392 0x1dec3ff80ab1046 0x10bc54b4115801a 0x22bc3a187211822) (w 0x280401f83a701fe 0x11dc3bd82bd022a 0xcc208ac00d0ffe 0x2112104c861085a)) (q (w 0x2aa42d787b11a26 0x1fc60882091082 0x23bc49287ed00e2 0x2ac02a8477022a) (w 0xcc208ac00d0ffe 0x8263d8877b08a2 0xb1650b8bc70501 0x114c1e3834115cd)))) (q (q (q (w 0x22bc60880710fda 0x280401f80ff01c6 0x214454a81c90dfa 0xaf4162829110ca) (w 0x82437e43698ef6 0xbfc1c485ba8413 0x2d6c1e383c516ae 0x304403887ed19aa)) (q (w 0x38c45787430e42 0x280401f83a701fe 0x21943108a950412 0x21041b487b110d2) (w 0x1f143ae805508ee 0xaf408a80ab1046 0x826006882f0ef6 0x2ac02a8aed0661))) (q (q (w 0xcc600686fd0392 0x1ec21b4c0851949 0x1f62198c00d0662 0x1c4426834114da) (w 0xfc07f80e31822 0xda43f683311402 0x1dec15e82091aaa 0x20bc412805508ee)) (q (w 0x82600681150156 0xbfc17c838919b9 0x2a541a883c7078a 0x1ec415c88651452) (w 0x1f143ae8841162a 0x1c43f6882f1046 0x11dc492807f1822 0xa645a542f991de))))))))) (q (q (q (q (q (q (q (q (w 0x1ec442280250646 0xbe455485af109a 0x1fb4038807f1822 0x824477804b124a) (w 0x2ac006805508ee 0x220413c40ab822a 0x456314861b05a6 0x1222104c0fd01c1)) (q (w 0x2cc45742f981ca 0x1fec23987d485ff 0xcc60588a868647 0x34d21b4c5bd1415) (w 0x107e01985870b6a 0x125c4ed89e314fd 0xe5c4a58033083e 0x30a455b436986d2))) (q (q (w 0x34220fc40107f2 0x223c457406d80da 0xda4271804d01a3 0x114a1b4c3690646) (w 0x110c1cd4453816a 0xe6e01984250846 0x2c4239cadd01c5 0xe6a28bc08509cb)) (q (w 0xe6e1b480b10682 0x282c1cd80850661 0x4644f38b228663 0x28844fd82c5170a) (w 0x37408080fd11de 0xcc19880850162 0xcc2da858706d2 0x28821cdc4e30663)))) (q (q (q (w 0x22bc610802313c2 0xda41cd8085009a 0xe6c0c988e28737 0x2832198c3690662) (w 0x16dc198436984ba 0x2c436043318066 0x14f605a84228737 0x3234449454d867a)) (q (w 0x2c436944e389c6 0x16dc2718a0a8ad7 0x222c19844e38066 0x145c271433189c6) (w 0x21405880dd090a 0x2462271c4e30066 0x15ce61081ff015e 0x16dc19884e30645))) (q (q (w 0x16a418243318066 0x16a44698594860b 0x1adc1be8b3089c7 0xf644f1857d13b6) (w 0xdf4352458d8066 0x1c431083d312ba 0x1224072830505a6 0x16a40f782990b1a)) (q (w 0xc16127854b0066 0x163612781311719 0xbca2d3c34108a5 0x186e20083ff104a) (w 0x1dec1548ca3125d 0x194619888450e86 0x16a46328c2310ad 0x1a8e01980fd01ca))))) (q (q (q (q (w 0x20fc61180e713d5 0x1b72360c83b0e3a 0x16a436046d381d6 0xcc20183d90e7e) (w 0x3741e583588d83 0x278a1e5c6c1014e 0xf2e01983cb103a 0xcc1fc839b0c35)) (q (w 0xe6c57283ca8737 0xcc2db83228737 0x121c4c1839b0647 0xcc42d885b714be) (w 0x30ba1cdc0330806 0x120c1cd43cb894e 0x93c52f439b8066 0x4ac3d644878662))) (q (q (w 0x197c5dd80b103c6 0x134c2fb814b0eee 0x1a241c5848d09da 0xd5c30286670c8e) (w 0x3194519857b09c6 0x1f0440d88330df2 0x103c1df883b0faa 0x181c4ae890510aa)) (q (w 0xaa431086230c4a 0xfd441f85a9146e 0x40c07286a307da 0xcc080871d0066) (w 0xe2e06984208297 0x1cfc0a583971436 0x12242db8a5f01fa 0xe6c24383310066)))) (q (q (q (w 0xfb620e80dc8297 0x39c38b80811572 0xaa462e896501ca 0x12b4414873918d6) (w 0x110c22482f3094e 0x16a40a58427088a 0x16c41cd84870066 0x16dc41e414b8066)) (q (w 0x52c20ec03307eb 0x1ab44b384208297 0x20ec18287ad0166 0xf4a182c033103a) (w 0xc1452f438b8716 0x52c01985b70662 0x2cc45b87b2860b 0x1d1417986ad0136))) (q (q (w 0x121c18288291086 0x3f4072833114be 0xcc244838b0722 0xe2c1cb839b0296) (w 0xc161cd80330912 0x111422183cb05e5 0x10740a58033060a 0x354a0a5c3230b0e)) (q (w 0x263c06e43058102 0x282a1cdc0811572 0x52c1e5c0330b6e 0x10761f3870c8297) (w 0x111632f81311055 0x121e07380ef0dbd 0x220c24b841f08c9 0x1c1c51b441f8066)))))) (q (q (q (q (q (w 0xcc2d480e50202 0x11143c944658662 0x3194611896489c7 0xcc45da44ed8b52) (w 0x11145da87768c37 0x1524303854103c6 0x119421a89650c42 0x1cfc41f8c230ff6)) (q (w 0x3942db85b10b52 0x297c080898301fa 0xcc44584970662 0x52c01985b7107a) (w 0x1fec21a84ec888b 0x16c42db873f107e 0x111441e84658066 0x39407e81011306))) (q (q (w 0xcc1988a5f0b6e 0xcc33f8488888b 0x278c19c841e89db 0xcc2d8814b09da) (w 0x121c232441f888a 0x20f41988a5f049e 0xe6c64889f3008e 0x52c222848916b2)) (q (w 0xe6e20f80330b6e 0x15f2232c6d30e01 0xcc2db85b118ca 0x1be4077871c89db) (w 0x16a44e782d70d47 0x382356c0330b6e 0x18ac35643cd879a 0x297c4c184ed0d7e)))) (q (q (q (w 0x3bc31344ed8662 0x1c8437e882f0ef6 0xf3401a804709da 0xf64201861b1306) (w 0x107c24d85690736 0xcc452f85b70296 0x16dc40e84450066 0xe6e0a58d090066)) (q (w 0xe6c1e6c9e91125 0x16dc40e814b0066 0xf34019439b8066 0xe6c0218c270296) (w 0xcc45c885f4879b 0xe6c0218c270296 0xf34254811d094e 0xf341a08a8c879b))) (q (q (w 0x52c1cd8043184e 0x52c58f80428297 0x2e32191c323184e 0xcc43cb877b1946) (w 0x308c63285968737 0xf363118905107e 0x20aa20fc5a905ae 0x7041cd87770b1a)) (q (w 0x288c5c6812705ca 0x34c06b8423004a 0x1c1c08180e500e2 0xcc452f85b70202) (w 0x139424d8033090a 0xffc242838b072e 0xc8c242856b0066 0x194206bc0330296))))) (q (q (q (q (w 0x39c1e78921083e 0x7c39f89cf084a 0x2f5424d8d0b0096 0x324405889f1006a) (w 0xcc42db80810e0e 0xb960198449084e 0x20f21c5c3ed07a5 0x273c24382d7079a)) (q (w 0x342c1a2890f13a2 0xb943838c910162 0x109c224838b0102 0x161c06b84890b6e) (w 0xcc401985a907fe 0x35e1e583230296 0x35a0a5c4e30eed 0x224c06b42e5991a))) (q (q (w 0x211a06bc2e50646 0x16d406b42e586de 0x5f40a140338066 0xc8e0578a1081af) (w 0x1192198c9a301bd 0x39c395436f890e 0x346c400438b8e12 0xf2e1ad83468737)) (q (w 0xcc49884150ff5 0x19240a685e8879b 0x2c045aa8189094a 0xb4c2cb83a3071a) (w 0xf3413c810b00d2 0x241446d893f04f6 0x1e4c4c182d2871b 0x30ac40843cd8532)))) (q (q (q (w 0x107e07a86ee87db 0x2f92222c0f50ded 0xae456d4465874e 0x13961d38be289c7) (w 0x2362276c5b30f61 0xccc019809d053e 0x161e079871a8ad3 0x206c1d1850f15f5)) (q (w 0x2bcc2cc814d0eb2 0xae414c8b5509c6 0x18ac1998413160a 0x241433488d50ce6) (w 0x163601984810cd6 0x16a601982b91451 0x3d40408cd10dcd 0x3204113461b9a86))) (q (q (w 0x119a311c0330572 0xe7c24a835f0d92 0x15a60b785688c4f 0x117a324c03315d9) (w 0x3412328c2e705d2 0x1ab607c866b8102 0x16cc3ec88cf0e1a 0xae421387cd0532)) (q (w 0x1afe01985b708c6 0x28b2222c4451011 0x1a7c27146c186fa 0x1a7e01982b90e0e) (w 0x1b4e05f80f911de 0x1a7a36cc66b08c5 0x118c36986d91a2a 0x118c07c86d88d3f))))))) (q (q (q (q (q (q (w 0x16cc2db869e8da7 0x1ba419a86fc8d3f 0xae437886e10de6 0x7141d380330532) (w 0x325c32481c9038e 0x16dc231826f0d3e 0xcd601985b30d7e 0xa438980ef0de1)) (q (w 0xa234fc3a70053 0x19ae1d380e50cd6 0xcd62db8463066a 0x16dc23183a707d9) (w 0x17ec0d94335866a 0x44a35fc0330262 0x44e1cf849506be 0xdc41ba8b550d61))) (q (q (w 0x1af43158905074a 0xcc2d58a6f08d6 0x91c63e88ea8db3 0xe3427189cf013a) (w 0x18ac53783bf15da 0xe3601982b90b56 0xf323a6c2990c45 0x3f463e80dd0102)) (q (w 0x91c576838d139e 0xae42d5862b09c6 0xfc06d438d8066 0x1c1c3a8c081079b) (w 0x138c1c681031a1a 0x26c2d5862b0a56 0x109c19a82b90e9a 0x22fc351438d8066)))) (q (q (q (w 0x26c1c683a701ca 0xcd43a6809d0e7e 0x252c23c438d884e 0x1f54199883288f3) (w 0x109c53789310826 0x29723f2c0330572 0x3f468247eb97ce 0x1fae04287eb0fef)) (q (w 0x2e613c80b90b2d 0x1b2455b837d0fc9 0xe3619a838d092e 0x1fea3f2c25d09c5) (w 0x33921c6c335071a 0x28b41be880b1572 0x20f455c8d46905b 0x20cc516837d1016))) (q (q (w 0xae42d5862b0faa 0x1fec213803304de 0x188a1c6c335071a 0x1a6a311c29f013a) (w 0x93c32e819106a6 0x15541cf87eb0f26 0x16642cb83110a16 0x1f0439f829916b2)) (q (w 0x188c1c684e9103a 0x24142d5862b084e 0xcc15c833514de 0x295234dc335107a) (w 0xae44058d470102 0xae42d5862b04de 0x1944089883d0066 0xe361c683350d36))))) (q (q (q (q (w 0xe361c683350ff5 0x202c419882d0db1 0x16d415c82990a56 0xae421387d51886) (w 0x1a6e1c6856f066a 0x189c08984ab16b1 0xe3434d839f080a 0x1b645bf84e2880b)) (q (w 0x16ac31580e501f2 0x37a313c0330572 0x189c3ea46d9803a 0x15bc52f85050db2) (w 0x2974209832b05ba 0xff41be84150136 0xcc15c8a6f1262 0xebc22f835f0532))) (q (q (w 0x1a6c295842707fa 0x10142da865108c6 0xcd43fd8335071a 0x10162da8844871b) (w 0x20fa313c8671669 0x120c19ac335071a 0x118c356840c871b 0xe3419a83b50ca2)) (q (w 0x1fae54b871c8d37 0x1632416c0331016 0x1fec405883319ca 0x15bc20485b30faa) (w 0x14ac21381130d36 0x16361c6833507b2 0x1d363a680f9160d 0x107c05c809b0799)))) (q (q (q (w 0x28a446d890501ca 0x1d343f8829914de 0xae424b8ab71852 0x2e6019840d07b2) (w 0x3e4282801d01c1 0x109c20680b90102 0xd6c1af865108c6 0xe3419a83b508be)) (q (w 0x109c41640b98b1a 0x16cc20483d90572 0x2e619a838d0172 0x2e434d85b3107d) (w 0x28b459a873c8173 0x2e7a19ac0330572 0xcd21c6c3d3010a 0xcc15c8a6f1262))) (q (q (w 0x10362d880b8866b 0x202441b8a690e35 0xcc4328a2d119a 0x1fc45bd8a288b1b) (w 0x2a5c386469b8066 0x1636213858c8e9b 0x1fc43888b7b152d 0x161c404482d8066)) (q (w 0x20b42c68a2d0b0f 0xfc37b458d884e 0x105404d837701b6 0x29bc51689311012) (w 0x2e2416c033084e 0x34ec39a48358b5e 0x24c44668cff1012 0xcc15c8a6f10ca)))))) (q (q (q (q (q (w 0x2ae41be8334908f 0x211e3fd87d5108e 0x24c45f8809d0e7d 0x215601982b914de) (w 0x21541be8ab90b0d 0x3b43f84335866a 0x1f5442383350e66 0xcd641a840d084e)) (q (w 0xc1c5488ceb0e99 0x109c3e687cf1582 0x20ca2c3c03308ba 0xdf4213874d945a) (w 0x161c22e845b08f2 0x2edc34d445b8572 0x1fc456083071522 0xae4213845b0fea))) (q (q (w 0xcd422e8835081a 0x204416445b8172 0xae43ea858d01f2 0xdf419a8835081a) (w 0x9bc22d8497071a 0x6fa19ac8350ff6 0x16841cf438d83b2 0x17412788d688b7)) (q (w 0x2ec59a82d30422 0x177c498862b0312 0x16ac0668aa710a2 0x1cd404e829714de) (w 0x109c2068803101e 0x17601982b90a56 0x2e405dc4591711 0x2b24230405d80ba)))) (q (q (q (w 0x8461cf849506be 0x174206c5b10fe1 0x16bc39f405d8172 0xdf45378931166a) (w 0xcc15c842707fa 0x16361738b208b0f 0x16342c385af0ff5 0x11dc05c83350422)) (q (w 0x13922efc05d0b0f 0x2e42ef805d0b5e 0xae4313873480bb 0xff41be85b10066) (w 0x16c42c644e5884e 0xcd405c845b09ca 0x2e420680b90176 0xcd607687328177))) (q (q (w 0x19aa206c5870175 0x17405d840d08ee 0x206202ec0b90b5a 0x2ee3e7894b0d82) (w 0xcc51480ed0e7d 0xae4213880b081b 0x174241883507b2 0x116441a880a88b7)) (q (w 0x3392272c0b908b6 0xf6405d8a2910b6 0xf643f545878066 0x207442d45df8066) (w 0xae421384e50bbe 0x116c22e883500ba 0x1c1c16b405d8172 0x116e2db84628173))))) (q (q (q (q (w 0x1396019870713ed 0x39c07583230db9 0x2bc50884868647 0x2f42191c3230e02) (w 0x34545ee84e50522 0x121402e845b0f5a 0x1eb4231832308c6 0x2b12191c05d08b6)) (q (w 0x1eb419181010102 0xc8e22d846300ba 0x141222dc01b01b9 0x27bc11844878306) (w 0x1c74126879289cb 0x118c2da83228bbf 0x118e02580268647 0x23bc3d888a31675))) (q (q (w 0x189e2d9846302fa 0x260c00e809f01c5 0xa2452f885f03c6 0x27042b985b30516) (w 0x3e407d80330c4e 0x3941e5805d084e 0x16dc06180bf018a 0xcc2fd409f8646)) (q (w 0x30e1d386e6817f 0x1e742db87a306ee 0x243a2fdc05d0646 0x180462b4627814a) (w 0x4f41228af90106 0x189c2fd460183fe 0x27022fdc323013e 0x25a4147469b8b6e)))) (q (q (q (w 0x297c42f8983003a 0x3742b980710102 0x16cc01980a501be 0x27c191805d0d36) (w 0xdf4330409f8bf6 0x17ee01983d307aa 0x27e19183a7013d 0x29740ff80850b05)) (q (w 0x198605289608b07 0x115422b8c5b08f1 0x1b063a687d48d37 0x11e43f5c37d084e) (w 0x1154300848317ba 0x217c3f5447988ae 0x1a6c18383d5010a 0x11e42538c5b16b2))) (q (q (w 0x11e44aa8b588907 0x2bd223cc81d0906 0x120c23c8a4f0c2a 0xc8c04f87ad0b72) (w 0x294231447980ba 0x120e01c86f888c7 0x27c19185b508c9 0x11e604f87fb08f2)) (q (w 0x18545278bdd0d81 0x1b2455b837d084e 0x11e43d68173092e 0x1806191805d013e) (w 0x1fec300809f0b71 0x18562da8601813e 0xd841e5817d08c5 0x185424b86c908be)))))))) (q (q (q (q (q (q (q (w 0x27c23c805d0f5a 0xdf43a643618646 0x14fa231c3fd0797 0x125c23185810796) (w 0x109c3ea836110be 0x11e430a86510c02 0x18043d68583013e 0x1854328805d013e)) (q (w 0x1fea1b0c479092e 0x2cea04fc361013e 0xc8c213861b0da6 0x228c02e87a30f62) (w 0x36019800c86c3 0x16dc08987a306c2 0x1eb402e87b1013e 0xed41fe436180ba))) (q (q (w 0xa444c643b5875e 0x189a1e5c2d30386 0x24a21fec323090a 0x117a231c35f06b6) (w 0x19440898463076a 0xff61b0809f07fa 0x260c36c807109c9 0x2943308a5f01ba)) (q (w 0xd8446f860b090a 0xcc1fe885f0646 0x11e6127895687fb 0xc8c1fe80cf1aa1) (w 0x121a067c361013e 0xed422f835f06b6 0x33c089865106c2 0xc8e2da80cf813e)))) (q (q (q (w 0x1741b0c5b30f59 0x4c43c940cf819e 0x121c06743fd9056 0xed422f835b06be) (w 0xc8c328809f0226 0x1eb2067c5b1013f 0x17404f81138b5e 0xc8e1da846080bb)) (q (w 0x2a6a05dc0bb0fe9 0x277c2a3861100e2 0x109c516837d0b56 0x16bc04f435b8066) (w 0x10344e38cfe890f 0xdf4435880b0cd2 0x109c4198033145a 0x11fc2ed80dc89cb))) (q (q (w 0x29bc4988bf10136 0xcc2138a2d06fa 0x1cf4076880888ff 0x93c27280e508fe) (w 0x1f5404f883d0ff6 0x2d0c24380cf00ba 0xfa44b9447f813e 0x133c240803b00c2)) (q (w 0x23340d8865f0466 0x18a442e860708f2 0x4c416b86210c4a 0x11fa23cc033049e) (w 0x16c4108447f97ba 0xfa443a4211813e 0xb4c24083750542 0x121e01986250cda))))) (q (q (q (q (w 0x1c452a83d90819 0x714243860b0466 0x93c0988479038e 0x1f0439f882b1016) (w 0x109c41e881b0eb2 0x292a206c7d50692 0x163420644798102 0xf2c16b440d8f26)) (q (w 0x1cfc076880a85af 0x19c2d7840d0797 0x16341da846108c6 0x11fc04f8211019e) (w 0xc8a1dac03300ba 0x16341da885f08c6 0x17423f8211019e 0x28b42c38ace819f))) (q (q (w 0x20ca108c7fb1066 0x125c12787fb06b6 0x8443ea4323907a 0x2ec56083071016) (w 0xe7c22c845d084e 0x33c04f85af0b42 0x16bc19187d48423 0x27c22e82110176)) (q (w 0x1e4205dc427019e 0x1f5405d8787145a 0x109c24b853f06fa 0x84404f859d0b5e) (w 0x33c02e82b3156a 0xef442f40bb813e 0x27c06782b30176 0xcc14140bb80ba)))) (q (q (q (w 0x27c2d680ba819f 0x7fc2d289168177 0x17605d809f00ba 0xf0a04fc03310c5) (w 0xcc24040bb8066 0xa0e01984168423 0x104a191c0330829 0xcc1e3435b8066)) (q (w 0xed601983c8873f 0x10621e1c0330789 0xcc1b343c58066 0xf1e019894086cf) (w 0x28a21e4c0330ba5 0xcc513440d8066 0x1056019862c8827 0x21aa20bc0330dad))) (q (q (w 0xcc46e44198066 0x1176019887688b3 0x237a230c0330b55 0xcc53744638066) (w 0x1206019886488ff 0x9f2243c0331511 0xcc031427d8066 0x1396019852e80c7)) (q (w 0x233a297c03310d1 0xcc03345818066 0x160e019869080cf 0x23b2180c0330601) (w 0xcc48e45878066 0x1676019887a8b1b 0x301a2d0c0331605 0xcc57545a58066)))))) (q (q (q (q (q (w 0x174e0198c968b57 0x3322edc03318f5 0xcc46c40cd8066 0x89e01982268c03) (w 0x13ba30ac0331165 0xcc36644ef8066 0x189601988508c37 0x2eca313c0330cb1)) (q (w 0xcc47c462d8066 0x190e01986428ca3 0x2a0a32cc033154d 0xcc678466d8066) (w 0x1a6e0198cfe8d23 0x32fa360c03319a9 0xcc31746cd8066 0x1b4e0198d1e8c5f))) (q (q (w 0x229236bc0331a41 0xcc1dd474d8066 0x1e1e01988908777 0x22ea3f5c03314e1) (w 0xcc4ac482d8066 0x211e0198a74906b 0x213202ac03300a9 0xcc055484d8066)) (q (w 0xdcc01b86c68067 0x2ae17d833306ce 0x18021b9ca95073d 0xcac1ad4601813a) (w 0x21562d9883a90a3 0xfae1f583f10c71 0x6b21f8c5b71075 0x2bc5b341498292)))) (q (q (q (w 0x218e07d80dc90bb 0x5242964865814a 0x18ac2fe8cac8293 0x92414982d08a5b) (w 0x4bc0b485c5022e 0x17f40d881af0252 0x20ea433c2bb0c56 0xd1410148698b5e)) (q (w 0x1d041d386fa90d7 0xe7a438c0ed01ea 0x12c5b4487385ea 0x21ee0578b5090ef) (w 0x21c643883f11019 0x1f72446c90508fd 0x5bc13e47dd8832 0x81610e82049123))) (q (q (w 0x37210ec0ff165d 0x32a2452c0e31372 0x23dc4f648b386fa 0x22ee22482b6916f) (w 0x22da0dccb870371 0x49245bcc730a96 0x231e0be89b31362 0x212a467c903073d)) (q (w 0xccc13648d38166 0x23662a589ec91af 0x33a46ecb870379 0xe141e240cf870a) (w 0x238e158828a91bf 0x114a476c1ef0f59 0x1e43cb4453804a 0x72437e48f98e42))))) (q (q (q (q (w 0x1b3c01a85129233 0x114c0c2447588ea 0x114e20c8ad2830b 0x1e82289c0af1909) (w 0xed2367c7af0d86 0x19d439a491d870a 0x217c03349298f46 0x25060778834925f)) (q (w 0xb5a4a5c6a708c5 0x10d4311494f82fe 0x255654a83b48c47 0xe144abcbb108fd) (w 0x259e4fa846092b3 0x77a4b4c42d0421 0x121a0efc11b023e 0x3fc5cd4973935e))) (q (q (w 0x263603081f6930f 0xa0a4c7c20b03ed 0x53c5154283885e 0x267e0f18bfa9327) (w 0xdb24dac22d0d51 0x26a43a641b5836a 0x223644685989353 0x1544287850d0ced)) (q (w 0x1b142cb8599081a 0xf7431c450d8832 0x274141455187b6 0x3ac14b86248507) (w 0x11662a584588cef 0xdce17d83730901 0x2ea446c2991119 0x15440546c78d8e)))) (q (q (q (w 0x4f42d685b11373 0x339c11082409383 0x271e09b881d18c6 0x154c4058c250a19) (w 0x14e429a85b506fa 0x91c12081e30c2e 0x18ac25a82d3029e 0x11841e389d30d4e)) (q (w 0x1f04419848d08c6 0x20ac093881b0eb2 0x20ec39f8291107e 0x3ac62086f88a1b) (w 0x235a30bc73f0796 0x1fec17d8435070a 0x1fa401a88d30faa 0x143469880e31256))) (q (q (w 0x126428188330c2e 0x1cfc0578a071076 0x271c0d08199055e 0x270441f813d1056) (w 0x90c286c0af1682 0x26f40ce8ce68c2f 0x5f428682210376 0x6c5a041bb8c2e)) (q (w 0x14340be81bb0382 0x11d619984748377 0x6ec0db823d0425 0x2a5424041b782fa) (w 0x13e2286c0bb0377 0x93c3d8461792e6 0xd5e1ab820691af 0x25ce43d8183147d))))))) (q (q (w 0x1efa13ec1ef04f9 0x26f616e82e109e6 0x27061a181810a11 0x5fc0de81531129) (w 0x1b5615986d482a7 0x9024e3c1831315 0x1f2212fc25f03f2 0x1f5c3e987d11ab6)) (w 0x252440347d18f96 0xfa7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949415999091713996111878),(4,10847144907794660253719),(6,1117019163706990689),(7,109963579097225),(20,123155504037921),(25,1117019163707261025),(33,1753174),(36,1121523315976298665),(42,1117024664419754081),(46,1094496220117393614),(49,846853145309220565352855535686),(50,52174511276858908223245567086349860904),(51,11677450286),(54,544757697290793402271590973580),(55,116560246309013),(69,133055538471123),(71,12416393279),(74,7416487435122425118868),(79,36574286124867380446691360),(85,454635022720153215127120197213664087130129),(92,96723215973969593140379680),(93,1540279456911474758),(94,927840490828922958),(95,2482238),(97,102265117949968),(99,14832607381),(100,56826155070416369027842188),(101,66498742218954119836795020),(102,32989308665882),(103,4243165518152533000218),(104,118211393020046),(106,968376736504094875),(107,1035930730847658126),(116,1080949682677227553),(120,118210788769881),(137,16980066362),(138,1059731987518835362877464117274),(139,14905419600110310195234),(149,102816284008602),(150,13208413748962376736809),(153,842269349062697110),(154,10847144912192706764806),(161,1035927981598785678),(164,3367551376800435435113348226649338853659590690),(165,93700606493217123155779634),(169,1058448728514699406),(175,9150666051479267631279),(184,262473513392659557448776220706),(185,123707676123293),(194,73148646149317538956542123),(199,25942769225122153478127861994331950864809295323162),(201,8929260079450915717303),(202,14429921343),(203,1026919682966642856),(205,1067478468093370536),(207,138554237534383),(218,932353986732105895),(219,131953946189999),(220,623978908149531051570102501518),(221,2809918),(231,100617260572735),(237,1085492866602901649),(238,15369650290),(239,131953543487662),(249,129208119910575),(250,282280555164959807612756787240),(251,2312442300355490579888528234397714),(257,139102919409821),(258,133053390676117),(259,32947139636544433371283490),(260,123705595445390),(264,1585320401323098144),(265,11745444006),(269,103916131229846),(270,100615582785678),(271,1103507265045233832),(274,76171477315281164491440278),(275,601692660903768064224295092250),(303,842273747780182166),(309,136351858475181),(310,227808473316528056540720521230),(315,1414163272303001642),(316,1414163272303001626),(317,1414163272302936090),(318,517946396431958042),(320,120409141239978),(321,12765583798203610259485),(342,9335061411529963667552),(351,11585118260682304167978),(352,6369300612288459218998474782474287),(354,8929210523360460988570),(355,118209178165311),(363,96720965439677298788204576),(370,601708682971479263127449272524),(380,123709823844385),(383,986406528444981390),(384,846849518089030855946956030024),(386,118209245290641),(391,126458401571015),(399,132506923163803),(401,1558296054712647706),(402,1094502817254269082),(408,129207784177818),(410,981870487184031777),(415,129207784661199),(422,1630361895557636173),(426,132503365976118),(427,32947139713105627036581922),(428,120410617782426),(429,1558296054712647754),(430,129207784546474),(432,16711630906),(435,1504245711217672206),(436,37783396492986990253547545),(439,85772108693537),(441,3800425643785434152982),(447,1094504467595583690),(453,837755302798901281),(454,1085463728604979342),(455,12470512453668838203410),(461,9298140883638609731611),(463,1540279456911376406),(467,1286289),(469,596740296283847350094909644856),(472,133605831123122),(474,1540278906820018198),(475,1094503917571219669),(477,7140032177226632345236223594078240),(478,103366643802269),(481,1540279456911474710),(482,1558295504352788506),(483,562984041503260701),(484,37782916774058281973399612),(485,131956428996641),(486,87971266216081),(501,123314123386405014953541657),(502,1135030265225281660),(504,16242188402),(506,16644841592),(507,2434136767347830231678982132613144),(509,1121521666105204940),(510,1080990366620311591),(514,138553565610104),(517,1117015867454570701),(518,436899747295903776),(520,118209782194321),(521,4612231017210124419128),(522,279253966913945622),(523,4464503913093844582425),(524,3383358),(526,7600743172038122463310),(527,981863890114265121),(546,1053965467771551777),(549,1139536064883155144),(551,1310870),(552,11806479189566281744401),(553,34088618950688),(556,37783396492986989851140125),(557,10738647183),(558,544999332492329016),(560,3539006),(561,3440702),(562,131956429406365),(565,4612208489316584243260),(566,7140032177226189398194071995605024),(567,133055739773139),(568,34760233285634986286137366),(569,120960977158294),(570,371416772350995155627658633295),(572,118207768830094),(573,15772434541),(574,13318999609771288756258),(575,3407934),(576,3506238),(577,1080943080708104207),(579,3473470),(583,194620672491619),(584,194621209362531),(585,194621209395299),(587,15705358563),(588,16242229475),(589,16242262243),(600,1441249195926708280),(611,8486511180284925698087),(617,1621353597059530792),(618,1621361843598065704),(623,1085496717511073962),(624,76171182131347190535766170),(625,1441220604195176480),(626,940939013525403965817992208413),(627,1117024664621220008),(630,132503634378810),(631,7708172341677700124820318760296474),(632,74962256293718159898493070),(646,396364601467912254),(648,129207314800815),(649,1139536062601158824),(650,1639378441399271468),(651,120960977658039),(654,76473598089726430331855014),(656,1094498968896454834),(657,1135039063399170220),(658,93694038682141518159069203),(659,931043344219167655751412285492),(662,1072111387911689159028580286478),(663,3383355),(669,36574286084318489246695449),(670,120960977551547),(678,120960977576123),(680,123314123386405015691821122),(684,13724918087124272185396),(685,13724936101522781667380),(686,921139219441970303187357696050),(690,8966176092743230144678),(691,1139544311555612853),(692,309517351981630540618521763869),(693,15772385499),(694,9298276039463032750258),(697,133605092712631),(704,4464548965583262547993),(705,32342381650910976496189482),(706,12765583798204147130397),(707,68723436568618),(710,4612122915973915607069),(711,10884029392041627942946),(717,9150688574425945243852),(718,4243233078742872473638),(720,522480785270915134),(722,53330005327897),(723,1089991520709894331),(724,436899747295879200),(725,32438814507037),(733,1751936541212688390),(734,1794255),(735,1769950939722170374),(736,14315123789751604543522),(737,963869287847886934),(738,1823994135250616326),(739,1842008533760098310),(740,15089887040847405711394),(741,37783396497491139636985912),(742,9298140864396686942298),(743,2810167),(744,3547451),(745,12483674158),(748,3186971),(749,4612231017210392854588),(751,131953610391609),(752,3514653),(754,14499591230488700059682),(755,14647165183078376472610),(756,14794739135668052885538),(757,11585037196439035723823),(758,3187043),(759,1094503917571096746),(760,96768768688143),(761,3350823),(762,8560329705972183711912),(763,2914855805465093472273),(764,37783396492987539606962226),(765,534855082268526168386226962446),(766,3547439),(767,247603725700719154157431570448),(768,27808651491857247890653213),(769,96218006110353),(770,14315123807345938333762),(771,3383607),(772,1049465171377512590),(773,3449143),(776,3547447),(777,37480722140563735033741346),(778,66524144861216),(779,481939041164967978),(780,1008919578443644982),(781,481918149437308975),(782,13872496542762679066649),(783,2332704912893443004169322554933270),(785,1094443435035156509),(786,34088887386144),(787,4243233078743140909098),(789,3547457),(790,279249568330498086),(791,76171477310785255069171768),(792,3187015),(793,14647165200672710262850),(794,3252585),(795,15772016806),(796,15052993570294320398402),(797,129204428857486),(798,11585073225236054728730),(799,1053955572166901857),(801,4612122915973915672605),(802,3514703),(803,3187027),(804,68723436552224),(805,3318099),(806,133602676686911),(808,463901001410535438),(810,123709823844505),(812,32989308600346),(813,9150593952648576835612),(814,1441220604195176496),(815,1396182408629731366),(816,118210050629785),(817,3514715),(819,14942313105852063088706),(821,123159732002849),(822,188022327369750),(823,309517654397539365418002808861),(824,9298240006267967611082),(826,11806195462790361382941),(827,279255615711453201),(830,284758551601733291994249576486),(831,15101305039),(832,7302553858654304739508496906911782),(835,2454431560583041301546289728946210),(838,3416427),(839,1008892086827352125),(840,871584748658467005220858331168),(845,106394622792095407274688544),(846,123707340300430),(847,123155839647777),(848,120960977207450),(849,131951597060129),(850,13651153631026661179442),(851,3449203),(852,108816532174561988472799270),(854,14429692057),(856,297140974714950986839901093940),(858,101167351906343),(860,2170465435547780508135207559380998),(861,16617195862012337906097615151594356742),(862,4612122917624927993888),(863,3800308532600788828174),(864,436883252675215389),(865,34760011924705551143452694),(867,56826525286097205461726660409856114694),(868,133605831188693),(869,29319845736440270149648410),(870,517946946456313882),(871,4908882922159277873238764220268566),(872,10738581531),(873,5111781311527983705351631355232316),(874,139100771729565),(875,846820508149126327687409426454),(876,11476926618),(877,15089999657227509891106),(899,136351656902713),(934,12987070831177165439005),(936,968361891150897297),(962,87971265175567),(963,544992735422562360),(975,8265105217604838694970),(1000,7505090787060779112545627602010162),(1001,8634112177563386011744),(1006,34088887451696),(1009,4125806661722910743014263376384913609589063714),(1010,11806479223651947511833),(1011,8634040080387332194393),(1013,4612122915973915475997),(1019,15100780694),(1020,9298212975316300472413),(1046,309521584070576447957808676896),(1050,30789479956497),(1059,846824135369716858559388114966),(1060,91276187042908412123127846),(1061,8929210537654111912079),(1062,542278793642921171429886263318),(1063,9150621011629736509529),(1064,1558357077675171922),(1065,1117024664016846937),(1066,16712089714),(1067,36574286084318489246892064),(1068,1094503917638443206),(1069,1026940026482163865),(1070,1139533863577649302),(1071,12215238719),(1072,284755528881373903497283764246),(1073,86321998774417),(1074,102814874517649),(1075,71946493676244855658828510660783128590),(1076,16980525170),(1077,139103993290909),(1078,113643639274789055085649976),(1079,4685796227187585439156907138277398),(1080,16241279009),(1081,1540340479873966102),(1082,72538648572195291275821096),(1083,132502896615594),(1084,3481959),(1085,15772115122),(1086,13892698187),(1087,129207314800711),(1088,100615380738099),(1089,127008023109834),(1090,129207784521915),(1091,1094495670428688586),(1092,1695942),(1093,15503909071),(1094,563009333223735355),(1095,1695899),(1096,481917599077490714),(1097,14765744335),(1098,1058448728514674830),(1099,91277699689437103546294314),(1100,9298248970029465772060),(1101,1080983767806124125),(1102,131951864815675),(1103,13892698183),(1104,932347382212280336),(1105,12483739711),(1106,8265073675916987793558),(1107,1040440377856114857),(1108,11142315338119512449038),(1109,12483674175),(1110,123705125642382),(1111,118209782169742),(1112,2028456387322359838346025126608914),(1113,1099011912292032595),(1114,1085496717980573866),(1115,309521584070549423609117614102),(1116,1044962122311065775),(1117,76170628665970734161887404),(1118,118208238657678),(1119,118208238665881),(1120,29319808829438023770046493),(1121,16107413520),(1122,113811198836890),(1123,8412557569709665632398),(1124,8265123232005697019962),(1125,1441184870067208224),(1126,3514721),(1127,1589819052812451862),(1128,3481935),(1129,1089991520709730447),(1130,3383643),(1131,1116994966062047287),(1132,113643639274792352479641625),(1133,3416379),(1134,76169300311222052193534094),(1135,12765664862997775466522),(1136,1040455773166624934),(1137,1139513521673158810),(1138,1630427866859126826),(1139,3481903),(1140,123154899664974),(1141,1116992773615460380),(1142,1080966172868272179),(1143,118209782341786),(1144,837768498281513018),(1145,3449175),(1146,3383639),(1147,3088727),(1148,9150404799263056519191),(1149,11437499272096421175318),(1150,9298276025712023183453),(1151,1040432131183337622),(1152,9150404798711757217846),(1153,2892119),(1154,3416445),(1155,1117015865104793657),(1156,13892845725),(1157,113811266068650),(1158,1135006073687965820),(1159,11745362074),(1160,133606032556210),(1161,16309330098),(1162,120409074057386),(1163,12617998514),(1164,1116971880478548015),(1165,12550815904),(1166,12618090910408099020822),(1167,120409073827982),(1168,1040455772025569454),(1169,9597206574),(1170,11745312918),(1171,12550791318),(1172,792349331851433204911765389344),(1173,113811198787734),(1174,1094504467595583658),(1175,12215238702),(1176,3416411),(1177,27808651550416138681237526),(1178,34760011924706101771681818),(1179,1040432130981970062),(1180,1040443126635159694),(1181,963884133134033071),(1182,8929260079443331440723),(1183,138548934582331),(1184,30789479899153),(1185,1089973374874959933),(1186,102816082608270),(1187,1135002774078464046),(1189,3039294),(1190,12550799535),(1191,96722736381154319212675104),(1192,1135030266030686301),(1193,129206173802669),(1194,1932092074401251350),(1195,522480784197009458),(1196,4280162589091381624882),(1197,120410080493651),(1198,3383667),(1199,86321998798998),(1200,118208037339289),(1201,9298154412583192723617),(1202,37783211921947516931080224),(1203,34088887451680),(1204,12987070831177367224352),(1205,102816753819802),(1206,11812593819),(1207,11806461172968749006865),(1208,837748702038319162),(1209,1090000314990772378),(1210,3652689537967054798854),(1211,120960976576539),(1212,8412557571358597644445),(1213,10334953487),(1214,3416435),(1215,91277847263391892178780174),(1216,76170591763467142023053466),(1217,136349642858551),(1218,9150639005139001606187),(1219,102814606041230),(1220,927843787484176442),(1221,12617998506),(1222,2312442300355490579888528234397719),(1223,2312442301262406305528384630046738),(1224,120960977617083),(1225,259998239548003133278443110434),(1226,132502896615590),(1227,13208332681418425950255),(1228,8523413693780991590574),(1229,15772434587),(1230,1040455773099507878),(1231,1396214301983711287),(1232,1094503917571063974),(1233,15772434575),(1234,11843088949288446083094),(1235,9298001285247925452954),(1236,309521583664748076135027572765),(1237,1139543212648317098),(1238,1094503917638443174),(1239,3481963),(1240,842269349196808334),(1241,96218677321870),(1242,7302553858654304744000000899833896),(1243,981897978128900186),(1244,1117024664420090039),(1245,15100985398),(1246,199027308986435),(1247,121510666354899),(1248,129207784562863),(1249,131955220553745),(1250,1089984367172526097),(1251,15772123323),(1253,1058466323049865370),(1254,131951059410991),(1255,131953073455153),(1256,1094495120404332698),(1257,3449191),(1258,8966153550553756844182),(1259,1139539913509036205),(1260,8412728729038447386839),(1262,9298240006267967332527),(1264,13893189807),(1265,1026944424662982860),(1266,1008908576414449681),(1269,309521584070535899066608844832),(1270,13872496542762007986201),(1272,123709890445454),(1273,13892845710),(1276,14698152078),(1277,1035928531555958934),(1278,247607957310063223078939590662),(1279,810743601982406719),(1280,10738679953),(1281,76171292834334579537576138),(1282,1094477526070509718),(1283,1094477526070542490),(1284,12618009843415447429145),(1287,61057174051084099417128989),(1288,15100756113),(1289,1103503417425625244),(1290,1135026963334570077),(1291,8929210537654179291290),(1292,297137347420983308888509530152),(1293,1094495120471548054),(1295,1094498968963555482),(1296,8929260061856581927062),(1297,1080957378722119729),(1298,133056142303399),(1302,3948017612972844769342),(1303,4612122917624525439038),(1304,101167352135833),(1305,14020088512500852293692),(1306,14765744338),(1307,11806479191216153165853),(1308,120409141239986),(1309,7505387856700126030729720984199195),(1310,123709487784078),(1312,32342381650910976496230442),(1313,134702725243050),(1314,123153624793184),(1315,10738581527),(1316,1013413832088191132),(1318,13892788369),(1319,1099011914909311159),(1320,113812004118673),(1321,120407261945998),(1323,8929260079450915717270),(1324,783705506509873198),(1327,1490998),(1328,9297942706013082640430),(1329,1094503914618151066),(1330,1085494518957400233),(1331,123314123386402266375880770),(1333,129207784308911),(1337,57128644842754463595454510),(1339,16979968046),(1340,13892845713),(1341,34712057819312087065511462699179299030122759577634),(1342,11677728814),(1344,12618090910408166268950),(1346,73450729886136926427529384),(1347,13892796566),(1349,1089973926376063130),(1351,10335993889),(1352,1026938926232289433),(1353,136900875386926),(1354,3514711),(1356,123706736050222),(1358,1950125162796302374),(1359,111613048217754),(1360,1121523315976364201),(1361,1121529913046130869),(1362,8560329705974331457736),(1365,15772434639),(1366,12618090910408166268998),(1367,1080992019110232231),(1368,1121529911972389045),(1369,120410617757883),(1370,129205234262173),(1371,9298276039463033012434),(1372,118761685926041),(1373,139099898642478),(1374,891425031574011810672575840326),(1375,129207382007965),(1377,15839617250),(1379,102816619430041),(1381,11806353090426855424025),(1382,11806461176816637050897),(1386,8966203116541158547657),(1387,927826745053945919),(1388,623996742166823858302160109778),(1391,9150368735829206351897),(1392,1085496717980950733),(1393,2908499),(1396,1711436585663037499),(1399,6937183316949163745137512682283054),(1402,133603280773303),(1403,1089992070801309908),(1404,1094477526137757862),(1406,170157800778040556971716553478144728039458),(1407,1089973376687325334),(1408,1441220604195110944),(1410,37782510941183409924735008),(1411,10738647067),(1412,34760417753075723381891134),(1413,1094478076094898330),(1414,108202661326189092844003375),(1415,9003105606939157643476),(1416,1914089222441812010),(1417,113809990828177),(1419,1044962122311327951),(1420,113810192154769),(1421,122408351372412926619615298),(1422,10738704526),(1428,129208053096635),(1429,127006881923177),(1430,517249969341432039186687935647780430217282),(1431,100616052613262),(1433,113810192122001),(1435,7895990143215137570841),(1436,614091710584585833374241325254),(1437,554653358258817627955743113248),(1440,103366643802266),(1442,95667712679960),(1443,127005875372207),(1444,9298086840444423774301),(1446,14020088505352482938909),(1447,963870386151424142),(1449,11806479223652149010464),(1451,14315123789751940145186),(1454,14905419600110645796898),(1455,851283146058317978),(1456,102816485294234),(1457,9150404814659709632569),(1458,13651153631026661310546),(1461,119861331804371),(1463,123705595478158),(1464,123707608768654),(1465,13893157039),(1466,13355929156954645700650),(1467,1040428282691272873),(1468,96218677100583),(1469,9150566928848098377817),(1470,132506184548448),(1472,123705327009934),(1473,15101018170),(1474,1135011021960085660),(1475,1135011021960126620),(1479,11678212159),(1481,1040432681274695830),(1482,6899906535768877908119),(1485,12550668430),(1486,129206173646957),(1487,1094498968359354550),(1488,1035927981598662798),(1489,12483035194),(1490,1035946125889749142),(1491,96218408771726),(1492,8966135553749580988598),(1493,14020088509751536091181),(1494,1089973926376104090),(1495,1058470170803388525),(1501,11437499272096421175334),(1502,139100771704989),(1503,1121493625538412688),(1505,1044962121573064870),(1506,824254950418817166),(1509,792356585258722878209776803872),(1510,120406858768467),(1511,8929282597998741119130),(1512,12617998496),(1513,240188176162233725026115518486),(1515,963870386554093720),(1516,819754099772031039),(1517,100066027626524),(1518,1491007),(1519,1058470170803527855),(1520,100615851294873),(1522,131956429406352),(1523,1135028616763613340),(1524,96768768688273),(1525,129758144454826),(1526,12416573609),(1527,436899747295846425),(1528,12765628834750780792858),(1529,990912328639144093),(1530,13355929156955920621615),(1531,1094503917571219657),(1532,8523233530552564129959),(1534,614090803558139179633424580776),(1535,6863017556719449718934),(1536,8892398125847945208020),(1537,15053101674829869383732),(1538,1040455772025569327),(1540,73450914556265487358607560),(1541,7969714099905612644415),(1542,9150548933144977547322),(1543,1008923974476701785),(1544,1117015867252736089),(1545,13208386729564038815782),(1546,7896134288640320413774),(1547,123156980039743),(1548,8634085150470546735193),(1549,8929233021562488823895),(1550,11812593830),(1551,9298140877039728304144),(1552,118210050842766),(1553,138554572505149),(1554,9298167934925336166493),(1557,1135020365459718241),(1558,927827294809759772),(1560,9298194954321929101383),(1561,13892935822),(1562,9150666051479267508390),(1563,123314123386407213708361757),(1564,132506990739505),(1565,100616052621465),(1568,123706803404945),(1570,74961665921321318558793817),(1571,8634098664021563957402),(1572,846818694760842776950768074774),(1574,13355924648408021327914),(1575,118209782366271),(1577,15637610633),(1578,968375087236792473),(1580,13651113095330339184727),(1581,8412728729038313152669),(1583,76171477310752275358351477),(1584,124806650757288),(1585,8412557571359201657000),(1586,1135040163111444597),(1587,111613048217770),(1588,123617277286604795088936994),(1589,1099011914909573335),(1591,68915671624569631903293594),(1592,842273747780321437),(1593,103367622207080622914215958),(1594,1040432681274720431),(1595,1695915),(1596,69823878640316744065187990),(1598,1040449723772100783),(1599,284758551601751309691830812694),(1601,1121521114201645228),(1604,3357663246472329019406),(1605,133605361377451),(1607,15100739608),(1609,206716307021912),(1610,810742502202212376),(1612,8265123242997524987979),(1613,96768767647783),(1614,118761685925911),(1615,1117024664017354841),(1616,1035926881885814886),(1617,9150620988537844391975),(1618,8966144560948835467414),(1620,1099011913835569335),(1621,132502896590993),(1623,11142603570144864419854),(1624,100616052613265),(1626,96723363809133160227602464),(1627,842273747780321434),(1628,2535548817784198423396314847182882),(1629,1094492919233421465),(1630,123315045737123898500702274),(1633,85771571437601),(1634,1612413468081176614),(1635,13872496536165609562167),(1636,11806461196059500052505),(1637,13208332681419566997542),(1638,1135043453861175351),(1639,427413596380028176164827685574127175172138),(1641,111829881506892948957519927),(1644,126455515504777),(1645,1058470169930997930),(1647,108203104088588605979025455),(1648,9150639005135377129515),(1649,1080992565912002603),(1650,131951596675105),(1652,1080990360245231687),(1654,981883686357368922),(1655,9150422813660022513722),(1657,9298275989428407902297),(1658,9298275991627162722397),(1661,76171476923427309207920729),(1662,9298122867041077305433),(1664,1080981568514433113),(1665,7896044216647773003834),(1667,945838393240854617),(1668,1925327),(1669,14698152081),(1670,118209782218897),(1671,614085966194320428728758779936),(1672,133605361377430),(1674,14429905056),(1675,9150512881256066572303),(1676,846779545692618803),(1678,8043618171438351753274),(1682,309519770017737215563647942678),(1683,1080947481573531735),(1684,8486466127797655748697),(1686,15772278959),(1687,9298167937122211668057),(1688,118210050842799),(1689,15975362285431414972430),(1692,9150593984536695742522),(1695,100617126535337),(1696,129204428857489),(1697,837753100084658209),(1700,102816619552921),(1701,8892357563210970554536),(1702,16107552831),(1705,96217536315537),(1709,111829881547431942942285874),(1712,132503433502889),(1713,10335994001),(1716,122105972343534686463975458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20343ef84710fe1 0x25261f086dc8faf 0x23cc2068bcd0785 0x33f454049c988c6) (w 0xbec48e49db9002 0x277e0bd8504923b 0x1dd43b98c7f0ed5 0xf0a4f3c7790ed2)) (q (w 0x2cda4f4c373127a 0x27be5a28c17057a 0x1f5e40687d30fad 0x10a4fac04d1289) (w 0x23cc1b682f5073e 0x279c02682bd08c6 0x1c411e89f5010a 0x12024fbc1e303fe))) (q (q (w 0x34044054a0b857a 0x14dc246893c941b 0x1a9c0218c1b0a6a 0x14de60c82bd08c6) (w 0x14dc2a486090b11 0x78c2da83d9009a 0x7fc042807f0472 0xf84549453793ee)) (q (w 0x27dc29b87050ed2 0x8f44fa807f010a 0xbc01581068a6f 0x1645c3828a8057) (w 0x2bc62980df020e 0x2bc2548c6e805f 0x16d4015802f02f2 0x12a4289812502f2)))) (q (q (q (w 0x37c29b84c51542 0x1fc11e81f9009a 0xae0ff849b015e 0x1a9c3e889e90fd1) (w 0xaf45058463152a 0x126c4ce8a0d13ce 0xac03f808500e2 0x78c0ff823d0b66)) (q (w 0xbe0be82128057 0x1892015c23d0056 0x1ddc35189cf057a 0xae2da802a8427) (w 0x27bc0798a7310c1 0x1c143b480670eda 0x28445068a808a6f 0x1fa45058213152a))) (q (q (w 0x2bc41d87fb0eee 0xac31b89c70522 0x16cc11e807103fe 0x1f52015c07f010a) (w 0x26744158a0d06e6 0x1c415e85b50086 0x169c24d807f047a 0x7fc0158bcf0b66)) (q (w 0x1dda109c0af010a 0x9fc42582130382 0x214057802b142e 0xae2d9823d03fe) (w 0x2542109cc2305a9 0x1b7a3e8c0b50152 0x5fc281484b8552 0x233e4678210927b))))) (q (q (q (q (w 0x20443e685690e69 0x25443d187f11012 0x5544b581248ad3 0x27a603c839e93cf) (w 0x1d8c5c78c770515 0x22924fbc7670572 0x2a1a29bc53700e2 0xb1c42e48a580fe)) (q (w 0x1de4452853710bb 0xae43b182b308ee 0x1d8c42e85a68567 0xacc3b588a50572) (w 0x1d9c4fb8b8f08ee 0x167c2a142b39576 0x945078bd306fa 0x38c038807f13de))) (q (q (w 0x305c0768a070ed2 0x1b543938c4f0b62 0xae43b18b0b03fe 0x1d8c05782b31246) (w 0x27bc69242b38572 0x21f41ad4537982e 0x1c4540864f1262 0x2a622cfc435070a)) (q (w 0x3f4393859f07ce 0x14ac2d3876b0a6e 0x1c143be82b90ec6 0x394042876900e2) (w 0x14de3b0804d01be 0x1de42cfcc77140d 0x1d8415c87630a6e 0xacc5c788a5150e)))) (q (q (q (w 0xaf415d87610ece 0x14de15c8b828567 0x14de29b85b7036d 0x2f722d3c88f1255) (w 0x27d229bc2b30a6e 0x2f74057817d172a 0x34943d947618566 0xcc29085ad0f5e)) (q (w 0x24dc3d0823d092e 0x8c01283410382 0x1e8c0218d0313c2 0x1fc69680290ec2) (w 0x2f7415c8071010a 0x169c29b82b300a2 0x31dc49b45378566 0x309452186ce8ec3))) (q (q (w 0x2a8c2d685890086 0xcc40547638572 0xbac1cc81250ec6 0x24ec17a830f05d2) (w 0x32ac0e8823b16e6 0xd0448581c10c12 0x125c1b5832b004a 0xe9c4478a110ec2)) (q (w 0x2f1403880851a5a 0xacc29b85a700a2 0x249c159430f97ba 0x14de15c830f0f3a) (w 0x248c15c89450f39 0x2e5418782b30346 0x1e7429b80af02fa 0xae41598bdd061e)))))) (q (q (q (q (q (w 0xc3e69f81248567 0x90a25fc4bf155d 0xabc57a45378056 0x98c3218c610e5e) (w 0x28c42d3c2b3048e 0xf7c3ed81ff0ada 0x18263e687d90f92 0x16bc304807f04bd)) (q (w 0x2ea12fc5b30b6e 0x23d465482f506fa 0x2f43108549114e 0xabc1558cc910ae) (w 0x7fc0068af50522 0x974321872f01e6 0x1f241ef825f0e1a 0x16cc3ec85b70f9a))) (q (q (w 0x2f62d787db0566 0x10b43e5839717e5 0x2bd41488581084e 0xfcc12e86430e5e) (w 0x1304078425f8566 0x20c2b682450b4e 0x97c3868cbb18aa 0x1f6c3ec80bd001a)) (q (w 0x16bc2db81ff0f9a 0x223c2cf40bd8b66 0x2f63ea80bd01e3 0x279c12fcc611221) (w 0x5540ff8a070332 0x3c405e42218442 0x9141108b0a817b 0x842078c1ff0482)))) (q (q (q (w 0x14dc11f422187be 0x66e255819a8a6f 0x22d212fc25f0249 0x5d443b459f82f6) (w 0x182616188968b4f 0xaca3b0c3770565 0x2cc5e7426d84da 0x19d615c86748ec7)) (q (w 0x5c2360c2b90d81 0xae433b41718216 0x1d9e25089928cef 0xb123e4c2b91119) (w 0x2bc46342c5815e 0x21de15e8bca90bb 0x45243ec2bd1969 0xaf429641158572))) (q (q (w 0x22361648a7a8a5b 0x1afa006c56f0019 0x12c42e42c38586 0x18be2b7862e8d7f) (w 0x257a42ec1630991 0xf7c04f4897814e 0x229e05a812a914b 0x2012463c1c50ecd)) (q (w 0x94c04f49118b62 0xa7614e8baa813f 0x1172491c09d0e69 0x4c064493b8a92) (w 0x32619084be8027 0x1e8c3f886230e69 0x72437843219022 0x257e5a4840c897f))))) (q (q (q (q (w 0xc8a4c9cd430f45 0x148c561432386fa 0x1c8c30e879893c3 0x1ec230ec811108a) (w 0x16024fbc70904ba 0x235c3bf4a0f885e 0x285e127883c91af 0x23342404a1d8f26)) (q (w 0x138a34dc69b144f 0x5bc6264a29849e 0x28fe2e48cbc9457 0x1eca521c42d0fb5) (w 0x24fe49f872b0552 0x1d9a521ca430f95 0x75c6a54a4b8d0e 0x295617d80ba83af))) (q (q (w 0x11be211846f0849 0x59c52dc0350585 0x2f7c284836b00ce 0x66c2844337866e) (w 0x33a43ea419b8a02 0x297667282108a03 0xf0c3c780790e31 0x3ac378478f94aa)) (q (w 0x221a52accc30e6a 0x3e45294887868a 0x29a64e7862494a7 0x5c2536ccbd0421) (w 0x9020b8c2770312 0x63a0c4c247010a 0x1844230418f8632 0x1ad635a84b694df)))) (q (q (q (w 0x88e04b82230121 0xd6a538c16f0cb1 0x78c0664a7386a2 0x4ec42e8af894eb) (w 0x20cc6ad882a90bb 0x29ee3f4883b0ff6 0x29fe07685b1101d 0x2a0e04e82970cb1)) (q (w 0x2a2640780f50df9 0x1034616842f136d 0x1d0c07d86fc936f 0x2a4e12e8700951b) (w 0x92c5ab88490b81 0x1ec29248498492 0xd2c1a984f28a4b 0x1c844c18aca8697))) (q (q (w 0x1884116865c86a7 0x5bc20c861b0c5a 0x3b438944f38532 0x39c39a4a978e02) (w 0x1eac24687a89533 0x2a9e02881429537 0x2a1a554c16f0c11 0x846554aaf911e)) (q (w 0x6842834abb8c06 0x2fdc17941a1970a 0x252c29c43b7876e 0x2424a5c1e30a0f) (w 0xaa439d4091875a 0xe142e6473b9062 0x1f822e6c5390a6a 0x127c3f9881f18b2))))))) (q (q (q (q (q (q (w 0xf7c05d47e1894a 0x2b064e784528fe7 0x2b160b381c30c59 0x242564c587107d) (w 0x7fc29040918766 0x14ee607853a9597 0x285206bc04f01ad 0x22f2567c4270846)) (q (w 0x295454b88bd807e 0x1cfa568c0e501e6 0x32dc35f4ad38b66 0xaf45ed872b0e4e) (w 0x9401187390572 0x2bc5b086be95b7 0x168c6334add82fa 0x1c022d1c92d0bde))) (q (q (w 0x3940798a551962 0x2b743934ae58e6a 0x2bd449f4ae78e56 0x2c6c6b44aeb8522) (w 0x1cac188864912ce 0x24dc50382f300ce 0x7c56d833d072a 0x2c42118c25004a)) (q (w 0x1cdc39c8427142a 0x343a2872d0e4a 0x2b4c3a185b70e6a 0xcf639f85af15d6) (w 0x259c28788db199d 0x5bc3e4847f0c92 0x281c39e80670e56 0x7c56d8345126e)))) (q (q (q (w 0x8ac3a28737004a 0x1d0c2db8735001a 0x16bc575852b15a6 0x2b6e058833d0e7e) (w 0x1c407885a90e55 0x274439883df109a 0x16dc39a80b115b6 0xcf456987430e7e)) (q (w 0x10342ba846a8b53 0x1cd43a28adb92ce 0x2bac56987430b6e 0x1ccc19e873f0b5e) (w 0xaf4573433d8b52 0x1c02573c7390572 0x86c042807f0a76 0x22642db8291056e))) (q (q (w 0x1d0c39f85af067a 0x164a10dcae715a6 0xa2c28586c50fa2 0x14d40c1850512ba) (w 0x318c532848b0936 0x1d1410d891703c6 0x2b9c19e88990e82 0x16dc39a800d0b5e)) (q (w 0x1ce439f8ad30e86 0x164e28d85048437 0x86e10d81791315 0xa4451987d1159d) (w 0x1d1420c86c50436 0x1cfc2db87350b5e 0xcf43a08ad30e86 0x2c4567421b95ce))))) (q (q (q (q (w 0x16bc2db8735142a 0x2b4c3a185db0e7e 0x2b9c19e87410e8a 0x1cfc2d7821b127e) (w 0x16bc2ed87448437 0x2b9c56987430e7e 0x16a456d8732867b 0x16bc3a2833d0e82)) (q (w 0x2b4c3a185b70e6a 0x24fa19ecae70e7e 0x28fa2d4c2910516 0x259c0e381c504ae) (w 0x28541a0872f0c4a 0x24dc03385a9067a 0x86c0118025003e 0x1cb43928737001a))) (q (q (w 0x16dc39a8ad30e86 0x2b9c39f85af0e8a 0x23ac57389668047 0x260210dcad30046) (w 0x24fc2a687d1153e 0x109c50a821b0522 0x1cfc2db87350b5e 0x199c5ba872e8437)) (q (w 0x70c5ae836b0756 0xfbc23f86150d1a 0x19c39e840d07d2 0x5f400e80250306) (w 0x1cb4392873702ce 0x2b9c2db87350e86 0x2b4c01188eb0e52 0x24fc3a282a30436)))) (q (q (q (w 0xa444c5873f0b5e 0x259c39f85af127e 0x2b9c569802311d6 0x10540f182268047) (w 0x1cac49f861f0e82 0x254404d80af00e2 0x23ac06f80e10e66 0xfc68587310e52)) (q (w 0x39452a8ad115ca 0x1cd43a28ae70046 0x2b4c39f85b70b5e 0x13140b18c348047) (w 0xc9c0b284e68437 0x89e296846082cb 0x2e7a193c0a30799 0x2a3219ec921079e))) (q (q (w 0x5f45af43ab86ee 0x2a3a1e6cb410d7e 0x6d4470454d8136 0x3ec19341b58612) (w 0x1c141b4877a864f 0x28cc3bd43698e4e 0x235426b86c50b53 0xccc21a835b0eee)) (q (w 0x162c3ba8727128e 0x187e09e899c89af 0x18ac16c836113ed 0x1eac1c58c4d0d2a) (w 0x70c49b816702fa 0x1fc60e804b15d6 0x126c24582b30572 0x1eb234ac58b027a)))))) (q (q (q (q (q (w 0x2fb40fd8125132a 0x1a545c988ff140a 0x4f425382b90936 0x1a565ee813d0c6e) (w 0x59c11488b30b05 0x2bd40578a07134e 0x1dd4159833303fe 0x22ac3bc8435092a)) (q (w 0x162c24586950e4e 0x2b2a2c1cbdd057a 0x22ac3bc81ff189e 0xd8c4ce4695857a) (w 0x1c0609e86bf8566 0x2674392c19518f9 0x160c34a8731827a 0xacc1b1840f17ba))) (q (q (w 0xacc1b187308b07 0x16dc60883688e63 0x23c399c7770b66 0x1cde15e85830e62) (w 0x271c0c18cdb18c5 0x1f463b8813b10f6 0x73c174806f0129 0x1ccc55284c300fe)) (q (w 0x1cdc35f87d109ae 0xacc1b18769070a 0xaf42c187311156 0x1004201836880df) (w 0x1d842fd876d07b2 0x1c9c21a82b30666 0x1f443ba4369857a 0xd401f86e306d2)))) (q (q (q (w 0x65404282431842 0xaf439888ab00de 0x22c1eb406f8b06 0x2141218a2507aa) (w 0x198c4284369832a 0x14e44e386ab12a6 0x135e1208c7903c6 0x17ee455823710f5)) (q (w 0x1dec28589df1905 0xd6c46c85990656 0x257433186b70d8a 0x9140f185390d56) (w 0x91c04787050bf6 0x251c253848b09ae 0xe1424d8727086a 0x1bc45583690ed2))) (q (q (w 0xaf4207858b0a56 0x2b7c23844d78b06 0x1c1443d81e30056 0x1da426b807100fe) (w 0xaf420788ab06d2 0x14ac037849b0916 0x1bc24d81f30b06 0xaec52f85830a56)) (q (w 0x7ce24d873080df 0x7cc0ff89130799 0xda609e80a50c6e 0xdc3d6838d0dcd) (w 0x2fc400082fd06ce 0xe1c34986450cc6 0x24dc0b38a41189a 0xccc380848b0096))))) (q (q (q (q (w 0x1d2c09e82b30f56 0x1c9402182b90f36 0x2dc09e83690c6e 0x1d403b8000806f) (w 0x61c288610d96 0x27bc46680f30421 0x31345b88693182e 0x313c0b3848b003a)) (q (w 0x14ac3268a070d2a 0x2f8438282b3081e 0xaf43ba88ab014a 0x4640bc897880eb) (w 0xe1e0ca808518f2 0x660b89ef0001 0x3743bc80e501fa 0x1d9405b82b901e2))) (q (q (w 0x2945f087050e8e 0x11c615e87691156 0x1d1c3b282b90001 0x615e87690e0a) (w 0x16d43bd825d116d 0xaf43b487050002 0x1de453180748003 0xe9c37180ef0002)) (q (w 0x1c141c3847100e2 0x1dc445580a517c2 0x1bc05b82bd006e 0xaf453e400197ba) (w 0x1d6051890e806f 0xdc1b487a301fa 0x1bc5ee8001085a 0x3ec4b840018572)))) (q (q (q (w 0x264c68188ce80df 0x1bc06c807100fe 0xbec5b787a3085a 0x28c477804b0086) (w 0xacc15c87a91146 0xcc3eb406f8002 0x8f401586371822 0x2494147807103c6)) (q (w 0x5f45b88a0717c2 0xda669880a50096 0x2f72099c133051d 0x4207806f06d2) (w 0x9b44bd893280df 0xda6081860284db 0x2af21c3c1011875 0x199c320868913a6))) (q (q (w 0xd41f283e706ce 0x10cc24680e308ea 0xbec1c2826d0862 0x1b0a1f2c2b30666) (w 0x8f40dc443185f6 0x5f40578b41051e 0x249c037858b0096 0x172a0dcc2bb14be)) (q (w 0x1ec44fb85450a92 0x2a8c0fd837d181a 0xbec092826d0d9e 0x34c0218d610b4e) (w 0x103c038808500fe 0xae43d388a30566 0x10ce0fd852081a7 0xb645c085b513ed)))))))) (q (q (q (q (q (q (q (w 0x199456b862b0f46 0x25b45f881c303b2 0xd8c02589250136 0x34c49f82b90566) (w 0x103c15c8d1d0f52 0x1bc2c581b9127e 0x125c159833301ca 0xae43d6800109d2)) (q (w 0x60465540d38372 0xae40dc8b8289af 0xacc26b86e713ca 0x6e43d680d30f56) (w 0x16dc3d140d38572 0x6e415c836089af 0x133461c87ac86c3 0x1ec44fb89a905b2))) (q (q (w 0x19cc285862b06c2 0x1cac68182110cde 0x345449f840f1a3a 0xe2c451858b01a6) (w 0x2e8c15c81b900de 0x2b5a1b0c1b90572 0x2e044b687a303a2 0x4dc02588f101b2)) (q (w 0xd8c0e7824303f6 0x1fc04782b90566 0x8140e740d99146 0x10c49a83d91816) (w 0xae43d7807f1a2a 0xd8403f80d9160e 0x34c68a804305f6 0x6e43d488a31a3a)))) (q (q (q (w 0xacc15c840f00de 0x2b1c497406f8002 0x34e03782bd1156 0xdf41c28ba50ed1) (w 0x305a06cc2b306c6 0x34c08080ff14b2 0x34e03782bd0566 0xadc33e89c70ee9)) (q (w 0x50452b81190ed2 0x90c0f181f9024e 0xd8c20780d90482 0xaf43b9892f0566) (w 0x166206cc52b1156 0x1dd44828183175e 0xed419583330c9e 0x1da417d838504da))) (q (q (w 0x1dcc1598071058e 0x10d42c589471156 0x126403782bd0e4e 0x271a09bc0010a56) (w 0xcac3ba801d0342 0xbec1c2826d07ca 0x3644fd81950ed2 0x14ac24c813701c6)) (q (w 0x43b9892f0566 0x162c3b2876f1156 0x1c9c0698705086a 0x125a069c06f057a) (w 0x1de434a8a070306 0x36645582bd125e 0x1bc000840f01a6 0x34e03788ab015e))))) (q (q (q (q (w 0xacc1b181930ed1 0x36429582bd125e 0x1bc2168036826f 0xa4401585a8806f) (w 0x24143ba8ab510f6 0xed4218864f0666 0x1dcc17d892f00e2 0x4dc1c282b3057a)) (q (w 0x22ac06980a501b2 0xdc207800100de 0x4dc1df803708e2 0x24bc45580d3014a) (w 0x103c15e800100de 0xde24a899a8003 0x1892037c16717d1 0x70c30182b901ca))) (q (q (w 0x9cc04d86fd00de 0x203a037c9850f62 0x18943a180f516de 0x70c02582b90cee) (w 0x34c02581bc81a7 0x26c4c2816700de 0x1eba037c7b104e6 0x1ff2069c2b9015e)) (q (w 0x1de44218001114e 0x16bc15c87af057a 0x9fc0de41939076 0x7e402581d71682) (w 0x64c15c87af1042 0x1e52069c83b01a6 0x1de2069c0d30576 0x1184069c0d3057a)))) (q (q (q (w 0x68601f8b9a8327 0x289a0dcc0a712c1 0xc6c525420581a6 0x1e1c10b818d0752) (w 0xd444b3845308ba 0x1f0c3ad82050422 0xfcc12e80f301a6 0x3ec5e842058e3e)) (q (w 0x81442a884084db 0x10342148a66840b 0x114a139c37107d6 0x64a12cc1c704b2) (w 0x16dc40641938c56 0x81641d820504ff 0x15ea163c8730991 0x3fc68543618ece))) (q (q (w 0x27121f2c2050717 0xe9c06f86fb009a 0x1ebc3a080a501f2 0xfc440682990552) (w 0x64c16a4431840a 0x21c406984310327 0xe9c37d81c908e3 0x7240c944c98ef2)) (q (w 0x1de406983e50df6 0x63a0c9c43110e2 0x12043f589670bc2 0x1ebc04e83e5887e) (w 0x72437d80ff0342 0x1d040c987fd08e2 0x1f0c3ad84310992 0x20343bc80d3103e)))))) (q (q (q (q (q (w 0x64e10283f110e2 0x64e0c988691085 0x54418e85771431 0x81612684528343) (w 0x64c1f8c0f900e9 0x64c41083cc8863 0x9344b34471815e 0x151612982328993)) (q (w 0x9022bbc3e713d1 0x86447f458384ce 0x169e03f8b928433 0x1b6c2d4c24f12cd) (w 0x2c0423887ae8b97 0x34c20c86211086 0x1c7a2fdc5ad10e2 0x17ec420825d0862))) (q (q (w 0x114c31284711286 0x1d9a218c87101a6 0x1040c944718636 0x199c1f4840c8083) (w 0xdec1bc81171636 0x18845a98acd0396 0x4f400643798832 0x1ebc03888648bf7)) (q (w 0x28dc27182330e82 0x49c2fd8795049e 0x118c3058041037e 0x106431081930386) (w 0x16cc42083790df6 0x21c421888691086 0x1d6c3e1881f01a6 0x10641d827f1076)))) (q (q (q (w 0x2312069c0511339 0x7ec0eb4193911e 0x37a13fcc75168e 0x273445440138026) (w 0x7ac1c1853886f3 0x1a5c34c85bb0c66 0x6440a785150c26 0x6cc3168317000e)) (q (w 0x21e423085fd1826 0xd3c23f897d090e 0x176a0f5c48d0c2e 0x110c172434f853e) (w 0x9da1c1c88b00ba 0x18442e88bbb1936 0x2684020443183de 0x1964166862c8a2b))) (q (q (w 0x10a421586048c67 0xa41d38a968c83 0x2eec0d282768cdf 0x25dc4ab468983de) (w 0x162349c1ef04fa 0x1e43c946958022 0xf9c3ff46978e3a 0xe7c1da83850e22)) (q (w 0x175e30385d68d33 0x108210fc4ad043d 0x151c02046ab888e 0x1b0e4fe82768a8f) (w 0xdf424585310a8d 0x1b2e058890e8a63 0x19ba367cd070421 0x152c2d046fb80f2))))) (q (q (q (q (w 0x7bc12481708e03 0x120c3ea4171829a 0x1c1649680408907 0x1021cbc3970081) (w 0x7f402041fb83f6 0x158e2b1804083fb 0x1022a0c5410081 0x150c020453f8a7e)) (q (w 0x125624a80408a87 0xe7224dc52b0935 0x157c020439d8a56 0xe4e1c980408abf) (w 0x1021cac3950081 0x158402041ff83fe 0x1c464e880408ac3 0x10224cc52b0931))) (q (q (w 0x2adc020471f943e 0x193632680408e4b 0x102393ca630081 0x2b6402047319562) (w 0x1cde56a80408e67 0x1023a0c8590081 0xec402046c98d92 0xdfe1bf80408763)) (q (w 0x1023a3c52b15ed 0x2a14020475b961e 0x1db659c80408ec3 0x28823b7cba90081) (w 0x14ac57f47798a56 0x1ebe50180408f2b 0x1023e1c52b1759 0x3024020456d8ada)))) (q (q (q (w 0x1f5e63580408fa3 0x317a3fec52b18c9 0x293c020480d8a56 0x208657c8040903f) (w 0x10241dcca90081 0x322c0204841973e 0x214650d80409087 0x102192c3250081)) (q (w 0x2a8c0204855994a 0x159e2b3804090b3 0x102290c5210081 0x89402045ef8bde) (w 0x147628e8040844b 0x18ba430c52b15dd 0x14ac369462f8a56 0x21a668880408da7))) (q (q (w 0x211a438c52b11a5 0x275402048478a56 0x228e2958a569133 0x102162c52b0589) (w 0x17402045738ae6 0x22ce57a804080bb 0x102172c2e50081 0x14ac3b146238c46)) (q (w 0x22de50380408ec7 0x1020c2c52b0309 0x2c2c02048cf935a 0x2356295897291a7) (w 0x10205ec0bd0081 0x3c4020425f84be 0x23862958a8a81e3 0x102045c52b0115))))))) (q (q (q (q (q (q (w 0x244c02043218642 0x11be295846e91e3 0x10247fc52b14f5 0x221c020485d90ba) (w 0x168e2d18040910f 0x102219c4330081 0xdc02043b7876e 0x7ce29581f2806f)) (q (w 0x102295c52b0fc1 0x2b2c020433d867a 0x9fe13f80408fc3 0x1022b2c5650081) (w 0x22743d640418706 0x2dc27283208707 0x241449888db0f46 0x20443f8800108fe))) (q (q (w 0x1fc400088108643 0xaec2d444e58da6 0xe5c0ee83cc8b53 0x1b4e05788ef0f86) (w 0x26c463085a3033d 0x1f0c02581530286 0xd1a2d1c17d16c2 0x50c25382ef036a)) (q (w 0x168c3698add129a 0xa2c060802711de 0x5f402580af121e 0xa2c147804b11ba) (w 0x3252013c0af02fa 0xaec1568ced141e 0x8c4d983cd104a 0xac42d68a5f1492)))) (q (q (q (w 0x1b4c1488027177a 0x12c0be828b16c2 0x249c04080af11de 0xa7c277827a804f) (w 0x492060c09d086a 0x50a0dac1d503a2 0x24920a1c04b0302 0xc145f241d18146)) (q (w 0x121c2468b1083ab 0x1fc41ef87fe853f 0xac654e8460855b 0x1df403380010ed5) (w 0x2362eb808c85df 0xd1e40785850e85 0x103221ac0f30cdd 0x1572277c7a31192))) (q (q (w 0x7bc20a45858d5e 0x175e0f788908b47 0xd3a369c93b0a85 0x6ec5404891887e) (w 0x6760ce82b48377 0x9da15ac9dd0be9 0x269405c406f80de 0x232653f87428173)) (q (w 0x237639580ed0f45 0x23be3d8879f09dd 0x242a1a3c3470ffd 0x26d42ae491382ea) (w 0x17a42e486af0d16 0x24a22aec2490496 0x248c3f8492d920e 0x1d0c04e87fe9247))))) (q (q (q (q (w 0x8c4004822e9267 0x19bc0798a988013 0x4fc025863a926b 0x3ac3a1413f8236) (w 0xea42d0463b8dfa 0xe1418043818702 0x59c5bc822e8603 0x182c31e827d0596)) (q (w 0x7bc23f88db08c6 0xc8619087349277 0xbae17584a91549 0x118431084b10861) (w 0x10c614c82b90832 0x126a258c0af0f85 0xa543f147c3912a 0xbae25382ea8fc7))) (q (q (w 0x1bc244acc150f99 0x72433b49439292 0x251e12e88348cef 0x1e24378824d1069) (w 0x203a4a4c0290e26 0x98409248fd91fa 0x126a4b9c2eb04ca 0x4f42d6815f0c6e)) (q (w 0x34c278415f8b5e 0x29dc0af84b081a7 0x13c612782d282bf 0x27d24aac9550901) (w 0x2e6a258c4b1027a 0x25340e1862501ca 0x1e224bbcbdd0522 0x182c334823508da)))) (q (q (q (w 0x3fc0f184630832 0x1c407280f90202 0x2bc4878087050a 0x10c093817d124e) (w 0x12c44bb894517ba 0x2efa142c15f0096 0x2bc487808701fe 0x126c0248927129a)) (q (w 0x4940578b608093 0xbac024817f02a6 0x12602584b1050a 0x12409e87c30c3d) (w 0x1dda024c4b10096 0x24544708c6314ca 0x2cc3b8849b030a 0x1d8c0af804905de))) (q (q (w 0x1260af804905de 0x2d020a9c4771221 0x20720afc7471176 0x201400688250b66) (w 0xa1625384a91172 0xbc40a980b302bd 0x129c69884ad103e 0x27fc14282b90f4e)) (q (w 0x484091811d17b2 0x42d8882882a7 0x27fc14281530fea 0x484091811d17b2) (w 0x57e2db881c82a7 0x2ae2142c071151d 0xd417f42eb8806 0x328409882b085ff)))))) (q (q (q (q (q (w 0x12a425380670bea 0x54c0908123023a 0x54c53742b18f1a 0x1e444b87168963) (w 0x1ce4258823100e2 0x16cc5b18c450c86 0x78c0af880502a6 0x4843eb85c311e2)) (q (w 0x207c3c6811d0246 0x176a258c4a7095a 0x109c209840d0596 0x20640c185028e8f) (w 0x118c3538535091a 0x48c40684ab094e 0x78c0a9811d0242 0x28d468387468ee3))) (q (q (w 0x131411e895706fa 0x129c0f18771102a 0x209440688050952 0x2434258815f0b66) (w 0x54c0918121023a 0x20c1cf85c28e8f 0x974120871700e2 0x48c08e8413048e)) (q (w 0x54c23188f30242 0xbfc657828e8b87 0x239c2e18c45016a 0x48408e8123090e) (w 0x49c412815f02a6 0xfcc38b8083048a 0x47409185c3188a 0x20940af88050242)))) (q (q (q (w 0x32041c15300ce 0x129c04182f50986 0x20940af88050952 0x243425885b30e8e) (w 0x20e0918121023a 0x1a9c29a81e3114d 0x328440c848d08c6 0x203404188b9127a)) (q (w 0x12ac25484a70b66 0x47448684b102a6 0x3112041c1230242 0x48c08e8413004e) (w 0x12c40af81530242 0x48c5b1890d104a 0xbfe0908083023a 0x20642818ac50a51))) (q (q (w 0x1c41ea82f50b3a 0x182c1ec8c450466 0x328423184130262 0x2d8c17f80670bea) (w 0x12ac25484a7104a 0x20c3c6815f02a6 0x48408e890d0962 0x1ce2041c5b30246)) (q (w 0x311415487170cc2 0x47420985db07e6 0x10b40a981210246 0x16cc412815f100a) (w 0x47448680830fea 0x3217fc1230242 0x8f436744b1895e 0x19a414882cb122e))))) (q (q (q (q (w 0x205426284190bb6 0x20945b1839d0962 0x12a417884a70b66 0x10b40908123023a) (w 0x54c0af88050fea 0x474486808305fe 0x35a17fc1230242 0x206451687cf162e)) (q (w 0x16cc41282b1127a 0x207c3ad81e306fa 0x10b417f88f103ba 0x12b425380830fea) (w 0x54c25584a905e2 0x474486815f100a 0x802041c1230242 0x201409188f1001a))) (q (q (w 0x2094257808302be 0x343c641dd8b66 0x109c25786930563 0x54c23587f50bb6) (w 0xbc60af88050532 0x123429a81ef0561 0xbc40b385031032 0x77440684630d4e)) (q (w 0x20140a984ab094e 0x243404187a702be 0x12bc0918121023a 0x2bf20eec5b3104a) (w 0x176c0f483e907de 0x71c0e285410b86 0x129c30d862d03c6 0x1ef43aa849d095a)))) (q (q (q (w 0xa640af880502a6 0x2b0c2fa881902de 0x1e9c0a984ab00ce 0x48408e890d0106) (w 0x49c2d988250246 0x205426182f5098a 0x54e25384a903ba 0x10c4091820111e1)) (q (w 0x54c45c878d16c6 0x129c2d981dd102a 0x243404187a70952 0x16bc0918121023a) (w 0x16b441f4083903a 0x48611e8520823b 0x48e1b182b312a9 0x48a0a9c3b50085))) (q (q (w 0xbd4038804306fa 0x2112091c889079e 0x166c2a0415f9a5e 0xac620d89be83bb) (w 0x54a178c3470f61 0xdf403882f5079e 0x1344f94153952a 0xd1e1ce805c85ff)) (q (w 0x216a179c08305e5 0x20c225439d8106 0x106e04189e2876b 0x492218c0830e65) (w 0x20c1fd41258106 0x112e041876c87f7 0x318a24ec0831521 0x20c63c44a78106))))))))) (q (q (q (q (q (q (q (q (w 0x12ae04188548953 0xb920edc08303b5 0x20c62d42e58106 0x12c60418512895b) (w 0xc3a0cbc083032d 0x20c4f3430f8106 0x75e04181d68987 0xf321dbc083076d)) (q (w 0x20c02043cd8106 0x9fe041827e8083 0x27620dac0830369 0x1e42a240838106) (w 0xb7c1708b64898b 0x174c0b786168a07 0x1e6c15c82e105ba 0x59c2f883668a27))) (q (q (w 0xb6c24086170c8a 0x1f122a2c2e105ba 0x16bc3e3459b8b66 0x151615d85448b87) (w 0xd9c02986150b35 0xb7416d84810c8a 0x70c0ec86e90576 0x39452340538a8a)) (q (w 0x1f1412786150466 0xd40d381ab0b66 0x185c322861106ce 0xb7416d8a0b08c2) (w 0x8ac49782bb05c2 0x1eda029c7b500a6 0x197c0938bc30fe6 0x282c2308a950c22)))) (q (q (q (w 0x8ac16f82db125e 0x5f45bb45458576 0x1f143dd854503ae 0x14c26d85b30b6e) (w 0x244a2e9c1fd03c6 0x21b416841d783ae 0x93c2a281a5099a 0x1f143dd865f137a)) (q (w 0x188435b86110d1a 0x11fc30b85b30b6e 0xb8416e841908c2 0x24bc02982bb09d2) (w 0x222c3db42d18456 0x4940eb82d08a8b 0x7f42d787c70ba6 0x1eea0ebc05303c6))) (q (q (w 0x1f1c3dc82d1945e 0x16bc48a85d38b6e 0xb8416e861702ce 0x75e0eb82bb05be) (w 0x1adc2be83df0a89 0x93c2a5850312ba 0x16bc3e287bb0f8e 0x75c02985b30b6e)) (q (w 0x23041ef859a83af 0x2c439687bb0f72 0x1c2c07280f90202 0x1c403c892b01c2) (w 0x144c028879b05be 0x1ee2281c05303ae 0xb7404d83c50162 0x19d439645f185be))))) (q (q (q (q (w 0x16cc3e280f9049e 0x144c46280e50f36 0x17c4495808700a6 0x195c327862b1262) (w 0x144c11585030cda 0x15141df805303ae 0xddc374405380a6 0x140e14c84f083af)) (q (w 0x1f5c17983b9110d 0x151624a873715c2 0x1524467899f0a81 0x1adc663857d099a) (w 0x2ec32b88f50c22 0x1f143dd824f07be 0xb7c16d85b30b6e 0x1edc02987bf092a))) (q (q (w 0x16bc42f85d28be3 0xb742f880270a8a 0x14c3df822b05be 0x140c2a6827a8a8b) (w 0x20431585d102ce 0x142c38586650e0a 0x10b41e4858106b6 0x1f143dd87c70532)) (q (w 0xb742d985b70b5e 0x1dbc3dc82b905be 0x8ac02987bf092a 0x14e2f885450f36) (w 0xaec3e287010f8d 0xb8402985b30b5e 0xb84380405385be 0x28bc3dc427b85be)))) (q (q (q (w 0xb7c16e808110a2 0x1c2c1ec85af0f8e 0x1f142db87bb07e6 0x76c0eb43c98b66) (w 0x13ec3da8b610a52 0x1c444e5872509fe 0x2fcc056844d064a 0x258438540ad872e)) (q (w 0xa644b380f3014e 0x28bc3dc80ad0f36 0x190c39682df05ba 0x1eec2d983c90f8e) (w 0x28d2056c5af0b6e 0x1ee41cb87250d92 0xb740568497145e 0x16dc3dd85b305be))) (q (q (w 0x1432056c5af0f8e 0x9ec05687b707be 0x1f143dd87c7049e 0x16cc2db85af0576) (w 0x1f0402982df05b6 0x2b60b3835c80a7 0x1fca0edc495067d 0x1f0213dc2df05b6)) (q (w 0xb6c28643c98b6e 0x1d9415e844d85be 0x1436042886889f7 0x2e9a2a2c0530f02) (w 0x12c3e280e30bf6 0xf243dd85130b66 0x1efc3e080530f02 0x144c05980f08a27)))))) (q (q (q (q (q (w 0x1ba2289c0530f02 0x13ec01283771956 0x2c41f087b50846 0x144c03f870b1126) (w 0x14c3c083c90f76 0x15ac3e085450f6e 0x1c2c03f889689f7 0x1e0407680f30e5a)) (q (w 0x240c110451380a6 0x109c289859b04f6 0x1f041e487bb09f6 0xb4213dc5450f6e) (w 0x16bc3e385b70002 0x9ec3dc82df05ba 0x3ec0eb40018f82 0x14c3c0808501ba))) (q (q (w 0x72411341d78146 0xacc3da80510eca 0x394457803503ae 0x28c06e80fb0dd2) (w 0x1460298781010a 0x1c2c54a83e10175 0x242415980f90902 0x1edc16f82db06c6)) (q (w 0x11343db41d780a2 0x252c2c1422780a2 0xf843e2870b00fe 0xb7c170822707be) (w 0x1443db80530f02 0x352438540518002 0x1d9415c879b07c2 0x89e0298781057a)))) (q (q (q (w 0x1ba413dc0fb0c05 0x1e6c3b280a506ee 0x1ed402882b9057a 0x1efa028c7bb03ae) (w 0x32ac0b3817f09f2 0x194c3e086e9135e 0x1edc11380bb06ee 0xaf43cd87651a62)) (q (w 0xb7416d82b90566 0x14c3c082df05c2 0x141a0ebc44d02ff 0x78c00082df05c2) (w 0x1c2c03f85830003 0x75c1ef83e10f8a 0x75e029878102fe 0x63dd817f0001))) (q (q (w 0x259c15485c30f81 0x2140008241048e 0x3b40bf81d70f6e 0x14c3c080510e5a) (w 0x10c2000c3c90f76 0x67a028c2e90732 0x14e24a89210b62 0x16d422582e90861)) (q (w 0x151c10f88b50a3e 0x1d040ac84950a7e 0x112a0bfc7050a2a 0x10cc09285b5116a) (w 0x56424a82e90726 0x14c0bf85150e82 0x137411e81dc83af 0xe641798c0107aa))))) (q (q (q (q (w 0xd741db817f03ae 0x1d0428a84950e0a 0xb9c3d7417f80a6 0x159c1d88c0109ce) (w 0xdfc0cd81fb10b2 0x56424a817f004a 0x14e02985150e82 0xe642d885b50861)) (q (w 0x12541ae82f3060e 0xd0c3e8417f80a6 0x75e291811909ce 0x17bc38283930b6e) (w 0x12540bf82e906ba 0xad442041dd8b6a 0xf4c61a84e7047a 0x16dc29181d70232))) (q (q (w 0xd741db85ef0e0a 0x12540bf83b105d2 0x5fe2d881dd0b6a 0x75e0bf802506fd) (w 0xbb40eec5b70f5d 0x5fc0eb84fd0b62 0x46c0fd85f4843f 0x2fe40cd41fb892a)) (q (w 0x7ee24a88cf03f6 0x139c10d811b17fd 0x32624a81fb0192 0x15b4112811b17f9) (w 0xf3c0cf81830192 0x14642da84310616 0x16c4029849505e6 0x87c0bf81d709fa)))) (q (q (q (w 0x16c417381dc80a7 0x3260bf81d709fa 0x32402984951555 0x3260db87ac80a7) (w 0x15fc2be854f0ecd 0x1be407a861482ff 0x184a0dbc83d0f26 0x17220ebc191038e)) (q (w 0x259c12c81c50416 0x9342d28273082a 0x15b20eec00101e6 0x39c33a41fb892a) (w 0x103421787fa843f 0x20f428187ac844b 0x38a113c83f0f26 0xad624a899b1346))) (q (q (w 0xb4615e8a1d12cd 0xb6e000803b0b75 0x59c13882870f59 0x2d5c16d81b3050f) (w 0x18540f180610416 0x20f450e8233045e 0x206c3ac879307fa 0x239c231860b0faa)) (q (w 0xb761688291090e 0xa1e0f18291050d 0xa1c16180030b75 0x287411980611056) (w 0x52c1058b5707fa 0x206c16884630c16 0x20f43c981a30c2a 0x1722001c0010eb2))))))) (q (q (q (q (q (q (w 0x415e827304b2 0x339438e87591036 0x260c05c414b9016 0x234c3c986970b5a) (w 0x1dc2f981348173 0x6ec13985a50c5a 0x29436a81e30172 0x62c41f87ad0e7e)) (q (w 0xa9c14a81c5054a 0x1fa440d82bd0222 0x340414884af0e3a 0x23411840778002) (w 0x256446987930d2e 0x85c39f87ad014a 0xa84149820b042a 0x340403b814b04aa))) (q (q (w 0x1c743f482bd08ee 0xc542bc40778522 0x3532046c4cf0966 0x13b205cc2b90192) (w 0x1b9c022838d0bf6 0xaec3bf82b306ee 0xae43d188ab0572 0xaec3bf80b90b6e)) (q (w 0xdf42a140c98572 0x305c4f7884c8223 0x27e4211848501ce 0x12c415582ef0046) (w 0x97c0128b450ed2 0x4ec038801d02f2 0x3c445b8c75039e 0xaf446981ff1042)))) (q (q (q (w 0x7ca09ac0c9015e 0x2e5448f414b8c6e 0x4d4024887102f2 0xaf409d84b105de) (w 0xbba09ac0c9015e 0x1afc24d85af0ec6 0x32415e81351042 0x52c13f41358172)) (q (w 0x4d605c8135027a 0x2e42d985f90ef5 0x14f4148837d084e 0x1df400f82c51566) (w 0x35425888af05de 0x12a40f1864d0232 0x21468a8c4f004e 0x4d606482bd026a))) (q (q (w 0x41c20380950651 0x3145c28447076a 0xb1408c8159018e 0x4dc01f81410a2e) (w 0x226406a8cd9115e 0x345462780270486 0x4d406483bf010a 0x324438891e812b)) (q (w 0x60c4d580b8818f 0x1dac1c2867d0eea 0x1dcc04a8769018e 0x32424c82b3057a) (w 0x35609a89fb03c6 0xaf406a80c705dd 0x61448a40c7812a 0x1a0c54a891d0ed6))))) (q (q (q (q (w 0x21ec3ba848d0972 0x4640638071047a 0x1da417d80c90282 0x4d415e8773012a) (w 0x322063c1270566 0x60c4d540d5923e 0x1aac0068c16826f 0x356c29c876b06fa)) (q (w 0x1df409b8775091a 0x23d44be86b711b2 0xf9c05c839f0c9e 0x2bc0f18b4504ba) (w 0x8fc3bd807100fe 0x126406385370486 0x2543b482fb0192 0xacc09a82bd0ee6))) (q (q (w 0x108c0628a12812b 0x74012881f01be 0x1c9c06c88b7092e 0x1d844598119015e) (w 0x3132063c1350192 0x366329876b135e 0x249c04ac095018d 0x4ac06440c78192)) (q (w 0x2bc063823d012a 0x254064802f0192 0x6542d889ee805f 0x32204ac02f011e) (w 0x65402140c7815e 0x5f4064412b805e 0x4de50889ce826b 0x142c16c8529139d)))) (q (q (q (w 0x26bc37184f501de 0x195c32980590c56 0x58442e82f5073e 0xa44092815b02c6) (w 0x234c245896b00e2 0xd8c024899d01e2 0x31c0ca82470566 0x23c5a281670256)) (q (w 0x1dd400b8179005e 0x4d415e80c90306 0x218424680d880b3 0xacc1b180f101aa) (w 0x1dcc09580c70192 0x16bc53040d5857a 0x1adc4f68549103e 0x354038839f11ea))) (q (q (w 0x1dcc24b82fb0172 0x91c15983e700b2 0x23c5a281670256 0x3240c18775005e) (w 0x49202cc135057a 0x1643bd826504c2 0xbc06482bd02f2 0x16bc05c4059826a)) (q (w 0x2e615e82ef011f 0x2e202cc01d00b1 0x16445b81950ec6 0x2e601780c9018e) (w 0xbbc3b5809508e9 0x65406482b310e2 0xaf43ba812b005e 0x31c06488b701c6)))))) (q (q (q (q (q (w 0xaf405c877300b2 0x2e614780c8812b 0x38c471887105dd 0x2e411c80950092) (w 0x16445b8195057a 0x126064802f018e 0xbc1478239124d 0x12406380c900b2)) (q (w 0x8ec11b81328093 0x31c064802f0092 0x28e40cc84c280b3 0x16405c808f05de) (w 0xbc0638049046e 0xbe5ee80c9057a 0x1260f185490a81 0x4240878ccb0ead))) (q (q (w 0x257c1bb894280b3 0x4458408f805e 0x2e60178a2e812b 0x259c44d829104d9) (w 0xf64017824d17de 0x1c746728be50f26 0x892063c3631016 0x31c330873f0796)) (q (w 0x31e01783d91016 0x326017838312cd 0x19206ac40910a1 0x174446582d3029a) (w 0x134a032c02f0c56 0x283452e40d98d16 0x253c033412b9016 0xbc20c82dd0c42)))) (q (q (q (w 0x20cc05f88a88267 0x11fa05fc02f00ce 0xbc2644135805e 0x52e2d8883e8283) (w 0x56601789cd0409 0x36a0b0c02f0831 0x10320b1c0ff008e 0xbc0674185805e)) (q (w 0x226c0748210819f 0x62e44080cc81d3 0x3a64058a0d01d1 0x65601781310989) (w 0x6c20ddc02f08b9 0xbc0d741b1805e 0x6b601781ac835f 0xb520d9c02f0365))) (q (q (w 0xbc11941cf805e 0x81601782d283e7 0x8d2105c02f045d 0xbc1e34215805e) (w 0x8c600086b8845f 0x104a119c02f10ad 0xbc35e4235805e 0x8e60178414846f)) (q (w 0x118211dc02f082d 0xbc231423f805e 0x986017848084bf 0x28b2136c02f090d) (w 0x42e24273805e 0xa8600085c6850f 0x1812152c0010ccd 0x431c42b38002))))) (q (q (q (q (w 0xaee00085ba8573 0x2cb215ec0010b7d 0x435842d38002 0xb66017896485ab) (w 0x160216fc02f1611 0xbc03342e1805e 0xba60178b5280cf 0x1a1a177c02f13d5)) (q (w 0xbc437430b8002 0xca6017858c862b 0x16821a1c02f0b39 0x458d435d805e) (w 0xec60178b3a86ff 0x33221dac02f0bb5 0xbc64443c7805e 0xf8601786248793))) (q (q (w 0x189a203c00113f9 0xbc316440d805e 0x1056017846a8827 0x223220bc001186d) (w 0xbc31744198002 0x112e0178786888f 0xb5a226c02f0fd5 0xbc0a442d7805e)) (q (w 0xfae00083ea8293 0x219a229c02f08a5 0xbc494445d8002 0x118e0178acc88c3) (w 0xfda1b9c02f06e5 0x42a843f78002 0x11d6017861688d7 0x257a23fc02f1391)))) (q (q (q (w 0xbc4ab4481805e 0x84e0178212890b 0x1a6a243c02f136d 0xbc53444a9805e) (w 0x132601789668987 0x14920c7c001031d 0x453644cf805e 0x139e0178d0e89bb)) (q (w 0x212219bc02f066d 0xbc12c44ed805e 0x13ee0178ac084b3 0x6821a9c02f06a5) (w 0xbc29d41a18002 0x13ce01784f289fb 0xf96000802f07c9 0x7aa281c02f0c65))) (q (q (w 0x32e20f5c001005e 0x436145078002 0x600086408a17 0x2242289c02f0b95) (w 0xbc2784515805e 0xd3e017834e89e3 0x168a28bc02f12a9 0xbc49d4519805e)) (q (w 0x13be01784ee8a3f 0x1b4a14fc02f053d 0xbc4bf4525805e 0x14ee01787dc8a53) (w 0x23ba004c02f0011 0xbc1c0453d805e 0x131601784c48703 0x77229fc02f1259)))))))) (q (q (q (q (q (q (q (w 0xbc11241dd805e 0x89e0178226844b 0xa16ec02f05b9 0x8dc08e4003805e) (w 0x47605783cc805f 0xff411f861103e5 0x9c1e6c79300ce 0xb722a2c793049a)) (q (w 0x1cfc073887d0abe 0x78c24588650a82 0x250410584b90df2 0xbd4013806707fa) (w 0x9342a2807107aa 0x58431087931056 0x97c4e9823f0c22 0x153605488b68a8b))) (q (q (w 0x16222a8c0b50955 0x2e141dc811904d2 0xf341fd85ad05ca 0x31412682e1107a) (w 0xa045b0871d0522 0x9c04080df122a 0x1c419283591016 0x109c212801f0aa2)) (q (w 0x22dc3c983970842 0x151205ac0b51086 0x1c7404183410082 0x2044c88ab306b2) (w 0x2d41cb8085015e 0x219439f40418aa2 0x20e38e80e70d46 0x114c01380af026d)))) (q (q (q (w 0x1c74200883d04ba 0x1882041c4030106 0x2d60be82d702c2 0x564148810317a1) (w 0x1c743c9824d0992 0x93405a80670233 0x2d638e85730f26 0x20c020805d0ca9)) (q (w 0x16d400140b5816a 0x222c05e80d700ce 0x6fa05ac0b506c6 0x1cfa09bc0670386) (w 0x19fc02e40eb81d6 0x10404180b505f2 0xf2c3308ce48107 0x13ac16940b59016))) (q (q (w 0xc7441f842d0172 0xc2b7802f0b5a 0x12dc24583371066 0x24144e983fd0972) (w 0xd2409a825f00ce 0x20ac179879301ae 0xd8c4458303017a 0x202c02087fb1036)) (q (w 0x2f920acc2f5016a 0x20cc139889b10ca 0x1043fd830d056a 0xe4c0ac87d51016) (w 0xf4c04183d506fa 0xef444d827284d3 0x4cc03382911066 0x287416e862b09e2))))) (q (q (q (q (w 0x20f402a823f0f26 0x2e72099c7d50ff6 0xcb441982d30306 0x2e413989050656) (w 0x15bc1be881b026a 0xbc2d6883f085a 0x9a418883070266 0x1f5405a880b0ff6)) (q (w 0xf4c1be839302b2 0x2e6020808307aa 0x1cfc05480f1018d 0x2d44058041044a) (w 0x1f5405c83d90106 0xc06b80668153 0x2a41b180bd1116 0x1fec05c83d9005e))) (q (q (w 0x20c05a880b0082 0xd8c05e80d68007 0x151c17a8cc4805f 0x85420481e307a2) (w 0x287430589d30e3a 0xf341fe825f049a 0x1c4415802f00ce 0x2f43c980030246)) (q (w 0x1a8a017c88b06c6 0x20405781191422 0x20e01380670006 0x202c0ee80810e39) (w 0x1fec3ac881b0106 0x1e4c00180710082 0xbc3ea802700ce 0x682001c003010a)))) (q (q (q (w 0xd1c4df402f8942 0x20e16288b28083 0xb62054c1c90c91 0x3c04940b5887e) (w 0x3e1d683b30122 0x1e443d58a29106d 0x2a5413040919072 0x72401c81ae8127)) (q (w 0x22cc14884c88073 0x2e613787b3048e 0x16cc4228acf05c1 0x1bfc1d38a111022) (w 0x9403385f7107e 0x1c8c147816702fa 0x22cc03f8291015e 0x7fc05e80b90482))) (q (q (w 0x3940ff891a8173 0x28c49f40b98172 0x39448780c7815e 0x148206bc4530a76) (w 0x30c4093823d0686 0x38404287ef111e 0x125c41c88310162 0x466010804b126e)) (q (w 0x70408c80e507c1 0x70c010804b018e 0xc7c41f40c792da 0x93c20240c7818e) (w 0x1ecc36080d71022 0x1e640518745015e 0x31e4b681c3018e 0xf0a06bc1c308a5)))))) (q (q (q (q (q (w 0x1a9c2ae40938126 0x114c246829510f2 0x19241f0826d04be 0x1d6440d88330c2a) (w 0x4ce24a88408233 0x174447d82cb04ed 0x7bc12f823f0c16 0x5f6308823e82b3)) (q (w 0xf820d0c1eb053d 0x2faa0f5c2a907ca 0x23b43c942258302 0x9ce18c83f684d3) (w 0x1c2210cc2191725 0x27e3d88cef013e 0xa4c14a81470bfd 0xa7e27886150cbe))) (q (q (w 0x852162c13103e5 0x12942e042d38c22 0x7bc0b485350576 0x12b406542d78216) (w 0x5a420340cb87f2 0x8fc2e882790cb2 0xb6626381f284f3 0x7ca169c2d3047d)) (q (w 0xc1c17942e180e2 0xbe61bf811685cb 0x20243d18d33047d 0x1bfc07a8810860f) (w 0xf5404583d6861b 0x1bd407a88068117 0x7040ad81968623 0x342c1b7415b837e)))) (q (q (q (w 0x1a820cbc0e5117e 0x39405881970892 0x3946858028832f 0x29520dcc1970372) (w 0x3940dc89350ea2 0x1b320cbc0b1032e 0x22f452a41b9927e 0x4218fc0e5126a)) (q (w 0x4602b805b02ba 0xbca02bc66b063d 0x12741e98303001e 0x3e1ce808101ca) (w 0x119c1d782eb06dd 0x57607786e680b7 0xa6448483b500b9 0x109c07786fd0dfe))) (q (q (w 0x10202ec15d01ca 0x17464782eb001e 0x16d4244805b08aa 0x3e07285b10836) (w 0x100c05180310195 0xc607284570912 0xdbc040845b1479 0xc4007404181ca)) (q (w 0x3e02b81970082 0x22b2018ccab00cd 0x5400840418102 0xfc24489f117ce) (w 0x106c0168010802b 0x1041d3801507fe 0x3c072803f0b62 0x1462007c19700ae))))) (q (q (q (q (w 0x2ba2008c6cd0596 0xa4468c40158a96 0x297c038853b0472 0x39400780dd010a) (w 0x3740428a5f049a 0x740408c8f01ca 0x284406f80dd139a 0x9c03380e5015e)) (q (w 0xc7c013c5b7001e 0xb4330869e805b 0x9da007c00f004e 0x17042768169045a) (w 0x924165845d05b6 0x9e2fe82cf0496 0x111407683a70e79 0x1c1a1402d88ee))) (q (q (w 0x74c0334005800a 0x15e12384c88083 0x14c202dc2990281 0x4c4586821503c6) (w 0x32e14c82ee80bb 0x6140dd85910991 0x49c0f940ed84ba 0xc04318800082bb)) (q (w 0x61454a8aad0626 0x191c159400184c2 0xd4421b837500c6 0x65e12f818511e6) (w 0x5c20e9c373100d 0x1f8c0e741718592 0xbae11b87b28567 0x4d44be826911fd)))) (q (q (q (w 0x19240b884e284d3 0x4d446d81610c42 0x42c08481b285df 0xc0e1c284588603) (w 0x169a0adc15b1725 0x163c004431384ce 0xc7e0e280648013 0xa8624982a10cf5)) (q (w 0x208a0dec1bd00cd 0x8640ad43259926 0x97410f415b827a 0x91c49f84c88433) (w 0xa7a10fc27f0b5e 0xa9c1b0429f83de 0x211414c863c865b 0x7645a343378f2e))) (q (q (w 0xd06445804283b3 0x1f643c18a290fb5 0x8d43d943478f3a 0x25a21acc7b111ae) (w 0x14a21b0c7a31a72 0x132c1b68127006a 0xeb614c84c88727 0xd021d7c88b1a71)) (q (w 0x16c411343b387be 0x56e0ad80668773 0x17241dec3eb09b9 0xed212ac37104aa) (w 0x1ecc395893f087e 0x192430a879887af 0xfae30a87b087cb 0x1adc1f782a30659))))))) (q (q (w 0x1d2c0b083590992 0x1ec43d9854b11ae 0x1dfc3d185af07d6 0xfae1238452865b) (w 0x110c33882b10861 0xe5409942b1892a 0xfde110883c87df 0xa7a1fcc46b09b9)) (w 0xa7e3cc875f104e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2332729674414680884921992781348896),(1,131955825270898),(2,517972787932028935),(4,421967084667289578646179748031015021772834),(6,126456119107681),(7,1761313),(8,4243016879569996300310),(9,6936786507619185672344),(10,14020088512500852424763),(17,1277980),(19,589421233734336549391709442841101262397458),(20,123155504037921),(21,1121499123834839191),(22,128649974784033),(23,472926894779105337),(24,132502560841774),(25,1117019163707261025),(27,129208119681138),(28,1360130521329647633),(32,132503030833198),(33,1753174),(36,124252666609715),(40,623996741871657931576532607090),(41,1058472921126355058),(42,1117024664419754081),(43,12415631392),(44,1612415116274950179),(45,562982392705581081),(46,7261870192064704909931283600498710),(49,846853145309220565352855535686),(50,8782565638935489725668479102959648),(51,1425454),(54,544757697290793402271590973580),(55,6369290704535133238451958136061979),(58,11745362077),(59,39881525640050199297348478489468461088),(65,120409141239991),(69,981902929555538035),(70,113652235457531251960594505),(71,41875225637054517871645300465569751072),(72,792357796619918102712984354848),(73,48384350765078),(74,247614305093061503704348508178),(79,5030498141343689653481935330533408),(84,562982392168710161),(85,454635022720153215127120197213664087130129),(86,129207784546347),(90,37783211944464415287672861),(92,1135009922716500082),(93,1540279456911474758),(94,102816619053134),(95,8855491093354860904462),(96,940939013525403961419945697309),(97,102265117949968),(99,138550210420860),(100,1080966175619743776),(101,37783396492985339040170016),(102,32989308665882),(103,517964540790104090),(104,118211393020046),(105,74962256293718162515812518),(106,9187464955233519714418),(107,11878727712),(108,1837526379173314600),(116,106394327572168925619912856),(117,131951864586257),(118,4612231007314519523353),(120,842273745968218226),(136,134152364900435),(137,16980066362),(138,129361814882669232803545114),(139,14905419600110310195234),(140,594281945260645027912400371744),(142,1532079),(144,68312352552513622515048562),(145,14161666199),(146,12081004712),(149,12987588814961758109788),(150,13208413748962376736809),(153,8671010161618616500338),(154,416),(155,91268994965550),(159,1058445980138340519),(160,32989040082969),(161,129208052793519),(164,411078048925822023393198867443441444667426),(165,16107970684),(169,235859405758615),(172,4243016879570600337430),(173,1040432129304018990),(174,1396207697464320022),(175,9298276029016866521177),(176,413),(177,932329795529916561),(178,136355549880457),(184,6368961373795883984928796530057262),(185,123707676123293),(190,311),(191,62476170258210127769589112657001414690),(194,53332488683552),(196,118209782366265),(197,6752183903911110189082),(199,386577386038335460941741772061737450971162),(201,13892968608),(202,93696215596118192817561625),(203,20771499876451454433562322909824335904),(205,1058470170803470504),(206,1135011022429913265),(207,138554237534383),(208,20605366676720917908702815054700265506),(214,1360113478899417126),(215,1360113478899417102),(216,1360113478899384334),(217,1360112928808026126),(218,98967926202513),(219,9150666024535729119280),(220,76169189527141825707958298),(221,66528238829624),(222,96768432914478),(231,175925887369248),(232,11745337494),(233,69521499201580148003037206),(234,8855446079908441612441),(235,37480722140563735369343010),(236,1085494516071653521),(237,1058472920723611762),(238,2028481148238765635688335702958102),(239,131953543487662),(245,37782621648639761320222746),(249,1396146674501730326),(250,282280555164959807612756787240),(251,2312442300355490579888528234397714),(253,76171477279255116050219122),(254,102816485367922),(255,102816619585650),(257,139102919409821),(258,175925887434784),(259,32947139636544433371283490),(260,123705595445390),(261,1396146674501828646),(264,1585320401323098144),(265,11807051246232075108384),(266,1396146124410372118),(268,1441218405171699737),(269,9150666051479267647654),(270,100615582785678),(271,596756921264649087705716506656),(272,12987052816778924843040),(273,7969808679346279465096),(274,129758144454831),(275,96723363845208145057464352),(279,68722698223645),(280,264949393471234821048244518918),(281,4464634531777025081376),(282,563016481593032760),(283,563003285842886688),(284,30790016974870),(285,544983387359035417),(287,432),(298,479138343840596640478122039811007288967193),(300,25841274978329),(303,420),(304,428),(308,594281949503914164043688362099),(309,136351858475181),(310,424),(313,36271464338121268625244184),(315,1414163272303001642),(316,247606143921333798935885725702),(317,96217804783761),(318,517946396431958042),(319,8892371076209278574706),(320,120409141239978),(321,12765583798203610259485),(322,10335035415),(323,222653386473478),(334,14020088509751536082989),(335,435612942355255766498880383356757734588432),(336,4206335084794386464774),(338,1824012830304206920),(342,9150593986729276547159),(344,41875712499088807383029146213448073330),(345,2268332864237751696078384669001728166583506698423408803872),(346,129208119640178),(348,1837523629186318408),(349,213857293451270),(350,216056316706822),(351,11585118260682304167978),(352,6369300612288459218998474782474287),(353,463901001343385614),(354,11437445227251558113302),(355,103371717906723774963310614),(360,9150666024530091565088),(361,30239925518358),(362,36272091640008665385730100),(363,503637012683250568798615480422418822086662),(364,6288116497256650051988519800659990),(365,14351922699557398528015),(366,74962256289203565623631904),(367,4243215057748501389391),(368,1396198901371297830),(370,1040449725651321031),(372,1441220608355901472),(373,76169189261416255499747360),(375,309519770349819125342000234528),(376,856729468851422489244722987090),(377,14228750536),(380,2535548817784198423388617124937762),(383,1695904),(384,166029410197518),(385,37783396492986990186684445),(386,118209245290641),(387,70730425426523139070091278),(389,299613227610234533879222730786),(390,1135030261064368161),(391,824257699667894444),(392,1035951069262037025),(393,1121523313090617497),(394,571996609764109550677930729494),(399,71946777714159531832676183560560132128),(400,9298167939325395959904),(401,1558361475721682970),(402,206724829847640),(403,10537320593),(404,563003285641232413),(406,5030634336511258725364434379161632),(408,129207784177818),(410,981870487184031777),(411,777502516148259315945191202842),(414,571996610391591634844800704626),(415,129207784661199),(416,15503843414),(417,517972787932479526),(419,792357796619792001923417751584),(421,199018786078797),(422,1630361895557636173),(423,4612231017210392829981),(425,96723215838844014482128951),(426,132503365976118),(427,32947139713105627036581922),(428,76171477058551791911370810),(429,1558296054712647754),(430,63779392733266),(432,7140022266452615480466820164960288),(435,1504245711217672206),(436,123706803437713),(439,85772108693537),(441,463919145969901590),(444,91282754466637057448337422),(447,14942425704640249831496),(448,517967839459205205),(449,131953878859837),(451,123707340308633),(453,14698094737),(454,1085463728604979342),(455,12470512453668838203410),(457,747785607533313106172325617711),(458,120410819158130),(459,120410953375858),(461,9298140883638609731611),(462,119311441690777),(463,1540279456911376406),(467,1286289),(469,9150310206077152124956),(470,68723436617760),(471,74961924220789191112073274),(472,67706708771828323725033504),(473,1040445321497026649),(474,563016481593065532),(475,1058472920589369458),(476,96723216235218512024879136),(477,7140032177226632345236223594078240),(478,8276094665860160089348510792810521),(481,1540279456911474710),(482,1558295504352788506),(483,1441218407722090521),(484,409871001766641678),(485,131956428996641),(486,8855473083362115518486),(491,76169189527145128001282106),(496,4026925088),(498,9297978734806208741408),(501,12415533088),(502,1135030265225281660),(503,71032915284526946693070962),(504,11745337497),(506,16644841592),(507,106394622792065170369339424),(508,8276094665860160089352909041008672),(509,136903762043084),(510,1080990366620311591),(515,30225322453892447099748358),(517,1117015867454570701),(518,517972787932512298),(520,118209782194321),(521,26391433527334),(522,563013731606028348),(523,15052993577442286829597),(524,517249968935729370497337877436156592119842),(526,7600743172038122463310),(527,981863890114265121),(537,8338910223695510675570),(538,123155503652897),(547,9298239943588354654264),(549,66527433523256),(550,563003285641101341),(551,1310870),(552,11806479189566281744401),(553,3758489632),(558,8782530964222715566986650928168974),(560,96722330548270654896406560),(561,1441218403963764753),(562,131956429406365),(565,15052993577442018517068),(566,7140032177226189398194071995605024),(567,986405979695562867),(568,3874275651231588646946),(569,120960977158294),(570,58830449360938),(572,118207768830094),(573,15772434541),(574,13318999609771288756258),(575,66194370657973198062354454),(576,76169927396920719559032864),(577,1080977169930641423),(578,63779392602162),(579,65894057930196371574030368),(583,194620672491619),(584,194621209362531),(585,194621209395299),(586,129208120270962),(587,15705358563),(588,15436898419),(589,15705333875),(595,842273747646120104),(596,9150666008039900545056),(597,986406526230118514),(600,139100771770536),(607,1008885487811043375),(609,1080959577744703520),(610,11437526309087280939033),(611,8486511180284925698087),(612,4026990624),(615,11437373171306787553299),(617,1621353597059530792),(618,1621361843598065704),(619,132503634182202),(622,1010265462141132823407404638240),(623,1085496717511073962),(624,76171182131347190535766170),(625,1441220604195176480),(626,623996741465770981068261556284),(627,74961665795205130460020768),(630,7870322672225898957079418149060642),(631,67707889516590669651984416),(632,1441218405239021600),(633,4612167936026800947247),(637,1080959577744670752),(638,554661820739554943553971159065),(640,1080990368231252039),(641,2176927492972508094490),(643,309515236545922659105659748386),(645,6368924221690545846916723656425478),(646,120410953146482),(648,129207314800815),(649,1012672735531866478068896120864),(650,4612231017210728374301),(651,47834259308566),(654,76473598062703732787036274),(655,52895744001403356337938458),(656,1017933376915914866),(657,1135039063399170220),(658,7748434218219788238904),(659,931043344219167655751412285492),(660,11142315338119445266446),(661,1666451723256750181),(662,130872972157180921396854798),(663,3383355),(667,1121499123901980838),(669,4026990640),(670,614085967375191324306421792800),(671,792356586808438597562869219360),(672,134155586650226),(673,134154512908402),(678,842273747042017394),(684,13724918087124272185396),(685,13724936101522781667380),(688,136905641074802),(689,136905640812658),(690,8671010163818981802098),(692,5111746643766496111482519551737903),(693,15772385499),(697,118210050842738),(699,12618117929805699014681),(706,990463861641951598581708652594),(707,68723436568618),(713,1085496716369961130),(719,1085496717980688557),(722,53330005327897),(724,66524480462880),(725,32438814507037),(734,1794255),(736,14315123789751604543522),(740,15089887040847405711394),(742,916151799441142539984130727986),(743,2810167),(744,3547451),(747,4243233054552609906714),(748,3186971),(751,131953610391609),(752,3514653),(754,14499591230488700059682),(755,14647165183078376472610),(756,14794739135668052885538),(757,11585037196439035723823),(758,3187043),(759,1058472919582457970),(762,8560329705972183711912),(763,2914855805465093472273),(765,824254950284402785),(766,3547439),(768,27808651491857247890653213),(769,96218006110353),(771,3383607),(772,11142297321521979711530),(773,3449143),(776,3547447),(778,66524144861216),(780,1008919578443644982),(781,481918149437308975),(782,931007081019835655304376189044),(783,8523413693231168676015),(785,563012631691485213),(789,3547457),(794,3252585),(795,15772016806),(797,1116978479159509025),(799,1053955572166901857),(802,3514703),(804,68723436552224),(805,3318099),(808,463901001410535438),(812,32989308600346),(813,9150593952648576835612),(814,1441220604195176496),(815,1396182408629731366),(817,3514715),(823,123155503128600),(826,1441184320109936669),(827,32438747373585),(832,7302553858654304739508496906911782),(836,6369444173129812637842476311650351),(838,3416427),(839,1008892086827352125),(840,871584748658467005220858331168),(842,60452784991333714511380620),(843,1080963976328306711),(844,846825948315481241548315213846),(846,123707340300430),(847,123155839647777),(849,131951597060129),(850,13651153631026661179442),(851,3449203),(852,108816532174561988472799270),(854,14429692057),(858,108205650081569638412247110),(861,16617195862012337906097615151594356742),(864,53330273763357),(867,56826525286097205461726660409856114694),(869,14698274976),(870,517946946456313882),(872,10738581531),(874,139100771729565),(875,846820508149126327687409426454),(876,11476926618),(877,15089999657227509891106),(893,8264825939997686505495),(899,136351656902713),(911,1017933926604423282),(914,9298276030116244635762),(915,1058448729051447410),(920,1121511768218574962),(925,1135033560404377661),(928,1058473471284658290),(934,12987070831177165439005),(947,31738066224962816346259490),(951,8338914727845095194738),(956,8486340044054076768371),(962,87971265175567),(967,846820506821127387566534443087),(970,837770147146154099),(975,8265105217604838694970),(996,68726725247035),(1000,71032952232058840738758770),(1001,8634112177563386011744),(1008,8338910223695779127410),(1010,11806479223651947511833),(1011,8634040080387332194393),(1019,15100780694),(1020,9298212975316300472413),(1022,1135039055613829235),(1039,1099002566443196530),(1040,842274297670320242),(1046,309521584070576447957808676896),(1050,30789479956497),(1053,1098993770350174322),(1056,1017928976990388338),(1057,120410953048178),(1059,846820507706404471567714803734),(1061,702640715096104976),(1062,542278793642921171429886263318),(1063,9150621011629736509529),(1065,1117024664016846937),(1068,1121520564311597170),(1073,86321998774417),(1077,139103993290909),(1080,986405978688839795),(1081,1540340479873966102),(1082,72538648572195291275821096),(1083,96723215973965194959642656),(1084,3481959),(1085,15772115122),(1086,96723363809133159824875552),(1087,129207314800711),(1089,127008023109834),(1090,129207784521915),(1093,15503909071),(1095,1695899),(1098,8265105228602035347534),(1099,120407060586646),(1101,1080983767806124125),(1102,131951864815675),(1103,13892698183),(1104,932347382212280336),(1105,8486484176836486152307),(1106,36574286124867380379582496),(1110,123705125642382),(1111,118209782169742),(1113,103366643867762),(1115,842273747041992818),(1121,16107413520),(1122,113811198836890),(1123,31738066224962816346284066),(1124,1139547055636545569),(1125,1441184870067208224),(1126,3514721),(1127,1058473471284396146),(1128,3481935),(1129,846779546565034098),(1130,1058448728984338547),(1131,1116994974383554617),(1134,1008908581581832225),(1135,12765664862997775466522),(1136,842273197286178931),(1138,1630427866859126826),(1140,123154899664974),(1141,1116992773615460380),(1145,3449175),(1147,3088727),(1148,9150404799263056519191),(1149,11437499272096421175318),(1150,9298276029017134923869),(1152,9150404798711757217846),(1155,1117015865104793657),(1156,13892845725),(1157,113811266068650),(1159,11745362074),(1161,113811266068653),(1162,120409074057386),(1163,12617998514),(1164,1116971880478548015),(1166,103367400792108542871592982),(1169,8265123215508995792923),(1170,11745312918),(1173,113811198787734),(1177,9150566931048664883227),(1178,123155772538913),(1179,1040432130981970062),(1180,1040443126635159694),(1183,138550948626493),(1184,30789479899153),(1187,544961395582771217),(1188,8264961083726608728111),(1192,1135030266030686301),(1193,129206173802669),(1197,120410080493651),(1201,9298154412583192723617),(1204,12987070831177367224352),(1205,102816753819802),(1207,11806461172968749006865),(1208,837748702038319162),(1209,75264155630656302309892268),(1210,3652689537967054798854),(1216,76170591763467142023053466),(1217,136349642858551),(1219,102814606041230),(1220,927843787484176442),(1222,2312442300355490579888528234397719),(1223,2312442301262406305528384630046738),(1227,13208332681418425950255),(1228,8523413693780991590574),(1229,15772434587),(1230,1040455773099507878),(1233,15772434575),(1235,9298001285247925452954),(1239,3481963),(1244,1117024664420090039),(1245,15100985398),(1248,129207784562863),(1249,131955220553745),(1251,15772123323),(1254,131951059410991),(1257,3449191),(1259,1139539913509036205),(1261,56829608526831814055728477041100251158),(1264,9298240006267967471788),(1270,13872496542762007986201),(1275,1116994972370288697),(1280,10738679953),(1284,12618009843415447429145),(1285,3506223),(1286,1080987070233772121),(1288,15100756113),(1289,1103503417425625244),(1290,1135026963334570077),(1291,136355548438583),(1294,136355549462585),(1297,1080957378722119729),(1300,11806479223651947700256),(1301,109411734719758510718410799),(1304,101167352135833),(1305,14020088512500852293692),(1306,14765744338),(1308,120409141239986),(1309,7505387856700126030729720984199195),(1313,9298140911124588765262),(1314,123153624793184),(1315,10738581527),(1318,13892788369),(1320,113812004118673),(1321,120407060586638),(1322,123155772473377),(1325,644071375254183978),(1327,1490998),(1330,1085494518957400233),(1333,129207784308911),(1336,481918149437284378),(1337,1558295504352813130),(1338,98410317701146),(1340,13892845713),(1344,12618090910408166268950),(1345,50031738830877),(1347,13892796566),(1348,1117015862554853409),(1351,10335993889),(1353,702645112874147868),(1354,3514711),(1357,8634112156672665083962),(1360,1121523315976364201),(1363,1035941725963935914),(1364,91277847448039477437923375),(1366,12618090910408166268998),(1367,1695894),(1370,129205234262173),(1373,132502896509073),(1375,129207382007965),(1377,15839617250),(1380,1135039051452530730),(1392,1085496717980950733),(1393,2908499),(1408,1441220604195110944),(1410,37782510941183409924735008),(1414,108202661326189092844003375),(1417,113809990828177),(1420,113810192154769),(1422,10738704526),(1428,129208053096635),(1429,127006881923177),(1431,100616052613262),(1433,113810192122001),(1446,14020088505352482938909),(1447,963870386151424142),(1451,14315123789751940145186),(1454,14905419600110645796898),(1461,119861331804371),(1463,123705595478158),(1469,9150566928848098377817),(1470,132506184548448),(1472,123705327009934),(1488,1035927981598662798),(1490,1035946125889749142),(1491,96218408771726),(1495,1058470170803388525),(1501,11437499272096421175334),(1512,12617998496),(1515,963870386554093720),(1520,100615851294873),(1522,131956429406352),(1530,13355929156955920621615),(1537,15053101674829869383732),(1538,1040455772025569327),(1544,1117015867252736089),(1550,11812593830),(1551,9298140877039728304144),(1553,138554572505149),(1557,1135020365459718241),(1561,13892935822),(1562,9150666051479267508390),(1565,100616052621465),(1568,123706803404945),(1571,8634098664021563957402),(1572,846818694760842776950768074774),(1588,123617277286604795088936994),(1592,842273747780321437),(1593,103367622207080622914215958),(1594,1040432681274720431),(1595,1695915),(1601,1121521114201645228),(1607,15100739608),(1612,8265123242997524987979),(1614,118761685925911),(1615,1117024664017354841),(1617,9150620988537844391975),(1635,13872496536165609562167),(1638,1135043453861175351),(1641,111829881506892948957519927),(1647,108203104088588605979025455),(1648,9150639005135377129515),(1649,1080992565912002603),(1655,9150422813660022513722),(1657,9298275989428407902297),(1658,9298275991627162722397),(1661,76171476923427309207920729),(1667,945838393240854617),(1668,1925327),(1669,14698152081),(1670,118209782218897),(1674,14429905056),(1675,9150512881256066572303),(1683,1080947481573531735),(1684,8486466127797655748697),(1686,15772278959),(1692,9150593984536695742522),(1696,129204428857489),(1705,96217536315537),(1712,132503433502889),(1713,10335994001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd415c83e909b9 0xa742e442b986e2 0x764033429d85aa 0xb563b3844a83b3) (w 0xfa63248299063d 0x1eb440d883f19c6 0x70c1f043ff847e 0x10bc14b86008803)) (q (w 0x101602a87968807 0x1016202800d0f25 0x90a204c8a30085 0x143c27a43eb87d6) (w 0x64427a441b82da 0x67c033419182da 0x10866a08066833f 0x322218c5af1079))) (q (q (w 0x2e9221bc71d04ba 0x34b40334397872e 0x11162de879c8887 0x112625284a30b29) (w 0x1156417891d0ffd 0x66a22bc99b09c1 0x12545508859068a 0x205c17788388337)) (q (w 0x116e2c3883088b3 0xb92233c9690ff5 0xb961e983d50722 0xf560938b2b0895) (w 0xb9220ec41d0fb1 0x102c1db439d873a 0xb60168808876f 0x12541f78ae105e5)))) (q (q (q (w 0x128424f84b487df 0xa8608782a08817 0xa6e0f4829b0c35 0xf601e82bd0ba9) (w 0x1e8c3d083af05d5 0x23341108340857b 0x11fc02142eb84c2 0x1e841b087b28683)) (q (w 0xebe091884086c3 0x864628021154d 0xcc20eac1d50951 0xd1423743319336) (w 0x17428b44778162 0x2c3426782a100fa 0x1844274813105f6 0x17612f89d3047e))) (q (q (w 0x12263ec8a430441 0x1cfa24ecd0b17c9 0x1eb43fd883f0182 0x8fc2e882610cc6) (w 0x13ba251c1610d8a 0x124423a44a999de 0xdfc1b282fb0cf2 0xdd41ef8221032e)) (q (w 0x65a256c261119a 0x222c4274197846e 0x10fe21f8b4c896b 0x1a4225bc48f0a71) (w 0x225225cc48119f6 0x1c32047c481011e 0x3042265ca090f1e 0x8042a044b5896a))))) (q (q (q (q (w 0x2ae05586fc89c3 0xa82275c09b019d 0x60403344ef80fa 0x5de0bb80668303) (w 0x19a0dfc1bf00cd 0x4f403341c18382 0x12e0258066827b 0x19a022c04500cd)) (q (w 0x4e4033404f809e 0x5d60ba80668273 0x17d227ac63700cd 0x68c3bc45198346) (w 0x15065d080668a63 0x19a2a2c1a31331 0x24ac0334547983a 0x157649b80668aa3))) (q (q (w 0x19a2afcc4100cd 0x243c033456794d6 0x15e649280668adb 0x19a2bfcd6100cd) (w 0x242c03345818c06 0x16364eb80668b07 0x77a2c7c9c100cd 0xc1403341df8346)) (q (w 0xc3e1878066860b 0x19a2cdcc7500cd 0x68c261459d9aa6 0x13ee0d184fa8987) (w 0x19a19ec1a30679 0x187c03345a1954e 0x169e55d80668b47 0x19a1c6c38d00cd)))) (q (q (q (w 0x1d4033411d823a 0xda61b4806680eb 0x19a13fc27f00cd 0x34c03345bb8bf6) (w 0xfc61f8806681a7 0x19a28fc51f00cd 0x244c03341b5836a 0x50e0a180668b7f)) (q (w 0x19a0e8c1d100cd 0x68c05f45c3974e 0x9ee13d8066817f 0xf32063c0c700cd) (w 0xc4c03341a38346 0x89611280668627 0x19a1e6c51100cd 0x87c03341d583aa))) (q (q (w 0x64e0c98066843f 0x19a288c93900cd 0x1b2c03340218042 0x1716007804280cf) (w 0x2c322e3c87f132d 0x3945eb44ef89de 0x742f745cb801e 0x12522e9c34508ee)) (q (w 0xf522eac48b19a6 0xb5c13b43d585ea 0x152408883c28bb7 0x8ec4f6807903c6) (w 0x58435b80430fce 0x44638d8261152a 0x6fa1e1c499067d 0x197c0938131009e)))))) (q (q (q (q (q (w 0x185441586110386 0x17be3d681ef047e 0x142419588df0ff5 0x2a3c04d827d02ce) (w 0x98411c866300e2 0x7bc2e2824f0932 0xf0c2f787ad0933 0x114c09381368787)) (q (w 0x4de11f86111776 0x260c284c0f91211 0x20f22f7c04f026e 0x1145f243c38786) (w 0x8ac16e81370be3 0x3c23b45f3849e 0x12642f945f58be6 0x20f41e187ad0bea))) (q (q (w 0x8ac0a143c38b5e 0x17ce07d8a468933 0x13ec06481a3008e 0x8a2fac24f0456) (w 0x8ac16e45f9852e 0x13ba2fdc4991a12 0xff43ea81a3099e 0x97c30889d31056)) (q (w 0x93c11587ad047e 0x342424c85fb0b8a 0x2c321e1c4e90786 0x18444e984cf0542) (w 0x20f2150c23f04be 0x160a1e1c5af0786 0x1542277c1670386 0x49c0f980710146)))) (q (q (q (w 0x70c308893f037e 0xf0c30a823f0992 0x265a0dfc04f049e 0xbd433d85fb8926) (w 0xa4c1b685c91776 0x7140e3861113a6 0x8fc12f84c9008e 0x20d409886ff0c2a)) (q (w 0x1ecc3af88271062 0xe9c49f45ff849e 0x20d437384c90c03 0x13a40df85ff075a) (w 0x30a0dfc24f0786 0x24fc15c8513039a 0x18540b084c90cd2 0x1d2c3d287b30f3a))) (q (q (w 0xddc14f41cd849e 0x18440b086210456 0xe9c615429f847e 0x6fc12784c9127e) (w 0xe9c37a45138786 0x93c1d685128bff 0x6fe1e181bf039a 0x20420e6c3a70dfd)) (q (w 0x93c0df87a3075a 0x296c06d41bf8786 0x9e206dc09b04ea 0x1f406d850304e2) (w 0x134432f81f300e2 0x4c411f844b0c22 0x3943d988271062 0x14ea13ac24f0b8a))))) (q (q (q (q (w 0x1840fb82a7038a 0x13442ab865f03e6 0x112c11a81bb0c22 0x1e943d48131047e) (w 0x9e211ac24f0e96 0x1c403e80db81b6 0x1844098865f03e6 0x93c29d81c7047e)) (q (w 0x9e43ab847084f3 0x14ec2508557038a 0x93c1ef844b0376 0x9d411a83ad8532) (w 0x17141ef80e50786 0x50e11581bf0286 0x1ec1d18ae3071d 0xe7c05d857d0926))) (q (q (w 0x21e454a86b7161a 0x8d6306860f0c0e 0x204414c82790931 0x50c3d18803100e) (w 0xf0c0df80e50b8a 0x72c1bd82f88287 0x294a0dfc649030a 0x1d0c3ff86fd008a)) (q (w 0x1d742268237037e 0x1a043ec41bf9046 0x1c44ba81630016 0x1b3410a809b00be) (w 0x1a14354849303de 0x13b40e285ed0bca 0x192443b824b0492 0x208c3ae822b0992)))) (q (q (q (w 0x17f40b086210532 0x97c4e9823f0c22 0x1f40e380da85f3 0x7cc29d820b00e2) (w 0x1f6206dc23f0c22 0x133c06d80271a12 0xd4c17c80e50b8a 0x8fc31086110ba2)) (q (w 0xa6424c8ca302c2 0x1d744118845105e 0xf0c0a187b1101e 0x16c4013c4e90456) (w 0x126024820a8287 0x188411385b7004d 0xbe60a1822b02c2 0x20c21c7c0e500cd))) (q (q (w 0x23ec09883c10d4a 0x111c3d68bbb03de 0x97c353823f0c22 0x14ec13881ac8783) (w 0x82c2fe89cd0f5a 0x6b611f86110262 0x1f52138c0471159 0x6b413887ad0542)) (q (w 0x4c40f9807100fa 0xf0411f8611004e 0x50c24c84e9049e 0x16dc41582f90b8a) (w 0x9c2db883d004e 0x14d20a1c5ad004f 0x20fa0d6c4a5093e 0x97c35381ad05de))))))) (q (q (q (q (q (q (w 0x7bc0a184e904e3 0x26c0b142a18f5a 0x130c366871d00e2 0xff414c805b042a) (w 0x7bc0a1822b107e 0x58e11f86110f5a 0x1f2421f842d0141 0x9242ec820700be)) (q (w 0xdc436681c5038e 0x192427184ed042a 0x1d641fe87d50532 0x1a9c0d68163107e) (w 0x188436285fd0c22 0x58411f825f03de 0x8ac150880b0f5a 0x2eba050c14309d2))) (q (q (w 0x28c13d41638656 0x237407a86e70543 0x26c28f42f98f46 0x19ec1c484b68783) (w 0xaee2e485c10576 0x92c1248131025e 0x26c1428239042a 0x161c366810b02d2)) (q (w 0x7bc0d6883f0532 0x97c30886a70f5a 0x2842e28499047e 0x9c2da814309d2) (w 0x122c2e3882a8143 0x126412f89d3067e 0x10c04080d4867f 0x20ac3ea871d00ba)))) (q (q (q (w 0x50c19f883f00b6 0x9c24c87ad0142 0xe9418c841881ab 0x1fec20a8237085a) (w 0x192427187591036 0x1b14310883f0532 0x81c3e4433f82c2 0x1eb406a833e8787)) (q (w 0x16d40a184991016 0x1743ed40d5804e 0x1c2fd433f9062 0x42c276803d0bda) (w 0x36c16786090ca2 0x17140728131099e 0x274c11f86110bfa 0x1714274805d04be))) (q (q (w 0xa6422480f51056 0x1f32003c1610d8a 0xcfc003880700ba 0x50c24c8d090f5a) (w 0x16d406a85c50142 0x1e01385b3004e 0x10a013c0ff0b4d 0x2c343ce405d80fa)) (q (w 0xf7c00040a18f52 0x5c436088ea81ab 0x14ac2f781370a7e 0x97c31085d10d4e) (w 0x8ac2748161047e 0x222c3d683cd009e 0x4da0a1cbe5000e 0x1eb40a18045142e))))) (q (q (q (q (w 0x50e07e8074826f 0x50c49f8a170991 0x2209bc1370b62 0xa5414981470212) (w 0x184426484531776 0x97c35381ad047e 0x1d74159400983de 0x93c125824902e2)) (q (w 0x1a9c0d682ef0012 0x8fc12f86210ba2 0x13d20a3c1ef0a5e 0x8fc308865f024e) (w 0xf042c0417183de 0x3940b88a89008a 0x1d20b8c13705f2 0x17e406642b381ca))) (q (q (w 0x93c11c82850136 0x26c1b4433f83de 0xcfc464863b066e 0x8ac11f85d10566) (w 0x4de3d68171026e 0x10b41bb84450f41 0xe9c37386ad013e 0x9ec4b8409f8f46)) (q (w 0x1e842de80a70f3a 0x27c02188a5085a 0x8ac46b87b10f46 0x24fc05a872a813f) (w 0x16bc3d9854b013e 0x8ac3d187b111ae 0x23341dd409f826e 0x51c04f40b58c52)))) (q (q (q (w 0x27e00384af09d2 0xacc52a80271269 0x4da04fc137013e 0x6da04fc09f0b6e) (w 0x51e4058137939a 0x51c0b8c3a70191 0x20f404f824f0456 0x14bc31083b8828f)) (q (w 0x51e0a387ad0456 0x9f416681ab08b9 0x424547809b019a 0x1c403d8bbb035a) (w 0x97c11c86110d4e 0x6ae0f785c5047e 0x93c0a3809f0f5a 0x1744344865c836f))) (q (q (w 0xace14c862b0c22 0x123c14383890a71 0x170410a85ed025e 0x26c0b48285022e) (w 0x174435380cd04ee 0xb2c12582490c22 0x7bc0d5823f04be 0x6dc3d8875d1046)) (q (w 0x12bc27481470b8a 0x16dc08bc09f000e 0x12bc115832c828f 0x73449f41b7800e) (w 0x16bc2788a2912de 0x6dc2978621013e 0x24cc26f839c839b 0xb5a196c3a70102)))))) (q (q (q (q (q (w 0x17c196848f00ba 0x6942e482150cf6 0x7140e3824902ce 0x138c2c386fd06a6) (w 0xcdc22882991602 0x1d7440785af108a 0x174435381ad039a 0x8fc12f86210c22)) (q (w 0x8ac0db81ef0a5e 0x27c00384af09d2 0x16bc08b405d822e 0x1760a3805c834b) (w 0x3c69c85af06b1 0x1f40978214828f 0x73612781aa836f 0x924196c1690575))) (q (q (w 0x21140d585870496 0x6dc0d681cd0eba 0x8fc12f86110d4e 0x6940f785c509d2) (w 0x1c257822b028e 0x16dc02e8117013e 0x214c18a405d822e 0x2040998707079e)) (q (w 0x125411582b500e2 0x21a04fc00700ba 0xcc40f0857901fe 0x4e4092813f1336) (w 0x12542d7858d01a6 0x1c840e185a481a7 0x2042b3809f148a 0x16c42d780d3056a)))) (q (q (q (w 0x1741158007092a 0xcf415a409f8b16 0xbd460240d3892a 0xb5208bc071073e) (w 0x1d6464f81c50526 0x4e612786150992 0x4e464f831b0895 0x16bc2578139849e)) (q (w 0x1c02e809f01a6 0x16c421881130456 0x4fe24a819e8227 0x34c25781390f59) (w 0x1c02e822b027e 0x7ea09cc83d0226 0x136428c811b0402 0x51e09f849507de))) (q (q (w 0x20443af8471198d 0x7141b082990526 0x185433486b70992 0x10c2578161049e) (w 0x4e40a3813f01a6 0x44c115800700ba 0xf741ed8418833f 0x8dc32484c90d8a)) (q (w 0x21140d2c29902c2 0x1ec43ae8823101e 0x51c0cf87ff11fa 0x4fc06980430272) (w 0x8ac003805d0226 0x51c158856a8273 0x34c09c819f80a6 0x8ac0038113027e))))) (q (q (q (q (w 0x1844024411380ba 0x233a024c23f0376 0x1242258127099a 0x55c28c4049892a) (w 0x4e624a8165119e 0x88c13581550249 0x173c0f94155812e 0x49c0aa8071022e)) (q (w 0x23dc08b41578456 0x86c2668097198e 0xf7c3378157119e 0x1714072849501e6) (w 0x25e127822b0272 0x4cc60281530c1d 0x49c0aa807103e6 0x16bc09c811301ca))) (q (q (w 0x1c02e809f092a 0x147427041178456 0x45c61a811b1586 0x1c02e84950b5e) (w 0x304402441178456 0x3c1db824f022e 0x54e02e80070226 0x1ac099886b0731)) (q (w 0x19bc08b82470132 0x54c40788c901e6 0x44c00780e5076e 0x17404f85af0272) (w 0x1ae2d8822b000e 0x3c1db80971015 0x174035813f0226 0x12204bc83d000e)))) (q (q (q (w 0x15ea04cc5c507be 0x18d42f384d30aae 0x7140e380f70bc6 0x188c29d86b70392) (w 0xf9c1f1829902c2 0x1d4c3d184af0b8a 0x20443f880491006 0x44c09f824f0132)) (q (w 0x1c02e8097028e 0x1f22024c06b0456 0x1ec442288fd08f6 0x8ac04b81470092) (w 0x1ac003805d092a 0x44c007806b033e 0x126003822b00ba 0x12202ec8c30191))) (q (q (w 0x16cc4f0406b8b5a 0x115a04bc04900d6 0x1ac04b8ae10676 0x14e404d895a812f) (w 0x97c35381ef04fa 0x162425d83d08133 0x14e4123854906fa 0x122c0f788fb0a6a)) (q (w 0x97c353823f0c22 0x1c404b87ad013f 0x1c02483fb05ca 0x59c27f809881ef) (w 0x71c16b40998916 0x20fc2a98b010b0e 0x18440db81610c42 0x14e41c48535047e)))))))) (q (q (q (q (q (q (q (w 0x44e12f86a703de 0xb2c124824b0bb5 0x1a9c11f85d10356 0xe2408981ef04be) (w 0x1eb40f781b70a72 0x97c30886a7044a 0x25c245806b047e 0x1ac29180f70086)) (q (w 0x1eb207bc0490b66 0xcec04b85050132 0x2c4211409781ee 0xcec04b835f0133) (w 0x25e02485b301ee 0xdf41fd8c9d013d 0x1a9c0f7848b0a72 0xbbc400409f84be))) (q (q (w 0x14e404f8043070a 0x1ac00384e90916 0x7bc12f86a7035a 0x1eb403589e10092) (w 0xe9c19a409f812e 0x2b0c2ea87f1083e 0x97c35385c5000e 0xbe40358523012e)) (q (w 0x7bc138409f813e 0x1ac27487ad01ef 0x9ec04d80cc8227 0x1fc419a8299083e) (w 0x31c2c041179002 0x161a063c0e5061a 0x45c2ea80c7015a 0x7bc2e2825f0d4e)))) (q (q (q (w 0x1c04f811305f2 0x130a04fc09700d6 0x2b614c873f074e 0x92c13b810b0659) (w 0x6b40d582cb0492 0x18442e886a7036e 0x7bc2e2823f04be 0x71c12483c28273)) (q (w 0xacc216875902d2 0x20fc1b885870c92 0x1eb40f787d50ff6 0x8fc03584e91016) (w 0x4e43d641479a12 0x13a404f81470273 0x16cc04b8007095e 0x13a407b40978092))) (q (q (w 0x130c1c5871c813f 0x20fc14c809f00b6 0x44a04fc06b0f5a 0x1242d9809f028e) (w 0x9dc08582ba813f 0x92412581b7035a 0x18442e886a70596 0xe3c11f825f0356)) (q (w 0x1eb40f785c509d2 0x27c04b8187095e 0x3de02485b3000e 0x16641ad85d502c5) (w 0x1a9c14c842d070a 0x31c08b86c50cc6 0x17140b0826104be 0x1d419040c783de))))) (q (q (q (q (w 0x1c0bb82f9018e 0x27c072809700d6 0x12bc274813901ee 0x1242d9809f000e) (w 0x163a035c0490b6a 0x10b40d24097892a 0xa6422487590ff6 0x1eb40b086c5107e)) (q (w 0x25c06980431016 0x1c02485ad0b7a 0x4fa04bc06b0456 0x1ac00380490b5a) (w 0x9242e483f8813f 0x11243ac81c5038e 0xdc414c864909c6 0x1b143d687d5107e))) (q (q (w 0x202c0b086210cd2 0x25c04f80d30086 0x1c024806b0b5a 0x25e02485b50456) (w 0xe6408f82ed13c1 0x27e09985210402 0x12542d6834508ad 0x31c24a809e818f)) (q (w 0x1242d68097001e 0x16cc035822b000e 0x30cc2d040078092 0x10a024c22b009e) (w 0x21d2035c1d507ee 0x4b42a783750322 0xd3441e81190faa 0x274c0b0866900d6)))) (q (q (q (w 0x14e41d181350d1a 0x1a9c415848d0a6a 0x20cc40581ef04be 0x1eb400380490b5a) (w 0x26c05381b880d7 0x21d418c84dc812f 0x92412585c90746 0x6441b885390a6a)) (q (w 0x4643ea848d09c6 0x18843ac882b107e 0x4d434681610cd2 0x116412f86a7035a) (w 0x1c03581ef0b7a 0x128a04fc80b0f5a 0x27c024845908ca 0x1263d6800700d6))) (q (q (w 0x37c04d80710021 0x17c4008c0e501c2 0x12407282f90042 0x1262d880218456) (w 0x1b32035c5b5044d 0x58431084f100de 0x7bc003823f0ba2 0x8ac024806a80df)) (q (w 0x1ae01081610c42 0x287447d80970509 0x1eb411f86110456 0x842da806b0092) (w 0x3c11582688043 0x86003806b0042 0x8c42f481f10b09 0x1ae00388328093)))))) (q (q (q (q (q (w 0x4c455482c91775 0x20ac04bc1ef0c36 0x18442fe87ad00d6 0x116a010c021047e) (w 0x1ae0f7816f012e 0x260c14b83f10e85 0x12bc004824f00de 0x843d685ad0013)) (q (w 0x25e2d882f88043 0x25c008c04b0021 0x59c0de40218042 0x19242c3804b0386) (w 0x1eb40f78021107e 0x25e00882f88043 0x463d680110041 0x20f430a83a71399))) (q (q (w 0x8ac16882970e7e 0x863d680110b5a 0x84419816f1591 0x1c00887ad03de) (w 0x56404d82848043 0x1eb44198ce30bae 0x4601080070022 0x170a010c3a50ab1)) (q (w 0x11404fc07102ba 0x1542063c55f06d2 0x8ac0278541075e 0x21d2069c007092e) (w 0x10a437c837508c6 0xe9c3fd87d50856 0x443b780d303aa 0x2874064880b092e)))) (q (q (q (w 0xa4c30a818d0456 0x584310883d09e2 0xc2a069c7ad000e 0x6ec07bc3510752) (w 0x10c64f8221198e 0x13c40c6829301a6 0x202c41e8a1d0c2a 0x1eb411587591056)) (q (w 0x58435b86690c42 0x20f42fa82dc81a7 0xf2a069c22b01a6 0x34c085c0e500ea) (w 0x9e41668aa88227 0x44c40d882b107a 0x34c07285c5005a 0x1c3d6823f0bfa))) (q (q (w 0x151c038815c81a7 0x32430881c303a2 0x287441e823f0c2a 0x20d402e41138456) (w 0x1761158a1d0226 0x2ea089c07b05b5 0x14943b3837d05ee 0x7142f581e303ca)) (q (w 0x174422585c5059a 0x44c11c40bb847e 0xa4c14a84070b82 0x104c29d803b0252) (w 0x24243ea80bb017e 0x1d45058ce3152a 0xf2c41e8a1d193e 0x171401687591036))))) (q (q (q (q (w 0x1c02e80e5001e 0x8ac06984af0f5a 0x2ee2d6803b8022 0x12c070809f01bd) (w 0x2ec41f409f81ca 0x34e1828be4817f 0x11ac1ee83db0539 0x16f406087fa8227)) (q (w 0x58436285090e7e 0x984331823f0ba2 0x2fc02d871d1066 0x119a060c0070f5a) (w 0x1cfc5f28105093a 0x34c0218113089a 0x1c7406087d506e2 0x92c22487591066))) (q (q (w 0x132433486c50492 0x1c008816100b6 0x2fc14c803b0ade 0x37a008c80b0f5a) (w 0x26c0d9803501fe 0x13242fe871d045a 0x8fc02d858714e2 0x338c27989cd0532)) (q (w 0x2ec3d6883f1066 0x7ca008c0070022 0x142c038803b825e 0x7140e383cb064e) (w 0x13cc22482cf139a 0xb40b780bf0532 0x174430881610d8a 0x1c3d6810b047e)))) (q (q (q (w 0x16e2d880118022 0x242205dc3d50aed 0x16d400840bf81fa 0x31c008405d80ba) (w 0x3aa060c23f0c22 0x30407286f900ea 0x16d402e822b143a 0x39c39f40758022)) (q (w 0x1f401d40c18e3a 0x7140e384070077 0x20cc67184f30b0e 0x8ac50e881b107e) (w 0x16c11f86110f5a 0x1d4003805d0b8a 0x14a2008c0110b6a 0x2d5c0f6822d05b6))) (q (q (w 0x8fc2fe83e10c36 0x2284050405b8492 0x1ea454d80f5132e 0x8c40e2841280bb) (w 0x834030807d03ee 0x6ec268865f03e6 0x1ea469c8cc70262 0x93c3a587a50f46)) (q (w 0x8fc30881610d6e 0x1d623e84d480c3 0xf5a050c5af0021 0x1e8c69c8cef0d5a) (w 0x28411587b106b2 0xa7c2f787da818f 0xa6449f8811108a 0x31e05080c700de))))))) (q (q (q (q (q (q (w 0x1e8c4b780c307ad 0x31c03580a10f62 0x584310822b0122 0x28411f86110bfa) (w 0x30e00885b3000e 0x17143d1805d05f1 0x1c12f89d30186 0x1ac04b80c280bb)) (q (w 0x8fc2fe861100ba 0x1c061802d0142 0x1ae2db801080bb 0x17600885b700b9) (w 0x33bc1d885910375 0x235c278893f07e2 0x584310822b0f62 0x25e3d180a10f66))) (q (q (w 0x30e03580110b66 0x25bc27886010dcd 0x34e05080c78f62 0x7cc15181c71319) (w 0x188410284530416 0x3ae11f861102c2 0x188400885b301a5 0x612061c0c302c2)) (q (w 0x33cc30e844b01ee 0xa5449f829307e2 0x20c4422824f09e2 0x1884115875f1022) (w 0x30c05081610d6e 0x1dbc089804281a7 0x10542cb87ff0876 0x72c2f486af0042)))) (q (q (q (w 0x92c01381bf0dfa 0x1d7440783530492 0x1124514864909c6 0x8ac04880d30532) (w 0x188402e84970022 0x1c05081610d8a 0x1ac00885b30186 0x24fc529872281a7)) (q (w 0xb0c2788195006a 0x8fc3088831108a 0x584310809102de 0x10c06980c30142) (w 0x17400384970ede 0x16f41a340f78456 0x28a4271875d00b6 0x1b1407b82990892))) (q (q (w 0x2840b086210122 0x34c061822b000e 0x1bfc2f9893e81ef 0x25bc278803503e6) (w 0x211409882c3049e 0x5bc11f86111062 0x2840b086210122 0x34c061822b000e)) (q (w 0x21dc1d382c0820b 0x3dc08282991452 0x17440b086210456 0x30c00380a1047e) (w 0x30e00885b301a6 0x17417c80610f61 0x1c01685c5001e 0x9c544405d8186))))) (q (q (q (q (w 0x4404f824f1306 0x30c11f861100c3 0x21140af8274813f 0x36a069c00f0142) (w 0x36e2e280e50262 0x36c40383ad105d 0xa6422484f3059e 0x1b1402e809f01a6)) (q (w 0xb42e280e502c2 0x442d980c3000e 0x25a02ec0110b6e 0x112a04bc0110b6e) (w 0xa4c1f88cf308e2 0x13c41f28295127e 0x1d7c4088845049e 0x188402e84af0456))) (q (q (w 0x27e04b80a102c2 0x1b142cb83f119e9 0x72c2f440c382c2 0x9c01086fd0d5e) (w 0x92412581bf0186 0x138c407875d06a6 0xa642248a290c92 0x5843628621013e)) (q (w 0x25c00480a10022 0x2600885b700ba 0x2840b08621018d 0x1c443140218012) (w 0x93c4b788fb0dfe 0xa6449f809b108a 0x8fc308806f0bae 0x2840b086210122)))) (q (q (q (w 0x84004822b000e 0x1acc238852680df 0xa5414981c70b92 0x13c41f2875f104e) (w 0x12bc115824f1452 0x58435b862100ba 0xcac23a40978142 0x17b4023849106d6)) (q (w 0x21dc02d8b57068e 0xa6432484e3057e 0x25c41188450eba 0x12bc010816f00de) (w 0x24411f85d100ba 0x1c05081610c42 0x182004c0090456 0x8fc00486110b6e))) (q (q (w 0x53c20940218022 0x16e12881290896 0x184412980bb0989 0x1861308a95047e) (w 0x1d9c325831700c5 0x362031c1c516ba 0x1e140d8406f8db6 0xc6c037812903e6)) (q (w 0x103c05380630a76 0x2a5411f86110bfa 0x15542ab8cc704c2 0x58435b824f0afa) (w 0x1b1c04a803c80c7 0x122c03e807b0696 0x4a428c81f30362 0x231c29d806f028a)))))) (q (q (q (q (q (w 0x155403187a10636 0xd642be84cd0aae 0x23743cf80f5198e 0x1d2c3d287b30f46) (w 0x1adc02e84af0456 0x8fc30885fd02c2 0x4d43468261152a 0x171400780e50142)) (q (w 0x24003802d0042 0xb8c601403d849e 0x7940e288c70b92 0x156a031c61b0a76) (w 0x1a2c35984d305c6 0x18c14a82930b92 0x57c663857d00b6 0x1adc3af88271022))) (q (q (w 0x16e0b7824f02c2 0x112401dc03b0a15 0x13cc14c81c5038e 0xf40b781ab00b6) (w 0x1b1402e84af049e 0x8fc2e8861102c2 0x842e2800f0142 0xf60048007005a)) (q (w 0xb3c0e281c70075 0x211467084f30532 0xb401e87b11046 0x28411f85d10c22) (w 0x8400485c5000e 0x1e00885b300d6 0x2637b80ef0e35 0x26e4008c00714bd)))) (q (q (q (w 0xb663b855c8043 0x86010804f0022 0x237a01dc0070f25 0x1a9c13086631476) (w 0xe1409a868d04be 0xf842778658807b 0x22bc0e8809b127e 0x276a02dc04f010a)) (q (w 0x70c038807f0c92 0x223c01285830aa2 0x16c021836b1016 0x13c13087ad152a) (w 0xec01085bd0b5a 0x1762df830e80b7 0x1b2031c04f01a1 0x150c083856108be))) (q (q (w 0x704091807f047a 0xce42a8819d036a 0x15b402e80250032 0x125c42c836b111e) (w 0xec2d685bd0886 0x66010805b009e 0xec010c04f0059 0x3940c940198032)) (q (w 0x160a00cc019005b 0x24fc1b580250802 0x642d8804f017e 0xf44044019805a) (w 0xcc3d187d30fe2 0x10c1b5832b111e 0x1fc41818734805b 0xb201ec80f1022))))) (q (q (q (q (w 0x110c2db85bd01a2 0x16cc02780110032 0x10402e402d8032 0x6600c857f024a) (w 0x16f400c80630865 0x440168443092e 0x14c200cc0110042 0x16ac5494021810a)) (q (w 0x40c3d689cd09f6 0xb607082091702 0x16f43fd8c730e39 0x2a54016807100fe) (w 0x154405804304c2 0x8600c803b0042 0x20f2016c0a316dd 0xde2010c04d0042))) (q (q (w 0xffa020c035008e 0x154003880b0b62 0xec00c80211a12 0x2cbc53c80088043) (w 0x1cd2004c04d01ca 0xdba027c029074e 0x3945978b1d14f2 0x86026803b0042)) (q (w 0x10bc04e818f0421 0x178414b86c10cea 0x5843108261119a 0x1ec400684d680b7) (w 0x1d0a02ec0110042 0x1ffc051806380b6 0x3401988230eba 0x96c0e2835680d7)))) (q (q (q (w 0x2c041748015076a 0x56408829909c6 0x1d4c40784e90b5e 0x1ee2de806a80db) (w 0x204414c850f00c9 0xcac27b840d0b5e 0x201c401816f06d6 0x4d4346823f1012)) (q (w 0x1f60388aae80cb 0x8400385b700c9 0x44684805d00f6 0x12fc18340658032) (w 0x1bf40e481ae8123 0x16dc048409799c2 0x1ec0328035008e 0x3424008802100ba))) (q (q (w 0x39417f40218032 0x20b2010c021008f 0xcac472405d8532 0x5bc18488830726) (w 0x3e44748b2e80cb 0x2460518be080f7 0x204fc6630229 0x10c35b87fb064a)) (q (w 0x12bc1b1888b02c2 0x28601083b30b7a 0x16bc3fc805d1071 0x16f405083b30f56) (w 0x28202ec0211a12 0x1f41cf40a18b5e 0xe4c03ec04305ea 0x1a3405082bd00ca))))))))) (q (q (q (q (q (q (q (q (w 0x98409a85fd152a 0x641d9805d047e 0x16f40108d090936 0xd4457804280bb) (w 0x2c4c25a80970002 0x1d0c2fe80a30122 0x1d743ff805b047e 0x16f402e87b11046)) (q (w 0x3424257801906c6 0x2df2000c0110042 0x12d4389825d0196 0x1fc4541873500f6) (w 0x20240b7880b0b7a 0xd8c00087a3101e 0x8468484af0032 0x1f41b640018022))) (q (q (w 0x1a34419804100ca 0x8fc09a8a950bfa 0x342400c87ad04c2 0xbaa02ec0210766) (w 0x1c4439407b8ff2 0x1f60268aaf06da 0x17f434680650086 0x8fc09a82bd152a)) (q (w 0x1742d7807b04c2 0x8468480190766 0xfa4408405d8b7a 0x8fc405816f0b5e) (w 0x1c3d188031012 0x16bc1f4884480cb 0x208c670823f107a 0x1c032805d0f62)))) (q (q (q (w 0x60008d090032 0x26ea02ec31f0ce5 0x1a7203dc001000e 0x8ca050c71d009a) (w 0x28414c825d07ce 0x10c3d6883f0ffa 0x8400085b11116 0x1ee00085b700f6)) (q (w 0x8403d81db00a5 0x1c1ff40218002 0x1ec2d880210032 0xfd400085b70002) (w 0x1fc59940018002 0x24240728a55126a 0x6c597402181ca 0x1043688a708037))) (q (q (w 0x16c449f87ad0012 0x64010823f0bfa 0x1c52f89091a12 0x842db800101ca) (w 0x6003800114be 0x2a0c05640098b5a 0x1eb43fd883f19c6 0x6468480090b7a)) (q (w 0x82004c0010b66 0x240038a5f0b6a 0x4f43ca40018002 0x152004c055010a) (w 0x66000849b0b46 0x6441e85bb09e9 0x15e2004c03b0012 0x167200cc0850162))))) (q (q (q (q (w 0x64451402180fe 0x40428795027a 0x12c0c081bc8033 0x16b441f86490386) (w 0x1fc50683728083 0x49c3ca805380e2 0x140402088330686 0x43ea87ad1056)) (q (w 0xec00480190086 0x168c27a849a8013 0xec00c8009027a 0x2f92004c80b0002) (w 0x2734296407b8822 0x2860428035007e 0x28c3fd805b0e7d 0xec05088af0162))) (q (q (w 0x8fc3d6881b0eb2 0x14c29840ad8012 0x402187d51056 0x10f421c88748177) (w 0x4ac1ba81c503d2 0x3fc1f0861b029a 0x342c44e873f0192 0x338c01c86f9074e)) (q (w 0x19a43ea84771066 0x8fc2fe87ad0a5e 0x2fe00480ad0002 0xe9c5f080770985) (w 0x1fec02d873f0146 0x1f5405680bb017e 0xec3ac881b0f5a 0x2640580010012)))) (q (q (q (w 0xe5a03bc04b02b5 0x9740b840ad810a 0x20f45f280210e3a 0x8600387930002) (w 0x10601080410f59 0x1cfc04d809f0505 0x2f940228411115e 0x16b4199883f0532)) (q (w 0x1f5404283970ff6 0x99c01786b4813f 0x28341ed84e306e2 0x20fc0cb88790c56) (w 0x1404029826d047e 0x20ac04f80430b5a 0x1e4c3ea87ad1036 0x40108009000e))) (q (q (w 0x166a017c0411066 0x2c144b987fb188e 0x14442e181c302ea 0x267402585470aba) (w 0x16b40428a0d107e 0xbc09e80770626 0x1eb400080210082 0x1012010c0070f26)) (q (w 0x1ec39f402f800e 0x20cc67183330806 0x21428682b50ff6 0x1f543d680070f26) (w 0x2c444d40418002 0x2f9401f83a701c6 0x10464f8001030a 0xbe0048021005e)))))) (q (q (q (q (q (w 0x1c7412e84650191 0x1e4c41e802f00fe 0x2f92017c001000e 0x198c191407b8002) (w 0x1cfc04e8115174a 0x1fec216807b0822 0x16b441f8299010a 0x40038793005e)) (q (w 0x404283970f5a 0x27e00387930012 0x3a205dc0b11ac5 0xe9c05d80e101fe) (w 0x19a44e186f9007e 0x27c021805302c2 0x1c3c987d51056 0x2ec03d40538002))) (q (q (w 0xfc4cd80e2813f 0xe9c39f40bf892a 0x20cc67183330806 0x1ec04f87fb017e) (w 0x43ea87ad0012 0x159203dc0530042 0x27e24a819b0242 0x1d3205fc5ad005d)) (q (w 0x2fc41f832900ba 0x1eb440d889d0e7e 0x27c671807f141a 0xbc029804100f6) (w 0x400480070f26 0x45f283a70042 0x21445140099016 0x1f2c20e88468043)))) (q (q (q (w 0x115469486d6805f 0xbe34c802f05f6 0x1062a381c307d5 0x1c403f8d2706e5) (w 0x20cc1a181270082 0x64021850108ee 0x20ac00087d50022 0x12c5c04041907a)) (q (w 0xb7c03883e70e3a 0x1fec00c8043123a 0x20f41308a950082 0x2400887d51056) (w 0x16d400440418002 0x2740c5867480a7 0x17637786df052e 0x10600485b50081))) (q (q (w 0x1ee00380ad14bd 0x15e204fc0fd00cd 0x97438e80b100fe 0x1e4c41e809f0192) (w 0x242da8009000e 0x6040258a22813f 0x24fc1f081c30842 0x2b600485b10286)) (q (w 0xf14066816d03e9 0xccc04e8a8304ae 0x20f441988cb029a 0x206c3d687d50ff6) (w 0x50c1c1873f0192 0x198c11f862b000e 0x27c00080ad04c2 0x242da80090082))))) (q (q (q (q (w 0x2cbc21b883c8083 0xec081803f074e 0x4010409d8012 0x27e324814a8043) (w 0x2404e89cd0f5a 0x10da020c0530082 0x50c41e807700fe 0x16d402080090022)) (q (w 0x86438e40418012 0xe9c01f873f165e 0x273404f409d8206 0x188404e87ad0012) (w 0x20f43d6800902c2 0x26029803b0082 0x1a8c00dc01b1875 0x2cbc073871c8077))) (q (q (w 0x3941d3803f0e7e 0x2452f80e50076 0x3cc0274009800e 0xee3378935016e) (w 0x28cc020c37f16b9 0x13e32482e90532 0x22029c5af0011 0x172420b409d8b6e)) (q (w 0x138c0e28254813f 0xdc41de40ad8c92 0x64012846e817f 0xc600480310162) (w 0x2544272806b09cd 0x14c150893f0062 0x9e00480270022 0xc600080070c31)))) (q (q (q (w 0x96c0e582070b29 0xd3c220854b05d2 0x204423086f11196 0x1e8c3a9880f0e6a) (w 0x188433486c508da 0x30e49f800102c2 0x1fc00c88970086 0x1fc0e840c78062)) (q (w 0x406184088193 0xc403f80c70192 0x341d587d88187 0x2dc23f807101ba) (w 0x152c27e40b7814e 0x20443898299018f 0x23a065c7a3101e 0x10c60880cb016e))) (q (q (w 0x30c01880010032 0x1f94389408f89d2 0x3463d1880f1022 0x431086690776) (w 0x23c06cc16101a7 0x9c27480530186 0x30e00088a2811f 0x1f6441780ab05e1)) (q (w 0xf7c1ee82ad0eba 0x30c021852b0c7e 0x198c13688d1090e 0x412f86a704c2) (w 0x19e08380668157 0x3246088001016e 0x40b0866908da 0x30e01880190086))))))) (q (q (q (q (q (q (w 0xd341c0830b0965 0xba417d8a330836 0x20443e988090532 0x1d4c3e6880f100e) (w 0x6402180c30f46 0x58436286210062 0x413689af10f2 0x24fc05584e48187)) (q (w 0x30c069807f0192 0xc4047816100a6 0x95c0eb4027804e 0xdd40278354811f) (w 0x1e5c29786210d8a 0x1d243c587890f06 0x400480070efe 0x2ae03f80ba809f))) (q (q (w 0x1c8442282590159 0x1ec4411875d0fb2 0x282c46680ab001a 0x242d781610c42) (w 0x5440740ad8002 0x1b1431087a30ea6 0x114437e401582c2 0x2b44c48c2b001a)) (q (w 0x16bc0b08621002a 0x13c000800909d2 0x23c2d54015804e 0x162c101873508c2) (w 0xa92047c7530f46 0x14cc0468b5d0742 0x152c32482990b2e 0xcbc04788110536)))) (q (q (q (w 0x2fd40b784f90656 0x203c40387d31012 0x1e8c40187530f9a 0x58436286b70c42) (w 0x1a9c13689af10f2 0x2622046c00104be 0x19dc397408f8002 0x345c04b40c38dd6)) (q (w 0x2b400680978002 0x5411f85fd011a 0xd8200ac027009e 0x23600485af00d6) (w 0x13c50588cd0042 0x1f4c51588088043 0x1e8c3e687f100da 0x58436286210012))) (q (q (w 0x84000826d135e 0x1c344a386ea8043 0x9c00a8020809f 0xe3409e8a5e802b) (w 0x860048007008a 0x168a013c13d09e9 0xc4013849b0032 0x5600a80010042)) (q (w 0x1c8a00cc3d70f61 0x132428a825d0156 0x16bc1d38019127e 0x2ea00cc0090022) (w 0x11344224021810a 0x8460880cb0032 0x242d783a70046 0x30aa00cc0110156))))) (q (q (q (q (w 0x6241be81e30d4a 0x24fc0218d070992 0x1fc44b846d0902 0x23c29786690002) (w 0x1bda010c25f0d4e 0x49c29685290392 0x2144578795006a 0x3b436e40278bfa)) (q (w 0x9c60883771856 0x12e421380a7157e 0x19a40108691009e 0x4047852f047e) (w 0x2a437e40218062 0x16bc01087b1108a 0x8600a80190012 0x1e8c37880a91021))) (q (q (w 0x2400c85af0042 0x3fc6864019802a 0x16a010c53d0952 0x2dec32d87030e2a) (w 0xe6c0c7402787e6 0x19d40c288270ebe 0x285449f86c10a2a 0x188400485af0046)) (q (w 0xe9c01081610bba 0x1ffa018c0190022 0x116411875d00c6 0x441d380210062) (w 0x16bc27240318032 0xc43d18735052e 0xc600c8009074e 0x2f84027c5af01a5)))) (q (q (q (w 0xc400880090146 0x17202dc01902c2 0x1884013807f06ee 0x121c04780c302c2) (w 0x23c022805d8002 0x4400c801500b6 0x19245be40198062 0x643d186f10392)) (q (w 0x16dc00480150062 0x24434f40158012 0x54018ca5f0033 0xcd2022c09d000e) (w 0x16bc4a8803d019e 0x29542e280090156 0x39449a8c3b0136 0x5446e800714be))) (q (q (w 0x1f6a00ac09d008a 0xf63e6872f089a 0x5600485b30029 0x71c0e28257013d) (w 0xa5c36084c9030a 0x16e04284aa808b 0x2f8400080b701a1 0x18e0b08621014e)) (q (w 0x11fc213807108e5 0x29c02d8043030a 0x18c021406d802a 0x2f8400a805b1822) (w 0x16e0298011014e 0x18e00a800100f5 0xf2022c0451525 0x94608884d03a6)))))) (q (q (q (q (q (w 0x15e40de807100fe 0xf840e180b10096 0x400880630086 0x12e02d8053127e) (w 0xdd402c804519e9 0x27dc01e8325030a 0x423680ab1822 0x58435b86690086)) (q (w 0x24fc264826d10f2 0x8640558712807b 0x203c3d187350de2 0x12c1f081c9007a) (w 0x5843108053127e 0xf6031805b0022 0x58406980f91a29 0xf400485af074e))) (q (q (w 0x17404b40458022 0x82025c23f0bfa 0x34178405380d6 0x121c1ec83d306fa) (w 0x984331800100a6 0x29d40c4400d810a 0x1cd42308923052e 0xf4022800d0f46)) (q (w 0x3600881610c42 0x584334803d0119 0x11b2006c00d0022 0x32402740458b5e) (w 0x4401e83a70012 0x13c2288b7c809f 0x188400483a70de2 0x13e00687a302c2)))) (q (q (q (w 0x33438981e31461 0x248c14b8219048e 0x1e8c027873508c2 0x584310800d101e) (w 0x242db803d0022 0x91c06b8546801b 0x44004827f027a 0x145a01ec015001a)) (q (w 0x174c17a80e300e2 0xbcc1be84d90e82 0x1254570871f0e4a 0x29c00485af0086) (w 0x5400680110a1a 0x13c0368064809f 0x29c5f0803d1822 0xf600880150a1a))) (q (q (w 0x76403b807f00cd 0xd144c0404f8012 0xf424a8ae11336 0x2400680150b5e) (w 0x1fc608847e80a7 0x11b405d80b100e2 0x14c03281610cd2 0x10c01e804f0002)) (q (w 0x3400a85af0a1a 0x36201ec0110012 0x242d783a70122 0x87a027c011007a) (w 0x44004800d002a 0x10cc0924053809e 0x268c56188af0a36 0x2424a803714ca))))) (q (q (q (q (w 0x8740134015802a 0xb040c28021007e 0x174400a85690096 0x13c4a88001047e) (w 0x44004800d0b5e 0x242db8053007a 0x400380308003 0x3400d8934801b)) (q (w 0x1c0008a5f01ca 0x242d980090b6e 0x2003c26f0003 0x7e400040099652) (w 0x460fe8000801b 0x200ac2ab0001 0x60c000401b82f6 0x9e05980008043))) (q (q (w 0x2018c0af0001 0xa2c0004037814a 0x12e1468000807b 0x2027c2890001) (w 0x7fc0004053851e 0x1760bc800080b7 0x2031c2af0001 0x1c9c0004065922e)) (q (w 0x1ae55a800080cf 0x2036c2810001 0x25ac000407797a2 0x236253800080f7) (w 0x2047c81f0001 0x20ec00040919042 0x2766388000812f 0x204fc8710001)))) (q (q (q (w 0x5cc00040a39166 0x29e4d38000814b 0x2054c8850001 0x21ec00040ad916e) (w 0x2c62588000815f 0x2059c9870001 0x235400040b791a6 0x3264e380008187)) (q (w 0x205ec0bd0001 0xac00040cb8a6e 0x33607880008057 0x2067c8e10001) (w 0x167c00040d18daa 0x35e51c800081a7 0x206cc11d0001 0x15cc00040db8fc2))) (q (q (w 0x39e48a800081c3 0x2041c0830001 0x153400040ed94a2 0x2e605c800081df) (w 0x263a000c0030001 0x1c0754003800e 0x20fc0f5873e800f 0x3ae3ac881b1016)) (q (w 0x612078c2a91021 0x15c41ae40f79822 0x21e41c282df0966 0x202413680db091a) (w 0x201c17d87f1092e 0x402141058fbe 0x204434784e48217 0x79c124820a8227)))))))) (q (q (q (q (q (w 0x15f418e806e822b 0x188435b84f10af6 0x5ac03a4117849e 0x1d632882c3029e) (w 0x12208cc1a10685 0x69c30a845302a2 0x274c66f86a7000a 0x45408c816b04be)) (q (w 0x1611f86110262 0x7cc0f8800b050d 0x2d7403a824f0cbe 0x17f408a80050362) (w 0x337c18b823f0c22 0x4c41a1825f13a6 0x99409d80ca800b 0x4ec00d81248017))) (q (q (w 0x904122805300f6 0x126148806a8037 0x71c12a86db0409 0x188433480bf038a) (w 0xed4224804080d7 0xdd4463857b0592 0xba40b086c50d6e 0x1062a5823f0c56)) (q (w 0x1041f08c6908a5 0x10613088cd0572 0x1d6212802500a5 0x203c3ff89691089) (w 0x43c2e6874e80f7 0x13ac01940bf821a 0x1fb440788fd0ffe 0x25435d8a72821f)))) (q (q (q (w 0x174046409585fa 0xc4500404f809e 0x3fc01f8b4e80bb 0x93438e41159402) (w 0x18ac2ef887c8233 0x36401f80b3047e 0x2ce5f283a70b5a 0x26e04d803701d5)) (q (w 0x8fc050c0a1115d 0x9423780e881d7 0x38c07f802b00a6 0x4761d3803f1402) (w 0x73c148804f0079 0x984466811d139a 0x13e075823f0c56 0x32c09384830361))) (q (q (w 0x13c08e8265139a 0x17f413088cd01d6 0x26c06c80b3047e 0x18ac109404f8b5a) (w 0x21c11f89cd01f2 0x26e54382ff022a 0x13c2d680d91116 0x47608c887c8167)) (q (w 0x3ec4e683fd0825 0x59c0408793023a 0x3640678a8705fe 0x2cc027823f0c56) (w 0x3642d6809b0b5a 0x2a1a04dc031009e 0x1fc50640b3810a 0x20fc3fd8a8712d2))))) (q (q (q (q (w 0x2cc13088cd1016 0x26c02785ad0b7a 0xfc37c404f8062 0x39406f880b01ea) (w 0x13e018804f0137 0x1740bf80ff10a5 0xdd422989cd038a 0x12bc4058a1d107a)) (q (w 0x58435b82dd0faa 0x17606c804f0eb2 0x126c38385450345 0x2a1c06180710102) (w 0x17602e804f01b2 0x3d64e68a1d08a5 0x13c06c805d022a 0x2ac38e405d8062))) (q (q (w 0x18ac14884c3078e 0x202c41e823f0106 0x2ae02e804f01b2 0xd941e2805f0129) (w 0xe145408aad0852 0x3ac3f48c9f07ee 0x98454a8663119a 0x206c3ac880b0ff6)) (q (w 0x13c06c80ab0faa 0x12bc06a405f80ba 0x20f43fd87e900aa 0x8fc050881b1016) (w 0x36402f83630b7a 0x13e018805d009e 0x13e02780310135 0xee0728c3b0075)))) (q (q (q (w 0x213a02ac5b3009d 0x1c40c28901058a 0x1e2202ec23f0c22 0x1844602805d05b2) (w 0x1c4040823f0e0e 0x38c24d83cf084e 0x30c23784250132 0x3640678025003a)) (q (w 0xa442d4835280bb 0x1c1c11c81e300ca 0x297c07180710102 0x8fc31580cf003a) (w 0xb84071405f80aa 0x1bc41b3803f0352 0x202430a896f1932 0x1f3440789070f12))) (q (q (w 0x36460282f500be 0x184431582610c8a 0x126c02a805d047e 0xe9c347405d8186) (w 0x13c400286f1012b 0x201c3e9880912de 0x1d4c401880f0f12 0x18ac06c805d00be)) (q (w 0x160618055047e 0x37c04380f90089 0x33c00e811501c6 0x15413088cd009e) (w 0x22c0050086 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107888754),(1,282280554353289553171869614098),(2,67707778926212518022897696),(3,20771499876439061652454516574141038624),(4,15772467419),(5,136904701305001),(6,12282405043),(7,1761313),(8,12148170866),(9,6936786507619185672344),(10,12685058205),(12,123157584519201),(13,8671010146774672425110),(16,1925291),(17,1277980),(19,1794203),(20,123155504037921),(21,136901480046743),(22,15100780686),(23,56829527426905171605481103130450649110),(24,155),(25,1117019163707261025),(27,1286299),(28,1360130521329647633),(29,123157584494625),(30,12617859226),(32,20771641890458392700066626544668524576),(33,1753174),(34,67707446776717404413894688),(35,1695777),(36,15771869245),(37,103366039781530),(39,16107962483),(40,623996741871657931576532607090),(41,11946770586),(42,16711942259),(43,12415631392),(44,1612415116274950179),(45,12282388594),(48,8522940745993075220505),(49,12684992669),(50,1540274),(51,129204898447474),(53,68457777331740951136357032616815493145),(54,14698381482),(55,309516747887696143326615240738),(58,120410617561242),(59,1540256),(61,871585959134137421898279747616),(62,188030380605527),(65,14698381495),(69,981902929555538035),(70,100617327837352),(71,134155586691186),(72,101167352037490),(73,48384350765078),(74,1008886039513399357),(75,134154512949362),(76,14765744330),(78,100617462038685),(79,120410885709939),(81,12617965682),(82,15101034653),(83,1135006074090520730),(84,15772434634),(86,100616723710066),(87,1925298),(88,16980041896),(89,118211393020058),(90,6511277479513430562093858804211744),(91,103366375194738),(92,138550747037810),(93,14698070161),(94,12281856078),(95,111834936455268722906390563),(96,131951865561121),(99,4543789635498581694094957997195289),(100,1925308),(101,136901547188390),(102,100615649935474),(103,100066967896179),(104,16980000925),(105,132506923581613),(107,14698381490),(108,46),(109,1017933376915955826),(112,14429905010),(115,14698299562),(116,106394327572168925619912856),(118,13892821137),(119,100616723734642),(120,1135030257842626589),(122,9150666024535728709664),(123,74961665921305920362217504),(130,4746653367380451796836415238307919),(133,16107061334),(135,5111781307901206246539635507265651),(136,579420621525262547955529220151),(137,76171477229708371712434272),(138,117659959246993),(139,68457777383740176032766089021243015200),(140,131951596347447),(142,792357796324418898062475649056),(146,12081004712),(155,9150666024535729119279),(160,32989040082969),(164,411078048925822023393198867443441444667426),(176,413),(190,311),(194,53332488683552),(202,93696215596118192817561625),(209,8855473083354196598806),(216,1360113478899384334),(221,66528238829624),(238,2028481148238765635688335702958102),(239,131953543487535),(249,1396146674501730326),(258,175925887434784),(261,1396146674501828646),(264,1585320401323098144),(265,11807051246232075108384),(266,1396146124410372118),(272,12987052816778924843040),(279,68722698223645),(282,28409287425890310251487321304264585782441577734191),(283,563003285842886688),(284,30790016974870),(285,544983387359035417),(287,432),(300,25841274978329),(303,420),(304,428),(313,36271464338121268625244184),(355,103371717906723774963310614),(360,9150666024530091565088),(361,30239925518358),(364,6288116497256650051988519800659990),(383,1695904),(384,166029410197518),(389,299613227610234533879222730786),(392,1035951069262037025),(402,206724829847640),(416,66196584523972169838100502),(451,123707340308633),(458,120410819158130),(467,1286289),(474,563016481593065532),(477,7140032177226632345236223594078240),(484,409871001766641678),(496,4026925088),(502,1135030265225281660),(517,196819494412326),(521,26391433527334),(538,123155503652897),(549,66527433523256),(551,1310870),(553,3758489632),(561,1441218403963764753),(566,7140032177226189398194071995605024),(567,986405979695562867),(571,129207314858099),(572,118207768830094),(575,66194370657973198062354454),(576,76169927396920719559032864),(578,63779392602162),(580,7140032177226632345205983198953504),(586,129208120270962),(587,15705358563),(589,15705333875),(598,170161290346365122795687037594315446894624),(602,9150593980686123450457),(607,1008885487811043375),(609,1080943079433035808),(611,8486511180284925698087),(612,4026990624),(613,56829162284100301369451494536578220087),(637,1080943079164600352),(643,309515236545922659105659748386),(656,1017933376915914866),(662,130872972157180921396854798),(669,4026990640),(689,136905640812658),(693,15772385499),(713,1085496716369961130),(722,53330005327897),(734,1794255),(738,704545),(741,100065894137889),(763,2914855805465093472273),(766,3547439),(767,126454374121488),(773,3449143),(776,3547447),(789,3547457),(797,1116978479159509025),(823,123155503128600),(842,60452784991333714511380620),(843,1080963976328306711),(844,846825948315481241548315213846),(849,131951597060129),(851,3449203),(854,14429692057),(876,11476926618),(893,8264825939997686505495),(899,136351656902713),(920,1121511768218574962),(925,1135033560404377661),(1000,71032952232058840738758770),(1019,15100780694),(1050,30789479956497),(1057,120410953048178),(1061,702640715096104976),(1083,96723215973965194959642656),(1086,96723363809133159824875552),(1093,15503909071),(1103,13892698183),(1105,8486484176836486152307),(1111,118209782169742),(1126,3514721),(1145,3449175),(1148,9150404799263056519191),(1155,1117015865104793657),(1164,1116971880478548015),(1178,123155772538913),(1184,30789479899153),(1187,544961395582771217),(1188,8264961083726608728111),(1192,1135030266030686301),(1193,129206173802669),(1201,9298154412583192723617),(1230,1040455773099507878),(1233,15772434575),(1254,131951059410991),(1257,3449191),(1280,10738679953),(1286,1080987070233772121),(1288,15100756113),(1289,1103503417425625244),(1290,1135026963334570077),(1294,136355549462585),(1306,14765744338),(1318,13892788369),(1322,123155772473377),(1327,1490998),(1347,13892796566),(1348,1117015862554853409),(1354,3514711),(1417,113809990828177),(1420,113810192154769),(1461,119861331804371),(1515,963870386554093720),(1520,100615851294873),(1522,131956429406352),(1544,1117015867252736089),(1551,9298140877039728304144),(1553,138554572505149),(1565,100616052621465),(1572,846818694760842776950768074774),(1595,1695915),(1601,1121521114201645228),(1607,15100739608),(1612,8265123242997524987979),(1617,9150620988537844391975),(1638,1135043453861175351),(1657,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4543e680390de1 0x364067804502ce 0x16002823f0bfa 0x28d201cc5af009d) (w 0x11621384cb06fa 0xd142b5895312c5 0x37400d800d0106 0x13c2d78009010a)) (q (w 0x812004c477000a 0x2341238263016a 0x130414885930486 0x268c01080c9003e) (w 0x22bc00d808b007e 0x16cc01985af010a 0x3fc4a880f6801b 0x11b200dc3a71402))) (q (q (w 0x6c010c3bb17c2 0x340218261119a 0x1402785b30b5e 0x124264400d8012) (w 0x44c5f0871304ba 0x3440780090b5e 0x26002804f0b66 0x12941d2857504e5)) (q (w 0x3624284c90902 0x3440783b51021 0x41c1a480890b66 0x109c06281e308d2) (w 0x39c148837d0722 0x7404184250132 0x22bc06e80bb003e 0x1c4a006c3bf010a)))) (q (q (q (w 0xd044078811018e 0x1c403f802b1822 0x94071829101ce 0x34237809f0106) (w 0x36002804f0072 0x1bcc37e80410dd5 0x14b41f683010392 0xf2200fc23f0bfa)) (q (w 0x1f3440487f11932 0xfc17a84af003e 0xd4042808b1146 0x16bc06c88af00aa) (w 0x13c0028009001a 0x312400d83ba803f 0x2a54038807f1822 0x10a01cc261119a))) (q (q (w 0x49c0d884bf0042 0x4143e64021933a 0x82019c033021e 0x17f413088cd0936) (w 0x44a010c033047e 0xe9c07f895101ee 0x38c06e80350042 0x36400f80550072)) (q (w 0x14004800d0b5e 0x31dc0674005809e 0x141c3f74009800a 0x724231807d07c2) (w 0x61405f8c1f06f6 0x312403d83250036 0x233431586b70d4e 0x8fc0b0825f152a))))) (q (q (q (q (w 0x16bc2d98c1104c2 0x364038808500fe 0x2400285bd009e 0x160188005150e) (w 0x2661d803f0051 0x37c006c01d019d 0x2400280e50037 0xc400280e501be)) (q (w 0x12004c5b1000b 0x40c58c401f9422 0x132442586fe8043 0xe62da80048067) (w 0x21f2019c8350065 0x1c1c11f862b0b6e 0x2406c80050072 0x104006802c8083))) (q (q (w 0x16bc261402d800a 0x7401f803d0522 0x97448c403d915e 0x16d411f80330a5a) (w 0x1fdc01a803f007a 0xf66478085115e 0x1fb437689470e1d 0x38c015804a8083)) (q (w 0x6c4209803502ce 0xa4412380cb024e 0x8fc26184530bfa 0xae06c85b3139a) (w 0x3f400981670139 0x8bc15380230292 0x4e10782910456 0x12bc3fb8071005d)))) (q (q (q (w 0x20fc11780130046 0x10440d82910106 0x27343ac84c308a6 0x17f41308a951422) (w 0xac2db803d047e 0x140168a110012 0x227c34c400981b2 0x16f4543804d00e2)) (q (w 0xe40208261152a 0x24010802d0166 0x6a004c0d9000a 0x2400283870202) (w 0x142db86a28013 0x32009c009003e 0x37c0028013070e 0x16018800901ca))) (q (q (w 0x2004cc2305a1 0x714003400d800a 0xa9c003401388a6 0x1ac2d2401b8282) (w 0xdc08a401f82c2 0x1fea010c9350052 0x7c41f402983ba 0x202c38e881b0eb2)) (q (w 0x842d687d50f26 0x11fa00fc0d9001a 0x1a5c014802b804e 0x202c38e881b0eb2) (w 0x8460887d50f26 0x36400f800d0086 0xa62ff873a803f 0x1cc086840b0005)))))) (q (q (q (q (q (w 0xa409881f30416 0x250412c8141038a 0x1406c824d0b4a 0x274c11f8611001e) (w 0x1ac1f0402d84be 0x93400d402f82c2 0x1c4c3c484c71022 0x1406c87531006)) (q (w 0xd62d9801e8037 0x1c641538131000d 0x132438a87030e46 0xe6421806c800f) (w 0x8c0c282a919e5 0x3c1dd83a7142a 0x204201ec1610cd2 0xe401e8949012a))) (q (q (w 0x142d784c90522 0x7c01a8707001e 0xd14054403981b2 0x1f4201ec005092a) (w 0x4409284db00a2 0x1254069803d0a42 0x8d2008c0050b5e 0x203c403819505f6)) (q (w 0x1406c87130f9a 0x10d40228210807b 0x30440218707007a 0x2a540b0866909d2) (w 0xd401c801104c2 0xf652f840f003e 0x85c02c830b1061 0x12241a883a90b22)))) (q (q (q (w 0x6ec2258221038a 0x1ec26484530036 0x97c4e981610cd2 0x3cc16c404181b2) (w 0x16bc020866f0df6 0x184460880430e0e 0xd401c8011047e 0x297c01e80d9003e)) (q (w 0x1c3425687228023 0x23e403c81110e26 0x35c0b381e30472 0x1adc148832500da) (w 0x142d781610992 0x7c2078c110086 0x4401080350e0e 0x1ba008ca5f0072))) (q (q (w 0x1c0c386872306ea 0xc94030844b0e26 0x1adc0e384af00f6 0x132422980410cd2) (w 0x297c06c85af02c2 0x10c60880210022 0x7c01a87070072 0x7e34b81a28023)) (q (w 0x2f5a010c5b50021 0x16c400840358206 0x2401b80348073 0x36401c800101ea) (w 0x260108011000a 0x2406080370b95 0x242004c0110b6e 0x14058813b00ae))))) (q (q (q (q (w 0x46c0ef86948023 0x4423482b705ce 0x41c509808f092e 0x26406f8395018a) (w 0x7400b829100ea 0xec0338199004a 0x36401380e701ae 0x46002800900b6)) (q (w 0x5e00280e10011 0x5c0b0866901d1 0x14004805b01a2 0x2dac2c440178022) (w 0x49425e85630e62 0x36c641800b0122 0x2b424b81990b72 0x36c0518031015e))) (q (q (w 0x2402d8017001a 0x24d2005c011000a 0x1407040118032 0x25c1be8092802f) (w 0x33405380710452 0x14018805b016e 0xba00cc0170086 0x1bc436e86f30dc2)) (q (w 0x2dc0b382910bee 0x6401b80ef074e 0x2f400b85b31822 0x2c2d780b901b2) (w 0x2400880050012 0xa4450884c28017 0xc406c8005016e 0x2a008c00b0012)))) (q (q (q (w 0x1b64056400b8b6e 0x440728031000a 0x652004c0090016 0x8dc3fd400b82fa) (w 0xac506880b107e 0x283438e80791016 0x10c2d985b50b5a 0xd8c05e8a5f1116)) (q (w 0x20f2008c0050012 0x12bc2d884b500c2 0x442d7800d0086 0x241b180bd14be) (w 0x362d7871d000a 0x5e264829100c9 0x12d408b85910309 0x16dc38a87230e26))) (q (q (w 0x23e434b80790212 0x5c0f182390416 0x13242298611038e 0x222c0218161047e) (w 0x1c1c25780d9001a 0x141b180bd14be 0x13ea006c0090022 0x47401b8b130232)) (q (w 0x2f452f81610c42 0x2406c800506c6 0x42a008c5ad0b66 0x1c1c06c85af003e) (w 0xd8c05e800d0022 0x308a00bc0050012 0x6616884fb01da 0x1d7465180131089))))))) (q (q (q (q (q (w 0x7e00280d91046 0x1c5438180130e45 0x6c014802d0262 0x6426488350b6e) (w 0x340088707002e 0x3640028363017a 0x1a400140138012 0x8ec40987570126)) (q (w 0x364005807907ce 0x4c0218007000a 0x132422981c5038e 0x2f40088707003e) (w 0x5c002800906c6 0x1ca2001c00d01b2 0x132437282a901da 0x5c0018799106a))) (q (q (w 0x2f406c80110e0e 0x11c002800906c6 0xc408a40038012 0x2607c8076800f) (w 0x273426182130522 0x40b08621000e 0xc00280d90b5a 0xc07f80768003)) (q (w 0xb44148880b026e 0x113a000c0d90002 0xaa4666400b81fe 0x2c43b800d8066) (w 0xc06c81610c42 0xc04086ad0046 0x11b4078400b94be 0x21dc14880090046)))) (q (q (q (w 0x5843108669000e 0x26021800301b2 0x8a008ca4d0005 0x21dc17f80f9001a) (w 0xc06c81610c42 0x2c004801114be 0x600085af0b66 0x2f94004c00f000d)) (q (w 0x16cc00080470017 0x49c1ef82c6801b 0x78c11c8215120e 0x74092805309b6) (w 0x37c00a806300e2 0x23cc01b807701ba 0x97c5448a550c16 0x11c006800b0012))) (q (q (w 0x407285c514be 0xc01f84788017 0x78c1694007800e 0x37c038801d00a6) (w 0x297c01b813101ba 0x41888a5501ca 0x606c800b000e 0x16d4000400b8b62)) (q (w 0x36400380f4801b 0x1e00085b7001a 0x18ec1278c230a75 0xa4450e853a801b) (w 0x27342da800d014a 0x2c0038a5f0012 0x42db800101b2 0x1fc01880cc8003))))) (w 0x180050002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h32 h40 h55 h56 h59 h61 h67 h69 h79 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4132,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1282 u73 73) u81 81),Z2255,Z3547⟩,⟨(R u79 Z545 79),Z1479,(R Z2458 u64 64),Z3789⟩,⟨(R u79 Z810 79),Z1769,(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R u69 Z1065 69),Z2067,(R u128 Z3109 128),Z4036⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4148,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2804,Z3938⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),(R u128 Z3217 128),Z4055⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4165,(R u69 Z329 69),(R u69 Z329 69)⟩,(R (R Z1390 u95 95) u123 123),Z2349,Z3683⟩,⟨Z711,(R u63 Z1568 63),Z2636,Z3866⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1893 69),(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨(R (R Z1181 u95 95) u119 119),Z2174,Z3321,(R Z4095 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1424,Z2377,Z3738⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2683,Z3898⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z2994,Z4017⟩,⟨(R Z1234 u96 96),Z2230,Z3456,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1290 18),Z2259,Z3574⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R (R Z2483 u104 104) u111 111),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨(R u18 Z1077 18),Z2080,(R Z3121 u123 123),Z4041⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4152,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1332 82),Z2330,Z3618⟩,⟨(R u69 Z652 69),(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨Z922,(R Z1850 u104 104),(R (R Z2908 u104 104) u119 119),Z3944⟩,⟨Z1135,(R u34 Z2134 34),(R u63 Z3246 63),Z4059⟩⟩,⟨⟨Z336,(R u32 Z1395 32),Z2359,Z3703⟩,⟨Z718,(R u32 Z1617 32),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u18 Z972 18),Z1905,Z2965,Z3983⟩,⟨(R u32 Z1190 32),(R Z2196 u59 59),Z3328,Z4103⟩⟩,⟨⟨(R u1 Z426 1),(R Z1441 u96 96),Z2381,Z3758⟩,⟨Z790,(R u98 Z1736 98),Z2700,Z3904⟩,⟨Z1025,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3001,Z4023⟩,⟨Z1242,Z2235,Z3491,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4140,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1302 18),Z2285,Z3579⟩,⟨Z613,Z1500,Z2512,Z3806⟩,⟨(R u18 Z890 18),Z1799,Z2773,Z3930⟩,⟨(R u18 Z1089 18),Z2091,Z3196,Z4045⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4157,(R u69 Z282 69),(R u69 Z282 69)⟩,(R Z1364 u59 59),Z2335,Z3633⟩,⟨(R u79 (R u69 Z659 69) 79),Z1535,Z2598,Z3848⟩,⟨Z935,Z1860,Z2932,Z3950⟩,⟨(R Z1154 u55 55),(R u98 Z2151 98),(R u128 (R u127 Z3293 127) 128),Z4063⟩⟩,⟨⟨(R u79 Z346 79),Z1403,Z2364,Z3719⟩,⟨Z722,(R (R u32 Z1628 32) u64 64),Z2656,Z3881⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1916 34) 40),Z2971,Z3997⟩,⟨Z1211,(R (R Z2217 u111 111) u123 123),Z3339,Z4108⟩⟩,⟨⟨Z512,Z1452,(R u63 Z2394 63),Z3763⟩,⟨Z795,(R u98 Z1742 98),Z2719,Z3909⟩,⟨(R Z1046 u5 5),(R u40 Z2013 40),Z3085,Z4027⟩,⟨Z1251,Z2241,Z3498,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4144,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1316 82),(R Z2302 u61 61),Z3594⟩,⟨Z617,(R u32 Z1504 32),(R (R Z2538 u81 81) u97 97),Z3813⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1810 34) 40),Z2782,Z3934⟩,⟨(R u82 Z1107 82),(R (R Z2112 u73 73) u97 97),(R (R Z3201 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨Z310,Z4161,Z310,Z310⟩,Z1370,Z2342,Z3641⟩,⟨Z674,(R u63 (R u32 Z1557 32) 63),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨Z950,(R u69 Z1882 69),(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),(R u128 (R Z3316 u96 96) 128),Z4083⟩⟩,⟨⟨(R Z402 u104 104),(R u32 Z1411 32),Z2371,Z3726⟩,⟨(R (R u79 Z771 79) u95 95),(R (R u32 Z1632 32) u64 64),Z2679,Z3885⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),Z2989,(R Z4009 u56 56)⟩,⟨Z1218,Z2223,Z3441,Z4112⟩⟩,⟨⟨Z522,(R Z1470 u61 61),(R u40 Z2446 40),Z3773⟩,⟨(R u79 Z804 79),Z1754,(R (R Z2726 u55 55) u61 61),(R Z3914 u56 56)⟩,⟨(R u69 Z1057 69),(R u40 Z2026 40),(R (R Z3092 u59 59) u64 64),Z4031⟩,⟨Z1262,Z2250,Z3538,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1285 u73 73) u81 81),Z2256,Z3553⟩,⟨Z548,Z1490,(R u128 Z2473 128),Z3791⟩,⟨(R u79 Z812 79),Z1777,(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨(R u69 Z1069 69),Z2074,Z3113,Z4038⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4149,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨(R u79 (R u69 Z646 69) 79),(R u32 Z1513 32),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2805,Z3939⟩,⟨Z1129,(R u34 Z2125 34),(R u128 Z3218 128),Z4056⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4166,(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1392 u95 95) u123 123),Z2356,Z3684⟩,⟨Z712,(R u63 Z1571 63),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1894 69),(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨Z1182,(R Z2191 u59 59),Z3324,Z4097⟩⟩,⟨⟨(R u1 Z421 1),Z1428,Z2378,Z3739⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1720 34),Z2696,Z3900⟩,⟨(R u82 Z1011 82),Z1958,Z2995,Z4018⟩,⟨Z1235,Z2231,Z3471,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4137 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1293 18),Z2270,Z3575⟩,⟨Z571,(R (R Z1497 u95 95) u125 125),Z2488,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u67 67) u97 97),Z2753,Z3926⟩,⟨(R u18 Z1081 18),Z2086,Z3177,Z4042⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4154 u56 56),(R u69 Z276 69),(R u69 Z276 69)⟩,Z1341,Z2331,Z3619⟩,⟨(R u69 Z653 69),Z1532,(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨Z924,Z1852,Z2912,Z3945⟩,⟨Z1141,(R u34 Z2137 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4060⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u32 Z1399 32),Z2361,Z3704⟩,⟨Z719,(R u32 Z1618 32),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1906 34) 40),Z2966,Z3985⟩,⟨(R u32 Z1196 32),Z2200,Z3333,Z4104⟩⟩,⟨⟨Z498,(R Z1442 u96 96),(R u63 Z2385 63),Z3759⟩,⟨(R u32 Z791 32),(R u98 Z1737 98),Z2706,Z3906⟩,⟨Z1027,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3016,Z4024⟩,⟨Z1245,Z2236,Z3493,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4141,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1303 18),(R Z2297 u61 61),Z3589⟩,⟨Z614,(R u32 Z1501 32),Z2513,Z3808⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1800 34) 40),(R Z2776 u56 56),Z3931⟩,⟨(R u18 Z1094 18),Z2093,(R (R Z3198 u61 61) u64 64),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4158 u56 56),(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1366 u59 59),Z2337,Z3635⟩,⟨(R u79 Z660 79),Z1536,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z940,Z1866,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨(R Z1155 u55 55),(R u98 Z2152 98),(R u128 (R u127 Z3295 127) 128),Z4064⟩⟩,⟨⟨(R u40 Z362 40),Z1404,Z2365,Z3721⟩,⟨(R u79 Z751 79),(R (R u32 Z1629 32) u64 64),(R Z2670 u56 56),Z3882⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),Z2972,Z3999⟩,⟨Z1212,(R (R Z2219 u111 111) u123 123),Z3341,Z4109⟩⟩,⟨⟨Z515,Z1455,(R u63 Z2396 63),Z3764⟩,⟨(R u32 Z796 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨Z1051,(R u40 Z2015 40),Z3086,Z4028⟩,⟨Z1256,Z2242,Z3506,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4145 u56 56),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1319 82),Z2307,Z3595⟩,⟨Z618,Z1507,(R (R Z2539 u81 81) u97 97),Z3816⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1811 34) 40),Z2783,Z3935⟩,⟨(R u82 Z1109 82),(R (R Z2114 u73 73) u97 97),(R u128 Z3214 128),Z4051⟩⟩,⟨⟨⟨Z319,(R Z4162 u56 56),Z319,Z319⟩,Z1375,Z2343,Z3642⟩,⟨Z694,(R u63 (R u32 Z1560 32) 63),Z2623,Z3860⟩,⟨Z952,Z1886,Z2947,Z3955⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3317,Z4085⟩⟩,⟨⟨(R Z403 u104 104),(R u32 Z1412 32),Z2374,Z3733⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 (R u1 Z1663 1) 34),Z2680,Z3886⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2990,Z4011⟩,⟨Z1224,Z2224,Z3445,Z4113⟩⟩,⟨⟨Z528,(R Z1471 u61 61),Z2448,Z3774⟩,⟨(R u79 Z805 79),Z1763,Z2732,Z3915⟩,⟨Z1058,(R u40 Z2029 40),(R (R Z3093 u59 59) u64 64),Z4032⟩,⟨Z1265,Z2252,Z3540,(R Z4129 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1286 u73 73) u81 81),Z2257,Z3559⟩,⟨(R u79 Z557 79),(R Z1494 u95 95),(R u128 Z2477 128),Z3794⟩,⟨Z814,Z1778,(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨(R Z1071 u81 81),Z2076,(R u128 Z3115 128),Z4039⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4150,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨(R u79 Z647 79),(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),(R u128 Z2900 128),Z3941⟩,⟨Z1130,(R u34 Z2131 34),(R u128 Z3219 128),Z4057⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1393 u95 95) u123 123),Z2357,Z3686⟩,⟨Z713,(R u32 Z1607 32),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z970,(R u69 Z1898 69),(R Z2962 u123 123),Z3960⟩,⟨(R u32 Z1184 32),(R Z2193 u59 59),Z3325,Z4099⟩⟩,⟨⟨(R u1 Z423 1),Z1429,Z2379,Z3741⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2697,Z3901⟩,⟨(R u82 Z1012 82),(R u40 Z1959 40),Z2997,Z4020⟩,⟨Z1236,Z2232,Z3488,Z4118⟩⟩⟩,⟨⟨⟨⟨Z185,Z4138,Z185,Z185⟩,(R u18 Z1297 18),Z2275,Z3577⟩,⟨Z588,(R Z1498 u125 125),Z2499,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u67 67) u97 97),Z2761,Z3928⟩,⟨(R u18 Z1087 18),Z2088,Z3194,Z4043⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4155,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1343,Z2332,Z3620⟩,⟨Z654,Z1533,(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨Z926,Z1854,Z2921,Z3947⟩,⟨(R Z1151 u55 55),(R u98 Z2145 98),(R u128 (R u127 Z3291 127) 128),(R Z4061 u56 56)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u32 Z1400 32),Z2362,Z3716⟩,⟨Z720,(R u32 Z1620 32),Z2647,Z3878⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2968,Z3993⟩,⟨(R u32 Z1199 32),Z2205,Z3335,Z4105⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1446 u96 96),(R u63 Z2388 63),Z3760⟩,⟨(R u32 Z793 32),(R u98 Z1739 98),Z2707,Z3907⟩,⟨Z1032,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3017,Z4025⟩,⟨Z1247,Z2239,Z3495,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4142,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1305 18),(R Z2299 u61 61),Z3591⟩,⟨Z615,(R u32 Z1502 32),Z2525,Z3809⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),(R Z2779 u56 56),Z3932⟩,⟨(R u18 Z1095 18),Z2096,(R (R Z3199 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨Z300,Z4159,Z300,Z300⟩,(R Z1367 u59 59),Z2339,Z3637⟩,⟨(R u69 Z664 69),(R Z1548 u96 96),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z941,(R Z1874 u5 5),(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨Z1161,(R u98 Z2154 98),(R u128 (R u127 Z3296 127) 128),Z4079⟩⟩,⟨⟨(R u40 Z369 40),(R u32 Z1406 32),Z2368,Z3722⟩,⟨(R u79 Z752 79),(R (R u32 Z1630 32) u64 64),(R Z2673 u56 56),Z3883⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1918 34) 40),Z2977,Z4002⟩,⟨Z1214,(R (R Z2221 u111 111) u123 123),Z3384,(R Z4110 u56 56)⟩⟩,⟨⟨Z516,Z1464,(R u63 Z2399 63),Z3765⟩,⟨(R u32 Z797 32),Z1746,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u69 Z1052 69),(R u40 Z2016 40),Z3087,Z4029⟩,⟨Z1259,Z2243,Z3521,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4146 u56 56),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1322 82),Z2309,Z3596⟩,⟨Z628,Z1509,Z2541,Z3817⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2787,(R Z3936 u56 56)⟩,⟨(R u82 Z1113 82),(R (R Z2115 u73 73) u97 97),(R u128 Z3215 128),Z4053⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),(R Z4163 u56 56),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1381,Z2344,Z3661⟩,⟨Z695,(R u63 (R u32 Z1562 32) 63),Z2624,Z3861⟩,⟨Z961,(R u69 Z1887 69),Z2958,Z3956⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3318,Z4088⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1413 32),Z2375,Z3735⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2681,Z3895⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2991,Z4013⟩,⟨Z1227,Z2228,Z3451,Z4114⟩⟩,⟨⟨Z532,(R Z1473 u61 61),(R u40 Z2450 40),Z3786⟩,⟨(R u79 Z807 79),Z1764,Z2736,Z3916⟩,⟨(R u69 Z1063 69),Z2064,(R (R Z3094 u59 59) u64 64),Z4033⟩,⟨Z1268,Z2253,Z3543,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1288,Z2258,Z3572⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3795⟩,⟨(R Z829 u96 96),Z1780,(R Z2751 u125 125),Z3923⟩,⟨Z1076,Z2077,(R u128 Z3116 128),Z4040⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4151,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1331 82),Z2329,Z3617⟩,⟨(R u79 Z648 79),(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨Z917,(R u98 Z1841 98),(R u128 Z2903 128),Z3943⟩,⟨Z1132,(R u34 Z2132 34),Z3222,Z4058⟩⟩,⟨⟨(R u79 Z335 79),Z1394,Z2358,Z3697⟩,⟨Z716,(R u32 Z1612 32),(R Z2644 u123 123),Z3874⟩,⟨(R u18 Z971 18),(R Z1899 u97 97),(R (R Z2964 u123 123) u125 125),Z3981⟩,⟨(R u32 Z1187 32),(R Z2195 u59 59),Z3327,Z4101⟩⟩,⟨⟨(R u1 Z424 1),Z1430,Z2380,Z3756⟩,⟨(R u32 Z789 32),(R u98 Z1735 98),Z2699,Z3902⟩,⟨Z1023,(R Z1984 u55 55),Z2998,Z4022⟩,⟨Z1239,Z2233,Z3489,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4139,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1299 18),Z2276,Z3578⟩,⟨Z597,(R (R Z1499 u95 95) u125 125),Z2511,Z3805⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1796 u67 67) u97 97),Z2762,Z3929⟩,⟨(R u18 Z1088 18),Z2089,Z3195,Z4044⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4156,(R u69 Z281 69),(R u69 Z281 69)⟩,(R Z1363 u59 59),Z2333,Z3632⟩,⟨(R u79 (R u69 Z658 69) 79),Z1534,Z2594,Z3847⟩,⟨Z934,Z1855,Z2922,Z3949⟩,⟨(R Z1153 u55 55),(R u98 Z2148 98),(R u128 (R u127 Z3292 127) 128),Z4062⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1401 32),Z2363,Z3718⟩,⟨Z721,(R u32 Z1623 32),Z2655,Z3880⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2969,Z3995⟩,⟨(R Z1205 u56 56),Z2211,Z3337,Z4107⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1447,(R u63 Z2390 63),Z3762⟩,⟨(R u32 Z794 32),(R u98 Z1740 98),Z2710,Z3908⟩,⟨Z1038,(R (R Z2010 u111 111) u119 119),Z3071,Z4026⟩,⟨Z1248,Z2240,Z3496,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4143,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1306 18),(R Z2300 u61 61),Z3593⟩,⟨Z616,(R u32 Z1503 32),(R (R Z2537 u81 81) u97 97),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2781,Z3933⟩,⟨(R u82 Z1103 82),Z2102,(R (R Z3200 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨Z307,Z4160,Z307,Z307⟩,Z1369,Z2341,Z3639⟩,⟨Z671,(R Z1552 u96 96),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z948,Z1881,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨Z1167,(R u98 Z2157 98),(R u128 (R u127 Z3298 127) 128),Z4081⟩⟩,⟨⟨(R Z401 u104 104),(R u32 Z1407 32),Z2370,Z3724⟩,⟨(R u79 Z755 79),(R (R u32 Z1631 32) u64 64),Z2678,Z3884⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2978,Z4005⟩,⟨Z1215,(R (R Z2222 u111 111) u123 123),Z3432,Z4111⟩⟩,⟨⟨Z521,(R Z1469 u61 61),Z2435,Z3771⟩,⟨(R Z799 u15 15),Z1751,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨Z1053,(R u40 Z2020 40),Z3091,(R Z4030 u56 56)⟩,⟨Z1260,Z2247,Z3536,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4147,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R (R Z639 u5 5) u15 15),Z1510,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2788,Z3937⟩,⟨(R u82 Z1115 82),Z2117,(R u128 Z3216 128),Z4054⟩⟩,⟨⟨⟨(R u79 (R u69 Z328 69) 79),(R Z4164 u56 56),(R u79 (R u69 Z328 69) 79),(R u79 (R u69 Z328 69) 79)⟩,(R (R Z1389 u95 95) u123 123),Z2345,Z3682⟩,⟨Z701,(R u63 Z1566 63),Z2630,Z3864⟩,⟨(R (R Z964 u67 67) u81 81),Z1892,(R (R Z2959 u123 123) u125 125),(R Z3957 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2170,Z3319,Z4093⟩⟩,⟨⟨(R u1 Z417 1),Z1423,Z2376,Z3737⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2682,Z3896⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z2992,Z4015⟩,⟨(R Z1230 u96 96),Z2229,Z3452,Z4115⟩⟩,⟨⟨(R u79 Z544 79),Z1478,(R u40 Z2453 40),Z3787⟩,⟨(R u79 Z808 79),Z1766,Z2745,Z3917⟩,⟨Z1064,Z2065,(R (R Z3096 u59 59) u64 64),Z4034⟩,⟨Z1274,Z2254,Z3546,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
