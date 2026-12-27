import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115288604825) (lf 3473695) (lf 141838208024582)) (node (lf 10403094675) (lf 13893197963) (lf 105563317338136) (lf 10403094675)) (node (lf 1288046537603203086) (lf 66526426882121) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1941677) (lf 1657386792259289136) (lf 1941677) (lf 1941677))) (node (node (lf 84122371432583) (lf 1532077) (lf 3473729) (lf 84122371432583)) (node (lf 47832447049751) (lf 1504245711217672206) (lf 126454441230366) (lf 47832447049751)) (node (lf 35736342700049) (lf 1810645) (lf 35736342700049) (lf 35736342700049)) (node (lf 62125695688721) (lf 134706483585203) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 12953460897) (lf 3473751) (lf 43432789811215)) (node (lf 7969714099905612644488) (lf 941365585509941392) (lf 117660629778496) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 15503777959) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466419) (lf 2039991) (lf 1466419) (lf 1466419))) (node (node (lf 113811198697611) (lf 1035945575462789254) (lf 3309941) (lf 113811198697611)) (node (lf 102815008776339) (lf 16443449557) (lf 1982578) (lf 102815008776339)) (node (lf 15637815465) (lf 129758144315562) (lf 15637815465) (lf 15637815465)) (node (lf 2007221) (lf 2007277) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9799024774) (lf 3959840811) (lf 3359023) (lf 9799024774)) (node (lf 12013723795) (lf 5436448843) (lf 126454038577176) (lf 12013723795)) (node (lf 87971601760398) (lf 136903762026649) (lf 87971601760398) (lf 87971601760398)) (node (lf 1360113478899417102) (lf 132506990543024) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 110511187370119) (lf 12953428125) (lf 3178821) (lf 110511187370119)) (node (lf 100615985504407) (lf 113813011087502) (lf 1425454) (lf 100615985504407)) (node (lf 106113677910169) (lf 14832738461) (lf 106113677910169) (lf 106113677910169)) (node (lf 106114751783081) (lf 1099011914909499570) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 25840603750407) (lf 1745097) (lf 3309923) (lf 25840603750407)) (node (lf 17044376608787) (lf 16309199059) (lf 136352327729216) (lf 17044376608787)) (node (lf 127004935774343) (lf 13282160193960348811304) (lf 127004935774343) (lf 127004935774343)) (node (lf 133603213615283) (lf 1892567) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 113811198828687) (lf 13490512009) (lf 3449251) (lf 113811198828687)) (node (lf 12550660251) (lf 1761367) (lf 131957099724906) (lf 12550660251)) (node (lf 129205167038635) (lf 16175177963) (lf 129205167038635) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 3162371) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 13355786375) (lf 12550824091) (lf 3359031) (lf 13355786375)) (node (lf 954862087519248530) (lf 15906480331) (lf 1277980) (lf 954862087519248530)) (node (lf 18144022470673) (lf 1117012018962432152) (lf 18144022470673) (lf 18144022470673)) (node (lf 96768768688294) (lf 7852679267) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476787339) (lf 1417373) (lf 3359055) (lf 11476787339)) (node (lf 118208171532435) (lf 62127843434569) (lf 1490998) (lf 118208171532435)) (node (lf 864779649745649816) (lf 16242229475) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 132504104607919) (lf 16443662549) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 113809185431691) (lf 56630687948871) (lf 3457383) (lf 113809185431691)) (node (lf 32437673615371) (lf 16309182611) (lf 131955220676686) (lf 32437673615371)) (node (lf 1035923583082487942) (lf 136905372803241) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 837769598330101906) (lf 2039929) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 97317584773263) (lf 15638143177) (lf 86871082516496) (lf 97317584773263)) (node (lf 86322065875085) (lf 14564384979) (lf 86322065875085) (lf 86322065875085)) (node (lf 129205167022219) (lf 15906726061) (lf 129205167022219) (lf 129205167022219)) (node (lf 828762948696850582) (lf 3326211) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 11208417415) (lf 12953542837) (lf 3522871) (lf 11208417415)) (node (lf 47830836387863) (lf 1695823) (lf 105563719991326) (lf 47830836387863)) (node (lf 35736342749201) (lf 14765670602) (lf 35736342749201) (lf 35736342749201)) (node (lf 1450033) (lf 63228563054643) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 175926222979120) (lf 3539279) (lf 13624500363)) (node (lf 7896026202252887867526) (lf 132505178595529) (lf 1523770) (lf 7896026202252887867526)) (node (lf 1417385) (lf 1612345848116297766) (lf 1417385) (lf 1417385)) (node (lf 132504104607913) (lf 1117027414004367540) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 96217938927759) (lf 127007083520135) (lf 3375473) (lf 96217938927759)) (node (lf 10671595675) (lf 14564368595) (lf 131955757547606) (lf 10671595675)) (node (lf 12416524455) (lf 130307900137643) (lf 12416524455) (lf 12416524455)) (node (lf 12148170901) (lf 1121530463204868280) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674638247921714299016) (lf 1486246156249423882) (lf 1179664) (lf 7674638247921714299016)) (node (lf 18144022454287) (lf 14430036119) (lf 18144022454287) (lf 18144022454287)) (node (lf 1417387) (lf 1974385) (lf 1417387) (lf 1417387)) (node (lf 66524279136281) (lf 3547567) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 136901614182553) (lf 3490079) (lf 1138823)) (node (lf 12013707411) (lf 129206509461643) (lf 113259898847256) (lf 12013707411)) (node (lf 87421577519247) (lf 66526426882073) (lf 87421577519247) (lf 87421577519247)) (node (lf 15906218125) (lf 132506789224625) (lf 15906218125) (lf 15906218125))) (node (node (lf 92918464454791) (lf 1532061) (lf 3506497) (lf 92918464454791)) (node (lf 47832446984199) (lf 114363102478534) (lf 128653464518686) (lf 47832446984199)) (node (lf 88521357631641) (lf 1810637) (lf 88521357631641) (lf 88521357631641)) (node (lf 62126769446929) (lf 16309313747) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 106115221553312) (lf 3539287) (lf 43433863553039)) (node (lf 7969822186296669536392) (lf 1728595) (lf 1572928) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 1044962122311188646) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225610018867) (lf 1990887) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 96217938911367) (lf 14027399367) (lf 3252619) (lf 96217938911367)) (node (lf 10671579283) (lf 14564368533) (lf 2031736) (lf 10671579283)) (node (lf 1400875) (lf 1062978719843958954) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 2007261) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1105927) (lf 3959840795) (lf 3440943) (lf 1105927)) (node (lf 14161207443) (lf 7315497035) (lf 131951596797976) (lf 14161207443)) (node (lf 87421510402190) (lf 136903761928345) (lf 87421510402190) (lf 87421510402190)) (node (lf 1360113478899384334) (lf 132506722107568) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 110512261243017) (lf 1581229) (lf 3293509) (lf 110512261243017)) (node (lf 118208171548823) (lf 1712209) (lf 105565330604086) (lf 118208171548823)) (node (lf 106113677910161) (lf 1859683) (lf 106113677910161) (lf 106113677910161)) (node (lf 97318524493969) (lf 2007157) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 43433863667727) (lf 1745101) (lf 3342691) (lf 43433863667727)) (node (lf 17044376608779) (lf 14295916691) (lf 117661569302606) (lf 17044376608779)) (node (lf 100617059360903) (lf 132506789404873) (lf 100617059360903) (lf 100617059360903)) (node (lf 102816619585683) (lf 1892535) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 6420178585566483398790) (lf 14564335817) (lf 3539321) (lf 6420178585566483398790)) (node (lf 12550627475) (lf 1540279456911474710) (lf 133056611369066) (lf 12550627475)) (node (lf 102816082649227) (lf 132507057873101) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396146124410372118) (lf 3187075) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 10134610055) (lf 12550758555) (lf 3424567) (lf 10134610055)) (node (lf 1237015) (lf 14832771277) (lf 136349911810076) (lf 1237015)) (node (lf 35736342749213) (lf 14832787659) (lf 35736342749213) (lf 35736342749213)) (node (lf 96768768688270) (lf 7852679219) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624270987) (lf 864793395117523100) (lf 3440975) (lf 13624270987)) (node (lf 100615985488007) (lf 62127843434513) (lf 126456051843126) (lf 100615985488007)) (node (lf 864779649745649808) (lf 1892455) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 132503030849681) (lf 16443662517) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 87420906365063) (lf 127007486189767) (lf 3506535) (lf 87420906365063)) (node (lf 87421711769747) (lf 1089988771796639890) (lf 136353267253326) (lf 87421711769747)) (node (lf 1035927981128999046) (lf 132506789159081) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089971177462849682) (lf 1693419988130267192) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 114909770817679) (lf 14564270217) (lf 100065222246416) (lf 114909770817679)) (node (lf 14832345237) (lf 14564384967) (lf 14832345237) (lf 14832345237)) (node (lf 837765199746654346) (lf 16175177933) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515577) (lf 3449251) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355901063) (lf 1581243) (lf 3350935) (lf 13355901063)) (node (lf 47832447000599) (lf 1504246261309063238) (lf 113260301500446) (lf 47832447000599)) (node (lf 18143888220177) (lf 14765670554) (lf 18143888220177) (lf 18143888220177)) (node (lf 35737416622125) (lf 16443662563) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 918828892453707914) (lf 175926222979104) (lf 3342675) (lf 918828892453707914)) (node (lf 7896026205551422750854) (lf 114912858284177) (lf 128655343566906) (lf 7896026205551422750854)) (node (lf 1482921) (lf 1612345848116068390) (lf 1482921) (lf 1482921)) (node (lf 132503030800529) (lf 2040051) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113810124972175) (lf 127008023109831) (lf 3457393) (lf 113810124972175)) (node (lf 10537361555) (lf 14832804051) (lf 1884262) (lf 10537361555)) (node (lf 15637749927) (lf 129207851638955) (lf 15637749927) (lf 15637749927)) (node (lf 1515701) (lf 942187) (lf 1515701) (lf 1515701))) (node (node (lf 7674638256168252850312) (lf 13893214411) (lf 131951059927056) (lf 7674638256168252850312)) (node (lf 1288047087694594070) (lf 972895731106496662) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 15906218155) (lf 1657386792527921232) (lf 15906218155) (lf 15906218155)) (node (lf 66524816023577) (lf 3424537) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 9150449853405433594024) (lf 3522847) (lf 1204359)) (node (lf 14161191059) (lf 15772246155) (lf 117657945423896) (lf 14161191059)) (node (lf 87971601793174) (lf 119311441764505) (lf 87971601793174) (lf 87971601793174)) (node (lf 1433647) (lf 132506990739664) (lf 1433647) (lf 1433647))) (node (node (lf 110510650499207) (lf 12953493661) (lf 3522881) (lf 110510650499207)) (node (lf 87421443301523) (lf 114363102478478) (lf 131951999451166) (lf 87421443301523)) (node (lf 88521357631633) (lf 1810589) (lf 88521357631633) (lf 88521357631633)) (node (lf 106114751783085) (lf 16309182643) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 25840603750411) (lf 178126521466952) (lf 3318163) (lf 25840603750411)) (node (lf 7969822190145161576584) (lf 1522279351851835410) (lf 126456722931776) (lf 7969822190145161576584)) (node (lf 96218610196615) (lf 1908841) (lf 96218610196615) (lf 96218610196615)) (node (lf 32439284424723) (lf 1990871) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 113810124955783) (lf 14564270279) (lf 3375481) (lf 113810124955783)) (node (lf 102815008776331) (lf 16443482325) (lf 131956831289446) (lf 102815008776331)) (node (lf 102816082665643) (lf 129207784521898) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 1941725) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 9597689991) (lf 3959775259) (lf 3457327) (lf 9597689991)) (node (lf 14161240211) (lf 14027432139) (lf 136349643374616) (lf 14161240211)) (node (lf 1318945) (lf 1117012018962530504) (lf 1318945) (lf 1318945)) (node (lf 1360112928808026126) (lf 1085497268139327664) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 5033385995) (lf 1581213) (lf 3342661) (lf 5033385995)) (node (lf 100615582834823) (lf 62127843434573) (lf 113261912113206) (lf 100615582834823)) (node (lf 88521223381137) (lf 194621209395299) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849705) (lf 66528306159701) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 87420906365067) (lf 14228750536) (lf 3359079) (lf 87420906365067)) (node (lf 32437673631771) (lf 16309215443) (lf 1687630) (lf 32437673631771)) (node (lf 127005338427527) (lf 132506789404841) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213631667) (lf 1761463) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7600770206283894702214) (lf 15638077641) (lf 3219847) (lf 7600770206283894702214)) (node (lf 12550627467) (lf 1540279456911376406) (lf 133057014022256) (lf 12550627467)) (node (lf 129205167055019) (lf 132507057873069) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617327796375) (lf 3227907) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208351879) (lf 102816351084699) (lf 3473719) (lf 11208351879)) (node (lf 17044108140563) (lf 15906513101) (lf 100066161770526) (lf 17044108140563)) (node (lf 18144022437905) (lf 14832722075) (lf 18144022437905) (lf 18144022437905)) (node (lf 96768768655502) (lf 64329148424243) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476885643) (lf 1581121) (lf 3457359) (lf 11476885643)) (node (lf 118208171532423) (lf 132505178595533) (lf 131953610063926) (lf 118208171532423)) (node (lf 864779649611399312) (lf 57731273252903) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 132503030833297) (lf 16712114389) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 96216999387271) (lf 113812943986823) (lf 3539303) (lf 96216999387271)) (node (lf 87421711769739) (lf 5973385299) (lf 1753174) (lf 87421711769739)) (node (lf 7046832169) (lf 1117020816129196200) (lf 7046832169) (lf 7046832169)) (node (lf 7852171315) (lf 1693419988130136120) (lf 7852171315) (lf 7852171315))) (node (node (lf 6493974569610265067656) (lf 8560262142083443769480) (lf 105562780467216) (lf 6493974569610265067656)) (node (lf 1302559) (lf 14430134471) (lf 1302559) (lf 1302559)) (node (lf 1053937981860438154) (lf 16175177901) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 35737953558553) (lf 3482023) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13356032135) (lf 12550840477) (lf 3375425) (lf 13356032135)) (node (lf 47832446984211) (lf 1504246261309063182) (lf 117658348077086) (lf 47832446984211)) (node (lf 35736342732825) (lf 14765605018) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416622097) (lf 16443662547) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 1171471) (lf 175926222913568) (lf 3359063) (lf 1171471)) (node (lf 84628054252200188107210772) (lf 132505178579089) (lf 133053390143546) (lf 84628054252200188107210772)) (node (lf 1482925) (lf 1612345298024710182) (lf 1482925) (lf 1482925)) (node (lf 7084346957107568115856) (lf 2040039) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 96217938911371) (lf 118211393151111) (lf 3482023) (lf 96217938911371)) (node (lf 10537361547) (lf 16443416787) (lf 1917034) (lf 10537361547)) (node (lf 12416589993) (lf 129758144512202) (lf 12416589993) (lf 12416589993)) (node (lf 12416622741) (lf 942139) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252833928) (lf 15772262603) (lf 86871619387416) (lf 7674638256168252833928)) (node (lf 1288047087694594062) (lf 1777753) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1450157) (lf 1657386792527921200) (lf 1450157) (lf 1450157)) (node (lf 101717107974297) (lf 3359007) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1204363) (lf 1531963) (lf 3195173) (lf 1204363)) (node (lf 10403111059) (lf 1053955576194228362) (lf 1245208) (lf 10403111059)) (node (lf 87971601793166) (lf 119311441666201) (lf 87971601793166) (lf 87971601793166)) (node (lf 1360113478899417126) (lf 132506990739632) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 92919001325703) (lf 1581237) (lf 3547567) (lf 92919001325703)) (node (lf 87421443301511) (lf 114363102445710) (lf 136350046027806) (lf 87421443301511)) (node (lf 88521357598865) (lf 14832803997) (lf 88521357598865) (lf 88521357598865)) (node (lf 132503030849709) (lf 133605898215603) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 43433863536651) (lf 1679561) (lf 3514795) (lf 43433863536651)) (node (lf 1269787) (lf 14430150867) (lf 131954281152576) (lf 1269787)) (node (lf 127005338443943) (lf 66528037642343) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 1990839) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113811198697607) (lf 15638012103) (lf 3424633) (lf 113811198697607)) (node (lf 10671579275) (lf 14832803989) (lf 136354877866086) (lf 10671579275)) (node (lf 129204361732267) (lf 1941613) (lf 129204361732267) (lf 129204361732267)) (node (lf 1396146674501828630) (lf 16376496348) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 11208302727) (lf 12550824107) (lf 3506479) (lf 11208302727)) (node (lf 14161436819) (lf 14832738507) (lf 100066027552796) (lf 14161436819)) (node (lf 18144022470681) (lf 1117012018962530456) (lf 18144022470681) (lf 18144022470681)) (node (lf 792729753094504590) (lf 1990771) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 1482909) (lf 3244363) (lf 10403045515)) (node (lf 100615985488019) (lf 44535523155985) (lf 117659958689846) (lf 100615985488019)) (node (lf 106113677861009) (lf 15705358563) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751783057) (lf 1675403390463148084) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 1630279) (lf 3424615) (lf 96216999387275)) (node (lf 32437673615379) (lf 14430134419) (lf 126457662455886) (lf 32437673615379)) (node (lf 1035927981531660455) (lf 136905372803273) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 133603213598867) (lf 1117025763931635894) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7600842263877932630150) (lf 14027399305) (lf 3383707) (lf 7600842263877932630150)) (node (lf 6862900449933387776138) (lf 1540278906820018198) (lf 136355548954736) (lf 6862900449933387776138)) (node (lf 129204361715851) (lf 15906726093) (lf 129204361715851) (lf 129204361715851)) (node (lf 12282388647) (lf 3293443) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 3506487) (lf 13355835527)) (node (lf 30238650343447) (lf 15906480269) (lf 102265185058846) (lf 30238650343447)) (node (lf 35736342749209) (lf 14161633435) (lf 35736342749209) (lf 35736342749209)) (node (lf 96218677297294) (lf 7718199347) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624369291) (lf 35737953509409) (lf 3490127) (lf 13624369291)) (node (lf 118209782210711) (lf 114912858316945) (lf 136351656640566) (lf 118209782210711)) (node (lf 160532187676712) (lf 1612345848116297798) (lf 160532187676712) (lf 160532187676712)) (node (lf 106114751733905) (lf 16712114357) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113809185431687) (lf 118210990497927) (lf 3211625) (lf 113809185431687)) (node (lf 102815008792731) (lf 7852433491) (lf 126458199326806) (lf 102815008792731)) (node (lf 11879653543) (lf 1925227) (lf 11879653543) (lf 11879653543)) (node (lf 1482931) (lf 1693419987324829752) (lf 1482931) (lf 1482931))) (node (node (lf 7674566190327676371080) (lf 1663051) (lf 113259361976336) (lf 7674566190327676371080)) (node (lf 18144022454295) (lf 14430134423) (lf 18144022454295) (lf 18144022454295)) (node (lf 11879686315) (lf 1080994218401956012) (lf 11879686315) (lf 11879686315)) (node (lf 66524816023607) (lf 3514795) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 7305658333200028598407) (lf 1532085) (lf 3440961) (lf 7305658333200028598407)) (node (lf 30238650327047) (lf 1504246261309030414) (lf 1294366) (lf 30238650327047)) (node (lf 35736342732817) (lf 14094516378) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446959) (lf 134706483716307) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 25840603766799) (lf 1441187618644951072) (lf 3424599) (lf 25840603766799)) (node (lf 6789122479188201341064) (lf 132505178546321) (lf 113262583201856) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 15638257891) (lf 12081004712) (lf 12081004712)) (node (lf 8855301943827497320616) (lf 2040023) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 113810124955787) (lf 127007486173319) (lf 3539313) (lf 113810124955787)) (node (lf 12550643867) (lf 14832836821) (lf 1966192) (lf 12550643867)) (node (lf 11879653513) (lf 129758144512170) (lf 11879653513) (lf 11879653513)) (node (lf 1482901) (lf 876603) (lf 1482901) (lf 1482901))) (node (node (lf 1812111379) (lf 15772278987) (lf 100065759117336) (lf 1812111379)) (node (lf 1288047087694561294) (lf 66526426882133) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 11879686285) (lf 1657386792527724592) (lf 11879686285) (lf 11879686285)) (node (lf 106115288703129) (lf 3440927) (lf 106115288703129) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def p2568379 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c623c81a10951 0xa92279c26b0499 0x113227ac2a904c6 0x11bc1fe444d88de) (w 0x3ec27bc41d07fb 0x102e234840a89f3 0xd1c27144fb889e 0x11bc20e44fd89b6)) (q (w 0x10961fc842489ff 0x100c11f83f70845 0x119e23484668847 0x140e1e98501883e) (w 0x1022183c3070499 0x11bc232450588de 0x142622684648a0f 0x1022285c469083d))) (q (q (w 0x141c208440989fe 0x141e13f831889ff 0x1162286c2cd0631 0xaec126450f88de) (w 0xfe42024511856e 0x10160b6819687f3 0x8fa289c141030d 0x11742004515833e)) (q (w 0x29c0844517881a 0x146e08c84788a33 0x42a28ec1cf0011 0x7dc0f240b7816e) (w 0x64c01983608a3f 0x148e20e823a8a43 0xd72292c3690709 0x13dc07f452786d2)))) (q (q (q (w 0x2ac0844529847a 0x14b603481068a57 0x10da21ac45d0869 0x103e2078437888e) (w 0xc721f9c3f30825 0xc1a223c32304f6 0xfd42064305860a 0x1036210818b060f)) (q (w 0x133422ec0690951 0x104623784108a5f 0x1072298c50107a9 0xfdc20b45338822) (w 0x105e20181e907ef 0xffc21fc469087d 0x10f229bc2ed0a6b 0x14e6232843d88de))) (q (q (w 0x7aa29dc3f307fd 0x9321fbc40307ee 0x7dc27144038646 0x41a29ec4b10986) (w 0x10a4122453f80be 0x150605281048853 0x3a4085454381c2 0x151e02f80088a8b)) (q (w 0x42a2a4c16d0321 0x42a2a5c0e500ba 0x103411e454d80d2 0x154607181048a9f) (w 0x1002237c46f0861 0x102c2094553886a 0xb9c07980908817 0xd1c19d40f383be))))) (q (q (q (q (w 0xb9e21180fe83bf 0x3fa0ecc1d90121 0xd52211c18b0a2e 0x15561c4838704da) (w 0x4122abc3f508b5 0xa1a2acc0ab0246 0xa3e18d831f051e 0x53a2adc15d0379)) (q (w 0xb1c126455d82b2 0x97612e82a88abf 0x242205c40b0319 0xefc26b42e385c6) (w 0x102411e4561877a 0xfa400045638312 0x98c13043e987d6 0x159600d82a687d7))) (q (q (w 0xf5a2b3c0e30011 0xa9227fc1e909fe 0x12321f5c2a907d6 0x9322b4c1f503ee) (w 0xefc269456b8572 0x50419e44cb8996 0x15b60328108867b 0xd9220ac3f50829)) (q (w 0x121a2b7c035006e 0x78c29e81f90252 0x9fc154457189c6 0xe2413682c08ae7) (w 0xcc1b24575870e 0xd1c1eb45778062 0x15ee1b4835e8af3 0x1082218c50f0861)))) (q (q (q (w 0xeac1f343f587ea 0x143e00e81948843 0xf9a1fac3f508b5 0x7dc24c445b86d2) (w 0x15fe1f2835c8afb 0x16061de83bb0661 0x160e1e383cb0661 0xc64201c3210805)) (q (w 0x3ac167831e8b0b 0x162604581048b0f 0x162e11d853303cd 0x5d2210c3670841) (w 0x3ac18d458d82f2 0x5e40be81928b1f 0x164e0ab81928b23 0x65c0ab801902a5))) (q (q (w 0xd40cb45958326 0x105620a84508b2f 0xe12228c2b9054d 0x142c11d434b8696) (w 0x3a410b44138826 0x166603280088a17 0xc7a2cdc0630011 0x19428c459d84fe)) (q (w 0x167e0fc84c88a33 0x113a2d0c2cd063d 0x96c154444f88d2 0x168e071810a84b7) (w 0xe141c4816106a9 0xcec20a81e886ab 0x16960ed8242882b 0x41a0e8c1d703a1)))))) (q (q (q (q (q (w 0x73410b45a7809a 0xb8617083e6839b 0x16a6191827d0639 0xa1a2d5c27f0545) (w 0x16b618d8319006e 0x14ee0f3853b01fd 0xa922c9c593032d 0xd722d7c037005e)) (q (w 0x49c084436f86de 0x36606c81068b63 0x3fa2d9c28506c9 0x3ea2dac2eb0a6a) (w 0x16de05085378a6e 0x9120e6c1710399 0x109c20c442d885a 0xa9400b82a28833))) (q (q (w 0x3ea213c2a304c2 0x10ac12245b98142 0x10ae076831e848b 0x8ea2ddc32107cd) (w 0x4122dec3d70a02 0x20c0ec45bf8112 0x7661f780008107 0x21f7c3f10001)) (q (w 0x101c09b400187da 0xfb623483fa826f 0x209bc46d026d 0x11140ec400188c6) (w 0x916222824483b3 0x9121f7c41b07dd 0x2e2122c30105fe 0x163410b43f18026)))) (q (q (q (w 0x101e003808d07f7 0x109a20dc4250479 0xdcc1aa444584f6 0x118e2a980fc86ab) (w 0x6041bb44698542 0xdde1f7844a8303 0xf5a225c03102e9 0x6641a2823f0a02)) (q (w 0xa72236c389070a 0x118e02082b308c6 0x14061bd84310535 0x222c6c36706b9) (w 0x115c1a445c1802a 0x14c0844137826e 0x6060c083e68693 0xe0222bc3b507cd))) (q (q (w 0xee21fac23f07ea 0x9321dcc3e703c2 0xb82193c3270652 0x98c1c242e185be) (w 0x9b41c3432984ce 0xa44143426d8712 0xdac13e835c8523 0x170e142831c86d7)) (q (w 0x75c0e945c581da 0x14922e4c2170b8f 0x8ea138c26b04e2 0x23416945038a06) (w 0x23c20345cb863a 0xc2c184824c880f 0xb7c14984f28613 0x13ce2e583188617))))) (q (q (q (q (w 0xdba06dc0db0635 0x9dc2c6436f84fa 0xa4e149824c8b1b 0x5ca16cc2d90a0d) (w 0xb74283417b82f6 0x115c12642e585ca 0xb8418644578806 0xb62186c36904e2)) (q (w 0x100c22d42d985be 0xe540f342df85ca 0xe5605080fe85cb 0x172e16880eb063d) (w 0x93215ac2b50ad5 0x9c61b4827105c2 0xc6a170c1cf042d 0xec416483a90422))) (q (q (w 0x15ae165831a8423 0xee206dc2d101b5 0x9321b9c24b06e6 0x2bc0824295852a) (w 0xcde19683368b9b 0x85a0fdc1fb096d 0x5c410b45cf82da 0x33c06883ee8ba3)) (q (w 0x174e074831e81a3 0x42a2eac1d7042d 0xaa22ebc0e3014a 0x54c0cb45d980c2) (w 0x740cb45db8b26 0xc7404683188bbb 0xcbc1d483ce811b 0x39407080088bbf)))) (q (q (q (w 0xc3c12483108bc3 0xc461008242861f 0x142419d41b7836e 0xbe405c450987ae) (w 0x51c0c842f98036 0x7fc100813e8bc7 0x111c129824c83ff 0x75423083ae8bcb)) (q (w 0xa6c145837a83ab 0x11642298437055a 0x100c18d428b889a 0x10de15c82a2875f) (w 0x114e09c81a70aa9 0x168a230c28d0581 0x22400445a38162 0xc7416d82928113))) (q (q (w 0x1542149c263063e 0x5ac2e445518162 0xade15b84788bcf 0x12422b3c0e70acd) (w 0x5ec1ae45e9864a 0x2c4082417b86ca 0xaa414982a48bd7 0x17b607381068527)) (q (w 0x61a2f7c27f06c9 0x10440f241878812 0xb6c18e41e5883a 0x2e2204c42b05a6) (w 0xb4a2f8c003000e 0x50426d45f385b6 0x114612a84508beb 0x17de12682c9075d))))))) (q (q (q (q (q (q (w 0xe122fcc26504c1 0x12c23845fb869e 0xfc23b44718086 0xa7a238c4710936) (w 0x17d4258429f84a2 0x17fe04b82e68bfb 0x14ea300c36d06bd 0x94415046038142)) (q (w 0x12fa302c4d109ca 0x12c24c4607833e 0x69409f4609897e 0x18c084460b8352) (w 0x38c2a0460d814e 0x64401785c08c1f 0x59409f45c18326 0x166e02e859a8c23))) (q (q (w 0x184e26282510981 0x64230ac3c3078a 0xd220acc15d02b2 0xdd42294617824e) (w 0xdc61b8835e8c33 0x178425c461b82ce 0x18761b483868bc3 0x17aa30fc0d30bd5)) (q (w 0x18c08545eb81c2 0x42a311c0b50c43 0xb8c05f462580de 0x9e0538027018a) (w 0xd9205fc15f017d 0xf0c2ef415f82da 0x1c2c4828e85c7 0x51402a818e8b13)))) (q (q (q (w 0x640ca418f8356 0x37418e45df8026 0x92c16040dd850a 0x6d40dd813e8c4f) (w 0x7860f0845a836b 0xc6a314c2bf0499 0x103c0c5462b81be 0x18be13f82a48c5b)) (q (w 0x18c625b830308fd 0x138c319c303090d 0x148231bc4d50c6b 0x56c0ca452182de) (w 0x146c24f415b82c2 0x18e602584ac8a37 0x6da28dc51b0985 0x18cc26a41b7825e))) (q (q (w 0x16ee1d885ba8c67 0x17ea0eac39303a9 0x29c30b45fb8572 0x9e09d80268c2f) (w 0x11122c4c0e30b11 0xc841084445848e 0x179e00385e68423 0x3ba013c005004d)) (q (w 0xa4a31dc003000a 0x94419d463d84fe 0x4ec1e581508c7f 0x2a6054810482a3) (w 0xd7c1ae803902e5 0x2bc059800882e7 0x11e415984cc8c83 0xc14183ea8c87))))) (q (q (q (q (w 0xa5e14b803a8507 0xaa2322c1c7027d 0x12ba287c0670a1e 0xd1c1e946318c62) (w 0x32c06483ee8c8f 0x32e06f831c8193 0x65a1f7c2850855 0x3ac2e0442b8296)) (q (w 0x192e128849a8c93 0x7e4181809b09fd 0x133c0a084ac89ff 0x13ee27d818a8c9b) (w 0x138225ec3db0979 0x89c09f464f87b6 0x13aa329c22b0ca3 0x12ea275c3df07ba))) (q (q (w 0x12ea25ec4eb097a 0x121225dc3dd07b6 0x1052242c0a1012e 0x26425744158282) (w 0x11e204cc48508fe 0x103c14e4115822a 0x50427344858312 0x12c15044af896e)) (q (w 0x7a232ac25109d7 0xe4419c46578142 0x5a41b8439187a6 0x19660cf823c86e3) (w 0xb9a32dc04b0999 0x6fa32ec19d007e 0x5140ca41bf82ba 0x19860d5813e8cbf)))) (q (q (q (w 0x1502331c08d0011 0xb442c7454181a6 0x199e13f808c8ccb 0xc7a06ac0d50b4d) (w 0x19a616883a906b6 0x19ae0d681a7027d 0x100a1a6c34d0c39 0xeac22d466d84da)) (q (w 0xc4609483108cdf 0x19c62bb80350525 0x766024804503b1 0x1272339c3690711) (w 0x19c41b2449d8132 0x18a615e86288ce3 0x115a33ac2bf0695 0x7dc11d42bd857a))) (q (q (w 0x19e60fb848e8cef 0x3fc28bc5170319 0x66415580788cf7 0xcf6128833c8cfb) (w 0x162a33fc067032d 0x1252340c1f50136 0x7ec23f46398c72 0x167c24041fb8ad2)) (q (w 0x26c23e447f8ad2 0x180223ec2e90132 0x12c07f459f82d2 0x1a0e10f813e8c03) (w 0xf6c27646858442 0xe41ac82908d0f 0xa4627d833a8073 0xcee0a0862d053d)))))) (q (q (q (q (q (w 0x7aa27dc5330cad 0x50431f440b8816 0x124e33c84928a67 0x13720bbc177027d) (w 0x6e4329462d8c9e 0x128c1ef84968373 0x13741ef84b8892f 0x44608884908947)) (q (w 0x139231fc2850011 0xda40b9464f84a2 0x194e0b8836482e7 0xd222f6c04d0bd9) (w 0x60c14b46578166 0xa5e0f1847c8307 0x197206ac12501a9 0xcc204447d8232))) (q (q (w 0x189e12486268cbb 0x86c33cc3dd0971 0x1a2e1e384e10d13 0x22325c64b0941) (w 0x5440f840d581aa 0x19e4270415183ae 0xace159829e83af 0x1222346c1cb0011)) (q (w 0x127a26bc4d70606 0x1242088c4790222 0x6a4121410f821e 0x49609285cc8d1f) (w 0x16c22a1c1270a85 0xf941b045b180b2 0x1a4e0b185628d23 0x61c11e4695842e)))) (q (q (q (w 0x5ee13f817a830f 0x85a2d9c16f0b65 0xc6a34bc16d0396 0xf1c3434699864a) (w 0x17405b468789d2 0x1a6e0768008816f 0x220a8c1db02a1 0xd5412646978d2e)) (q (w 0x1a760bc857a86ab 0x50c0c8417382e6 0xdb4229469f835a 0x114e1f2866c86db) (w 0x19b613282690185 0xa8a309c613097d 0xbc1f546a1856a 0x3b42044037806e))) (q (q (w 0x38c2b54409800e 0xa042d7831c8ad7 0x14540cf840c8b5f 0xb3e167858e881b) (w 0x1272204c2810811 0x2d41a44297852e 0x12762f8810a8693 0xea2e1c0e70b85)) (q (w 0x1de03b807b02fe 0x41a0bfc16b0bb5 0x19408545778aee 0x15ca352c0b50d47) (w 0x774048425f84be 0xd7a0eec0c1018a 0x11fc25546a78426 0x121c08a849e88ff))))) (q (q (q (q (w 0x121c0908478822b 0x1a3e100868e8243 0x130c2488113093d 0x1aae20b80fa8d53) (w 0x8ca136c36904d9 0x48426142338276 0x1abe0fd823e8d5b 0x1562358c51d07f5)) (q (w 0x5ac004455981ae 0x13940a084b48d67 0x105e20b86008d6b 0xe1235bc141012e) (w 0x13dc32c438586a2 0x2400981968d73 0x10aa35dc1cb03da 0x64c254442b8026))) (q (q (w 0x26414b84948d7b 0xa5e0a0840a8133 0xbba205c53505dd 0x3413a453584a2) (w 0x540a94275802e 0x16c62d884a88d7f 0x3ea03ac13100e9 0x1fe04a80bd00fe)) (q (w 0x148a04ac0e50ba1 0x4a408240bd87fa 0x9ac13285aa8a47 0x19fc030800884cb) (w 0x72c043821684d7 0x16442c9813e8ba3 0x10c414e459382d6 0x1b062a6828e8863)))) (q (q (q (w 0xaf2361c0b10011 0x5741c542bd857e 0xe2e1a883d906a2 0x12a213ac27508a1) (w 0x160c17146c5832e 0x7ec23f42e38752 0x11a6063846888ff 0x1b1e18c83af04ee)) (q (w 0xede1db81db07b1 0x15ae12684030ad5 0x12f22fdc5fb08ad 0xe2c1b4813f043e) (w 0xeec1268375076a 0x12f61df84450bf6 0xdd41f0838b027d 0x17ec25e834f076e))) (q (q (w 0xd3e1de83bf088a 0xe2e1dd868503ad 0xf640ae861d0c59 0xd4415a83bb076a) (w 0x18b21a7c34f0716 0xd3c26643518776 0xe2e0258100869f 0x1ec07880130181)) (q (w 0x127203ec02100fa 0x22060c1750896 0x1afc0c840f181d6 0x23c0e943b58326) (w 0x5b41f2835e876f 0xf860b6857a87b3 0xeba09bc155026d 0x27c064415585ba)))))))) (q (q (q (q (q (q (q (w 0x12ca04fc0fd01fe 0x10b2064c4b70af2 0x165207fc2b1055a 0xab60b585e70786) (w 0x1a12158c1ad0cbd 0x7bc10b41438286 0x65c017865c83df 0x1c0a183c7079a)) (q (w 0x5f409f42dd82d6 0x5660ed819102b2 0xd92216c20f0321 0x11bc274860504ee) (w 0x46411e841d07b6 0x65c01e8063094a 0x6ac23d820f0cfe 0xcc4276842d0332))) (q (q (w 0x5940be8190885b 0xf3426c842d027e 0x71c0a183c70796 0x131c16e81cb0012) (w 0x5640f841cb8d16 0x1a1a0a1c1430396 0x50e0a1815982da 0x220e5c4f90475)) (q (w 0x50c0cb842b005e 0xb740a5869a85bb 0xb760a185d1042e 0x131c25281190a51) (w 0x664305805d08f6 0x64435d803d009e 0xb740e381ed032e 0x13e0ac81430126)))) (q (q (q (w 0xc6a08cc5c70129 0x5661ce814387c6 0x71e09c83750aa9 0xd3a0f6c2590685) (w 0xb54162425984e2 0xad2162c2ed05de 0x198a15cc2b905be 0x18bc13f85af002e)) (q (w 0x9fc33840178b56 0xb7635c80fc85ab 0xa3a16fc43106fd 0xd0e00380eb080e) (w 0x30a065c3250195 0x58429240298052 0x21406141618ce6 0x80c1df82d30116))) (q (q (w 0x924123802b0612 0x21613f84f48057 0x1012101c1f50bfd 0x64e0b6819302ae) (w 0x67c34a80c705b9 0xc260fa81e885bb 0xd3e22a846b0721 0xdfe050840b0729)) (q (w 0x121c24f81170985 0xe7630384d08723 0x101e300855309d5 0x137a205c04b0941) (w 0x88c354442b8c86 0x10c60b6835e885b 0xda222c09b05d9 0x108c24f40378006))))) (q (q (q (q (w 0x1922211c4df09e2 0x2f42dc446b8426 0xdce191837288f7 0x13720f2c1e50a29) (w 0x2cc08543db87b6 0x18b224ec0e900c6 0x1a6435444b7878e 0x242968588897b)) (q (w 0x41c01880130896 0x1aa40748217020a 0x88c086821b0442 0x34c09240318946) (w 0x48e0918540824b 0x1f2101c1170405 0x1c08c407d825a 0x4b602e85928233))) (q (q (w 0xea226cc04b0951 0x19c32f43a982b2 0x13a6053862089bb 0x65430881ab0269) (w 0x88c10d8217043e 0x2e40858019020e 0x65608584b705d2 0x22c0a1c14305c5)) (q (w 0xeec174810b032a 0xb4400441958c5a 0x6540348063051e 0x3a410b816b0c5a) (w 0x85c11080c0832b 0xba425b819501d2 0x5041e184da8183 0x8ec20e841103d2)))) (q (q (q (w 0xeec26184b10ae2 0x112c08581070126 0xc425b862d0952 0x3a410b821b0442) (w 0x29416886c0832b 0x6540b584e90012 0x30431680e9042e 0xd1c27f40c18946)) (q (w 0x86c25141958282 0x91c1f185ac8897 0x18b41dd84e2848f 0x181432c861487c7) (w 0xf0c14c804b080e 0x12a4330846a880f 0xa341108355080e 0x10d41e1858504ee))) (q (q (w 0x3ec1fe841d0802 0x118c23a44ed818e 0x11ac0cc823d098e 0x107427684070952) (w 0x3ec20083fd086a 0xa341aa8277018e 0x1362203c3c30b0a 0x94423986c7031e)) (q (w 0x12cc09f800908c6 0xd5420380a1096a 0x9dc14682210426 0xf4412683230b0a) (w 0x3ac07680c70786 0x112c01884b7048e 0x5641d883b30532 0xf8c1e882e905c6)))))) (q (q (q (q (q (w 0x30424f84a30c5a 0xa362be8494848f 0x14d209bc19b026d 0x10f425884db0142) (w 0x8ec261419b883a 0x18b41e1849f0336 0x112c0608031096e 0x12dc29e82470586)) (q (w 0x66e1f183d10896 0x130a123c4b70961 0x95415342e38896 0xfd41e184fc84ab) (w 0xaac28884790346 0xf422884df04aa 0x14f4018862d072a 0xf4425b84b10896))) (q (q (w 0xa0400480bd07c6 0xc6c18e85f70592 0x19941718031088e 0x112c316853d0946) (w 0x9561f183d1096e 0x14f412a80c708f5 0x112c01884b70962 0x13341f182e307a2)) (q (w 0xc540a142558336 0xe5401e84f50626 0xf4417480310c5a 0x9541f18403048e) (w 0x50c0fb80bc8287 0xf8c17182470062 0x30424f819b099a 0x30609980c48063)))) (q (q (q (w 0x50e27a82950549 0x18b401883c509a9 0x43e08784868337 0x1b20b3c1670769) (w 0x13ba123c005000e 0x95625a84c703ee 0x134214ac65b093d 0x85a152c4a50096)) (q (w 0xa9e07581cf0cd2 0x65a171c1f70b15 0x7dc209426b84d6 0x17cc18f43b18a3e) (w 0x89408843b3863a 0xf8e34c813487a3 0x1282203c64f09a1 0x11e2223c4b30142))) (q (q (w 0x47e24884c3023e 0x112e086868f0a35 0x452228c3bb03ad 0x18c4064444b8896) (w 0x10c0d0833a8193 0x18b40e4819a8343 0x47608e84908677 0x932138c37304e1)) (q (w 0x6f216cc2d904ca 0x173a231c67302c2 0x36428d44738a3a 0x130a06cc10d023e) (w 0xc9c28344758d16 0x92431e82c90c76 0xcc4109836488f7 0xf1c13f83cb0766))))) (q (q (q (q (w 0x12ce1e380050c5a 0x5dc32281fd03e1 0x7f6009856483e3 0x24226cc3c703ad) (w 0x12ca276c0c30276 0x1022259c4d9079a 0x160c2bf4409879a 0xf1c316827f063a)) (q (w 0x12cc1e3840901e2 0x16720ebc3c703ae 0x5fa043c08b010e 0x148a0bfc00300c2) (w 0x13fc27144098156 0x18b2259c4b1090e 0xb540bd44f18b3a 0x13d6073853e82f7))) (q (q (w 0x118e339817d08c5 0x6600c80130809 0x111227cc1f903d1 0x114c22d43038606) (w 0x75c1db859c888b 0x8dc1c044ff8c5a 0xf0c270423787a6 0xeee1dd84e08703)) (q (w 0x13321e1c3c509c1 0x12c423c84df0342 0x68621584a909b6 0x136c26f83470965) (w 0x108a1e2c4e30bfa 0x17f423c80a1007e 0xd4c1c644238962 0xe661cc83ba871b)))) (q (q (q (w 0xaca1cdc39b09c1 0x164409f40418082 0xace0b685d50326 0x140cd851d0c59) (w 0xb8427044b3800e 0xb3616684e085c3 0x13821e3c3c709c1 0x147427041c98392)) (q (w 0xe9e1d384e08a3b 0x13821d1c3a309c1 0xe3c0e9439f873e 0xb2616484e083a7) (w 0x1382169c38f05a5 0xe9427042d185a2 0xe861d084e0874b 0x13821e7c38f079d))) (q (q (w 0x168427041cf839e 0xcc61c783308a3f 0xee20e6c1cd09c1 0x16ec27043b9871e) (w 0x13ce1c784f28a47 0x138229ac5cb09c1 0x36c27042118422 0x14fe2fb84e081b7)) (q (w 0xdca2a0c38f0bcd 0x14342704373871e 0x154e1c785c68a1b 0x13822b2c6b109c1) (w 0xe3c08c415982b2 0xae1c7802a8233 0x13822bcc38f0b91 0xe3c1d943a98752))))))) (q (q (q (q (q (q (w 0xa9e15384e08767 0xeda239c47309c1 0xe3c27843b7871e 0x11ee23d84e089e3) (w 0x13fa138c38f04e1 0x34c08f438f871e 0x13fe074862289c3 0xf622bec0690581)) (q (w 0x11cc16783c90662 0x2407484ff0966 0x17415643d989fe 0x3a41ec80b70a96) (w 0x1740b785da816f 0xfdc080405d8006 0xab61a480d482df 0x13ca16cc2d907b5))) (q (q (w 0x13ca1ecc24b04fa 0x92e125827d0646 0x71a0edc1db0409 0x71e1dd817d0702) (w 0xcc41ed859f08a1 0xf6a102c3bd038e 0x884198861902e6 0x71a102c1c7040a)) (q (w 0xcfc1af41c787b6 0x5e41028387038e 0xed20e3c37502fa 0x140a102c13902ca) (w 0xf4428d432383ee 0x121c08e84c2867f 0x17b42a88008823b 0x1a3c32843758692)))) (q (q (q (w 0x1a2435443b58456 0xfde1f2858e87a3 0x4fa279c4250cb1 0x3942a0415b82b6) (w 0x18c0a6819681cb 0x3842ea813e832f 0x5341ed816d0012 0x51e1e580e5028e)) (q (w 0x11bc27fc29d0999 0x8f42614503883a 0x174c13b842b0a06 0x4140868685035a) (w 0x3842e78089011e 0x1a401e819901ca 0x10140cb800900b2 0xf2c072854902da))) (q (q (w 0x86c25483db028e 0x22c009854681c3 0x146c028800881cb 0x65e29c83d6828f) (w 0xe940cd450385d6 0x2ec009801b0ae6 0x15cc1ed81d70116 0x22c05d80130036)) (q (w 0xf6c164453983ae 0x66c1d081808a83 0xe8617b85388303 0x6040fec2b503f9) (w 0x9ec13f854105a6 0x75c04580b90626 0x2240cd40b985ee 0x2e4053827f0502))))) (q (q (q (q (w 0xe8407282930742 0x15cc0e8819a8173 0x3a408181d70116 0x22072c0b90742) (w 0x2e407380e50036 0xf6a05cc3a10116 0x26c27c40e586d6 0xc9c33783228207)) (q (w 0xda41c3826d068a 0x9ee04285848303 0x52c2d980f10d2d 0x3c619983310cf2) (w 0x1a5c3548469093d 0x135402a805904a2 0x66426682df0856 0x6441b38277007a))) (q (q (w 0x57c1e684050446 0x3c433c816d0862 0xccc19883790b66 0x18a41c440558d16) (w 0xf6c0b6857881e3 0x45c0fa84168297 0x14e029810a822f 0xb4e01e85450cf1)) (q (w 0x23618e808d01dd 0xbec01c83170af1 0x9fc12482570772 0xdea01cc2cf07b6) (w 0x113422c837d0cfa 0x1344326834703be 0x127a077c4cb099e 0xd9c1b480ef0096)))) (q (q (q (w 0x12a43538471007a 0x93c00e8011080a 0xebc31582fb0076 0xf417480390abe) (w 0xdc41df83cd04fa 0xb3c00483c90662 0xb4c1ed827f0cf2 0x55c10d80748023)) (q (w 0x1a0a01cc01f029e 0x12a423880390046 0x64c3414023807a 0xbc4315803b0046) (w 0x24008830505e6 0x9f4169803d059e 0xcc41b883cd04fe 0x461ed86790792))) (q (q (w 0x52c254803908e1 0x4c203ac03d000a 0xf423880770436 0x10140c9815281df) (w 0x1d407784a90263 0xbec182830b04e6 0xf3413f82d3007a 0xec1898403062a)) (q (w 0xcc41b88011064a 0xf6c13e86790792 0x504205864c80eb 0x20c10b8163030e) (w 0x6640df84c30186 0x3bc03b8079025e 0x4c425484710c72 0x9a413182670a4a)))))) (q (q (q (q (q (w 0xec03a82f304ae 0xc94201832107a2 0xf341b88011062a 0xb4c01e83c90662) (w 0xf6c13f827d0cf2 0x57c0a683308023 0x8a01dc4050012 0xe2011c3cd060a)) (q (w 0xbec16380910186 0x4ec11181830046 0xdc41e6855d029e 0x11c4198836f06ba) (w 0xec25482d304ba 0xf433c80110b0e 0xf24007801d07b6 0xbd412b8584801f))) (q (q (w 0x9341638584803b 0xdbc00e801f004a 0x11c400783c90662 0xec25482d304ba) (w 0xf433c80110b0e 0x442c3800907b6 0x161c004400f8cf2 0x173c14a84a88023)) (q (w 0x4413f800901d6 0x1b0c00783db0112 0xa52008c679001e 0x12a401e801b0ae6) (w 0x4405a83db0032 0x3e1ee84b9001e 0x19e40b886910b89 0x3e1ed800f050a)))) (q (q (q (w 0x1892008c13902cd 0x34c0038005024a 0x31c1594019815e 0x6e1ca85b9007a) (w 0x161200ec097022d 0x6642b1401f84fe 0xf64165824c8047 0x40a012c3270636)) (q (w 0x13dc1ca40398282 0x43c24f403b8cee 0x1de34581d080eb 0x96c0eb80350bb5) (w 0xa4c03080030502 0xa4a03cc0610502 0xfac2ec83410b2e 0xa04001806100f2))) (q (q (w 0x12a4211849e80c3 0x20e140829280f3 0x51c069c22d0221 0x17c02880070006) (w 0xb541ed40ef8106 0xa0428f83c90662 0x18d42da849e821f 0x9a41dd81dd0132)) (q (w 0x3bc01e85e50bf2 0x75c00180bb09aa 0x1c1d9808300be 0xc7c16d82c3021e) (w 0xa0418e83250806 0x1a841c080788177 0xc9410d81330176 0x20c02f805100c2))))) (q (q (q (q (w 0xecc0eb84d501de 0xc7416d810f000e 0x1462518281063e 0xc7c02883a305a9) (w 0xa0408780070766 0x50c190850c80a3 0xb541b082830662 0x14401780350502)) (q (w 0x12ec1e18036806b 0xd601a805101da 0xde02880ed0cf1 0xd601b83810069) (w 0xde01a86670011 0x10a2028c2cd0635 0x10c0c4406187d2 0xb941ea4043833a))) (q (q (w 0x10dc213407983ee 0x2ee298823e8107 0x112a077c19907e9 0x187c156410f8356) (w 0x4962d38008822f 0xd2410385eb0bc2 0x46c1ba84788263 0x121c086822d0922)) (q (w 0x46c11680748237 0x8ac0db813e8237 0x34c113811b0267 0xc4410080be81a7) (w 0x2205fc081027e 0x1024295802f0a32 0x4fc11680268273 0x2fc09c806f03fe)))) (q (q (q (w 0x1024295802f0156 0x46c06982270456 0x1a3c09f4027821a 0x9c0a1c22b0273) (w 0x9e086811b044e 0xd2411580bf0011 0xbc0558227004e 0x34c204810d0a56)) (q (w 0x19e41e140278236 0xbc013842c805f 0x434098811e8157 0x2fe01780ab004e) (w 0x2fc2ac81170d59 0x434013802f0156 0x1dc07185be804f 0x1a405c81088157))) (q (q (w 0x42178278817f 0x34e0d384a88003 0x12a2084c1650951 0xe640f541178b22) (w 0x12a208dc141067a 0x13dc00d41318036 0x12a200dc4a90476 0xcd426d41478566)) (q (w 0xe041eb81030606 0x7e423383f3087e 0x10fc03c82ea8297 0x12a203cc46707e6) (w 0x694008405580aa 0x57c25440118d16 0x54e0d38204829f 0x12c20abc1b301e1))))))))) (q (q (q (q (q (q (q (q (w 0xddc196415f8142 0x2841e184d482cb 0x60e181848082cf 0x9b412681550889) (w 0x100c0f0415586e6 0x6d41a6813e8327 0x69e33c8380833b 0x6d615c8403002d)) (q (w 0x6de12982bb0545 0x6fe2d4826d0a7d 0x74622d839f02e5 0x124c24781670b15) (w 0x57c17184b083bb 0xc9402884d509c6 0x33410584d903ba 0x14633c80c70972))) (q (q (w 0x8ca0d1c1a307e9 0xda40d985550302 0x74418c4181838e 0x19cc078840308c2) (w 0x3c61b4852304da 0x72a0d9c1570951 0x13540af84b103ee 0x136402884e30786)) (q (w 0xb400040518cf2 0x614f82a10512 0x6d415c83290105 0xb613f83c306d2) (w 0x18a2028c0510985 0x20e1b481610a46 0x10ec219843f0589 0x3e406780d10002)))) (q (q (q (w 0x9c26a825101ee 0xa4405685fc8003 0x57425480c50096 0x12f403e81990356) (w 0xbb417782fd0586 0x146c1c88021021a 0x135407a84db04a2 0x43c03d407d804e)) (q (w 0x4041c5803d0952 0x43403e844307f2 0x3d428d83910042 0x13541e3815e8043) (w 0xeac11b407b804e 0xd9c233845907ce 0xa6c280843308de 0xdec210823680fb))) (q (q (w 0x110421e855708ca 0x9dc18c82c305de 0x1ec01082ab00fa 0x135426682510002) (w 0xf7c27184db004e 0x374004800b0972 0x20c26f84fd01b6 0x17a41178231027e)) (q (w 0x128c28d86a90226 0x69c02880f50cf2 0x5c16485108003 0x146c2f480010a0e) (w 0x3d433c81130946 0x19ca000c4c300a2 0x15d2005c369057a 0x4fa00bc36906de))))) (q (q (q (q (w 0x6a40d781a5067e 0x4e2010c10d0486 0x1460868229044a 0x5bc08082090a2d) (w 0xaa42ee85da80f7 0x334116849080fb 0x18cc09783b48107 0x10412884790a6e)) (q (w 0x16ac13780c28083 0xf5c127848703e6 0xffc23385b70296 0x30a056c2650b72) (w 0x19b2061c26f03fe 0x18cc06185ab03fe 0xb442ce8081015a 0x2140338009010e))) (q (q (w 0x8b4046840304ca 0x104266803504fe 0x2842dc8401086a 0x138c27e83c309aa) (w 0x4407a84db09be 0x20c2588451034e 0x106251868b07ba 0xa5c01e863d0529)) (q (w 0x82c106816709b6 0x2061ee80f5018e 0x592046c3dd02cd 0xce40248045038a) (w 0x17f427e807b03d6 0x113c1ee84db09be 0x23407d83ff07e6 0x128c1ab868b0102)))) (q (q (q (w 0x11440d380410952 0x1d2020c68b0962 0x1694116813f0402 0x860d7810d0042) (w 0x8408a80510221 0x460d380f50022 0x15cc126847b04c1 0xfc31782b7010a)) (q (w 0x17f403d803d052a 0xf7404180110952 0x9c26a84b10142 0x3d434584a30082) (w 0x18ec0364011834e 0x14840ad8157037e 0x8b430e82270a46 0xdb40d880f506d2))) (q (q (w 0x69c0168451034e 0x8600884a307ba 0xf7401fc1b901e1 0xb400884a30042) (w 0x4425183dd034e 0x11141cd80168023 0xda429181b102ae 0x4600884b8802f)) (q (w 0x7e4010c1970605 0x2fc034827a8083 0x21c082404584fe 0xbe42b9404981c6) (w 0x2428c856d00ca 0x12601a868b0092 0x127c02480ab0335 0xca42d540498022)))))) (q (q (q (q (q (w 0x14615c81b506d2 0xeca032c56f0aed 0x1a600380e7050a 0xe200bc017007d) (w 0x68201cc4430832 0x1a2c11381430266 0x121c3198040807f 0xf0c26a8251007e)) (q (w 0x136c26684e309fa 0xeec33c804909be 0x5c33c83810cf2 0x125a00bc6790092) (w 0x1dc0cd403f8022 0x5c024803f0b12 0x7a00bc68b0962 0x14bc28180850586))) (q (q (w 0x135431b83c50136 0x138c24382990786 0x8200fc4df09fa 0xf0c26a863704a2) (w 0x121c345801f099a 0x127c2b884e30252 0x137c27e84db0022 0x19e400b84510702)) (q (w 0xdac2be401f8946 0x19cc136861d02b6 0xfe0b981b1044e 0xcc41cd82410889) (w 0x127c09581c7007e 0x7c0d384a30022 0x5b42544011802e 0x7e03384a8802f)))) (q (q (q (w 0x12a201fc14d0951 0x18c2544041828a 0x18e0c2806e8093 0x12a2033c18500d5) (w 0x6b4254406b8322 0x1be0c2817480db 0x12a203ac1850379 0x6a4254407782d6)) (q (w 0x16602c84a880f7 0x156a040c1ab0951 0x6141fd4083830a 0x2362f184a8810f) (w 0x12a2055c60d0951 0x63c25440ad8c32 0x30e2e084a8817f 0x12a2062c54d0951))) (q (q (w 0x143c25440cd8bbe 0x3460c28172819f 0x12a206dc18502f5 0x6140a840dd8d3e) (w 0x3d62d984a881cf 0x12a207bc1850ac9 0x186c25440f98b9e 0x43e09684a88203)) (q (w 0x12a2088c52d0951 0x10c4254404f809e 0x4561f084a88227 0x12a2094c1850685) (w 0x1274254412b8562 0x4be23584a8825b 0x12a2099c4e90951 0x9ac254413989ba))))) (q (q (q (q (w 0x51633584a88287 0x12a20a5c18508c5 0x5fc254414d88e6 0x55e0c281a082a3) (w 0x12a20adc6b30951 0x174254415382a6 0x2de05b84a880bb 0x620aec59b0951)) (q (w 0x1142544019830a 0x3c60c280f0808b 0x12a20afc1810951 0x9c26a407d80fa) (w 0x17e02f828282cb 0x43408283f1020d 0x442584167804e 0x424f40118d16))) (q (q (w 0x4426140018022 0xaac07780ce82d7 0xf0c13f862f07d6 0x7dc33c84df09fa) (w 0x33e000845d02d6 0x4067810d0089 0x33e2128238808b 0x36c195833908aa)) (q (w 0x137c2fe84fd033e 0x78c0fb804509b6 0x16f2022c4e302d6 0x36e00485d70c6e) (w 0x3be21581a308f1 0x135424386370041 0x16430b80da8043 0x135412880ef0042)))) (q (q (q (w 0x136c26684fd0786 0x78c02e816b03ee 0x137c0008679008a 0x4142d884e080b3) (w 0x840558009014a 0x137c26684fd04a2 0x5940b581f709b6 0x4402c810d004e)) (q (w 0x40f1805d008a 0x8240f2402189c6 0x67c0a084b90a26 0x137c28a841d0a0a) (w 0x840b581f709b6 0xbfc180806080b3 0x27405180470516 0x105414885330a12))) (q (q (w 0x133427e819f04a2 0x7dc26d84df0bfa 0x78c02c816502d6 0x862718021008a) (w 0xa2022c679005a 0xc642c281db01e6 0x241d1812b014e 0xf413b85d70a4e)) (q (w 0x944186829f0536 0xcda023c3c309aa 0x11b412283450892 0x11c15582af0a4a) (w 0x11e41288303090e 0x10f422684db099a 0x19dc0af841d08de 0x44022816b03ee))))))) (q (q (q (q (q (q (w 0x135402e836906ae 0x19e400080210786 0x183c0ae404783c6 0x148c0d9812101b2) (w 0x44023810d02d6 0x19e4000802106d2 0xcf4266400189c6 0x11401784d509b6)) (q (w 0xcac33b841d089a 0x5ac010800101a2 0x106c22a833c8023 0x3c41e1819909aa) (w 0x44273802d09a6 0x344195867902d6 0x33a008c0210002 0xcf407884550332))) (q (q (w 0x7dc02284db099a 0x4068832b0cf2 0x5ac00881650042 0x184c0c1400189c6) (w 0x1454212834e8023 0x11440004021868e 0x26c03c4001834e 0x5840f0813e805f)) (q (w 0x49c2f84045838e 0x1660cf837c808f 0x128a030c0e30189 0x5041d840018002) (w 0x41e384b08137 0x190403080088003 0x6dc0334061806a 0x9fc01b8403010a)))) (q (q (q (w 0x18c2eb4037806a 0x633c800080cf 0x434356865701a9 0x27610d8000810b) (w 0xeb407f40a38986 0x119c04f829d0c8e 0x107c00783fd08de 0x6c11d84d5083a)) (q (w 0x12c424f84910a7a 0x138c00082350d52 0x9dc13f84df099a 0x5c198822306ca) (w 0x27e26d80010146 0x1f429a801f0011 0x400b815104fe 0xf0c00d84d4803f))) (q (q (w 0x8d4258849f0a7a 0x8d411186a90002 0x6e000809f0146 0x136c0008055009d) (w 0x5c198836504fe 0x6c1e380010036 0xcc41e3801e8037 0x7e000827f029e)) (q (w 0x425681310935 0x154c04783f680fb 0x2fc09f409f8002 0x5c14d842b0012) (w 0x111c07d40a58002 0x1f405282510c96 0x8f420e83fd08de 0x4bc06380eb0332))))) (q (q (q (q (w 0x130c04f8217043e 0x27435483bf09aa 0xd94080822304ee 0x5c198811301ea) (w 0x7e000801f0036 0xf0400f83bb0035 0x88c000401b8036 0x1f600d83da803f)) (q (w 0x204fc1c90001 0x87c00040a58432 0x2fe0b480008157 0x2067c1710001) (w 0x14740004017802e 0x356076800081a3 0x206cc0eb0001 0x3a400040db81be))) (q (q (w 0x38e10a800081bf 0x206bc0d70001 0x42400040e9842e 0x1de03b800081d7) (w 0x2076c1cf0001 0x88400040ef841e 0x3ce109800081e3 0x207ac1cd0001)) (q (w 0x14d400040fb8b8a 0x406108800081ff 0x2084c2e10001 0x19140004087810e) (w 0x4ae1f780008243 0x2098c5430001 0x194c00040f781ee 0x25604a8000829f)))) (q (q (q (w 0x207cc0f90001 0x13c000410f821e 0x44e0898000809f 0x208ac1150001) (w 0x7bc00041298252 0x46608c800082a3 0x20aec5d30001 0x4b4000415f8d0a)) (q (w 0x4be0978000825b 0x20b2c5790001 0xcec000416985ba 0x5b6153800082d7) (w 0x20a6c14d0001 0x12cc000417183e2 0x5d62ea800082e7 0x20bdc50b0001))) (q (q (w 0x54c000415b82b6 0x2de05b800082a7 0x2070c0e10001 0x874000417f8d1a) (w 0x32e06580008303 0xea2000c1470001 0x4e40ad80d105a2 0x3ac052813f00f6)) (q (w 0x1f41e1407b80ee 0x130c05082e2814b 0x704258849f09c6 0x2741dd84d50336) (w 0x1f603e801b014a 0x274052c01f0d51 0x6c25b807d01d7 0x1f6229831c8037)))))) (q (q (q (q (q (w 0xdcc09f828700da 0x1de03b80170156 0x4e607780170335 0x45600d83310229) (w 0x3a4097806d02bd 0x4ac1d1814e825f 0x30c020814d0c7e 0x3b40a2813f00d6)) (q (w 0x54c08a812f013e 0x4fa08ac1390036 0x4541ed412f8156 0x24019807c828f) (w 0x1ac06186bd0082 0x27c0768145027e 0x4e408a81470336 0x57a03ec01b02a6))) (q (q (w 0x1aa061c01701ba 0xf04056807702a2 0x48403b80e880d7 0xf1c03580d300da) (w 0x30c25b406b8782 0x4fa00dc01b00fa 0x240a180f10082 0x66a020c10902ea)) (q (w 0x3c409f406d81c6 0x6c05b83ce80ef 0x534024800080fb 0x2041f1404980ba) (w 0x34409f80cd0266 0x1ec05c83a9013e 0x10408880c5022e 0x124197845d006a)))) (q (q (q (w 0x10600d807d01be 0x5ac1d2810f051d 0x12402080df0336 0x10600d807d01be) (w 0x12dc02a80f50299 0x184035804f09b6 0x10400d812d01be 0x13e042811c8083)) (q (w 0xedc08983e50635 0x12407c81750662 0x6e00d80df002e 0x6e00d83510081) (w 0x6a024c6410215 0x12d200dc0410782 0x4426440418192 0x15607c819a8023))) (q (q (w 0x12d4263867709dd 0x186077805480bb 0x234040838f048d 0x5d4000801b00ee) (w 0xf6c02a806102ca 0x8ea000c01b0702 0x36c354405589f6 0x5c036800080c3)) (q (w 0x36406a8008802f 0xec261406b8002 0xf2426a84b1093e 0x1b14271803d013a) (w 0x1ac00d8017007e 0x404e8060802f 0xef400d83cb002e 0x3c407040018036))))) (q (q (q (q (w 0x6c1c080010036 0x3c0cf85628003 0x7c35483cf0986 0x63200bc00102c6) (w 0x15428284d5001e 0x1742638255083a 0x5c25284b50d6a 0x58c000801f0d52)) (q (w 0xdfc2554017813a 0x135430486130932 0x7dc2fa840c8037 0x12bc2a7403b8002) (w 0x196c000819f0076 0x28c19880170bde 0x8200bc4b10002 0x1254253828d0282))) (q (q (w 0x27405180170942 0x2941ed84df0002 0xac2404017813a 0xc7433d8403012e) (w 0x13c431e827f007a 0x1352010c3db0002 0x19ec01dc0a1077e 0x2fc09f80210c12)) (q (w 0x12641ed801702c6 0x27425584c50282 0xec25540218002 0xe5c1df801a8077) (w 0x18041ff83f303d6 0x842f784bf0076 0x126426284ab0282 0x5c04e83310002)))) (q (q (q (w 0x5040c3402187b6 0x122201dc001033e 0xc7410184030056 0x13c431e827f007a) (w 0x12c2b1402b87b6 0x4fc01d802b099e 0xf6c00b8163017e 0xae0008021033e)) (q (w 0x67c32d854f0001 0x284294403b8002 0x19340a0804b0ac2 0xcc401585ef0076) (w 0x840cf83db002e 0x137c24f84b10002 0x96200bc09d014a 0x8c26140218096))) (q (q (w 0x42bd815502c6 0xae1ed80238662 0xae015800f079d 0x9b415581990909) (w 0x58c09f838504ee 0xda412c852708ae 0xee34e80010af6 0xac01083db01ca)) (q (w 0xf6c0728001013a 0x3ac00b849f0662 0x46c17740178156 0xae07985ee8043) (w 0x3cc2bd403f8662 0x139432c84c480bb 0x1861fe841d0002 0x6c177819f080d)))))))) (q (q (q (q (q (q (q (w 0x5040b7818b072e 0x27401f800100c2 0x10fc050833100ba 0x16e4200830707fe) (w 0x6e00b80c709aa 0x6c15286590c11 0x13542dc83fd083a 0x27401f80c70002)) (q (w 0x6e198801700ba 0x122c049830505f5 0x131c12a801d0d56 0x67c261401d8002) (w 0xe74275824f003a 0xd9413b8317077e 0x5040c5818d02c6 0x1004183843500c2))) (q (q (w 0xdbc00d800f01fa 0x27401f80c70002 0x127c198801700ba 0x76198805c8037) (w 0x12d405581d302d1 0xac31c403f8002 0x36404e84ab007e 0x400d8495003a)) (q (w 0x5e1ed80170662 0x4ba00dc25f006d 0x664294401d869a 0xf2426a80a1003a) (w 0x33c1b0402b838e 0xd2c201403f850a 0x9dc14e82ab008a 0x6640c4816306c2)))) (q (q (q (w 0x10041838435003a 0x12fc1e484d5072a 0x5c04e80010056 0xf6c1b481c7093e) (w 0x11c4055819c803b 0x71c00b8001003a 0xf2400b401d87b6 0xf4c18081368057)) (q (w 0xe4c0e184ef07aa 0x28430182e70a2a 0xff420e83ff08ce 0x196412a4045872a) (w 0xe541fe841d008a 0x274199802b09aa 0x400e849f002e 0x127c32d809d0986))) (q (q (w 0xef400b401d8002 0x6a00ec01d00c3 0xb64060406b807a 0x32c0098057001a) (w 0x6c12581f30ad2 0xccc022827f006e 0x127c0518061003a 0xf6c04e802b09aa)) (q (w 0x40358001002e 0x14400e801707b6 0x5e25883db003a 0xf3400b401b8796) (w 0x3ec1f2803e803b 0xde1e080168057 0x117c275858d00b1 0x135420d82510872))))) (q (q (q (q (w 0x67c19884fd09b6 0x1a2c26184cd0002 0x7400d801709be 0x761ed849f006e) (w 0x66432a840f0311 0x9dc0b181550982 0x149c2bd805d079a 0xf6c34584bf0002)) (q (w 0x182434584c50662 0x400e80170d16 0x158a01fc0370036 0x66409781bb08e2) (w 0x15ec02e815502c6 0xdc00e80458d3a 0xfc000801b0662 0x11424c403f87b6))) (q (q (w 0x401f80170d16 0x7400d8331006e 0x29400b81d707b6 0x4c0314017813a) (w 0x61a00dc107020a 0x5ec0b1801d8bfa 0xde000819f0112 0x153a01fc69302f5)) (q (w 0x42c01e819f0bfa 0x426f84c3006e 0xde00b8119077a 0x58c26f819f0039) (w 0xdc00281650986 0xf6c06f83bd0002 0x175c09a401d802e 0x6c0318009003e)))) (q (q (q (w 0x7201bc001002e 0x11c083401d8782 0x1ba022c04d0216 0x21c0b281d3027a) (w 0x24058810a808f 0x5c08c800100c6 0x23c01e803e809b 0x1a8c05c84f080af)) (q (w 0x114098800880b3 0x9c00f811f023a 0x43408281070026 0xf0400e805d802e) (w 0xf6a00ec01701be 0x18600b80090232 0x130c23f85fd0819 0x168c0268127007a))) (q (q (w 0x409483c90aa2 0x4c4033404d802e 0xbc2434067800e 0x1abc20f84e30962) (w 0x74261819f0c6a 0x400b806709be 0xbc02684d4805f 0xbe00e806109be)) (q (w 0x40078553007d 0x1e2026c005002e 0x42c30b80930c6a 0x624021803d08f2) (w 0x145420e841f0a0a 0x1334271853d0962 0x40cf804d09aa 0x5940b1801d0986)))))) (q (q (q (q (q (w 0x137c00b802f000a 0x13c402b863c803b 0x67c00b800107b6 0x401a800909be) (w 0x7402c801d0986 0x7600b80df002e 0x5fc01f402f88ea 0x5c000800f0056)) (q (w 0xf4024400f87b6 0x3c034817f007e 0x3e1ed80170002 0x4007819f09bd) (w 0x13fa007c02f003a 0xecc13b84f30872 0xf43518005079a 0x14c21580b30216))) (q (q (w 0x137c05984c30d46 0x7400b8001001e 0x172007c01701be 0x7600b800f01be) (w 0x4342e680a9009d 0x3c00b80df003a 0x19341848482801f 0x2ac0dd8176803b)) (q (w 0x5c044817b0016 0x1c4005402b800e 0x4a4015810b020a 0x1c01b80170002) (w 0x5840bb402b801e 0xda42bd82bd0156 0xac030400b8016 0x1c433983da8057)))) (q (q (q (w 0x1c031855100e6 0x15aa017c0b10216 0xdc1b485a90cea 0x184003800f002e) (w 0x3c01783cf07b6 0x400b80610056 0x2c09a801a800f 0xc2c08001003e)) (q (w 0x2e00b8007001e 0x1d401e813b0075 0x185c05385750216 0xecc1b583590016) (w 0x140b280bf0002 0x3c2c083bf000e 0xf24011400b802e 0x2d400b810b007a))) (q (q (w 0x64c09f4023802e 0x7b2015c1bb0cea 0x1d41c182c10292 0x5541e7802b0296) (w 0x9f405f800f0002 0x5941d9835906b6 0x3c0038023000a 0xc00080470016)) (q (w 0xf34001c007000a 0x4fc0398160800f 0x39c0bc810b026a 0x2bc00c806702f6) (w 0x4004817f0b9a 0x20c31384ec8017 0x4d42c1835f02e2 0x9c407881550296))))) (q (q (q (q (w 0xf04000801f06d2 0x5400b8105001e 0x2cc029810b001a 0x1c034800b000a) (w 0xf6c001800f002e 0xe1ed800f00a2 0xa003c2510041 0x174001c01701be)) (q (w 0xafc1c6400b8796 0x6ec0ae802506b2 0x22c08e8181027e 0x224074800900ce) (w 0xcc434e80650036 0x9c00780010016 0x43408281070026 0x37c1ed80170006))) (q (q (w 0x48c004400b802e 0x4c02d811f0d5a 0x43427a8105020e 0x47430b8566801b) (w 0x2c00680d7023e 0xe04e80170006 0x14ec258400b8776 0x3e00183c6801b)) (q (w 0xf12009c0030785 0x400984d50702 0x180200ac00b0006 0xc1c04017817a) (w 0x148c314846c8033 0x11f400b847709a6 0x26431b84c3093e 0xe4400a83690026)))) (q (q (q (w 0x2c23f80030002 0x12fc35b84c4802f 0x6e24084990956 0x5e00183c7002d) (w 0x8624181f50959 0x40fa80070911 0x12c4227843f07e6 0x7ec000860107fe)) (q (w 0x131401c8010800f 0xeec23f40118902 0xc00080190036 0x704006401b8722) (w 0x402580070062 0x72003c09909aa 0x1c25680210826 0x400c80130132))) (q (q (w 0x127c00d8391002e 0x1c00b84b6800f 0x59c00280f6800f 0x47435680d7008a) (w 0x42002c0030002 0x135400584c90702 0x12ac00080030026 0x17f4081400d801e)) (q (w 0x104424384b109c6 0x4740cc86af083a 0xc000801f037e 0x4c00c84d5001a) (w 0x1c06f80150016 0xc40e086808023 0x123404d8488802b 0xc40e08001002a))))))) (q (q (q (q (q (w 0x44002801909aa 0x1c006800b0026 0x1352002c00f0962 0x40058007878a) (w 0x4c00c8003078e 0x13140ca84c8801b 0x3e24084ab098e 0xb9c03f81d903a9)) (q (w 0x128424482eb05ae 0x12bc0a084d70176 0xfb402081e703d2 0xff4208843d08ce) (w 0x67c28a841d083e 0x135423f800f0132 0x64016800c8023 0x152006c003000a))) (q (q (w 0x4425284b50d6a 0x64005847f001e 0xf1c00984d50002 0xd4c13a400f8006) (w 0xc40b5813f01a2 0xd5401a8003038e 0x3c26a8101056a 0x1400c800d065e)) (q (w 0x2c009830f0006 0x1a8c004400f8722 0x342008c0df006a 0x66c06f80350d4a) (w 0x3fc2cc40158006 0xc06f827f0c7a 0x400a8006802f 0xf1c00c800b001e)))) (q (q (q (w 0x1e0068003000a 0x4408081fd01ed 0x40b980df006a 0xcbc0018005001e) (w 0x2740038019001a 0x130c29e8054800b 0x4c26a80010bfa 0x2c00c849f0962)) (q (w 0x1e0528003078e 0xd407b80a70d45 0x159c0228008801b 0x406f800c801f) (w 0x3a006c0050006 0x1430b81310026 0xf941b1400f800e 0xa142e180cf074e))) (q (q (w 0x1352008c0950256 0x3c000801302ae 0x17c00b400f8032 0x1c00c800f0026) (w 0x4c406f8124802b 0x1c00281270c2e 0x54006800e802f 0x29c014400f800e)) (q (w 0x2440be80830012 0x6fc055853f02da 0x16a400881590a46 0x14001800101be) (w 0xc341b48007003e 0x3c00183bb0026 0xb8c2714001802e 0xcc08580930962))))) (q (w 0x37c1d2828f02ba 0x2c26180070006 0x6000819b0382 0x1c006800f00a2) (w 0x7c08f40018002 0xc1e380170002 0x13a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568379 : (runProg 5 (evenMask 217) (s2568379,get4 s2568379 0) p2568379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h59 h61 h94 h95 h97 h109 h112 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1437,Z3464,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R u109 Z1893 109),Z3925,(R u65 Z437 65)⟩,⟨(R (R Z750 u31 31) u47 47),Z2231,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2884 u55 55) u64 64),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z172,(R u126 (R u94 Z1535 94) 126),Z3617,Z172⟩,⟨Z531,(R (R Z1984 u47 47) u55 55),Z3975,Z531⟩,⟨Z794,(R u126 (R u109 Z2361 109) 126),Z794,Z794⟩,⟨Z1192,Z2948,Z1192,Z1192⟩⟩,⟨⟨Z309,(R u94 Z1646 94),Z3721,Z309⟩,⟨Z613,(R Z2059 u112 112),Z4068,Z613⟩,⟨Z935,(R u123 Z2640 123),Z935,Z935⟩,⟨Z1235,(R u127 (R u123 Z3051 123) 127),Z1235,Z1235⟩⟩,⟨⟨Z342,(R Z1796 u97 97),Z3848,Z342⟩,⟨Z656,(R u98 Z2157 98),(R (R Z4138 u48 48) u112 112),Z656⟩,⟨(R u82 Z1009 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u126 (R u94 Z3221 94) 126),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u61 Z1465 61),Z3536,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u34 Z1906 34),Z3934,(R u65 Z446 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z2265,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2909 u119 119) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z176,(R u94 Z1540 94),Z3632,Z176⟩,⟨Z544,(R (R Z2010 u111 111) u119 119),(R (R Z4025 u48 48) u112 112),Z544⟩,⟨Z809,(R u126 Z2375 126),Z809,Z809⟩,⟨Z1213,(R Z2963 u125 125),Z1213,Z1213⟩⟩,⟨⟨Z317,(R u98 Z1736 98),Z3773,Z317⟩,⟨Z619,(R u109 Z2096 109),Z4077,Z619⟩,⟨Z953,(R Z2670 u50 50),Z953,Z953⟩,⟨Z1268,(R u127 (R u123 Z3061 123) 127),Z1268,Z1268⟩⟩,⟨⟨Z346,(R u98 Z1829 98),Z3861,Z346⟩,⟨(R u109 Z660 109),Z2170,Z4158,(R u109 Z660 109)⟩,⟨Z1058,(R u126 Z2781 126),Z1058,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),Z3317,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 Z1479 94),Z3572,(R u65 Z118 65)⟩,⟨(R Z510 u66 66),(R u98 Z1937 98),(R (R Z3952 u48 48) u112 112),(R Z510 u66 66)⟩,⟨Z779,(R Z2274 u112 112),Z779,Z779⟩,⟨(R (R Z1177 u95 95) u119 119),(R u61 Z2917 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u126 (R u94 Z1546 94) 126),Z3680,(R u65 Z232 65)⟩,⟨Z551,Z2017,(R (R Z4041 u48 48) u112 112),Z551⟩,⟨(R Z826 u112 112),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1217,(R u126 Z2997 126),Z1217,Z1217⟩⟩,⟨⟨Z330,Z1763,Z3789,Z330⟩,⟨Z632,(R u109 Z2109 109),Z4110,Z632⟩,⟨(R Z966 u81 81),Z2691,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1282 u81 81),Z3071,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z387,(R u98 Z1839 98),Z3897,Z387⟩,⟨Z702,(R u123 Z2199 123),Z702,Z702⟩,⟨Z1069,(R u126 Z2788 126),Z1069,Z1069⟩,⟨(R Z1388 u95 95),Z3327,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 Z1527 94),Z3579,(R u65 Z128 65)⟩,⟨Z519,Z1958,Z3966,Z519⟩,⟨Z785,(R (R (R u109 Z2323 109) u111 111) u125 125),Z785,Z785⟩,⟨Z1182,Z2932,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1628 u30 30) u31 31) u64 64),Z3688,(R u65 Z239 65)⟩,⟨Z562,Z2043,(R (R Z4056 u48 48) u112 112),Z562⟩,⟨(R u82 Z906 82),(R (R Z2616 u55 55) u59 59),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1226,(R Z3015 u114 114),Z1226,Z1226⟩⟩,⟨⟨Z334,Z1782,Z3826,Z334⟩,⟨(R u109 Z648 109),(R u98 Z2145 98),Z4120,(R u109 Z648 109)⟩,⟨(R u82 Z998 82),Z2736,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R Z3123 u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z402,(R (R Z1877 u33 33) u45 45),(R (R Z3909 u48 48) u112 112),Z402⟩,⟨Z726,(R u123 Z2216 123),Z726,Z726⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2859,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1404,Z3339,Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1440,Z3465,(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1894,Z3928,(R u65 Z440 65)⟩,⟨Z761,Z2233,Z761,Z761⟩,⟨(R u82 Z1121 82),Z2904,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z173,(R u126 (R u94 Z1536 94) 126),Z3618,Z173⟩,⟨Z532,(R (R Z2005 u111 111) u119 119),Z3976,Z532⟩,⟨Z804,(R u126 (R u109 Z2363 109) 126),Z804,Z804⟩,⟨Z1202,(R u123 Z2952 123),Z1202,Z1202⟩⟩,⟨⟨Z310,(R (R Z1657 u95 95) u128 128),Z3724,Z310⟩,⟨Z615,Z2064,(R (R Z4070 u48 48) u112 112),Z615⟩,⟨Z948,(R Z2643 u119 119),Z948,Z948⟩,⟨Z1239,(R u127 (R u123 Z3055 123) 127),Z1239,Z1239⟩⟩,⟨⟨Z343,(R u98 Z1826 98),Z3854,Z343⟩,⟨(R u109 Z657 109),(R u98 Z2158 98),(R (R Z4139 u48 48) u112 112),(R u109 Z657 109)⟩,⟨Z1023,(R Z2751 u125 125),Z1023,Z1023⟩,⟨Z1341,(R u126 (R u94 Z3222 94) 126),Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z88,(R u61 Z1466 61),Z3539,Z88⟩,⟨(R u65 Z447 65),(R u34 Z1911 34),Z3936,(R u65 Z447 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2269,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2910 u119 119) u128 128),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z187,(R u126 (R u94 Z1541 94) 126),Z3639,Z187⟩,⟨Z545,Z2011,Z4035,Z545⟩,⟨Z811,Z2488,Z811,Z811⟩,⟨Z1214,Z2965,Z1214,Z1214⟩⟩,⟨⟨Z320,(R u98 Z1739 98),Z3774,Z320⟩,⟨Z620,(R u109 Z2097 109),Z4103,Z620⟩,⟨Z960,Z2679,Z960,Z960⟩,⟨Z1273,(R u127 (R u123 Z3062 123) 127),Z1273,Z1273⟩⟩,⟨⟨Z347,(R u98 Z1836 98),Z3864,Z347⟩,⟨(R u109 Z663 109),(R (R Z2193 u47 47) u59 59),Z4159,(R u109 Z663 109)⟩,⟨Z1063,Z2782,Z1063,Z1063⟩,⟨(R (R Z1367 u31 31) u59 59),Z3318,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 Z1481 94),Z3575,(R u65 Z125 65)⟩,⟨Z512,(R u98 Z1942 98),Z3959,Z512⟩,⟨Z780,(R u109 Z2307 109),Z780,Z780⟩,⟨(R (R Z1179 u95 95) u119 119),(R u61 Z2919 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u94 Z1547 94),Z3683,(R u65 Z233 65)⟩,⟨Z555,Z2021,Z4044,Z555⟩,⟨(R Z827 u112 112),Z2594,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1218,(R u126 Z2998 126),Z1218,Z1218⟩⟩,⟨⟨Z331,Z1778,Z3791,Z331⟩,⟨Z645,(R Z2114 u97 97),Z4112,Z645⟩,⟨(R Z967 u81 81),Z2692,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1285 u81 81),(R (R Z3093 u59 59) u64 64),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z388,(R u98 Z1840 98),Z3901,Z388⟩,⟨(R u94 Z716 94),(R u123 Z2204 123),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1070 u81 81),(R u126 Z2793 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1394,Z3333,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u126 (R u94 Z1530 94) 126),Z3613,(R u65 Z129 65)⟩,⟨Z522,(R (R Z1979 u47 47) u55 55),Z3969,Z522⟩,⟨Z788,(R (R (R u109 Z2325 109) u111 111) u125 125),Z788,Z788⟩,⟨Z1184,(R u123 Z2940 123),Z1184,Z1184⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3706,(R Z298 u66 66)⟩,⟨Z564,Z2044,Z4060,Z564⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u59 59),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1227,(R u127 (R u123 Z3045 123) 127),Z1227,Z1227⟩⟩,⟨⟨Z335,Z1789,Z3829,Z335⟩,⟨(R u109 Z651 109),(R u98 Z2148 98),(R (R Z4135 u48 48) u112 112),(R u109 Z651 109)⟩,⟨(R u82 Z1000 82),Z2745,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u63 (R u61 Z3135 61) 63),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z404,(R u109 Z1880 109),Z3914,Z404⟩,⟨(R (R Z747 u31 31) u47 47),(R Z2218 u111 111),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1413,Z3434,Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1442,Z3467,(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R u109 Z1898 109),Z3929,(R u65 Z441 65)⟩,⟨(R (R Z773 u95 95) u111 111),Z2253,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1129,(R (R Z2906 u119 119) u128 128),Z1129,Z1129⟩⟩,⟨⟨Z174,(R u94 Z1538 94),Z3619,Z174⟩,⟨Z539,(R (R Z2008 u111 111) u119 119),Z3977,Z539⟩,⟨Z805,(R u126 (R u109 Z2365 109) 126),Z805,Z805⟩,⟨Z1210,(R u123 Z2954 123),Z1210,Z1210⟩⟩,⟨⟨Z314,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3756,Z314⟩,⟨Z616,(R (R Z2089 u33 33) u45 45),Z4073,Z616⟩,⟨Z949,Z2647,Z949,Z949⟩,⟨Z1247,(R u127 (R u123 Z3056 123) 127),Z1247,Z1247⟩⟩,⟨⟨Z344,(R u98 Z1827 98),Z3858,Z344⟩,⟨Z658,(R u98 Z2160 98),Z4154,Z658⟩,⟨Z1051,(R (R Z2752 u119 119) u125 125),Z1051,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),(R u126 (R u94 Z3223 94) 126),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u61 Z1467 61),Z3540,(R u65 Z115 65)⟩,⟨(R u65 Z450 65),(R u98 Z1932 98),Z3938,(R u65 Z450 65)⟩,⟨Z777,(R Z2270 u112 112),Z777,Z777⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2911 u128 128),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u126 (R u94 Z1542 94) 126),Z3641,(R u1 Z212 1)⟩,⟨Z546,Z2014,Z4038,Z546⟩,⟨Z814,(R (R (R Z2513 u17 17) u33 33) u50 50),Z814,Z814⟩,⟨Z1215,Z2968,Z1215,Z1215⟩⟩,⟨⟨Z328,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3784,Z328⟩,⟨Z621,(R u109 Z2102 109),(R (R Z4105 u48 48) u112 112),Z621⟩,⟨Z962,Z2680,Z962,Z962⟩,⟨Z1274,(R u127 (R u123 Z3063 123) 127),Z1274,Z1274⟩⟩,⟨⟨Z348,(R u98 Z1837 98),Z3868,Z348⟩,⟨(R u109 Z664 109),(R (R Z2195 u47 47) u59 59),Z4162,(R u109 Z664 109)⟩,⟨Z1064,Z2783,Z1064,Z1064⟩,⟨Z1381,Z3321,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1490,Z3577,(R u65 Z126 65)⟩,⟨Z513,(R u98 Z1943 98),Z3964,Z513⟩,⟨Z782,(R u109 Z2311 109),Z782,Z782⟩,⟨(R (R Z1180 u95 95) u119 119),Z2922,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1606,Z3684,(R u65 Z237 65)⟩,⟨Z556,Z2040,Z4046,Z556⟩,⟨(R Z829 u112 112),Z2604,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1224,(R u126 Z3003 126),Z1224,Z1224⟩⟩,⟨⟨Z332,Z1779,Z3792,Z332⟩,⟨Z646,(R u34 Z2119 34),(R (R Z4115 u48 48) u112 112),Z646⟩,⟨(R u18 Z983 18),(R Z2697 u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u18 Z1297 18),(R (R Z3094 u59 59) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z400,Z1850,Z3903,Z400⟩,⟨Z724,(R u123 Z2210 123),Z724,Z724⟩,⟨(R Z1072 u81 81),(R u126 Z2794 126),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1400,Z3335,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z1532 94),Z3614,(R u65 Z130 65)⟩,⟨Z528,(R (R Z1982 u47 47) u55 55),Z3970,Z528⟩,⟨Z789,(R (R (R u109 Z2326 109) u111 111) u125 125),Z789,Z789⟩,⟨Z1190,(R u123 Z2941 123),Z1190,Z1190⟩⟩,⟨⟨Z300,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3716,Z300⟩,⟨Z588,Z2053,Z4062,Z588⟩,⟨(R u82 Z910 82),(R (R Z2620 u55 55) u59 59),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1229,(R u127 (R u123 Z3049 123) 127),Z1229,Z1229⟩⟩,⟨⟨Z340,Z1790,Z3830,Z340⟩,⟨(R u109 Z653 109),(R u98 Z2151 98),(R (R Z4136 u48 48) u112 112),(R u109 Z653 109)⟩,⟨(R u82 Z1007 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),(R u63 (R u61 Z3137 61) 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z405,(R u109 Z1886 109),Z3919,Z405⟩,⟨(R (R Z748 u31 31) u47 47),Z2223,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2881 u55 55) u64 64),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1423,Z3460,Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1447,Z3489,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R Z1901 u97 97),(R (R Z3931 u48 48) u112 112),(R u65 Z443 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z2258,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2907 u119 119) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z175,(R u126 (R u94 Z1539 94) 126),Z3620,Z175⟩,⟨Z543,(R (R Z2009 u111 111) u119 119),Z3979,Z543⟩,⟨Z808,(R u126 Z2374 126),Z808,Z808⟩,⟨Z1212,Z2958,Z1212,Z1212⟩⟩,⟨⟨Z316,(R u98 Z1735 98),Z3763,Z316⟩,⟨Z618,(R u109 Z2091 109),Z4075,Z618⟩,⟨Z950,Z2652,Z950,Z950⟩,⟨Z1262,(R u127 (R u123 Z3057 123) 127),Z1262,Z1262⟩⟩,⟨⟨Z345,(R u98 Z1828 98),Z3860,Z345⟩,⟨(R u109 Z659 109),(R u98 Z2161 98),Z4156,(R u109 Z659 109)⟩,⟨Z1053,Z2753,Z1053,Z1053⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z1478 94),Z3542,(R u65 Z117 65)⟩,⟨(R u65 Z452 65),(R u98 Z1936 98),Z3944,(R u65 Z452 65)⟩,⟨Z778,(R Z2272 u112 112),Z778,Z778⟩,⟨(R Z1176 u95 95),Z2912,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u126 (R u94 Z1545 94) 126),Z3665,(R u65 Z231 65)⟩,⟨Z550,Z2015,Z4039,Z550⟩,⟨Z820,(R (R (R Z2537 u81 81) u97 97) u114 114),Z820,Z820⟩,⟨Z1216,(R (R Z2990 u50 50) u62 62),Z1216,Z1216⟩⟩,⟨⟨Z329,Z1746,Z3787,Z329⟩,⟨Z630,(R u109 Z2103 109),Z4108,Z630⟩,⟨(R Z965 u81 81),Z2690,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1280,(R u123 Z3068 123),Z1280,Z1280⟩⟩,⟨⟨Z349,(R u98 Z1838 98),Z3881,Z349⟩,⟨Z665,(R (R Z2196 u47 47) u59 59),Z4163,Z665⟩,⟨Z1065,(R u126 Z2787 126),Z1065,Z1065⟩,⟨(R u123 Z1382 123),Z3325,(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),Z3578,(R u65 Z127 65)⟩,⟨Z518,(R u98 Z1950 98),Z3965,Z518⟩,⟨Z783,(R u109 Z2320 109),Z783,Z783⟩,⟨(R (R Z1181 u95 95) u119 119),(R u61 Z2931 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1623,Z3686,(R u65 Z238 65)⟩,⟨Z557,Z2041,Z4048,Z557⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2615 u55 55) u59 59),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1225,(R u126 Z3004 126),Z1225,Z1225⟩⟩,⟨⟨Z333,Z1781,Z3794,Z333⟩,⟨Z647,(R u34 Z2125 34),Z4118,Z647⟩,⟨(R u82 Z997 82),Z2700,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z3096 u59 59) u64 64),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z401,Z1852,Z3906,Z401⟩,⟨Z725,(R u123 Z2212 123),Z725,Z725⟩,⟨(R u82 Z1103 82),(R Z2802 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1401,Z3337,Z1401,Z1401⟩⟩⟩,⟨⟨⟨Z139,(R u126 (R u94 Z1533 94) 126),Z3616,Z139⟩,⟨Z529,(R (R Z1983 u47 47) u55 55),(R (R Z3972 u48 48) u112 112),Z529⟩,⟨Z791,(R (R (R u109 Z2328 109) u111 111) u125 125),Z791,Z791⟩,⟨Z1191,Z2946,Z1191,Z1191⟩⟩,⟨⟨Z308,(R (R Z1631 u31 31) u64 64),Z3719,Z308⟩,⟨Z612,Z2056,Z4067,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u123 Z2622 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1230,(R u127 (R u123 Z3050 123) 127),Z1230,Z1230⟩⟩,⟨⟨Z341,Z1791,Z3832,Z341⟩,⟨(R u109 Z654 109),(R u98 Z2154 98),(R (R Z4137 u48 48) u112 112),(R u109 Z654 109)⟩,⟨(R u82 Z1008 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u63 (R u61 Z3139 61) 63),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u1 Z411 1),(R u109 Z1892 109),Z3923,(R u1 Z411 1)⟩,⟨(R (R Z749 u31 31) u47 47),Z2226,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1432,Z3463,Z1432,Z1432⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568379 ok2568379)
