import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (lf 96768768655502) (lf 6241820755) (lf 25636634686)) (node (node (lf 9346855575561) (lf 138552827412566) (lf 9346855575561) (lf 9346855575561)) (lf 11437260579666835947542) (lf 138553297944788) (lf 3391803)) (node (lf 12550627467) (lf 1135011022429913260) (lf 9150666052578913616040) (lf 3359083)) (node (lf 7046766631) (lf 58829979623499) (lf 134706483585203) (lf 16241278992))) (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 16174686381) (lf 47834326425623) (lf 3482023)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 8634112179769926238370) (lf 3293509)) (node (lf 10403111055) (lf 1728707) (lf 62129722712141) (lf 3506545)) (node (lf 32438747488267) (lf 7315496973) (lf 112434676543674628493180980) (lf 16241279000))) (node (node (node (lf 5033271307) (lf 128655343566906) (lf 5033271307) (lf 5033271307)) (lf 102816619585683) (lf 8120901717) (lf 3391773)) (node (node (lf 30238247673863) (lf 136355683172466) (lf 30238247673863) (lf 30238247673863)) (lf 34638710399027) (lf 1612345298024710182) (lf 3293523)) (node (lf 1482921) (lf 1630279) (lf 139104396091565) (lf 3473785)) (node (lf 8633913991695749628042) (lf 663629) (lf 136905641238745) (lf 16107044892))) (node (node (node (lf 42333143965709) (lf 16107044931) (lf 42333143965709) (lf 42333143965709)) (lf 12416622771) (lf 14698569883) (lf 3440943)) (node (lf 48929945346057) (lf 846779546229620890) (lf 66528037642313) (lf 3473761)) (node (lf 100617059377319) (lf 5973286983) (lf 132506990739664) (lf 196624)) (node (lf 8707709976289488486540) (lf 50033483997203) (lf 1925307) (lf 14631067738)))) (node (node (node (node (lf 1138823) (lf 11677769774) (lf 1138823) (lf 1138823)) (lf 62125695688749) (lf 7852499029) (lf 8658034801)) (node (node (lf 10035389073414974177288) (lf 128657491050586) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 101717107957927) (lf 1585337443753328720) (lf 3522875)) (node (lf 33537051025429) (lf 1432179320012849198) (lf 59930564976683) (lf 3506539)) (node (lf 7046766601) (lf 7181262859) (lf 133605898215603) (lf 1335320))) (node (node (node (lf 79187223900077411688054791) (lf 128655075131446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32439284441139) (lf 1540278906820018198) (lf 3424519)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 66524279021593) (lf 827491) (lf 3424585)) (node (lf 417827) (lf 827469) (lf 59930564993069) (lf 3473779)) (node (lf 90067113590792198824411146) (lf 15906513101) (lf 136905641320629) (lf 1335324))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 8929061901273753084066) (lf 8120901657) (lf 3195173)) (node (lf 10256777044238822162438) (lf 11584834534455804051498) (lf 127558852821190) (lf 3408215)) (node (lf 1876149) (lf 56630687899719) (lf 9298226494919463764140) (lf 3375485)) (node (lf 7315234859) (lf 7583965201) (lf 136905574121688) (lf 11677319203))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 6241869901) (lf 3211569)) (node (lf 10330573028832560988168) (lf 33539064438813) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 100617059360903) (lf 7047028745) (lf 1085497268139327664) (lf 11677319184)) (node (lf 11142112670088899674150) (lf 63227757748243) (lf 68727329366077) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 62125695672337) (lf 14832836821) (lf 3187075)) (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 193522637144144) (lf 3277119)) (node (lf 10478020865789331144716) (lf 12617973936) (lf 1630362445917274154) (lf 3309933)) (node (lf 12416589993) (lf 1053954476615417994) (lf 66528306159701) (lf 548888))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 118761685926086) (lf 3457297)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297269) (lf 1876195) (lf 3457357)) (node (lf 1466531) (lf 1745091) (lf 110016382146554406048989228) (lf 3277173)) (node (lf 96218878664843) (lf 5436432455) (lf 9150688575524852891828) (lf 548892))) (node (node (node (lf 9597722763) (lf 14631329882) (lf 9597722763) (lf 9597722763)) (lf 1482805) (lf 136354006221012) (lf 3326245)) (node (lf 12282159239) (lf 11584834533905444192282) (lf 127008761233574) (lf 3391835)) (node (lf 56628003282983) (lf 56630687883271) (lf 62129722695729) (lf 3506557)) (node (lf 7315234829) (lf 7583965201) (lf 2072819) (lf 12482723875))) (node (node (node (lf 1140973575) (lf 119861129461846) (lf 1140973575) (lf 1140973575)) (lf 9002857885867424759956) (lf 8389369941) (lf 3359031)) (node (lf 50029725442067) (lf 68723570745373) (lf 132506789404841) (lf 3408231)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 1666395641519816786) (lf 1597456)) (node (lf 11142112669538808283150) (lf 102158438020455122562727954) (lf 14020102025498287898684) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 132503030849709) (lf 1761367) (lf 3293443)) (node (node (lf 10134659219) (lf 15705350250) (lf 10134659219) (lf 10134659219)) (lf 100617260679318) (lf 106993846205060452603936802) (lf 3178821)) (node (lf 10478164998020038557708) (lf 680003) (lf 15772442795) (lf 3408241)) (node (lf 1400875) (lf 5167996941) (lf 68727597867093) (lf 1875992))) (node (node (node (lf 13745036271623) (lf 119859250413626) (lf 13745036271623) (lf 13745036271623)) (lf 102816619602099) (lf 1777753) (lf 3293463)) (node (node (lf 14228553877) (lf 138554169589866) (lf 14228553877) (lf 14228553877)) (lf 16711622837) (lf 1892455) (lf 3457359)) (node (lf 1384611) (lf 1745101) (lf 132507057873101) (lf 3375481)) (node (lf 129205167055019) (lf 183623811153934) (lf 13872528070710125199448) (lf 827420))) (node (node (node (lf 11476885643) (lf 15435874371) (lf 11476885643) (lf 11476885643)) (lf 3825639445) (lf 1558296054712647754) (lf 3244331)) (node (lf 963870385950048390) (lf 102816351084699) (lf 62129454243881) (lf 3318163)) (node (lf 56628003266567) (lf 963880284776317062) (lf 13577380161131920359472) (lf 3441023)) (node (lf 12685025453) (lf 1728595) (lf 1990891) (lf 1597603))) (node (node (node (lf 9961448974183116652550) (lf 128657222615126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 34638441930775) (lf 8389369885) (lf 3506487)) (node (lf 50031738707979) (lf 12685107373) (lf 136905372803241) (lf 3178857)) (node (lf 8486322024707295297670) (lf 1663051) (lf 16443662563) (lf 1875984)) (node (lf 96218744414351) (lf 120410953375891) (lf 16980484285) (lf 16912449571))))) (node (node (node (node (node (lf 286727) (lf 13087653934) (lf 286727) (lf 286727)) (lf 96218677297294) (lf 7852433491) (lf 8658067577)) (node (node (lf 26939175854093) (lf 14630559834) (lf 26939175854093) (lf 26939175854093)) (lf 11437233557518980268054) (lf 138553297944780) (lf 3440955)) (node (lf 14698111115) (lf 4228341815) (lf 1925227) (lf 3391851)) (node (lf 3825606697) (lf 58829040082955) (lf 16309313747) (lf 16643981328))) (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 16174686377) (lf 1540279456911474758) (lf 3514795)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 8929260084949279064226) (lf 3342661)) (node (lf 10335993998) (lf 1859779) (lf 62129722712109) (lf 3359091)) (node (lf 58827831894059) (lf 100344827939109294114947084) (lf 112434676557187076642734132) (lf 16643981336))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 133603213631667) (lf 5973385241) (lf 3490077)) (node (node (lf 47830433718279) (lf 138554706460786) (lf 47830433718279) (lf 47830433718279)) (lf 34638710399003) (lf 128108608643239) (lf 3342675)) (node (lf 1876137) (lf 5839069255) (lf 132507057627309) (lf 3506553)) (node (lf 1417261) (lf 663625) (lf 136905641238713) (lf 16241279004))) (node (node (node (lf 11543879818) (lf 16107724912) (lf 11543879818) (lf 11543879818)) (lf 12685058227) (lf 990912328639266970) (lf 3457327)) (node (lf 48932092846103) (lf 1548349) (lf 66528037642281) (lf 3490145)) (node (lf 127005338443943) (lf 7047028807) (lf 132506990739632) (lf 229392)) (node (lf 1433647) (lf 63227623530515) (lf 1794235) (lf 1876003)))) (node (node (node (node (lf 1204359) (lf 15369355310) (lf 1204359) (lf 1204359)) (lf 26941189333009) (lf 102762974726248130400632852) (lf 1056889)) (node (node (lf 10035389090457605750792) (lf 131956025983066) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101717107957911) (lf 193520221225040) (lf 3277117)) (node (lf 51131384569883) (lf 1548473) (lf 58830516477995) (lf 3539307)) (node (lf 11879653543) (lf 58829979607051) (lf 1099011914909499570) (lf 11677319192))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 119311441748167) (lf 3358987)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11511025036863824265240) (lf 860261) (lf 3539273)) (node (lf 811043) (lf 11953940565911115726914) (lf 68727060930637) (lf 3506547)) (node (lf 90068884532267570048622626) (lf 14027432077) (lf 139104933028053) (lf 11677319196))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 8929043885775664726162) (lf 136903762043093) (lf 3227941)) (node (lf 12282159251) (lf 11584834534455804051482) (lf 127558852821158) (lf 3424599)) (node (lf 1026919682631073954) (lf 6912925767) (lf 1974385) (lf 3391869)) (node (lf 4094042157) (lf 7583965261) (lf 136905574121656) (lf 11678277678))) (node (node (node (lf 25839664226315) (lf 16644595832) (lf 25839664226315) (lf 25839664226315)) (lf 12416622741) (lf 8389369947) (lf 3162419)) (node (lf 10330573028832560971784) (lf 68723570860077) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 127005875364007) (lf 99135754527527676485877768) (lf 1990771) (lf 12214255632)) (node (lf 11142049619144025096206) (lf 63228026183699) (lf 14020102025498824900700) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 62125695639569) (lf 16443449557) (lf 3195139)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 1585337443753328720) (lf 3309887)) (node (lf 10478164980977407000588) (lf 1597507) (lf 1630361895557480490) (lf 3342701)) (node (lf 15637815465) (lf 1679437) (lf 66528306159669) (lf 1597464))) (node (node (node (lf 13355901063) (lf 12482797626) (lf 13355901063) (lf 13355901063)) (lf 63225610002451) (lf 118761685926038) (lf 3490065)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (lf 12416639145) (lf 1908965) (lf 3359055)) (node (lf 1859747) (lf 1679561) (lf 110016824868412175078228012) (lf 3309941)) (node (lf 129204361732267) (lf 5436432399) (lf 9298262528114529304756) (lf 1597468))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 4094074931) (lf 136354006221000) (lf 3162407)) (node (lf 14429642887) (lf 103916399648939) (lf 1908841) (lf 3473755)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 13577380161132188991568) (lf 3359103)) (node (lf 11879686315) (lf 14027423944) (lf 2072811) (lf 12483584058))) (node (node (node (lf 3154255887) (lf 14362124374) (lf 3154255887) (lf 3154255887)) (lf 1499191) (lf 6241820701) (lf 3408183)) (node (lf 32437539397643) (lf 11658617006051033448476) (lf 136904835915977) (lf 3424615)) (node (lf 8486322024707362447522) (lf 14564335817) (lf 1666395641519816754) (lf 14362001424)) (node (lf 97318524510375) (lf 133605092925651) (lf 16980549869) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879702697) (lf 48934106587207) (lf 3326211)) (node (node (lf 10403094675) (lf 16107044965) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 106994141352965631956762658) (lf 3195205)) (node (lf 1269911) (lf 811075) (lf 1062978719843958954) (lf 3441009)) (node (lf 32438747504683) (lf 6241787981) (lf 68727597867061) (lf 15435874328))) (node (node (node (lf 22541666230281) (lf 12483076154) (lf 22541666230281) (lf 22541666230281)) (lf 100617462112403) (lf 8120901719) (lf 3490073)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 1612345848116297798) (lf 3490127)) (node (lf 1417379) (lf 1876173) (lf 132507057873069) (lf 3408249)) (node (lf 129204361715851) (lf 183623811121166) (lf 13872528070710125199416) (lf 1875996))) (node (node (node (lf 7453250302387237781643) (lf 15436636262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 1558296054712647706) (lf 3309867)) (node (lf 13745439023113) (lf 12550824107) (lf 66527500755017) (lf 3375457)) (node (lf 56628540137479) (lf 1035937878814244998) (lf 132507057856721) (lf 3473791)) (node (lf 15906250925) (lf 50033618231379) (lf 1990875) (lf 14362001443))) (node (node (node (lf 11745222795) (lf 131955757547606) (lf 11745222795) (lf 11745222795)) (lf 31339772698647) (lf 139103053766869) (lf 3522871)) (node (lf 10404224881745549475850) (lf 16980091067) (lf 136904835670185) (lf 3211625)) (node (lf 1384489) (lf 6107537483) (lf 16443662547) (lf 15435874320)) (node (lf 792729753094504590) (lf 133605092909203) (lf 139104664527037) (lf 16912769148))))) (node (node (node (node (node (lf 548871) (lf 117659421818926) (lf 548871) (lf 548871)) (lf 1450033) (lf 5704933397) (lf 8658067569)) (node (node (lf 26939175837705) (lf 15369715802) (lf 26939175837705) (lf 26939175837705)) (lf 11437260579666835849238) (lf 6241853521) (lf 3473723)) (node (lf 14698373275) (lf 4228341807) (lf 59930565173323) (lf 3441003)) (node (lf 7046832169) (lf 7181393995) (lf 16309313715) (lf 16912449552))) (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 1080961229026328744) (lf 1540279456911474710) (lf 3547567)) (node (node (lf 12013756563) (lf 16912449637) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 8929278099347788546210) (lf 3162439)) (node (lf 319523) (lf 630857) (lf 68726792478797) (lf 3391859)) (node (lf 58827026554891) (lf 14027432139) (lf 139104933028083) (lf 16912449560))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 133602945163411) (lf 8120901705) (lf 3522845)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 128108608413863) (lf 3391829)) (node (lf 1482925) (lf 6912811079) (lf 139104127393965) (lf 3187075)) (node (lf 3288703019) (lf 925777) (lf 136905641107641) (lf 16643981340))) (node (node (node (lf 13691363466) (lf 16241279043) (lf 13691363466) (lf 13691363466)) (lf 12148170901) (lf 1810525) (lf 3506479)) (node (lf 10330573011789929414664) (lf 33539064504349) (lf 62129453998121) (lf 3514795)) (node (lf 100616656707719) (lf 4899528713) (lf 132506990543024) (lf 286736)) (node (lf 26941189349391) (lf 63228026216531) (lf 1135040162709586106) (lf 1335397)))) (node (node (node (node (lf 1335431) (lf 126455514972206) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 14564368595) (lf 1056881)) (node (node (lf 10035389090457605734408) (lf 133055537627226) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 101717107859607) (lf 193522637176920) (lf 3326269)) (node (lf 33537050976269) (lf 1548465) (lf 1630362445917470794) (lf 3178861)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 2007157) (lf 12214255640))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 119311441748119) (lf 3211535)) (node (node (lf 1220629) (lf 133056342933606) (lf 1220629) (lf 1220629)) (lf 11511308765289616048152) (lf 893029) (lf 3342667)) (node (lf 1368227) (lf 1646787) (lf 68727060930605) (lf 3539315)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 139104933028021) (lf 12214255644))) (node (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (lf 8929061900174174208146) (lf 136903762043081) (lf 3260709)) (node (lf 14429642899) (lf 11584834534455803985946) (lf 1044962122311188646) (lf 3490135)) (node (lf 1368103) (lf 5839052807) (lf 70926084186217) (lf 3416479)) (node (lf 7315267629) (lf 7583965257) (lf 136905573990584) (lf 12214255651))) (node (node (node (lf 1140973579) (lf 16912449603) (lf 1140973579) (lf 1140973579)) (lf 16443187381) (lf 6241869853) (lf 3309875)) (node (lf 1269787) (lf 68723570860061) (lf 136905372803303) (lf 3342691)) (node (lf 127005338427527) (lf 14027399367) (lf 64329148555347) (lf 12482723856)) (node (lf 11142112670088899674126) (lf 102157552558725185994768402) (lf 14020102025498824900668) (lf 15704809578)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 11215841098488869093392) (lf 14564368533) (lf 3227907)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 101167352135830) (lf 1859683) (lf 3350935)) (node (lf 10478164998020038606868) (lf 581699) (lf 15906726115) (lf 3285391)) (node (lf 15637881001) (lf 6241755211) (lf 68727329415253) (lf 14362001432))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3522833)) (node (node (lf 12080816274) (lf 133056611369066) (lf 12080816274) (lf 12080816274)) (lf 16711622839) (lf 1941733) (lf 3408207)) (node (lf 335907) (lf 1745097) (lf 110016824881924623227781164) (lf 3342709)) (node (lf 102815948431499) (lf 5436399631) (lf 2039929) (lf 14362001436))) (node (node (node (lf 10403045515) (lf 1597541) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 136354006204616) (lf 3211559)) (node (lf 14429905047) (lf 12685107379) (lf 66528037642343) (lf 3490139)) (node (lf 30239724199943) (lf 127008023060679) (lf 13577380161132188991536) (lf 3383707)) (node (lf 12684992683) (lf 16107839692) (lf 2072795) (lf 1597475))) (node (node (node (lf 3154239499) (lf 15369683030) (lf 3154239499) (lf 3154239499)) (lf 34638441930803) (lf 8389369933) (lf 3424567)) (node (lf 50029725442059) (lf 11658900734476825231388) (lf 136904835915945) (lf 3457383)) (node (lf 8486285992611741450374) (lf 15638077641) (lf 1666395641519685682) (lf 14630469648)) (node (lf 97318524510351) (lf 118211795902611) (lf 16980549821) (lf 16643981347)))) (node (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 48934106587159) (lf 3350935)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 31339772813337) (lf 106994141370980030466244642) (lf 3227973)) (node (lf 1269903) (lf 1630403) (lf 1941613) (lf 3457393)) (node (lf 58827026571307) (lf 7315529805) (lf 68727329169461) (lf 15704342552))) (node (node (node (lf 40133852274697) (lf 15369453626) (lf 40133852274697) (lf 40133852274697)) (lf 133602945179827) (lf 5973401625) (lf 3522841)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 1116994424628740264) (lf 1612345848116297766) (lf 3162451)) (node (lf 1482915) (lf 1876181) (lf 139104127639725) (lf 3424633)) (node (lf 6862972516324592599178) (lf 183623408467982) (lf 13872528070710125068344) (lf 15435874332))) (node (node (node (lf 15944059559947) (lf 15704342595) (lf 15944059559947) (lf 15944059559947)) (lf 7852236853) (lf 1558296054712582170) (lf 3326251)) (node (lf 31337759301653) (lf 12550824091) (lf 66527500754985) (lf 3408225)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 132507057856689) (lf 3506559)) (node (lf 15906349229) (lf 63227757764691) (lf 1990843) (lf 14362632278))) (node (node (node (lf 11745222791) (lf 133055269191766) (lf 11745222791) (lf 11745222791)) (lf 34638307680279) (lf 139103053766861) (lf 3211577)) (node (lf 12550627475) (lf 16980091061) (lf 8855486620552901755048) (lf 3309929)) (node (lf 3288670247) (lf 7181279307) (lf 16443662515) (lf 15704342544)) (node (lf 96768768688294) (lf 8929206034056162730178) (lf 1139544861982818492) (lf 100067235512366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858445107246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189365777) (lf 6241853525) (lf 1056893)) (node (node (lf 10035244958226898321416) (lf 126458467762266) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11437260579116744491030) (lf 8657805393) (lf 3506491)) (node (lf 981886983751221386) (lf 4228309039) (lf 59930565173291) (lf 3457387)) (node (lf 7046897705) (lf 6107521035) (lf 16309182643) (lf 229400))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 1540279456911376406) (lf 3383707)) (node (node (lf 14161240211) (lf 16913309820) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 1876069) (lf 3342663)) (node (lf 352291) (lf 696393) (lf 68726792478765) (lf 3424627)) (node (lf 58827831861259) (lf 14832771277) (lf 136905641320661) (lf 286748))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 6863008549520194945170) (lf 5973286937) (lf 3178789)) (node (lf 10256777027746147745798) (lf 32439015923739) (lf 127008828350631) (lf 3359063)) (node (lf 1876141) (lf 4899528711) (lf 9298240007368016167116) (lf 3219847)) (node (lf 4094009387) (lf 663569) (lf 136904835801273) (lf 16912449564))) (node (node (node (lf 13691617421) (lf 16241942642) (lf 13691617421) (lf 13691617421)) (lf 16443154611) (lf 6241869909) (lf 3522863)) (node (lf 10330573028832560988180) (lf 68723570860085) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 127005875314855) (lf 7047094345) (lf 132506722107568) (lf 1335312)) (node (lf 26941189316623) (lf 50033618214931) (lf 2072701) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 128654538260526) (lf 1597575) (lf 1597575)) (lf 62125695688721) (lf 16443416787) (lf 3162371)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 193522637176912) (lf 3162431)) (node (lf 51131384569869) (lf 1515697) (lf 1630362445917470762) (lf 3244397)) (node (lf 15637749927) (lf 129207314768011) (lf 68727597867123) (lf 12482723864))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 119311441649815) (lf 3375377)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 12416639157) (lf 958565) (lf 3391821)) (node (lf 1400995) (lf 1679555) (lf 68726792233005) (lf 3178869)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 136905641074869) (lf 12482723868))) (node (node (node (lf 80396297311661228071944203) (lf 14630469699) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8929061901273685835922) (lf 119311374647496) (lf 3309861)) (node (lf 118209782145171) (lf 11584825526706189451290) (lf 127558852591782) (lf 3359067)) (node (lf 30239724216359) (lf 6912794631) (lf 62129722695761) (lf 3441021)) (node (lf 7315365933) (lf 5436416017) (lf 136904768684216) (lf 12215148598))) (node (node (node (lf 25839664226311) (lf 16913031292) (lf 25839664226311) (lf 25839664226311)) (lf 16443220149) (lf 68725718605853) (lf 3506485)) (node (lf 32437539397651) (lf 68723570810909) (lf 132506789404873) (lf 3359079)) (node (lf 127005875298439) (lf 14564270279) (lf 64329148424243) (lf 548880)) (node (lf 11142112670088899641358) (lf 102158438002440724053245970) (lf 14020102025498824769596) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 101167352037526) (lf 63229100089443) (lf 3547567)) (node (lf 10478164998020038606860) (lf 614467) (lf 15906726059) (lf 3375473)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 68727329415221) (lf 14630469656))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3277079)) (node (node (lf 14228299922) (lf 136355146301546) (lf 14228299922) (lf 14228299922)) (lf 136901614297257) (lf 2007269) (lf 3440975)) (node (lf 10773348927599370633250) (lf 1876169) (lf 139104396091627) (lf 3252619)) (node (lf 102816082649227) (lf 183623811153990) (lf 66528306077753) (lf 14630469660))) (node (node (node (lf 11476787339) (lf 1876163) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 1794139) (lf 3162411)) (node (lf 118209782145159) (lf 12685107371) (lf 62129454243913) (lf 3539291)) (node (lf 56628540203047) (lf 127008023044231) (lf 13577380161132188794928) (lf 3408255)) (node (lf 15906218155) (lf 16107839688) (lf 2072763) (lf 1335363))) (node (node (node (lf 3154239495) (lf 126458199326806) (lf 3154239495) (lf 3154239495)) (lf 34638441930791) (lf 6241755165) (lf 3473719)) (node (lf 50031738724379) (lf 12685107381) (lf 136905372803273) (lf 3539303)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 1666395090623021106) (lf 827408)) (node (lf 97318524477583) (lf 133605361377491) (lf 16980484317) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 16174686383) (lf 48934106488855) (lf 3449251)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 133606435250403) (lf 3260741)) (node (lf 1237135) (lf 1663171) (lf 68727060930667) (lf 3482023)) (node (lf 58827831877675) (lf 7315628109) (lf 112434528969722038816768052) (lf 16107044888))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 66526426882073) (lf 3244315)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 1612345848116068390) (lf 3277139)) (node (lf 1417385) (lf 1026937276964864194) (lf 139104396091597) (lf 3449251)) (node (lf 8633913990596238000266) (lf 1712209) (lf 13872528070709319761976) (lf 15704342556))) (node (node (node (lf 24740957921293) (lf 15705071722) (lf 24740957921293) (lf 24740957921293)) (lf 93091568025198314593337364) (lf 1558295504352788506) (lf 3408175)) (node (lf 31337759301641) (lf 12550758555) (lf 57731273269289) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 132506789224625) (lf 3539327)) (node (lf 15906218125) (lf 63228026200147) (lf 1925339) (lf 14630469667))) (node (node (node (lf 95667109314694) (lf 136353804124246) (lf 95667109314694) (lf 95667109314694)) (lf 11437260579666835947558) (lf 121510666338508) (lf 3277113)) (node (lf 14698111123) (lf 16980091053) (lf 9150634525732254580904) (lf 3342697)) (node (lf 3825541159) (lf 5167996939) (lf 134706483716307) (lf 16107044880)) (node (lf 96768768688270) (lf 8929206032956583854226) (lf 1056831) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda299c4ad0a65 0xc6c25d48c7878a 0x4ac25e48c9862a 0xdcc19f48cb824a) (w 0x233e1a08430919b 0x1982377c7550ddd 0x234e37988d18e7e 0x11243cd48d583d2)) (q (w 0x22f4224879e91af 0x235e46b88ae91b3 0x1c6a46dc73f0e79 0x115238dc73d0e7e) (w 0x127c26448dd86e6 0x238639f86de91bf 0x239624888e38e7a 0x13542dc48e78b7a))) (q (q (w 0x189c3a9860091d3 0x23b63aa873891d7 0x1d4a477c7550db5 0x180436d88f18eaa) (w 0x1dea47ac49111e7 0x1bd247bc8ab07a2 0x23e626086f58c42 0x1804478c8f10e71)) (q (w 0x19c6476867091f7 0x1c5a476c3a51199 0x23fe3a988fd8eaa 0x7a2319c6e50c65) (w 0x11b43e0490182ae 0x1d7430049039116 0x1804312875e920b 0x24261e88490920f)))) (q (q (q (w 0x19aa485c1a303d9 0x8dc323866b8e8a 0x3540914237826e 0xdc426284fe921b) (w 0x166c17385ec921f 0xea42b142e78c06 0x138c2aa49118ace 0xdcc21a420d841a)) (q (w 0xdb41ad491386da 0x245e2768562922b 0x1b7248cc16b0995 0x6a48dc74b0e9a) (w 0x6a48ec84d0fba 0x20743e7891f80f6 0x247c40b49218ffa 0x1d2248fc7fb10de))) (q (q (w 0x1b9437146278c4e 0x249638f86b89247 0x19d235dc6e50d75 0x1d5436749278c3e) (w 0x1a1a494c6db0d9f 0x1d3434046238c46 0x188e31186d49257 0x1f8642887e10035)) (q (w 0x6a496c6cf0e91 0x6a497c7fb10de 0x1a8a3e9c8350fa6 0x24c6328832b0c3a) (w 0x19ea3acc7590c01 0x18843314907920e 0x3fc081801a9267 0x24de39f86ca926b))))) (q (q (q (q (w 0x1ce449cc7550d8d 0x20743e7801a9277 0x198c38f875a8f9f 0x24f60f786638c02) (w 0x1ada333c6250ccd 0x11f419f493f926e 0x250649c86da88fb 0x52a4a1c74d0e95)) (q (w 0x85c0a54945831e 0x251e45387fb102e 0x251e4a3821b102d 0x1f7643a87dd0295) (w 0x52a4a4c6990655 0x19423fdc8a70ff6 0x109a30ec1370c3a 0x16942e646518d8e))) (q (q (w 0x12dc2d489448d8f 0x251609685cd0b9e 0x252e09681310531 0x41408080fd0fc1) (w 0x253e03d8122929b 0xc8421b49518202 0x87c1884953863a 0x255e495867292ab)) (q (w 0x124a4acc2870596 0x3fc00d495b9236 0x257e3aa86b292bb 0x258e1dd89618db6) (w 0x1b24368c74d0da1 0x22fa4b2c45b0d93 0x12fa4b3c8b109da 0x87c45f49698de6)))) (q (q (q (w 0x16942e4496b902e 0x25a630f896892db 0x25be43d84ed10ed 0x19d24b8c60b105d) (w 0x5ac267467591a2 0x25ce0b5820291a3 0x25d645683e5110d 0x25de18e832309a1)) (q (w 0x6a4bcc4d5097d 0x6a4bdc7cb1006 0x22ba4a5c9531296 0x24542b3497d8c16) (w 0x5d60968174922b 0x15942b1837509fd 0x99c2be824c92ff 0x58410d82009303))) (q (q (w 0x1d76372875c9307 0x2616306860b1179 0x261e25984b70b95 0x159a4c4c2410529) (w 0x1c724c5c37306ee 0x1d5438046218c42 0x1c6e38d85be8e03 0x1c7617681a30599)) (q (w 0x263609f81450579 0x1a0c393c73f0e4d 0x26463aa8722931f 0x15224c9c51d0ac5) (w 0x6542b385630752 0x55c44349958286 0x264438b49979042 0x189e31387229333)))))) (q (q (q (q (q (w 0x16fa391c8e30925 0x187c3a7499b8e72 0x152230fc73d0bde 0x250c39d4549896a) (w 0x7c433a827e8e7b 0x267e33a81f0933b 0x191c4d0c7450c1d 0x6944d1c137000e)) (q (w 0x16442de419d833a 0x269e22485bc934b 0x1ce24d4c74d0e49 0x7c24d5c5731322) (w 0x1d3437849ad8346 0xb8c2f649af8e4a 0x184430780069363 0x184649586f08c1f))) (q (q (w 0x17c44d9c9430e31 0x26de2c78574936b 0x6fa338c6710b7d 0x1d3432f49b983a6) (w 0x5ca4dec6811377 0xc041884173825a 0x5044e0c223137f 0x68c40a49c3827e)) (q (w 0x189434449c5908e 0x11e417685ee8c4b 0x269e15289a68d13 0x48a391c4490e46) (w 0x12c425149c78176 0x11e42f544a38266 0x272e47185be9393 0x23f435949cd8926)))) (q (q (q (w 0x1c6e38d85588d67 0x11f247ec2310aed 0x104c2d8447b88f6 0x1c964dd872488fb) (w 0x1a144ddc71f0e0d 0x7540ec81fe939f 0x274e0c581fe93a3 0x14424eac2310595)) (q (w 0x1d3438149d78346 0x1e524ecc6730e07 0xacc18849db854a 0x277e31282c893bb) (w 0x15824f0c4ef0ac1 0x1d1435e49e38a3a 0x27324f2c6990d7b 0x25724e6c3d109aa))) (q (q (w 0x16fa4aec88f10d6 0x27a62b389e789a6 0x48a4f5c51f0be1 0x105405c49ed8062) (w 0x48a135c0ab04d6 0x147c2ab49ef88c2 0x1bce39f86f293e3 0x27ce0188035086d)) (q (w 0x7a24fac0ff0245 0xdbc19f46758cea 0x27e6113829893ef 0x17242e7826d0b65) (w 0x27f60ea81fa93f7 0x27fe269858d0b91 0x13f2500c4d30b9d 0x280e2e485cd032a))))) (q (q (q (q (w 0x5d2502c1bb0405 0x281e14c8295031a 0x1e263c987890035 0xcac00389a10d31) (w 0x2bc01e80390d33 0x1e4e07380e90166 0x8a6114822f1345 0x27ea09cc1390035)) (q (w 0x172a4d0c5c9096e 0x24c409b4a0989a6 0x21c407b87b49263 0x19d633a82869417) (w 0xd62250c4b10941 0xce42414a0d86de 0x1b9439044818902 0x17240ca85cc8907))) (q (q (w 0x284611d8294941f 0x23c630088f10b79 0x23cc2464a138b1e 0x285e3688756942b) (w 0x11ac50cc60108b2 0xaa40744a1b8c0e 0xe1c34c4a1d8076 0xdb42674a1f86f6)) (q (w 0xb1c2bb4a2186ea 0x88c2b14a238a26 0x289e4b08488944b 0x1432514c3c50772) (w 0x13b42b34a2b8a3e 0x109c4a08490945b 0xf9c1ed8698945f 0x1c1c38f86d29463)))) (q (q (q (w 0xcfa383c51308b2 0x28ce4c585630a86 0x23b419f83a90a35 0x23942df4a3586e6) (w 0x28de26a88e58892 0x80a51cc46b08b9 0x24a424649d393a6 0x120c3714a3b88b6)) (q (w 0x135c1e685528907 0x28f61e285568dc7 0xa0251fc3c5091d 0x25841db4a41920e) (w 0x1d6c3004a438922 0x1ae635c871f0eb7 0x1b2e36588e10919 0x132a470c3c50aa5))) (q (q (w 0x1232522c16709e2 0x62c0ba4a478892 0x18043ae86cc9493 0x292e3ab86008ebb) (w 0x1942526c4791429 0x11ac50a46518eaa 0x1d2c3a68756949f 0x1d5e2f5874b8c02)) (q (w 0x17b2351c6a30655 0xd42654a518e92 0x156e2ad85c894a7 0x1d4e3a988ef0911) (w 0x1d7a366c6e50d99 0x23be30082d10c4a 0x24d252ac35b0861 0x19ea3e5c7cb1006))))))) (q (q (q (q (q (q (w 0xcc219467b8d2e 0xbb416549358862 0x2966241848894af 0xf4c2b34a5b8aa6) (w 0x297e111831094bb 0x2952530c67b050d 0xadc2e74935926a 0x23ee47d88e894ab)) (q (w 0xa4c14a803102e9 0x2996494848e94c7 0xd2c2114a6788b6 0x23fe47f860094d3) (w 0x1092535c4d50975 0xa52536c6df126e 0x6342e74a6f8146 0x132a538c4f50996))) (q (q (w 0xcaa539c4f502ce 0x26cc2f5469d8d3a 0xd41ac4a758aa6 0x292a53bc4c90996) (w 0xb34340c6810e9a 0x29ee27685c894f3 0x13f253ec5d1102d 0x2a062e78a7f831e)) (q (w 0x2a0e21389410911 0x16e2350c6a10655 0x6042754a8591c6 0x1802543c4bb0982) (w 0x258424747538ea6 0x27941954a898772 0x258e4b1849093cb 0x1ffa36ac6e50da9)))) (q (q (q (w 0x1a041654a8b8606 0x2a36479848e8d03 0x116a547c2e30621 0xc4250bc601142e) (w 0xd2c1db4a91832a 0x2a5627685609527 0x48a54bc14d0979 0xd041dd4a9980fe)) (q (w 0x2a7615a85cc9537 0x1282251c3230945 0x4c412644a18266 0x5c60968170849b) (w 0x16c20bcc12d02f1 0x12dc2d945b1896e 0x129609984a48b67 0x92a1acc31d06b1))) (q (q (w 0xc841ff424b8262 0x6f609781bc87ff 0xff20dfc12f037d 0x4b40bb43fd8642) (w 0x93e098824e82ef 0xd6a487c4b3121d 0x4c4124435b863a 0x91e09882468493)) (q (w 0xe420e0c12f0381 0xc7c4764391863e 0x13f625984fc91db 0x151a280c4b30a01) (w 0x12cc27f4547896a 0x2606098898089ff 0x26e223ec4b708f9 0xc7450649b9825e))))) (q (q (q (q (w 0x6b609381ac941b 0x23a20d5c1270355 0x12ac27348e98c12 0x168625785a089cf) (w 0xe321a9c31506a5 0x12ac274438d862e 0x13ae25584ea89d3 0x167a2d1c4af0b45)) (q (w 0x4a411a459f895e 0x576092815c846b 0x14c229ac4ad0a69 0xc641f84531895a) (w 0xfb618c83ec87e3 0x6a21f7c31907dd 0x4940af41a9824e 0x126e095849a82bf))) (q (q (w 0x127224cc12b0931 0x182c4d3449d8256 0x281603d8a04934f 0x832484c60d1211) (w 0x276c43f420d8c12 0x25763fb895c953f 0x28a211bc129046d 0xc0c4ac4a298c1a)) (q (w 0x1c8e305872292b3 0x287a0cec1270339 0xc645184a1f862e 0x296e3068a5a9463) (w 0x28da48ac31d1229 0x18344e64a378c16 0x186630c8006939b 0x1a30dc61b000d)))) (q (q (q (w 0x185400346138c26 0x1e30b80068c2b 0x13a014c6290051 0x191c09b404f8c56) (w 0x18a632481368c2f 0x4da315c64b026d 0x193c09b46478c9a 0x97e337825e826f)) (q (w 0xc22324c6910611 0x1a3c184464b8d26 0x193634d832a8613 0xdaa195c69f0655) (w 0x1aac1b5464f8d52 0x19be35883a286d7 0x102a1d1c6af0745 0x1d7c300440b8d8a))) (q (q (w 0x19063a686408c03 0x102a1d1c74d0745 0x1cfc014440b8e9a 0x193e39f864e8053) (w 0x19ba318c71f0c61 0x1d54027466f8e3e 0x18ee372863a809f 0x18d2321c6e50c85)) (q (w 0x1a5c31e46358d2e 0x191634b86448c7b 0x1a92347c7450dd1 0x1d1432946918e8a) (w 0x195e3a286568ca7 0x184a184c7450611 0x1d1c31446138e8e 0x19363a3864c8c53)))))) (q (q (q (q (q (w 0x18aa30ac7370c29 0x1cdc34e462b8e6e 0x1e38a80068d27 0xcaa323c7150c8d) (w 0x1b6431c432b8e2a 0x1a5e36c86c08c73 0x1a8230cc6d90c31 0x1a5432e469b8db2)) (q (w 0x1a3634a868c8cbb 0x6a30dc6950c35 0x4f400d412d825a 0x4ce099801a827b) (w 0x6a097c12f0035 0x4ec00d41318262 0x1a563eb801a8277 0x6a34ec7e50035))) (q (q (w 0x1fcc00d469f8fd2 0x1a963f8801a8d43 0x6a354c7a90035 0x1fb400d46ab8fee) (w 0x6e3b3801a8d5f 0x52a006c00d0295 0x5c0a540138026 0x52e3ec814a802f)) (q (w 0x126224dc31b0935 0xc6c24e44998636 0x126e254849a893b 0x127224cc4a90931) (w 0xc8c250449d8952 0x129625884a48943 0x4ca358c18f121d 0xc4c34a41338646)))) (q (q (q (w 0x1a5642a869c8627 0x1a7a0a5c8570295 0x219c350469d90b6 0x1a8643186a48d3f) (w 0x1aaa352c7b30d51 0x217c35746a990d6 0x6e3b8801a8d57 0x293a357c3050e39)) (q (w 0xe1454946c18c0e 0x1b6636886b48d8b 0x1b9618182b50ff9 0x1ff2374c0f714ad) (w 0xd6a38ac30301aa 0x34098471d805e 0x1b44525471f8026 0x1cfe1c28a188e6f))) (q (q (w 0x24c21d6c3ad0ac9 0x292226dc4db09ba 0x1d1614a829301a2 0xa523a3c8ff0aad) (w 0x1864336442d885a 0x16f449d84248cdb 0x159c0ed85488e9b 0x26ec3ad47558ac2)) (q (w 0x203c4088a2b0ebf 0x1dc62d38a7a8ecf 0xee23d4c8ff0aa5 0x26cc2f647d78d72) (w 0x344bd47d98aae 0x10d23f2c013002e 0x2c08347e981aa 0x1fc639b845c8fdb))))) (q (q (q (q (w 0x1fce12280cb0529 0x147c3a347f7856a 0x215e1ab84368e8f 0xeea433c0cd025d) (w 0x287a487c071069e 0xd041db493b87d6 0x28664a186f09367 0x1092496c92d08b5)) (q (w 0x17ba524c45b0d92 0x3143a64a578e96 0xae415d87e48e9b 0x24b42f74a939016) (w 0x1ffa496c2ed01ee 0xbb428f880f0bc2 0x1ffa550c5ef0bd6 0x1b943ff47158e2a))) (q (q (w 0x1ba42b7845a8dcb 0x24ac3688aa38bde 0xbb44758a4b0e92 0x32c4bd4aa581ee) (w 0x3142124aa781a2 0x2aae016812c9553 0x16f23a6c2a50e99 0x16342b8461f8c3e)) (q (w 0x1bf634d86fc955b 0x1c423f4c3410fd1 0x2abe0e785310d36 0x24c2496c46f1259) (w 0x154a558c52d0a56 0x13b453b4ab38a3e 0x2ade1ec8432956b 0x173255cc53b0ac5)))) (q (q (q (w 0x2af614d8abb8b1a 0x2a8e23780f71545 0x10da55fc341086d 0xc9c1f74ac1805e) (w 0x2b161ec84309587 0x144c28681c90a69 0x1f9640587e4958f 0xd4a1f7c9e507dd)) (q (w 0xee446389e58046 0xf143a94ac9878a 0x139e0c384e68ea7 0x125c2b688f10b72) (w 0x1c3c563875911b6 0xf7c32686930df6 0x292c38183850e7e 0x8c30d86a68d27))) (q (q (w 0xee456483eb0086 0xf1422c845d118e 0x2b1e30e871291e3 0x1a4a511ca2308bd) (w 0x1a4e24483c30782 0x1eaa564c51f0bd5 0x2b362478acb88da 0x1164567c3411589)) (q (w 0x203a569c8c715a3 0x2b5e40b8ad58ba6 0xf1448289231599 0x10c405183fe959b) (w 0x174c40b4ad9886a 0x1c3e387853095b7 0x2b761aa84ef0991 0x205456fc4490f15)))))))) (q (q (q (q (q (q (q (w 0x17ac26989e295c3 0x236c56d858f0b72 0xefc52589430eb2 0x278e48289230912) (w 0x95c0c38527026d 0x1a6c2dc85eb0bde 0x1a4c1ef858f1426 0xf044f1880f0e7e)) (q (w 0x250c57084890786 0x1d64525892311b6 0x1f244008809120a 0x2b2c5668811102a) (w 0x278e1aa84c88d27 0x2b362b283750ac5 0x27961dc89e5076d 0x204a1d8c3b10975))) (q (q (w 0x2b8450a4adb8bb2 0x204c2358a7c95c7 0x1682349cae30d26 0x29f62dc85bf04b6) (w 0x205c571c4790f55 0x1302572c8070baa 0x7c30d4ae782ba 0x2ba61dd83b7008e)) (q (w 0x201a349c69315c9 0xd042644ae58baa 0xfc457486c295d7 0xfc621184270126) (w 0x16f2576c5d5102d 0x23d2273c5b909ce 0x25c1f64aef878a 0xe32578c5730ae2)))) (q (q (q (w 0x11e1dd83b7008e 0x14321c6c0d710ad 0x139a1cfc39f072a 0x187437f4857864a) (w 0x1a4e3498a1495e7 0x17bc57ac91b0919 0x2b262c78ac895ef 0x1a4e40a8adf0d25)) (q (w 0x2b7e26883710995 0x279a536ca6d0919 0xd5c21a49e78536 0x2bee052829495f3) (w 0x15a257ec4d315d5 0x17844074aff8a3a 0x2c0e1a584269603 0x2c1619a836d15b1))) (q (q (w 0xd5619a835515b1 0x2c1e19984ef0ea9 0xa4a584c5d70ffd 0x16342e54b0b8486) (w 0x2c3e0698af8961b 0xc42588c6fd09d1 0x246c2f84b13856a 0x11e4176848f1237)) (q (w 0x2c5e1e38768962b 0x248c58b8ae3091d 0x5c258cc817120a 0x2c6e26584c9006a) (w 0xa6414b82610499 0x2c7e068816f163b 0x2c62590c34b1009 0x1732591c8070baa))))) (q (q (q (q (w 0x1a454d4b258872 0x2ca60918b27886a 0xcfa595c3d30ac1 0x278a596c44d0896) (w 0x35c57c44f389e6 0x13241b78a7693c7 0x10441d388cc95f3 0xcd427b89fa919b)) (q (w 0x2cc62d985cc965f 0xa5a599c1851621 0xac42e54b35898a 0xdd44fd4b378b5a) (w 0x195c0d44b39866a 0x1c9c2b84b3b8c2e 0x134c2644b3d8eb2 0x2d0626984be967f))) (q (q (w 0x18842f589ff0aa5 0x27fe36e89430dc2 0x1eaa5a1ca710fc9 0x205c2358813154a) (w 0x2a962f087ff1646 0x13e42b181910b9d 0x174c5524b458a6e 0x13f40a085b2954b)) (q (w 0x147c2b68a74968f 0xe144088767078a 0x204c591846b0e7e 0x149434c4767901e) (w 0x14341a783450092 0x203424b84bb0a26 0x1c0c51c876709da 0xf7c1f586d50de6)))) (q (q (q (w 0x1cfc48287591496 0x1a4c3e488011012 0x11ac40783851026 0x2042024c4d31646) (w 0x17ac28e851f1656 0x172419a83390b1a 0x202c475874913f6 0x2c8c235880f0d26)) (q (w 0x12655288170092 0x1d4c1f2836111e1 0x20444638acb0e7e 0x1f2440084b909da) (w 0x1b5435d83850d26 0x2c8c552880f120a 0xfac30d47679026 0x1a8c3ff8a23034e))) (q (q (w 0x202423484670bae 0x23c628987c91002 0x20144788ac50e7d 0xd041a5834f068a) (w 0x1d9c40684970976 0x1b5437987270e06 0x204c48287591496 0x2c8c552880f070a)) (q (w 0x2d0a511c4d30092 0xd8c5994a758a82 0xf1446385570aa6 0x202428e8a751022) (w 0x29d625c85b51002 0x158426483bf1365 0x2cae5658b22958b 0x2b4c562cac51021)))))) (q (q (q (q (q (w 0xd5419f839314ea 0x1b541f283df100a 0x241439f87170d76 0x204c22b880b11d6) (w 0x203c1c28803094a 0x16ac5958b23154a 0x1a4c51185c90b5a 0xb1c58443558092)) (q (w 0x144c2e4858d0ae6 0x1b54393870308ba 0x125c48287591496 0x288c5958355101a) (w 0xe1440986930092 0x1265918aa5101e 0x1b021aac3df1275 0x24ee59180490872))) (q (q (w 0x1172511cb35086d 0x2b1253ac48d1252 0xd043f288c70a8a 0x2cb459b84c914e6) (w 0x124349880b1006 0x1aec3b3893b102e 0x2be40244545920a 0x2a9440184a50ece)) (q (w 0x20441df85668d27 0xd040c588c7076e 0x151426484cb1636 0x129448286bb0d26) (w 0x15163b38803154a 0x2c8c2a2838515a9 0x29a22a2c93b102e 0x10e450a469387ca)))) (q (q (q (w 0xd1447840498092 0x1d9e24b8385069e 0x13041e1802111e1 0x1243b383b7077a) (w 0xe1424b893b102e 0x1c9c3818aa5101e 0x292c35d86d50de6 0x151440689050eb2)) (q (w 0x1a4a024c8131646 0xefc2b245458eba 0xf1428f8a5a8ebb 0x23c61b98b068ecf) (w 0x2aca384c9230e11 0x174458c493b878a 0xbe418840498092 0x13ce24f84f294b7))) (q (q (w 0x13f2534c2ed1545 0x14e419f4aa38326 0x2ace24b84ba954b 0x280a562c5af0b99) (w 0x5d2569c3350b56 0x168a583c4f909da 0x2c262b8857704aa 0x123a554c43d1551)) (q (w 0x120c2ab4b1987a2 0x2cae2c785ee9647 0x1f92471c8e30919 0x12f2599c2ff05fa) (w 0x5c226ec4dd02a6 0x33c2194b35805a 0x10342274b4387f6 0x2d2e1fd84329693))))) (q (q (q (q (w 0x1cca123c263048d 0x120c2484b4d8d36 0x12425a8c553169f 0x10341ff4b538876) (w 0x2d5e39c85b896ab 0x1384542ca850921 0x1b343954b59879a 0x2d7601c80e496b7)) (q (w 0x24245afc4830ab1 0x10925b1c3d116c3 0xf942114b6587ca 0x163c1f2874c96cf) (w 0x116436484288e9b 0x188e31182cc8d93 0x17f25b4c2270525 0x15942b0830d0b82))) (q (q (w 0x172c2ae831096d7 0x17cc2a085f91526 0x3dc367845c8be7 0x119424587ab0db6) (w 0x175c3ff843916d6 0x205430388170be6 0x2dae30688110c16 0x2a4c5b6c5ad0b99)) (q (w 0x1f943b483c716d6 0x15942b081930442 0x174c40783850be6 0x1834408860b102a) (w 0xc425b5c607102e 0x157c2e384f91666 0x1f942d685fc96df 0x158c51282211666)))) (q (q (q (w 0x202c40188cd16de 0xe9c1e948cd8be6 0xc442e185fd16df 0xdd42af84f91666) (w 0x8845494b718be6 0x23345b885630b9e 0x182c40a8b6b0be6 0x181c40b860d1022)) (q (w 0x1f942d685ca919b 0x2dae11082231526 0x233602488cd100d 0x17cc5078b330bf9) (w 0x1243038aec8be7 0x13b42644049919a 0x283e15d85ce919b 0xb3a576c6190e65))) (q (q (w 0x195c2b78387035a 0x3dc30b845b08ba 0x1da43d585970426 0x204c3ff846b0bde) (w 0x177c2ec85e1100e 0x15642a9880f039a 0x1b3c31089431276 0x1b6c37086dd0c4a)) (q (w 0x20241e284910dce 0x2dc602485ff0f92 0x1da43d583d11629 0x178c40787ff0a3e) (w 0x2dce02485ff0bbe 0xb8c5bac2050621 0xf145b8855916ef 0x11ac24686e10c42))))))) (q (q (q (q (q (q (w 0x1242ff8b73100e 0x171c26984391022 0x11e448d848c96e3 0x2dc65b8881696e7) (w 0x147c2c78adb101d 0x1b744a185f10bde 0xb8c3d58479091a 0x14040c981950622)) (q (w 0x204402485ff102a 0x2dc41bb8439102e 0x172c2c68aa096e3 0x205c4a180490bfe) (w 0x16ca5bcc81708f2 0x2df62e58b7b8826 0x124436e8b790f55 0x1241e285ff0872))) (q (q (w 0x2c8c4844b799022 0x2dc45bc4b2387a2 0x2de613785ca96e3 0xa4c14b80cb0499) (w 0x2bde23c8af696ff 0xb8c02485ff0f56 0x1f662ff87d89703 0x18625c1c5e10dc9)) (q (w 0x290c05780c10712 0xda41b180eb01d2 0x1841d14b858bfe 0x16545c286a306fa) (w 0x1f2440088091026 0x17ac2a986e70c7a 0x147c23c86dd1286 0x1b8431085ff101e)))) (q (q (q (w 0x1241e884391212 0xbbc30e81370bba 0x147c2ab85f10426 0x18844a18b83101e) (w 0x242423c86e10dba 0x20243b487ab07a2 0xa6c21c85ff0f92 0x1e2c54981c30dca)) (q (w 0xe8e02482b50ffa 0x2dc2580c51f1601 0xe8e40b88110746 0x123436e89431541) (w 0x1242ff87ab08f2 0x2a842c78ada9543 0x2c8c3b44aa18872 0x2dc610280490bfe))) (q (q (w 0x2a8628f8aa1101d 0x205421c831116e2 0x250c55085f096e3 0x1eac23c848d0dba) (w 0x1242ff8b7105c6 0x8d2550c8150872 0x15c42b983e304ea 0x185c376866b0932)) (q (w 0x138c1f1cab10c3a 0x23a42de82ef05da 0x250c46d85ef0b72 0x1b6c36e86df1322) (w 0x2d643d58479091a 0x1f2440088090b1e 0x14b428f80490bfe 0x2a8655088108cd7))))) (q (q (q (q (w 0x18845acc3c50ab1 0x143c1c181a896e3 0x195c351849b1456 0xbb430b861d0d1e) (w 0x17642f8880f05e2 0x166c2cc88131562 0x135427184e10b1e 0x250c46d85bf0b7a)) (q (w 0x1b6c36e86df0e02 0x20243d58479091a 0x1242ff87c91002 0x28f21c1c29b0872) (w 0x13842cd85991562 0x236c2df85bd09c6 0x202437086df0c42 0x1242ff87c91002))) (q (q (w 0x17c42a885be947b 0x1b7c4a188db147a 0xe0c5504a3d8dba 0x205c40883a3102a) (w 0x166c2cc8ab08707 0x138c27083e28747 0x23a417882ef05da 0x2b242f585bd0b72)) (q (w 0x26442ff858f0bde 0x236c36e89430db6 0x19ac2f543e38dbe 0x166602485ff0b1e) (w 0x138c335c2a90b7d 0x13842ac4aa18bfe 0x15625c1c5ff079a 0x18843b483d11402)))) (q (q (q (w 0x8142ff848d0dc2 0x2b6a500c0490622 0x28042ccc8150b32 0x1da4591851f101e) (w 0x250c4088311040a 0x1242ff848d0dba 0x116a500c8170706 0x17342cc4b8581ee)) (q (w 0x17c42c6851f101e 0x250c50082e31702 0x1242ff848d0dba 0x166640b83831022) (w 0x28fc2ff8b710dc1 0x1242ff85cf09a6 0x28061888ae1040a 0x2aee2ff8abb0bdd))) (q (q (w 0x2aec3a88923147d 0x280417180490bfe 0xe0c408859915c2 0x166640b8ae3102e) (w 0x280602485ff1479 0x123c4ff8b010dc9 0x1242ff876907a2 0x28f62ee881293ff)) (q (w 0x1eac17683e30ffe 0x2004404848d1402 0x204402485ff0f92 0x27fc40a829b102e) (w 0x205c1c185991022 0x27fa500c81715c6 0x2804224881515c6 0x205c40885990f16)))))) (q (q (q (q (q (w 0x28c09643838706 0x78c03f40a38062 0x27fe4af83ba8b33 0x1172500c2ed0be1) (w 0xf1c2474abb870a 0x13842718ab095c3 0x2c062248a1495c7 0x209400b80130f9d)) (q (w 0x2e062c7857096e3 0x7f25c3c3c70ed5 0x11b451d4b89843e 0x2dc60068b709717) (w 0x7fa5c6c4950991 0x3343e74b8f8432 0x25925c8c43701a6 0x80a4b2cb6707ca))) (q (q (w 0x7f24dcc2011372 0x145c2b24b93837e 0x124c28e875c972b 0x1d0c4a189230bd6) (w 0xe1428944938e76 0x1d7649c899a8e77 0x11625cbc5631055 0xee25ccc48d1252)) (q (w 0xcd42294b9b92c2 0x2d3453e445188a2 0x124432786de88a7 0x20945b84a7d807a) (w 0x2dc60c78176969b 0x2e7624784790f59 0x1aba5cfc16303f9 0x195c0d646af81ee)))) (q (q (q (w 0x15bc29882cf0e1a 0x7441d08041060a 0x117453485f10bde 0x18943678943022e) (w 0x1b9c36d86dd0c8a 0xbb407b8a3b091a 0x177c41085d9105a 0x178440c85d31062)) (q (w 0x256c4f540419052 0x2d1c50141ad87a2 0x28c21a41d193f6 0x8644bf40a38862) (w 0x199c0f64531827e 0x1c3648883d28caf 0xe941e9495b8ace 0x27d606689f493f7))) (q (q (w 0x10d25a3c5df1371 0x2840984ba196aa 0x2e961b7835a9747 0x268a5d3c4370866) (w 0x5ac14b4ba9838e 0x4bc09682029757 0x34c06687e0975b 0x13440c78170975f)) (q (w 0x13544474bb18992 0x2ed64de82c89767 0x6345dbc24d0529 0x2ee658e81750282) (w 0x2eee0ac81511345 0x15d252cca5913e1 0x261c4514bbd8462 0x2f0633381e8977f))))) (q (q (q (q (w 0x268a5e1c23104fd 0x296a5e2c31b0952 0xdc421a4bc78442 0x27cc58e4bc986ee) (w 0x1bc25e5c5db08c2 0x1cc0f746f18e06 0x2f3e17687c0979b 0x77e0eb81df00b5)) (q (w 0x10dc219802f1749 0x2ee40168b1c974b 0x2ed65da81f097a3 0x16445e9c5931261) (w 0xb401784d097ab 0x2f6622a843297af 0x2f6e06880cb1239 0x2f76004801101b1))) (q (q (w 0x27c423c82ed1369 0x175443c88810a3e 0x2f6c09149b58bbe 0xb240a68b6897bf) (w 0x2f86333862503d2 0xa5c14980d11745 0x1cf639e85ec97c7 0x7a25f2c4ed0995)) (q (w 0x62c4df4be7829a 0x5d40a089bf827e 0x2fa614a829301a2 0x163c22484930b79) (w 0xa6c18782b510fe 0x163c224861e8927 0x2fae24b850e8c3f 0x4a552c98b1549)))) (q (q (q (w 0x147c2f64bed83c2 0x17402f89a297df 0x3c4057811497e3 0x2fd624b857297e7) (w 0x15625fbc34b0775 0x198c0f84bf98792 0x18341e28b508cc7 0x24f60ab893c96a3)) (q (w 0x18341e28b9b0921 0x22fc52687c097f7 0x2ffe1e2849097fb 0x11e42464c018c1a) (w 0x301630285529807 0x2382603c3c50771 0x25a435b48e18c1a 0x277e4ef860092d3))) (q (q (w 0x17fc2368a6508b9 0x6a430c865a9813 0x4c006869e8353 0x85c006465b913e) (w 0x85c38f4c0b8436 0x7540df4c0d8436 0x3409781fc981f 0x34096814b0026)) (q (w 0x343e94c118026 0x3042609c83d0026 0xc0c3e94c118296 0xc0c4104c158f9e) (w 0xc1c5454c179072 0x1b6636c83b89517 0x30660db807b03fd 0x2aaa395c9230e55))))))))) (q (q (q (q (q (q (q (q (w 0x2aae0ff81fd00aa 0x304a60dc3e51475 0x17741254c1d802e 0x5c6084c1f85c2) (w 0x26ae4d585ba9823 0x13542ff873d0b75 0xea42a4473d8a3e 0x7f2610c5630ace)) (q (w 0xf1c6044c2385ae 0x80a613c385184b 0x163c4964c2985be 0x30ae03e812e925b) (w 0x8640fe82010362 0x30be07b8c26985b 0x2a22618c8e30b79 0x2a262ff83c7070a))) (q (q (w 0x7f2619cadf06b1 0x12f261ac191031a 0x4da61bc4970dde 0x2a2261cc69b0426) (w 0x6cc4dc4c3b80d2 0x11b45444c3d8406 0x22443e388b9187f 0x310e2a085309883)) (q (w 0x28ea622c07d0245 0x309c4144c4787b2 0x11ac23687c69893 0x31360b482029897) (w 0x1db43d78c271071 0x4040818c4f9082 0x3fc6274c5181da 0x2532627c0ed01fa)))) (q (q (q (w 0x1aac35287d3184e 0x3b46288c4f0036 0x2e92628c5e1189f 0x1f41004c53871a) (w 0x242423c83e298ab 0x210c422876d18af 0x1f4442387af1092 0xe0c18288331076)) (q (w 0xad42b185d90ba6 0x281c0e981d7098a 0x10e421b81bd0382 0x29414c80a70866) (w 0xd6a0e0c0d51296 0x316e14c8c5982d6 0x10cc1b78c590381 0x29414c80a7086e))) (q (q (w 0x316a0e0c0d51296 0x10dc219836f014a 0x316606a894b014e 0x2b5262dc5ff17fd) (w 0x1eac3b48383184e 0x83c5914c5d900e 0x1db44218c5f8bfe 0x1474630cc5d060a)) (q (w 0xf4c03281e10ace 0x115419e8339002e 0xad4157830f0616 0x3b462c8a07098a) (w 0x29414c818d01fe 0x10dc219836f0872 0x70406a894b014e 0x2e940b5807e8383))))) (q (q (q (q (w 0x2e2e2ff8b8a940f 0xf5a62cc33907a5 0x244c21a86b10e1a 0x318e20684548e1b) (w 0x2d42386c9130e1a 0x1ef43e08c6589aa 0x31944434c678f8a 0x319c5c5888f1116)) (q (w 0x201c5c587aa98cb 0x7fc2ec8c4f060a 0x3b421c840d07fe 0x1641ec81030022) (w 0x11245c54c6980aa 0x1e3c3d78839108e 0x3b42b38c5d060a 0x317606a84350d62))) (q (q (w 0x116c36786db147d 0x11243c34c6b8bfe 0x11b46354c6d8f8a 0x223c224879698d7) (w 0x31a40ff8c5c98df 0x40c02c83d90e1a 0x70402a830f056a 0x5ac5d3470d81aa)) (q (w 0x159c6304c5d81aa 0x4c0f0851d18ba 0x1ac422a833d18b2 0x10cc21b843906de) (w 0xabc187830b0e1a 0x164076818d056a 0x3540e0810300a6 0x1da4613880e8e1b)))) (q (q (q (w 0xc14630c8070f56 0x40c07685d9189e 0x704008870d163a 0x164386820301aa) (w 0x28da02ac1c100aa 0x14ec42041c18792 0x11b44218a8912fe 0x5c15a88470382)) (q (w 0x1e3c41e80690536 0x20e441f87af0eda 0xa640fb818d07f2 0x1ec4a58ba50152) (w 0x1c3602a890d01aa 0x1c32634cbc909fd 0xf1c4b1470d855e 0x31c61a089638bfe))) (q (q (w 0x31ce21984370872 0x1a40b582990152 0x1c34486876d01aa 0x154486807b1296) (w 0x2ecc25f470d81aa 0x31b446b88d908da 0x1b6c24782b50ace 0x2ca435b895f0de6)) (q (w 0x1a42ff83c712c6 0x10d41a083f9121a 0x10cc0548299029a 0x3dc63546b781aa) (w 0x1dd42b387630efe 0xd6c5828bc90d6e 0x2a414c816b03ee 0x10d45a183d907f2)))))) (q (q (q (q (q (w 0x243403d894b0866 0x3dc5c546b781aa 0xf641fc8775160b 0x31ae23185e49767) (w 0x10442fe83918722 0x75c0d983390826 0xa640fe8455048a 0x2ecc21b8a0706de)) (q (w 0xc3c1858763002e 0x1de415a82af0566 0x354486807b1296 0x15438686b70872) (w 0x2a46388436940f 0x2ece21c816b0532 0x222c44381c10f2d 0x319463380f7111e))) (q (q (w 0x19400b81e10a3a 0xa6c157830b0ace 0x31a446e8333066e 0xfe41ec843908aa) (w 0x2a414c818d07ea 0xad406a890d174a 0x2a414c81f903ee 0x3540348bb3174a)) (q (w 0x15925d9c90d00f6 0x281a632c33907a6 0x1ec4a586b71766 0x1c3406a8055121a) (w 0x1e2c2248b048d6f 0xc1440a88070f56 0x281e22489628e1b 0x2c163c7876d108e)))) (q (q (q (w 0x20543c58a070ed1 0x10d41a08b05060a 0x2f4a503c06901aa 0x204c550837d134a) (w 0xd8c1fb8811101e 0x16f438685410a7a 0xf6440b83b90b7e 0x10dc58a895f11b6)) (q (w 0xd0428e86db0dbe 0xf1c4b181e10922 0x17fc03f805100ae 0x200440480690536) (w 0x1e2c3d588150f92 0x1f940e183050ed2 0xabc15a80d5060a 0xd04582453d8566))) (q (q (w 0x175423f4bb3886e 0x16341d188490bfa 0x147446d85bd1542 0x210c4848c5f0dbe) (w 0x1154199835d1316 0x1db44238bb3081a 0x20ec3e8878f0ffe 0x281c21c853d1066)) (q (w 0x1adc15a830f0616 0x17fc02a890d00d2 0x134202ac0d50536 0xe341ab82990b12) (w 0x2c06a8b1f02de 0x28c2068a328a7b 0x244a9803513e6 0x1cc4b146b7907a))))) (q (q (q (q (w 0x1ffc2c384370682 0x1adc14c8b1d185a 0x1db422481c11086 0x31a4157830f1826) (w 0x2c06a89530536 0x14f441f88470f1e 0xfdc386453d80aa 0x2f2c08346b787b2)) (q (w 0x315435b8c530246 0x2c74004853d061e 0x15400580d50566 0x20340e08810940f) (w 0x2ece40a878b0ed2 0xf6429e84610e19 0x5a401689f30246 0x15415980d5140e))) (q (q (w 0x1ec60a4055856a 0xc3c100453d80fa 0x2d32386c0550a7a 0x30f2503cc130606) (w 0x16140554bcb8022 0x171c26580b9094a 0x2c2198ba70896 0x2a243b54bd38032)) (q (w 0x2a243b64c539052 0x315662983031082 0x1eb2633c46d0f5d 0x3154633830308da) (w 0x4745e983f9182e 0xae40d98bcb00d2 0x2f2e38680cd00aa 0x5c5a683031079)))) (q (q (q (w 0x85c5e581fc97a7 0xae415d870d17a6 0x11b4533470d80aa 0xf641fc8c1701ee) (w 0x17fc3d68b8718e6 0x299e1818069019a 0x2f2e18181ff0ed6 0x2f2e5e5853d03fd)) (q (w 0xaec1818b4d042e 0x41a638c0550572 0xc44f9812308c2 0x30bc60b4461825e) (w 0x1eb43b5846113ea 0x6c40fc81b31052 0xc0c40e8b4d18e2 0x1c3402a82b90576))) (q (q (w 0x48c0d98c4e903b 0x2c0668bd303fe 0x7fc0d8846093eb 0xaec15c89f5140e) (w 0x154187870d106a 0x9f42bb4461903a 0xdec2648793092a 0x10e42e3842b070e)) (q (w 0x257c4c88b290772 0x123c37386db0c7a 0xfec60b884508da 0xf1c63983d907f2) (w 0x14f408f811d02ee 0x1db4230806900fa 0xaec14d85ff0f5e 0x1f4441d88330e1a))))))) (q (q (q (q (q (q (w 0x15440e88190f1e 0x1b94182881884fb 0x9f602a827d1516 0x31ca230c5370ac5) (w 0x20760ff870d80d2 0x1dac1828a671241 0x11e430f49218606 0x176c418882d05da)) (q (w 0x187e18185ff0baa 0x17c428e8ae3172d 0x206c2ff82ed0b36 0x134c18187cd1046) (w 0x174c617882893eb 0x16f420189f51062 0x1b7c4a188db0b7e 0x11b45c5848d0dba))) (q (q (w 0x17fc30f8c1701ee 0x1dac22487ad061e 0xc0c3c6827d105e 0x5da30fc29b00aa) (w 0x7fc0fe807d031a 0x134c230884893eb 0x236c4d385bf0b1e 0x6fc1e384910dbe)) (q (w 0x112454585ff00f6 0x2428b81be972f 0x145e0c6817712fe 0x2e5c0df85d91089) (w 0x210c28b820100f6 0x263414d883f0382 0x2a2c423878f107a 0x146426845179032)))) (q (q (q (w 0x7e458281bf0682 0x1c8a5cbc06900f6 0x11b4638c58f078e 0x176460b8849108a) (w 0x31ce40c85df0ba6 0x144c28885291789 0x3a41be80af0072 0x1c043c980e7143a)) (q (w 0x124437386db0c7a 0x16409180bb078e 0x31cc42081bf007e 0x63415e82510f5e) (w 0x66428b8b970402 0x20cc4c6829b0bfe 0x206454587d11076 0x9f4423844900aa))) (q (q (w 0x1e4a28bc61f0f1e 0xdec50f85298182 0x319c22c87af070e 0x1b3c46d835d134a) (w 0x11544228c170c7a 0xfe437386db0dbe 0x12441ec83f507f6 0xd041e3881d086a)) (q (w 0x14f4582808f019a 0x17fc28b81ff00d2 0x1f4441d88330536 0x112402a88191516) (w 0x187c3c7827d108e 0x148c4d289308a2f 0x174442088450a42 0x2a841d188490ba6))))) (q (q (q (q (w 0x188446d8b83134e 0x242459186e10dbe 0x87c15e884304a2 0x17fc28b82050322) (w 0x1f4441d88330536 0x112402a88191516 0x187c3c7827d108e 0x1874376849a84fb)) (q (w 0x145e1c283b68937 0x2e9a40ec3850771 0x9f43b649a587f6 0x1ec00d427d8c3e) (w 0xc3c0ff461f80fa 0x34c00d81b71517 0x2e82582c61f04fa 0x80c5c1c9f3006a))) (q (q (w 0xb7c09181050bba 0x2c1409181010036 0xef2582c27d0c3e 0x11bc1c2848d12c2) (w 0x1df43ba83410872 0x178c21b84330f0a 0xb8405485d70bc2 0x9ac2194b978bfe)) (q (w 0x13441a083bc84d7 0x125c369877b124a 0x9ac1ec870708b2 0x1e04252846f070a) (w 0x177416d87850eea 0x1d8c00c85d70bc6 0x144a369c77d0332 0x11b41c2848d0e12)))) (q (q (q (w 0x6e436947078bfe 0xc2c3b18b9703f2 0x3f4066812300d2 0x3112369c27d160a) (w 0x30fc3e1470981a6 0x264c2874b05911a 0x1b6c0e087011116 0x2a242478797111e)) (q (w 0x2e5e1e3829b0bfe 0x4bc06682db04d5 0x9f40db870904d7 0x1e740e088b285b7) (w 0x22f2622c8a9116e 0x143c2b8851f0b1e 0x31d62378a8898e7 0x31cc24b88870f7a))) (q (q (w 0x124436d87011322 0x31ce2ff8c41078e 0x11544c58c45160a 0x2e5a63bc29b0872) (w 0x235c636849708f2 0x31145828c4118e6 0x132c63b8435122a 0x175c14d82bd032a)) (q (w 0x31d43dd491584fa 0x310415d8017110a 0x2e5c44c8016972f 0x175c06689150576) (w 0x11e4629491584fa 0x2e5e3d688211062 0x1c8a622c46b1511 0x11e46384c538b1e)))))) (q (q (q (q (q (w 0x1edc3cb888f18e3 0x1a45828069188a 0x1e7463888b4960b 0x310458287bf116e) (w 0x175c48a82b9172e 0x6e40d781990da6 0x7d4034827d0bc6 0x48c0fc829903f2)) (q (w 0xfd405483d9019a 0x4bc16d83fb094a 0x9f40dc81b70e12 0x147c2b2886285b7) (w 0x144428e85d710de 0x11b424786db0e02 0x17fc18783d3078e 0xe143d9832f065a))) (q (q (w 0x1b4c16d885f10a2 0x9f42f181b90332 0xae415d800c85b7 0x1ece1e3849087eb) (w 0x24563d68c491041 0xb6e13e82df05b5 0x7ea16fc07b1515 0x3544a5807d02d2)) (q (w 0xb841308c1e9517 0xc2c54581ff023a 0x9f416d82df061e 0x185c060860e85bf) (w 0x1b4c38681229517 0x33407e82e10152 0xb7c13e82db0616 0x2d341838a9285b7)))) (q (q (q (w 0xb7e15d82b9056a 0x307a369c5dd07fd 0x317a386c2e10152 0x20a4418882b0a3e) (w 0x2c161c183070ed6 0x2cb42f085d71222 0xad413e84390b8e 0xc3c16d82df028e)) (q (w 0x33454c4b978642 0xbc0914c498016 0x4bc069843518e7 0xc8438681b51892) (w 0xc1c48a876a8e1b 0x245607685e118c2 0xad413e8b970e1a 0xc2c16d82df0572))) (q (q (w 0x2a62386c27d0bc6 0x34c6394a999746 0x1aac24b8706972f 0x1a745d786a50d3e) (w 0x5c42678199036a 0x34c21c85c7183e 0xaec21b8431019a 0x1c342ee85e10bc6)) (q (w 0xad415c82df0616 0x9aa383c27d05b6 0x28cc582426b836a 0x10cc21c844b0b8e) (w 0x2e5c1358c1f019a 0x175c2f08707063a 0x51c15c82b504fa 0xc2c18782db05be))))) (q (q (q (q (w 0x9f42f189150e1a 0x1b4a135c2db056a 0xb7e21b8435081a 0xccc19c83ff17b1) (w 0x201c18388208da7 0x16f42c78a3c8e0f 0x112424686df11b6 0x1eac40b881508f2)) (q (w 0x9f414d85ff0f16 0x2242386c26b05b6 0x245662587b708f2 0x164c3fc84db1161) (w 0x22b2519c4ab0b1e 0x1e8445d87810382 0x17fc2df85bd1466 0x1cc6224a338536))) (q (q (w 0x22dc3c188c5160b 0x163c45a4bd9911e 0x1cc5448c41188b 0x163c3c04c49922a) (w 0x163c4464c738f0a 0x31cc0398c491882 0x30c62ff8c309883 0x1e743d28b050ec1)) (q (w 0x310461884490f2e 0x178c48a829b17b2 0x9ac38685dd0bc2 0x104423f426b84fa) (w 0x9f42eb826a88ff 0x10fc2ff874c84d7 0x207c18388048e1b 0x2c161a58a2e8e9b)))) (q (q (q (w 0x2f6617080a1183d 0x29b2365c6cb16c9 0x172c4174a6d8bfe 0xeec1b185589883) (w 0x18bc319895f0e42 0xf242ff803d0116 0x1da4183876a8c5f 0xe1c1bd8a309893)) (q (w 0x31de10d814a98eb 0x258a11fc23f05c1 0x11245914c798696 0x2f5c0b6820098f7) (w 0xac018820098fb 0x146c2ec84a298ff 0x17341bb8a7e9903 0xcd45404c838b96))) (q (q (w 0x2a0664185b30826 0xf5a62cc33518b1 0x6fa1eac3d50666 0x4fc61a820100ae) (w 0x15521ebc191031a 0xbec1884c3589aa 0x1f5e1c287d6990b 0xd6a643c3bf1519)) (q (w 0x32261ff8ad90016 0x1ea6302851f0f51 0x171c0ca83770a01 0x32360d1850e9917) (w 0x24c2647c4f50995 0x296a648c03d0076 0x182c4624c93856a 0xad41494c958c0e)))))))) (q (q (q (q (q (q (q (w 0x4b42eb8c15192f 0x1d6a64cc14b0262 0x1b2247cc49711f2 0x3dc3f846c987ca) (w 0x10fc3c747f1860a 0x2e7264ec8471937 0x156441887211246 0x20ac5a683d10b5a)) (q (w 0x81410d821f042e 0x17d41804b9d8ed6 0x207c13e85cd04de 0x28a64fc303057e) (w 0x7545e540a3806a 0x134c5ce8311193e 0x207c13e85cd0b9e 0x1ff42ff8439087a))) (q (q (w 0x9f618182bf060a 0x1e3413e8449105d 0x7744bf427d8606 0xad42e74b9d828e) (w 0x327e0968be29797 0x328621d843d0f45 0x932651c4490f29 0x160613385810152)) (q (w 0x2602652c34b097d 0x329e14b82930196 0x4b2654c62117f1 0xd6a655c0ff0206) (w 0x32b62c383ff066a 0x29c5558059020d 0x328c43f4caf8642 0x32ce15a8cb19942)))) (q (q (q (w 0x16408380a5052a 0x47408d81ff0866 0x2e12657ccaf0872 0x1f1423683d114ca) (w 0x32b421a4a658bfe 0x23645328ca30866 0x2944c08a9d1942 0xa5c14a816b02d2)) (q (w 0xc3c10f84390236 0x32b615f827d195e 0x2944c08a9d1961 0x10e408d82950866) (w 0xc3c65683d9196b 0x32b615f827d195e 0x16042248a9d0f05 0x1d8408d8cb5052a))) (q (q (w 0x10e4657830f195a 0x22e2656c27d057e 0x99c1494caf870a 0x10cc2c08294996b) (w 0x21c415a8a9d196f 0x46c224843d111e 0xafc21c8cad0f2e 0x252c48e4cad84fa)) (q (w 0xb6c15a887e9973 0x40c65c8169052e 0x10f465dc11b01fe 0x32843ca4cbd8892) (w 0x5a414b82db056a 0x46c07f81030f12 0x32b613e8cad197a 0x24d2313c6270bd9))))) (q (q (q (q (w 0x4b265ec43106e2 0x10cc14b807b07f2 0x1544a9890d0e12 0x13dc632405581aa) (w 0x2a745e58a810b66 0x286650c84bc98cb 0x11e417684970bde 0x21e443b888110fa)) (q (w 0x1e7265fc5ff0f6a 0x1a243d24cc1887a 0x1e82661c43d0f0e 0x30dc3a44cc5887a) (w 0x17fc21e8cc30f36 0x177c65f8cc1198a 0x2a742c685d50bb6 0x9f46588bcb09a6))) (q (q (w 0x1540a6816b0872 0x10e415f827d195a 0x1546588a9d194e 0x10e413e82bf195a) (w 0x10e402a8cb1056a 0x156656827d057e 0x252a16dc2db1965 0x10cc14a807b0152)) (q (w 0x1c2606a890d0e12 0x17d42be81dd18c9 0x5ac13383111822 0xa5c14a81f702c2) (w 0x30de54e89870246 0x27f618689fd0601 0x86c10b814b1819 0x9342d289fd0622)))) (q (q (q (w 0xc424fec28f04ce 0x25164a2821713a2 0x87c4aa89d11821 0x1b22632c9871502) (w 0x10f43cb879b0696 0x3092364c915198a 0x21c43da87731416 0x19c02d83790d92)) (q (w 0x7cc1968333025a 0x9bc4aa831114fe 0x58405d8c65028a 0x5ac4a280d11796) (w 0xafc4c389fd0526 0x2a7461b80cb023e 0xb6c65687091962 0x15621c805504fa))) (q (q (w 0xc4410b80131931 0x1542d689870bea 0x47c4fe829302c2 0xafc61b80cb01a2) (w 0x1c246588a9d130e 0x10e413e8cad05b6 0x85c17f831080ab 0x1b2602b81fc85b7)) (q (w 0x32da384c35b0869 0x20143728a9d01aa 0x1e2c224843d102a 0xafc21c827d00aa) (w 0x1b241004055860a 0x172c2098aa484fb 0xa4a364c5cf1842 0x15da4a2cb7f05aa)))))) (q (q (q (q (q (w 0x2a961f28b6516b6 0x2d6e0c9818f0401 0x243408080fd1971 0x13e46104c2581aa) (w 0x4c00b86aa98cb 0xaec15c889907ea 0x2626065898887eb 0x314615f8c510245)) (q (w 0x329e213834b12e9 0x32b621c85cf1961 0xcf4259844f0b91 0x2c42659c337096e) (w 0x2c4625583150686 0x32de11182211699 0x113a65cc3c51055 0xc8c2524cbf8672))) (q (q (w 0x29fe2598a7e894b 0x328a5edc0d517b5 0x18144f84ca38876 0x1c7e00b871e93e3) (w 0x27aa595c6031655 0x51c62149eb8c0a 0x330e0d98b8e9887 0x2cba503cbd3140d)) (q (w 0x24345ef4b2f866e 0x2f160958bc497a7 0xfba51fc60d147d 0xcf456943ef8632) (w 0x2c7e0058b1e95a7 0x6a249dc60d1275 0x261c64141a9824e 0x319609f8c6497bf)))) (q (q (q (w 0x23ea588c34b1621 0x180c50948fb8c12 0x1d4e30687529427 0x2c8a558c4ad1561) (w 0x12ac5714b238c1a 0x320e3038af695c7 0x29f21d1c4ad0745 0x4945dd4a7d879e)) (q (w 0x6b630681ac9777 0x296226dc4ab09b5 0x182c5424a598c0a 0x31ee3058c7a950b) (w 0x124a5f0c30517c1 0x52c38f44938c0e 0x1b8e30686e28e3f 0x2b2216fc5e305bd))) (q (q (w 0x51c2984ac98c12 0x2c563038b148a63 0x29f25b5c21f16d5 0x18344da4a7d888e) (w 0xf1c03983ba936b 0x12c3364cc58696 0x2440618255046a 0x15dc2b8845b08b2)) (q (w 0x12e24b83e516ca 0x2b02061c83d1839 0x17fc24842358056 0x147c418457180aa) (w 0x2b062e385628cdb 0x15c2607cc0f03f5 0x174c4184c1d8db6 0x331e291852d1052))))) (q (q (q (q (w 0xeea664c3db143d 0x2b9a665c071069a 0x237c666c82709be 0xd64327849d09a6) (w 0xf41a186550dd6 0x3324309861906ba 0x11741f28387105a 0x11b407b88291476)) (q (w 0x15418285ff185e 0x1b3c41187cd1036 0x1b7c3d6878d0dde 0x1dac66584190ae2) (w 0x2c60e895f0606 0x1a44e34cc9811e 0x17fc4b18a2f199f 0xf74292894899a3))) (q (q (w 0x176c418882d162a 0x208c40d88290baa 0x2ec21285df07bb 0x1a403681230c1e) (w 0x1eb449c87cd1036 0x23c60e895f1996 0x305c07f8cd10686 0xafc181876b1992)) (q (w 0xe243074cd380aa 0x206c2ef882907ba 0x165441643dd8f9a 0x102c2ea85db1062) (w 0x15423980b319ab 0x15c436e87ad0f1a 0xb042bb4cd78606 0x176406d882d0232)))) (q (q (q (w 0xe6441484990112 0x1bac4a4837d072a 0x1f3440d860f0c32 0x1dac3c689911046) (w 0x1b9c32286350f5a 0x257c1dc83030ae2 0x177c4144089983a 0x335c044838901b7)) (q (w 0x334c1dc83dd084a 0x3fc66883430696 0x1540478cc9182e 0x1dac66587ad1272) (w 0x30744af8303057e 0xe560b68b468113 0x48c4138103182a 0x109421180bb0696))) (q (q (w 0x14f460e893900aa 0xc0c18287fd0112 0xe543fe4399857e 0xe5615f8303060a) (w 0x3ac0bf8187097d 0x17c04082e50c2e 0x11cc0598113022a 0x177c414837d1292)) (q (w 0x258c1db806d0c1e 0x30541ca88270696 0x206c02a80ed0206 0x1e3437788230f9a) (w 0x1b9c322863d0f5a 0x257c3b58ccb0ae2 0xafc044853d183a 0xf7618183050ffa))))))) (q (q (q (q (q (q (w 0x3645ee8395104d 0xf7466881230696 0x14f43b5841900aa 0xc0c18287fd0112) (w 0x176c41643dd857e 0xe641ee83e9168f 0x31d422e43998606 0x11b407b8a3b07bb)) (q (w 0x1542ff83991042 0x1eb436788230f9a 0x257c181876b1996 0x294c1ac4399983a) (w 0x127466688df093e 0x30bc5b38829105a 0x1eb43778939060a 0x193c269835d0832))) (q (q (w 0x1bb401e85710dbe 0x1b4309865515d2 0x257c3b58ccb12c6 0x2fc3e6881b183a) (w 0x1541cc8343145e 0x127e181878d0bfe 0x209c26f849715cd 0x33440818c15072a)) (q (w 0x127c60b83f1008e 0x2ba430986ad0caa 0x28bc327806d017e 0xc9c01e834312c6) (w 0x22429e8399064a 0x1ff402a85ff1996 0x257c3e6881b060a 0x1e3460e86ef1272)))) (q (q (q (w 0x15c436f83030ed6 0xea41e94047857e 0xc9610f895a8113 0x193c26984d71056) (w 0x3042193c35d068a 0x58c0ea839584de 0xe6610081ff0622 0xfc62d686891061)) (q (w 0xe6410b821b140e 0x138441785cb0b1a 0x258c03483251056 0x20942ff84d306c6) (w 0x9ac36e89430f5a 0x209c023881f06ba 0x1dac3c6803d064e 0x15415f85710dbe))) (q (q (w 0x127e18183050ffa 0x304441482fd0cd9 0x7fc18881d50a32 0x15645a88921040a) (w 0x1324415816d02c6 0x18844128325099e 0x207c1ae826b0dc2 0xf41938827008e)) (q (w 0x1ff402a85710dbe 0x127c53e8341060a 0xafc3c6876b0bfe 0x3dc62344df8606) (w 0x177c0dd88211722 0x1ff43d680550bfe 0x20ba327c303060a 0x19b6276882d1656))))) (q (q (q (q (w 0x147c60b882b0bb6 0x11e43278829185e 0x304417e8831162a 0x20945ad81ff13a2) (w 0x209c36e89430f5a 0x15c436f803d064e 0xd0418287fd00aa 0x1dac2ff849f14fa)) (q (w 0xc4417184df0f1a 0xafc023881f04d6 0x299c29e43278606 0xafc3b583050ffa) (w 0x2fe441544df8606 0x137c1938205043e 0xc143fe85ff093e 0x15c437086210ed6))) (q (q (w 0xc9e1818047103e 0x61c06480b301cd 0x183c5f886371292 0x208c3e6881b000e) (w 0x3352064c05d00c2 0x4dc60b869b08e6 0x3ac04981871716 0x32407780af01ca)) (q (w 0x22c030805f00e2 0x1f3440d8055011a 0x1eb43b5878d1046 0x1b9c31e86350dba) (w 0x20ac2ac8327008e 0x18842ff8205043e 0x281c12885710dc2 0xc143fe821b042e)))) (q (q (q (w 0x24c202fc2bf0606 0x4442398477039e 0x32607780af0226 0x258c03680810c1e) (w 0x331c30b869106a6 0x12e402f80390076 0x208c3e6881b00aa 0x19143d6876b0f1a)) (q (w 0x155c19380470dce 0x1884102821f1056 0x9442ff85710dc2 0x1ff410d8217140e) (w 0x17e15f8303060a 0x20bc2e5858d07e1 0x134c02f882709aa 0x86c4158a070ab2))) (q (q (w 0x17fc102821f042e 0x18843d683050ffa 0x15c436e89430dc2 0xc0c023881f04d6) (w 0x17d4418405f857e 0x20bc2e5858d1906 0x1eb402a84d309aa 0x9ac02f831105c6)) (q (w 0x2061818047103e 0x9ac02f85f50621 0x4461818047103e 0x20bc0888b5b0b95) (w 0x281c26f8055150a 0xbf418287fd05b6 0x207c135805f0622 0x44615f8303008e)))))) (q (q (q (q (w 0x1ff416d8b5b140d 0x17c18882fd060a 0xc0c023881f04d6 0x2d1c60b43f1857e) (w 0x1eb43b58c2f092e 0x20a2239c303057e 0x57425e84730ba6 0x70415386170ca6)) (q (w 0x16341f885cb105e 0x208c3e683050222 0x137c135878d0dde 0x257c4878047103e) (w 0x2fe41098211183a 0x17fc2b886e10c42 0xc0c41380810ed6 0x20bc5ef82008223))) (q (q (w 0x11e42f7858d0746 0x2d4410981111062 0x17fc413808117f2 0x206c18287fd00aa) (w 0x18843d6876b0f9a 0x15c436e89430dc2 0x17c18882e3064e 0x207c26f854b04d6)) (q (w 0x3102040c303008e 0x193c41684c51656 0x11e428f88290bb2 0x281c17e8831162a) (w 0x8040ff89d102c6 0x1ff426f80810732 0x250c3d68825060a 0xc4417185710dba)))) (w 0x11c40f826b00be 0x3042040c303057e 0x17e417e856316b6 0x11193a2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(20,127242025229758921382625287),(32,450648864058654192851753549853),(35,819702966306463803),(36,11677450286),(37,2268352339660451890939053325606752926706107784534572679193),(39,124824321182498850242396171),(42,5973205051),(47,819752444329713723),(64,819717259957624891),(68,15906513096),(81,7969961820426247159943),(97,837768498281513018),(100,25942869589361757876199195588723330678209330176012),(109,120408737923126),(136,76473450448193454005936270),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(155,14905419600110310195234),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(165,107214464712872),(175,10847144907794660253702),(184,819750800968704134),(185,1035927981531660455),(186,1035923583082487942),(187,1035927981128999046),(188,1035927981531652230),(206,2170465435547780508135207559380998),(212,163425616307353245215308726278),(213,10994736881380318609451),(214,37783101309053563637825553),(222,837765199746654346),(223,1053944578930204810),(224,4464621029224211488785),(232,5111783787408652626005325860470984),(239,8744666513181148037259),(262,13577348635934796931113),(276,16616688732438838669006218255830958086),(282,118211594018951),(283,282280554095039643588122443794),(287,6936818044362321772691),(291,851282596369686674),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(295,1089973376620322962),(303,129359342613637189834522644),(309,14429921343),(318,96768768655499),(365,139100570378413),(367,968382784086392978),(371,14020088512500382261301),(388,1751934893556154414),(393,80273610948675),(402,132506722042031),(405,14794739153262386675778),(425,12027736550504451858438),(426,284756435538809090376894529542),(428,117661167575174),(429,126457260597382),(437,130567825837508035028238344),(449,138554572652590),(454,1040449725516931207),(456,5111766453829513031604081840570506),(458,74055119017970746848018600),(463,1630361895557636173),(465,2535600817311215543840439949131810),(470,1085489020191482032),(472,13208337187768711651403),(490,1966289),(491,1053944579802652841),(494,57491139286466450171145560656651173894),(497,3936251688831021646868733900778557884997058589),(502,12470404365078758055954),(503,282280555275775397087943393298),(506,1121524962492252266),(510,1089990970954121427),(511,1089990970819895442),(517,126034796753829742013726740),(534,8006855317920656318642),(552,16644776150),(553,4192714342501109059612010883309064809450373186),(560,1139543212648366256),(573,9335079443522806939842),(574,1117027414004408500),(575,121510666379468),(576,16913244378),(577,3023201),(585,4888590608736437943449702925778969),(588,194620672491619),(589,282281160255261575416230772770),(590,194621209395299),(592,15705358563),(593,16242229475),(594,16242262243),(621,2454431560583041301546289728946210),(622,13208413748962376736809),(623,968373985039867963),(627,7627077366491404415415201427030088),(628,13282196222757367775272),(629,13282196226605859799080),(633,9187573052624927908041),(638,1080992019110232232),(639,1117020816129196200),(640,1117024664621220008),(651,1504261105521393734),(660,25577393810342749760629556947743772732714110763015),(664,9150670557827942441133),(665,13429788191944845393964),(666,13429788193594314162220),(670,6863008546769201127487),(674,38689869442725882091987006),(675,1135039063399416012),(676,1135037413930401964),(685,9187577559523492823249),(696,193519415713851),(704,134704335896755),(716,78624343506991),(719,13724918087124272185396),(720,13724936101522781667380),(721,13724936103172250435636),(728,1117027414004367540),(729,1135041812513849524),(761,626472924513770026206315790382),(768,28992077886),(775,14351864145614343323654),(776,2941243),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,96217066496016),(784,3481969),(785,12802319643320634392602),(786,3547451),(787,13688060632172052971580),(788,14499591230488700059682),(789,14647165183078376472610),(791,34154847912501202261254158),(792,3481873),(793,3514641),(794,3547409),(796,3318039),(797,3514649),(798,3547417),(800,3416349),(801,3514653),(802,3547421),(803,14794739135668052885538),(804,1801474489457229870),(805,1819488887966711854),(806,14499591248083033849922),(808,1860035030454681622),(811,15975159617400802197518),(813,8929034874177625145458),(814,3350827),(817,4722645731887884320782),(819,3547439),(821,113643749955250747489984537),(822,63143238739665115054934761160577613878),(823,128452353245149422426865676),(824,11474451341127078051896),(826,153521189446297461233054695446),(829,3547447),(832,4722645739035850850330),(838,3350845),(839,3187043),(840,3187015),(841,12618090917005437370455),(842,80273610948709),(843,3318099),(844,2028448957264014187361744988487686),(845,14942313105852063088706),(846,1035908187906162790),(847,1089951383434608754),(848,1080944184179867760),(849,15052993570294320398402),(850,80273610948636),(852,1116972981198831736),(853,1053922586415644778),(855,94905289007702009469853725),(856,136355079839911),(857,3023183),(859,74962366902116761712713787),(860,22482518078),(861,3514703),(862,3187027),(864,68725584363582),(866,12322906983029065572432),(867,1139547611231617208),(868,41875732783974895613087122125630079148),(869,38689869393186286190911510),(870,3514711),(871,3383643),(872,3416411),(873,74962330022141614280065170),(874,3514715),(876,190770636734478),(881,1657386792527913033),(882,9187316319954550644782),(884,94905288935628472513347613),(887,3383655),(888,2974055),(889,3449191),(890,3481959),(894,13318999627365622546498),(896,3383659),(897,3416427),(899,981884786002575423),(900,8486475169636828758150),(902,309521584070549423609587621913),(903,14610325769466728251436),(906,7932937716893443678254),(909,316949224232533276310196650032),(910,126457260597391),(911,1026919683100868776),(913,4464634533977390506009),(914,3039535),(915,3449203),(917,3039585),(923,23287824446),(925,1630361895557619754),(926,2535600817008984079946625629782072),(927,4722848418613416312894),(930,8486331036855090684078),(931,38690238422652148112670768),(933,25569525822),(934,963870387493060671),(937,62128581705790),(938,9298244509318241714380),(939,4722929496601989447742),(940,28186771518),(941,28455206974),(942,12655042961844489355320),(943,24361566270),(947,4612194984016132931672),(952,9187573055923462799573),(964,80273610948632),(969,3122240455364105195389349438561857214248787978),(980,4612194984016132833342),(985,193522637144081),(997,986383986308726830),(999,819735405792378934),(1001,837749804301860922),(1003,4722848418062922137614),(1004,309520072839564486373655674928),(1006,963869287847886934),(1008,981864992377716826),(1010,810743601982406702),(1012,118761685704775),(1014,981886983751155847),(1016,38689020838445948128845853),(1017,133603012305043),(1019,136905506611347),(1021,1135006073687965820),(1038,1504261105521393678),(1067,7627077366491404415415201427030093),(1075,7932973744041195815046),(1123,183626025746502),(1124,196819561537603),(1125,196819561537571),(1126,1121528813870399686),(1127,118761685925959),(1128,1044962120432017583),(1129,2941231),(1130,13245041494491788558374),(1131,136354877718617),(1132,136355548889177),(1133,3449209),(1134,136354006204625),(1136,202317723697256),(1137,207266532524120),(1138,4722911475604530855961),(1139,4722911482202137690168),(1140,13872496542763753201752),(1141,27717009470),(1142,1026940026280878283),(1143,4722645738485490991130),(1144,9298244509318174679241),(1145,23690477630),(1146,70374650413118),(1147,131956831207505),(1148,38689869460746876463071270),(1149,4464634545523806371902),(1150,13651108582383788974135),(1151,24764219454),(1152,91277699689437103546294314),(1153,131956025983069),(1154,28723642430),(1155,20871905342),(1156,193521630511121),(1157,91277847263391892245962766),(1158,118209782169742),(1159,1504258905759424519),(1160,132506722082992),(1161,118211527385238),(1162,16913219677),(1163,1121528814205984944),(1164,1044962122311065775),(1165,13023977845517972111420),(1166,963850593868234838),(1167,9297816617319285096494),(1169,3514721),(1170,3481935),(1171,3449143),(1172,2892123),(1173,3416379),(1174,316950433453550337364026941469),(1175,1134987379708313724),(1176,2028448957264014187371642338213922),(1177,3481903),(1178,8486475169637500256450),(1179,3449175),(1180,3383639),(1181,1657393389933256808),(1182,38689426536200734446575630),(1183,2810191),(1184,2892119),(1185,3416445),(1186,8929075413172348158118),(1187,1135006074023149614),(1188,14315123807345938333762),(1189,7932924192900087103622),(1190,102814740168794),(1191,96217603424395),(1192,102816082477195),(1193,14430003350),(1194,132503769120943),(1195,2580791),(1196,18136064257745605194104854),(1198,9150283194377475915866),(1199,3383631),(1200,2892111),(1202,34760011924706101771681818),(1203,9298280537558256320614),(1204,1508763056686546982),(1205,1135004421198839854),(1206,1139547611231748312),(1207,9187528005075795230806),(1208,136351656714294),(1209,1040432130981970062),(1210,8929260079443331440723),(1211,15503745190),(1212,13208413754460270542886),(1213,783706608773414958),(1214,136354877939814),(1215,74962293209726508034556072),(1216,134702658117778),(1217,100617059377294),(1218,16644964481),(1219,16711983288),(1220,102816686727315),(1221,132505715417264),(1222,136351858475181),(1223,3039547),(1224,3383667),(1225,132506721845357),(1226,76171219020309195453202601),(1227,8486484158686758821927),(1228,3039601),(1229,15200693644016407478328),(1230,153521491862228812826698629134),(1231,11474154062865580212238),(1232,9298280542513307254996),(1233,2028404384168011861222355525255174),(1234,8966153565944704819334),(1235,1693419988129865753),(1236,3416435),(1237,316949224343263289145656016946),(1238,91277847263391892178780174),(1239,3039591),(1240,14020376746725965987948),(1241,183631797157962),(1242,542282418907697457277400645661),(1243,13651153631026661179442),(1244,8633913992245169733770),(1245,3481963),(1246,2580783),(1247,9297996783847455662247),(1248,76171218804135863852040361),(1249,1135039609732268201),(1250,9150422825756194070571),(1251,10335928343),(1252,14020102025498824900637),(1253,13023977843318680387640),(1254,36574175471424535953604625),(1255,2974011),(1256,103915594293390),(1257,96218677321870),(1258,94904919870141509616984090),(1259,13355929156954310008879),(1260,2974007),(1261,963836846482595895),(1262,103366375375017),(1263,4722645739035850850346),(1264,1085497268072218825),(1265,1040450275608289415),(1266,100957333674372041076719688),(1267,13873000983856176635992),(1268,931003754997875986706373214264),(1269,14020088508102268911676),(1270,91819556847751),(1271,120410684440718),(1272,13577366650333239574576),(1273,118211594215559),(1274,8486335539904828006570),(1275,8412692695292619317442),(1276,100616455241779),(1277,14027415752),(1278,338961949685475581602663823059968425345166),(1279,227054520418318),(1280,114852675792881974466011165),(1281,75264635363109006095352008),(1282,129204361674891),(1283,6863008549519725232191),(1284,136905573728361),(1285,981902372282785819),(1286,119311374540934),(1287,136904768684201),(1288,828762948898046099),(1289,4612231017210124419128),(1290,70374918914110),(1291,4722780864068645797914),(1292,1715928639545819174),(1293,562999986703908926),(1294,84629271881429188815798289),(1295,247615514018863101733507317766),(1296,127007620407462),(1297,70428452356703584194584726),(1298,132506990739625),(1299,1508776250088030288),(1300,508957341333929998),(1301,13356005721448725102666),(1302,1121528813870252208),(1303,4722762847470978908182),(1304,2028466291749516060052333485178886),(1305,34348098700604446121056690405741575714464665690156),(1306,581900735574752482063663251626),(1307,4464621029225822355481),(1308,1558314196654440474),(1309,4722780864069048614938),(1310,102816015073326),(1311,23623245916),(1312,4722645736836559159318),(1313,576509136184361030),(1314,1085494518957400233),(1315,1585337445699518489),(1316,27808651554922487624187926),(1317,27918336062),(1318,576529477686247453),(1319,576529477887787070),(1320,15200693646216236204092),(1322,1121523865061089449),(1323,4722929496600915460156),(1324,37783101309053563637989424),(1325,102816686669997),(1326,1085495067236958384),(1327,132503769120937),(1328,15975159621249294188566),(1329,8486331036855090659496),(1330,614054531429511088533861261329),(1332,63145348290971402350547984298977746973),(1333,13208413754460270772294),(1334,3394597274164025352214),(1335,950360688727310483),(1336,1121523315976634537),(1337,1121523315976364201),(1338,4722780864069048549402),(1339,8560329705974331408578),(1340,4722645739035850784794),(1341,1121530463808970968),(1342,4722834897367763984401),(1343,1080992019110232231),(1344,5111783787408652626005323712725159),(1345,38689020824942297481789462),(1346,544999333566283856),(1347,7302553858654636807934968194465862),(1348,3948017612971569192974),(1349,136123914015001898205888760669593382567946),(1350,70374918848574),(1351,12349472829),(1352,128105722544297),(1353,1121498023719174190),(1354,1121528814205984976),(1355,1612380482799722594),(1356,7158142940600452857990),(1357,183631797157902),(1358,136905573990583),(1359,1117010361103884343),(1360,113643491664796120766554137),(1361,1080992019110232241),(1362,34760233285634986286137366),(1363,824254399454986286),(1364,1540278906819895321),(1365,7158129430352400441490),(1366,1666466560019808338),(1367,2271899778577775247328590166507581),(1368,2535581007851665260734022372622370),(1369,13208386729564038815814),(1370,75264524642109967228797122),(1371,118761685434451),(1372,1085496718383251629),(1373,1558304301117038618),(1374,136903694131257),(1375,118211594076231),(1376,9187564045974489211056),(1377,12470512451469747757074),(1378,1121515068766748853),(1379,13466573562360965169186),(1380,114852565094406983399596124),(1381,95663753486382),(1382,132506990485680),(1383,118761684885575),(1384,104580053358429769665429575),(1385,9335174029561080512725),(1386,139099898724398),(1387,95665833984046),(1388,8929206035155875692742),(1389,129204294139950),(1390,1085494518957662409),(1391,127008761258150),(1392,193522637176849),(1393,2535600816102142132265419658395682),(1394,139099898593326),(1396,1012735900393173226457181380626),(1397,127558852821063),(1398,13761568335255637671942),(1399,70376328200254),(1400,916177787583101432530488442964),(1401,13318999609771288756258),(1402,209465555779672),(1403,4722929496600647008285),(1404,8560329705974532849858),(1405,828762947153215635),(1406,127008760471623),(1407,1085495067505197165),(1408,576527278931427353),(1409,1540287703315832854),(1410,4722830402015615123478),(1411,9187564044322335940742),(1412,921139219441970303187357958226),(1413,1094477526137757862),(1414,136904768422005),(1415,127008090284167),(1416,36271648796553706417479720),(1417,136901815623856),(1418,563009332418404381),(1419,11677605934),(1420,1585337445162647569),(1421,8560329705972183711912),(1422,8929061901822569136274),(1423,1089998115900416135),(1424,963865984681697326),(1425,508966137426739217),(1426,136905573728345),(1427,12323397936965059993680),(1428,12323397936965328486480),(1429,14020088512500852293692),(1430,9187505488733838868674),(1431,9298280542513911234761),(1432,76171514204260216671240372),(1433,1139514621251878958),(1434,819750800968704143),(1435,1139547610493149365),(1436,76171514204266814009647305),(1437,2028384577127457100133599765872650),(1438,4722888963654916128830),(1439,127008761233513),(1440,1612416766616059942),(1441,1094493471136735379),(1442,9335174030111171870889),(1444,119311374639304),(1445,1094493471136465043),(1446,819754099772031030),(1447,202868485980240),(1448,62129655578712),(1449,1585337445699477584),(1450,1089990971155439762),(1451,15200693644017212915800),(1452,1657395039200673840),(1453,128104850071694),(1454,84628054112583101765001223),(1455,13023977838920633810992),(1456,38689795660251537076518929),(1457,4722875446808048697361),(1458,12618090910408166268950),(1459,12618090910408166268998),(1460,101167352037427),(1461,9335174030110970224686),(1462,1139547609419415733),(1463,14832771272),(1464,1049465169229701254),(1465,4722929492202600497181),(1466,12617973809),(1467,12348530737),(1468,1121523863249158325),(1469,1135041812513890484),(1470,76171514204269013099806900),(1471,8929061902373466046630),(1472,13651153631026661310546),(1473,73148055835466941607329927),(1474,12765561280206010277917),(1475,12214476854),(1476,132502896591014),(1477,3357703783266551832602),(1478,127558852591715),(1479,1085463729074946190),(1481,70729023428980979902234762),(1482,1085496716772638891),(1483,118210855911559),(1484,4722780864069048614986),(1485,194069171617806),(1486,74962293182682366792278184),(1487,1040428282691272873),(1488,73148055835491134084399250),(1489,873796744135131270),(1490,1035946125889290383),(1491,1035946125889290374),(1492,16616688737389691836617105506075492358),(1493,1040432681274695830),(1494,7158124910807975280774),(1495,981902926401323098),(1496,8523413684433464967302),(1497,9150666050926021115950),(1498,153522700935622380045549748238),(1499,73146875104243433853862034),(1500,599232499111764944048062873734),(1501,2089335797133173826439968242941962),(1502,13651113095329265180727),(1503,15369437304),(1504,15975159617400802197542),(1505,93695994050526330485137446),(1506,29922832695026112912244742),(1507,132503702012077),(1508,128107534688406),(1509,136904768684215),(1510,11142112670088899641361),(1511,1080932637562347579),(1512,599232499111764944048062873743),(1513,824243403734728790),(1514,20106946762926914808466907235166257186),(1515,127008760782983),(1516,56826413423925238221193367),(1517,100615448510550),(1518,117659959222411),(1519,9187577558973266985127),(1520,1072111691360620170398830813226),(1521,873799495061913738),(1522,1121528813870399654),(1523,11142585555746422120490),(1524,76170812975766242443280558),(1525,13355960682703672369194),(1526,4787213223945863495938016134922379),(1527,114852675792886373922201660),(1528,16616688715103144019930474951534026758),(1529,85837127803408787347546131),(1530,13651113095330943262770),(1531,1504258906229702670),(1532,13577380161131920097297),(1533,62128313155598),(1534,9298239947436444024894),(1535,193522637348952),(1536,23623245912),(1537,1585337445967921181),(1538,13577366650333306880080),(1539,183626025746446),(1540,3357667750071486357530),(1541,1026919682966675591),(1542,68915929865480813361356946),(1543,579413066993516285054074077322),(1544,8412526042313250930856),(1545,6862999537922155364410),(1547,981886985562701887),(1548,102816149790859),(1549,38689869393186286190911514),(1551,56826413423925238221193362),(1552,9298244509318241452204),(1553,851283145722814630),(1554,7932942225440269975638),(1555,3948013093976497405969),(1556,842269348727054478),(1557,7158124924552139104394),(1558,8892204438074592379026),(1559,3948013093978510696465),(1560,4464634533977927442488),(1561,8523413693230698774662),(1562,111225898316026438285582384),(1563,75263602093213457147183254),(1564,153824246902122092289668271055942927532049),(1565,5276250740824702705681),(1566,6862977020473640075402),(1567,3948013093976497332238),(1569,9335169526511208620205),(1570,8929278042715825545322),(1572,100067235586064),(1573,16912195675),(1574,824254950485901447),(1575,1053927533948952634),(1576,842255603220922431),(1577,37783396492987539472703513),(1578,70729023455956942497243150),(1579,170161290366662387679477983088646499311633),(1580,1745105),(1581,193521630511167),(1582,7933045808233914359942),(1583,4169450597800854544401),(1584,8634058106876576776218),(1585,136354006196424),(1586,9298280541963685331113),(1587,102260823253050),(1588,9150634525731381903510),(1589,623994928445985477490598428826),(1590,16643727388),(1591,136354072313945),(1592,37783396492967195084791825),(1593,1135040155125456912),(1595,878300895263449260),(1596,3800425643784360042510),(1597,4464621031972453687313),(1598,1040455770549117063),(1599,96768768532615),(1600,1062978720112394410),(1601,563013731001794589),(1602,139100771778736),(1603,114907555790910),(1604,599232500292505206097327055048),(1605,131957033476281),(1606,13355929156955920621615),(1607,1121523315976249510),(1608,16617053857904990317674203731435069449),(1609,1121499123834814637),(1610,16913465473),(1611,136901480038566),(1612,5132066178271445055940234295951423),(1613,837736057117794362),(1614,1116994968142667834),(1615,7158165463545855164550),(1616,16643727447),(1617,14362288217),(1618,1612345848116207654),(1619,846824135369770900105581977622),(1620,15680308985534808981521),(1621,986394982230483078),(1622,127557711626329),(1623,1135035757280059467),(1624,16644751449),(1625,16711983318),(1626,1103483076057931942),(1627,1085467577835462710),(1628,131953609809974),(1629,66195440920447080005812287),(1630,8597218685024632193218),(1631,119311374590152),(1632,128649974718551),(1633,1085496714558021774),(1634,1504258906229432337),(1637,1504250109666402311),(1639,10334953487),(1640,46546891073977348851752977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576962,get4 s2576962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242ed866d02ed 0x140c61781bf182e 0x50428e80410ac6 0x20c41808b1508f2) (w 0x8040ff89d10222 0xb8c040882b09be 0x207c135805f0622 0x1ff402a85ff008e)) (q (w 0x1eb43b58825060a 0x15c436e89430606 0x3dc60d4041857e 0x11a02fc46d008f) (w 0x12f2023c0550bfe 0x243f64081892e 0xc9e4c6831082bb 0x1060208303170d))) (q (q (w 0xe6601a84c516e1 0x12cc0ee8c110fc9 0x12321f8c5670aca 0x17fc5b944739246) (w 0x137e1828b16893f 0x260c0b0807b1725 0xabc17e83108ae3 0x14dc2b88c110c9f)) (q (w 0xf1c3c245718a82 0x19b61e387628ca7 0x19b4344c2ed093d 0x6fa356c0550ca6) (w 0x113c54e47cd83ae 0xce402c84ff121a 0x75c2a481bf0666 0x237e37784be8fdb)))) (q (q (q (w 0x147426f85710d59 0xafc2b385650966 0x1a2226fc3bf0082 0x9f43e6468980aa) (w 0xabc18846ad83fa 0xacc1578c108f9b 0x256e19985489243 0x8024b1c0cb1421)) (q (w 0x1272508c069029a 0x1a4c2608a538dda 0x257c49c86ef15d2 0x17fc2448a830db6) (w 0x2b9e655812294cf 0x237a574c5ff145d 0x124461086db09a6 0x17fc57488750222))) (q (q (w 0x6c40dd8201029a 0x125c43e48df83fe 0x134c37785db097a 0x30bc61086db10e2) (w 0x21e43b981110922 0x237c1a588750f6a 0x53426f80550bfe 0x7fc0d881bb0402)) (q (w 0x173465f83d291bf 0x1fb44bf8565159a 0x3044088826f1842 0xa3418888df112a) (w 0x5ac4c182bf0176 0x6c40dd80410402 0x30bc443411183fe 0x1fb6454877b0f7a))))) (q (q (q (q (w 0xc4446fc2630529 0x2c5e4908c1115d3 0xcdc19d84b314b9 0x6c40888b1714bb) (w 0x1044c181ff121a 0x2744589897e8223 0x260c0ff814703ae 0x1a725a3c20102d6)) (q (w 0x2f4c05d80cb160a 0x5ac0b481110246 0x10402a85ff0402 0x11b41ee411189be) (w 0xfa434c43dd81ee 0xbb464185250b2a 0x205c40788130d12 0x201c2ea85df0bb6))) (q (q (w 0x24e4367842507ba 0x12441a1834d0db6 0xfc3b487ab19a2 0x201409180bb154e) (w 0x4443e488091002 0x137c02a83050bfe 0x2202088c041121a 0xf4a1a6c7b5162a)) (q (w 0x2c5c5ca83370676 0x1640df80410236 0x2a45d3433b857e 0x2c5e13582951296) (w 0x7fc4c18b470675 0x205219dc1110082 0x2d1e14d82b50b7e 0x7542b1831109a6)))) (q (q (q (w 0xafc2ff81bd03ae 0x2dce0208055060a 0x14742a08b15102d 0x2a743358814970f) (w 0x163405780b117e2 0x11e46418115022e 0x78417182ff102e 0xf4c19c83ab089e)) (q (w 0x158c2b28acd09a6 0x20243e48041170e 0x1b9c322878b1002 0x257c66586df11b6) (w 0x17fc02a84910db6 0x137c1828769100a 0x1f941578ae88757 0x3182335c563031e))) (q (q (w 0x205c29b8ae98baa 0xeac335851d162a 0x1eac07684df0082 0x2dca335c11b060a) (w 0xabc3f24b7380b2 0x2941264b918566 0xeac5c88296982b 0x1eac07680410cd6)) (q (w 0x1b7c46d8b730236 0x137c2ff80550922 0x134c2b143ab860a 0x19ae36f88db0b7e) (w 0x1f2e3e583f713e5 0x1f2c4f9c5d918c1 0xa5c0528263049a 0xeac13582950622)))))) (q (q (q (q (q (w 0x3b402082bf0236 0x446088833b060a 0x20542488b870cd5 0x17fc14d82b51722) (w 0x1eac26f804100aa 0x1424167433b860a 0x2fcc60482370757 0x203c40382a901ee)) (q (w 0x204c2ec85db0b7e 0x320c2cd858f09a6 0x205c2b1868908f2 0xc0c0e182ff03ba) (w 0x189432282e31012 0x124436f88db0dce 0x205426f85ff00aa 0x2c0ba466b860a))) (q (q (w 0x98c4a287cb849a 0xc4408f88de96e7 0x2e1e0888041055e 0xf4c58b8cbf186d) (w 0x13fc15a811d023e 0x7f42b18acd02d6 0xc141f881d503ba 0x44403d807d0082)) (q (w 0xfc652e8b871822 0x13440d985850949 0xd640b5829903fa 0xc9260dcacd0a62) (w 0xd2c458432589fe 0x1a241a587bc983b 0x1b6c49c8423183a 0xf6402a85ff0922)))) (q (q (q (w 0xcd409680b90156 0x5ac1448325065a 0x15c429d834d0d5a 0x9ac15a8c1b0a3a) (w 0xfc4188811d023e 0x10415f8b871822 0x1ec03e8a5d09be 0x47c14b43258222)) (q (w 0xc941598161069b 0xd32192c1110082 0xc9402081110676 0x137e2fc856287e3) (w 0x15c618087e5031e 0xcec1888305057e 0xc4418287ab0cd6 0x245c0ba45f98676))) (q (q (w 0x17e42b8813f03ba 0xb408f878b11be 0xc9419d83f10622 0x4440208305057e) (w 0xc9601582968223 0x2bda19dc95b09fd 0x320c48f43f18bfe 0x1fdc1c189d100fa)) (q (w 0x15418282bf0602 0x163417181110082 0x1a9227fc26f0b4a 0xc044e8807d00f6) (w 0x9bc27f87f70706 0x10418282bf0b4a 0x5ac5ef44ff8222 0x17e61a682008ae3))))) (q (q (q (q (w 0x17441c1466b8ae2 0xc1427f82b50cd6 0xa6227fc0410222 0x237e06587f7848a) (w 0x13fe02084ff1625 0x305248fc34b19a1 0x256e091829504ce 0x260c4e883950cd5)) (q (w 0xad42da8bbf1626 0x2dfc0c785ca872b 0xe0c59982fd0bea 0x44418282bf072a) (w 0x10415a8b1309fe 0x17d40b38bde872b 0x47c1c182971666 0x2bde02082b5060a))) (q (q (w 0x30dc13785f516f5 0x2c4c08e811f0cd6 0x2c4c1ca8af7056a 0xe56020811109fe) (w 0x201c023c46d008d 0xc143d58813100a 0x19ae1e3877e89ff 0x252a57bc571052d)) (q (w 0x2940b48aab00b2 0x9ac4a98295052e 0x2e1e28c84a49557 0x14062658adf0a01) (w 0x6cc25282451855 0xacc28084b11242 0xe5408882970532 0x9f40fe804112ee)))) (q (q (q (w 0x32c0974c158402 0x9f460a802b1837 0x1044bb820103fa 0xd2c4ff8738982b) (w 0x135448e85bf0792 0x1a8434e826b0c3e 0x1542ff807d0d52 0xa6c03483950222)) (q (w 0x9f410085f911be 0x316a2fcc041182a 0x16fc3a1892300aa 0xa6c02a85ff09aa) (w 0x175446d8a3291bf 0x1fb436f837d0b22 0xf242488bfb11ce 0x21643bd88a9115a))) (q (q (w 0x44402a85ff11be 0x24221bec29b00d2 0x27fe4af88df8db6 0x1e0c1e4834b0776) (w 0x1541be88af10fe 0xdf61358069072a 0x1dfc43d8c791155 0x70c0d9826b06fa)) (q (w 0x1a460a811100aa 0xdf62fc81fd0402 0x225445181c10ef1 0xdf44908799113a) (w 0xe5408880410536 0x804020834d182a 0x35448f887a869b 0xf1c02080550236))))))) (q (q (q (q (q (q (w 0x13543ae842686fb 0x2c122fcc5ff0696 0x148c30b475d8bfe 0x28ce1e2875c923f) (w 0x2312582c963002d 0x21ea5fdc8b109aa 0x11b43ba4c1597ee 0x19ae1e2866a9857)) (q (w 0xd2c5334c378222 0x11b41ec8c5d10f6 0x15461780f71716 0x21843f78169029a) (w 0x299e020816b1156 0x48c58b80691829 0x32c533888b01fe 0x22ac0b48011011e))) (q (q (w 0x1f04020834d02d6 0x124436d895f0efe 0x30dc2ff80550222 0xdf61be8122982b) (w 0x317443d4c2f9956 0x2e2c53383d907ce 0x154617888b01ee 0x1040b588ab02d2)) (q (w 0x5403d8a678efe 0x4443e08c150d42 0x30dc020834d02d2 0x32c0088b16982b) (w 0x25d407f8cd0985f 0x24e421189790ef6 0x17fc24886db0dde 0xbb42c78c829883)))) (q (q (q (w 0x17544584c4780aa 0x22b40238887188e 0x154620834b18b7 0x1a4c4ae8cd09883) (w 0x22bc3c188c10696 0x1b6c49c80111882 0x5ac60a81690922 0xe541a6814d0082)) (q (w 0x257661b85ff00aa 0x135c1ee85db111d 0xd2c4878423097e 0x1fd445088af0f06) (w 0xf745c54c4180aa 0x332c2ed888701ee 0x135427087e70ef6 0xa6c62085bf0956))) (q (q (w 0x24e44af895d0fe6 0x236c36d86ef0d9e 0x5ac60a84910dbe 0xe541a6814d0082) (w 0xf7661b85ff00aa 0x125c1dc837f0a65 0x187443e806d0e26 0x7341d187f3178a)) (q (w 0x15642a9829b054e 0x28dc1a2890f097a 0x2a8447484d512f2 0x1e5443b887f0ee6) (w 0xf743ed884b10e6 0x257c377862111b6 0x124436d86e10dbe 0x1542ff808f185e))))) (q (q (q (q (w 0x5ac0b4814d072a 0x305461b8041069a 0x1a8c1d080c886ff 0x21f401f85910c32) (w 0x24321eec4af123a 0x1ec1ff85339956 0x2e9c21a8b17081a 0x5ac0b480d512a6)) (q (w 0xd1448783dc8e27 0x19f410a82ab0e26 0x4dc30e86290cd2 0xd040e6818304b6) (w 0x232c2ac85530b7e 0x188446d89791192 0x12bc322895f0dde 0x1b9c36d86e10dbe))) (q (q (w 0xc142ff8491150a 0x5a40a6830300aa 0x243210ac4d50082 0x1ec155c0d51556) (w 0x5ac0b4869d10ee 0x223a181c041069a 0x32ec1eec3d914ca 0x1ec06a8ba7121a)) (q (w 0x854354887f0f06 0x5ac0b483950606 0x305461b8041069a 0x2b9c447421586fe) (w 0x1ec3ae80470176 0x22bc35488c1002a 0x1040b5816900aa 0x19f61a589788cd3)))) (q (q (q (w 0x124462d86db0dde 0x5ac0a680550bfe 0x854334895d8082 0x305461b834d072a) (w 0x214072421586fe 0x186405780c9017e 0x16fc12d81cd026e 0x18f454285590aa6)) (q (w 0x1b8431086e70c8a 0x124436f88db1542 0x1a2205fc5ff00aa 0x22c41768c830746) (w 0x1f9c42c80550ba2 0x13841a18a7c84b7 0x1e6c3bd8aa104b6 0x1b7c37788db0cfa))) (q (q (w 0x1542ff84910db6 0x85460a8c37029a 0x96e020834d02d6 0x24e436786ef1881) (w 0x96c24886db12be 0x5341ca80550bfe 0x30dc020834d02d6 0xf7212dc215182a)) (q (w 0x1e0c06a8ba707ee 0x4a1a1c04110fe 0xaac02043dd85b6 0x14141dc42ab80f6) (w 0x1bb4064849d0106 0xd140e6861d178a 0x243c4bc84bd0ab2 0x19144af86ef0c42)))))) (q (q (q (q (q (w 0x1b6c37082a9054e 0x12445a88a370dce 0x212c43987950ee6 0x17fc01f82ab0fb6) (w 0x15ac61b814d00aa 0x5ac10a834309aa 0xe54020834d02d2 0x30541bf825b0606)) (q (w 0x24745ed8b168107 0x5a41bf825b0106 0x20e020834d02d6 0x1f1c4a5823d07b9) (w 0x35414a8c2f0e26 0xd2c1a287b50746 0x1b6c37789790682 0x2a145a8829b0552))) (q (q (w 0x1ef426a8a370922 0x1f143d887a70f0e 0x30dc60a80830f76 0x5341ca80550bfe) (w 0xd340b5816902c2 0x4441c140838082 0x3262f383050106 0x236c2878aa10935)) (q (w 0x73636d86df0e02 0x21607580850231 0x20c2ea85d109fd 0xdc05d80e8842b) (w 0x2ccc0b38197052e 0x9ac10a40378622 0x16fc2698bb3006e 0x1b9c36f863d11b6)))) (q (q (q (w 0x205c3c587691212 0x10402a85ff0192 0x20c40a81111022 0x2fa01bc305072a) (w 0x28bc01f83510692 0x1542ff80bb154e 0x1eac40088090f92 0x1043b483d10f16)) (q (w 0x20441ca881509aa 0x32618281110106 0x141c05f80f3059d 0x25e425e83510692) (w 0xa5c14a814d044e 0x200440487c90192 0xa6c18882e30f56 0x1bbc3738625006e))) (q (q (w 0x205426a85530db6 0x18842ff83d1072a 0x1543b489090dc2 0x10408888110f16) (w 0x204a05fc083060a 0xd0424b84370d6e 0xa5c0a68979097a 0xa6c05f880501aa)) (q (w 0x242436d86ef006e 0x135402080550ed2 0x20c4088395102a 0x186205fc3050222) (w 0x2fc40640c980da 0x25142e98167101e 0x2ccc17e80410ba2 0x20c01b829b0622))))) (q (q (q (q (w 0x4440418383060a 0x15cc56d4037860a 0x95c30b868f0932 0x14b42f7880f0582) (w 0xc1440487c913e2 0xdc10285570972 0x140c57440838bfe 0xc1440b82c315ae)) (q (w 0xa9c0598930817f 0x1f243d5878b022a 0x22a088c8011012 0x183c0cbc03900e2) (w 0x3bc07982a70c2e 0x8143d5878b0ed2 0x200440487c9006e 0x14842918111060a))) (q (q (w 0xc1437386450c6a 0x26444a18083017e 0x155c27184e10b6e 0xdc10286e10c42) (w 0x17fc24486dd0db6 0x20c40b8ad500aa 0x1b6c4c883050b6e 0x1b8431086dd1286)) (q (w 0x138c2ff80550912 0x9541d5880e8107 0x204c2d085d905ca 0x7241674111860a) (w 0x164c2b7861d05d2 0x1a8c34d87330222 0x2e1422e8403072e 0xc1440088090f92)))) (q (q (q (w 0x18943d58ae501ee 0x205c36d86cf0dce 0x1b7c46d85bd0746 0x122437086210aae) (w 0x17fc01b820500aa 0x20c18288010f92 0x97a041c4e309c2 0x44611682e50162)) (q (w 0x1a620e4caf309d1 0x2bc1d0805d003e 0x3a4046808b0166 0x4440e4818901d6) (w 0x22c00f80e480bb 0x25407986130072 0x8b412c8575022a 0x2fc27481c90df6))) (q (q (w 0x81402a805d030e 0x12e440088090f92 0x1eac40985e70b1a 0xdc3f287690386) (w 0x16945bf81670f16 0x1042698b370b96 0x2054372854b0706 0x256a02ec305057e)) (q (w 0x113c04580d500d2 0x1da402e835d06d2 0x172c1c184130b4a 0x20c40a86e51796) (w 0x19144c886210aae 0x1b8449186350c7a 0x17fc24486e70db6 0xafc01b820500aa)))))))) (q (q (q (q (q (q (q (w 0x152c2698041060a 0x20e1e8876880bb 0xe0c2ea8acb100d 0x152c182808300ba) (w 0x2fe25284c880bb 0x205411e8b2b1025 0x1b742e582711286 0x11e4641848d0b1a)) (q (w 0x134c02a85ff05da 0x88c3f280411722 0xc3402e88110442 0x44618287ab006e) (w 0x175440380f718c1 0x62618287ab0ba6 0x205405d85b701cd 0x1b9c2e582950c7a))) (q (q (w 0x12342c680ad04ca 0xbb423c8c830222 0x1eac3c5818912d6 0x2e4426980550bfe) (w 0x88411187e50082 0xc1401b805d1022 0x11b4572896a80bb 0x20c2ac40ad88f2)) (q (w 0xc1401b82050bfe 0x17fc5a3411180ba 0x726182804100aa 0x20440418b4f0221) (w 0x20e18280550bfe 0x27ca056c54b0159 0xc143d5880701ee 0xa5c26285ca8223)))) (q (q (q (w 0x311c06a8437102a 0xf64088881309fe 0x17fc40380f71476 0x320c2c68041015a) (w 0xdc3d5808305da 0x172a056c055060a 0x311c40a811189da 0x163405685db1026)) (q (w 0x20c02a82ed1906 0x25aa056c3050f56 0x20c2a580ad0312 0x2042041c305006e) (w 0x8843a087691952 0x17fc0418b910392 0x1740208037040a 0x2a5c14b405d860a))) (q (q (w 0x3dc51d80d50ada 0x2034020880709fe 0x1b6c37787ab00ba 0x204c2ff8055091a) (w 0x1c545904083860a 0x12f425d814d052e 0x20c2ef880f092e 0x311c40a85cb09a6)) (q (w 0x1b6c11e86ef1026 0xfc42468be90b1a 0x62440b82ed08f2 0x17440680550bfe) (w 0x2e4411187e50f56 0xdc15f80410442 0x5141124083860a 0xad45d940ad8282))))) (q (q (q (q (w 0x17418280410536 0x2c0688bb68313 0x16945bf818b02ea 0x135440a8b370b96) (w 0x1b84310855909a6 0x1da41e881891212 0x10402a85ff0706 0x203415f8037040a)) (q (w 0xc14041881100ba 0x2f8c0b4812c80bb 0x6262368a748107 0x72606580d11759) (w 0xa5210ac2af0521 0xa4a12ac5cb04ce 0x15c41494259847a 0x230212dc23d0b52))) (q (q (w 0x2eb212fc8ad09aa 0x302c0098265802e 0xaae10b821b0296 0x1a72160c2a70381) (w 0x85c6058013002e 0x17fc38d42c38436 0xf1401b820500aa 0x225415782c2859f)) (q (w 0xd0e15780168607 0x3400980170d51 0xad41a6c8a30693 0xdfe0c88217055e) (w 0x1021cacc3309a1 0xdfe02e803706fe 0x20a1d0c0cb15f5 0x1d721d1c00b001e)))) (q (q (q (w 0x48c05d83c500aa 0xeae02e807b0206 0x22a41eec51f1645 0x81402a877b1162) (w 0x26d43da44ff806e 0x25cc1d584fe8a0b 0x243428285df0baa 0x17403d80410206)) (q (w 0xeae01b8205078a 0x172c1bb839509f9 0x7cc14989fd153a 0xafc2ef84a50756) (w 0x48c48680110012 0x85c5df801304b6 0x1ec081837f0436 0x10402e854b006e))) (q (q (w 0x23443ae88ae8757 0x1b84310855909a6 0x21fc51784910682 0x243409180bb0756) (w 0x1542ff807b0206 0x17401b82050082 0x3c35443ab878a 0x14164518b050106)) (q (w 0x1634231811b15ed 0xbb44f587d908ca 0x147c4f887191286 0x17542ef892f0d56) (w 0xc841e2854b040a 0x20c00786a5063e 0xeac2828987160a 0x17410b821b06fe)))))) (q (q (q (q (q (w 0x254a18fc041006e 0xeae007891d17b6 0x118e5d584fd04a9 0x118c05d846d1491) (w 0x1a9407b83ab07ca 0x52c3f0825b0d3e 0x2c14041800f065a 0x10402a8505130e)) (q (w 0x86c10b837f0a96 0x118e18f803700ba 0x2f2c2e58413089d 0x2d3c2ac450581aa) (w 0x1542ff850509a6 0xdfc01b83c5040a 0x329c21245058082 0x282c60488708b43))) (q (q (w 0x16c1bc85a10f6a 0x99c468829303e6 0x134c5e585cb06de 0x1b8449c86210ab2) (w 0x1542ff84910db6 0x1ec18f83c5040a 0x152c12d80d50176 0x141419980670082)) (q (w 0x86c23189870026 0xdc02e821706fe 0x61c588405b8236 0x18f431087930ab2) (w 0x302437386e1072e 0x24245178b2301ee 0x21fc53287c507b6 0x22843c1888f0f46)))) (q (q (q (w 0x35402d87f510d2 0x10402a85ff0176 0xc7c01b83c5040a 0x21fa02dc463007e) (w 0x29941ec83e518ba 0x223c3c182970012 0x4c11e88c1063e 0x86c23182171146)) (q (w 0x16c14a803700ba 0x4a033c37f0082 0x19c4c3857104ce 0x118c02d8297052a) (w 0x1041bf82170436 0x16e2a5805d006e 0x2e2c43b83d918b9 0x97c3de8887008e))) (q (q (w 0x1b84310855909aa 0x48c07681030922 0x2eac14b8295047a 0x10402a85ff055e) (w 0x16d41e28037040a 0x17403d800900b6 0x11ac2e88946808f 0x221439089230912)) (q (w 0x93426a85db0ab2 0x17fc5d58295112a 0x10402a8305057e 0x4402d83c5040a) (w 0x86c10b80470026 0x2252033c05d006e 0x9ac16784d514ee 0xcdc25980670536))))) (q (q (q (q (w 0x5402380130962 0x17410d821700b6 0x12c438f4047806e 0xc0c0b582990996) (w 0xa6c16784d309aa 0x86c10b805b0082 0x48a033c03700ba 0xa5c04181f70742)) (q (w 0x85c020814b00ce 0x19e01b805d0436 0x8f41d5895d0d49 0xa5c14a808302d2) (w 0x11c03382af12c6 0x17402d83c50082 0xd2c3288716808f 0x19e02a80470176))) (q (q (w 0x5ac03389090ef5 0x1c84491804100ba 0x17444ba406780aa 0xe3c443425b8baa) (w 0x2b8c45483db1902 0x1f9c42c851d13e2 0x96c5fd42cf89aa 0x94426a85b5059e)) (q (w 0x109449c88de84b7 0x1a7444a82ab04b6 0x15642ab84d50ef6 0x81402a85ff00ce) (w 0x32c05d805b078a 0x7cc0b581f701a2 0x11c020805d006e 0x21dc26a8b6080cf)))) (q (q (q (w 0x17fc0b580670ee6 0x16c1e2820500aa 0x174020804701aa 0x163c4404067806e) (w 0x154248425b90fa 0x8142ac87211246 0xb3e2ff83c5006e 0x281427f85d50fd9)) (q (w 0x32c068869d00ce 0x1354020805d008e 0x1292167c05b059e 0x4c50282af04b2) (w 0xb3c28084b10266 0x34410b821b00ce 0x16c2da80470196 0x17401b80410a96))) (q (q (w 0x8f42528394808f 0xabc02c8293121a 0x1ec50280130406 0x302a02dc16b0012) (w 0x22743508083055e 0xd0c5f14067843e 0x86c44e805b00ce 0x5ac4bb821f042e)) (q (w 0x11c02e80370082 0x19e2ff818880b7 0x1dfa0c4c26b0529 0x87c02d88ab06fa) (w 0x966023803700ba 0x852167c05d00f6 0x32c10ac0170476 0x96403e81f70d42))))))) (q (q (q (q (q (q (w 0x86c10b8041059e 0xdc02e821f113a 0x8543504259808e 0x85c03e81f70242) (w 0x48610f889d0436 0x22ec1a5846d12c9 0x1fcc43d888b0f82 0x1543508c2f01fe)) (q (w 0xabc076805b1156 0x227412c81210556 0xdc02e8047043e 0xaac15783a30082) (w 0x87c44e80410242 0x964023803700ba 0x1dfc1e38a668083 0x1ec02c8203002a))) (q (q (w 0x87c12c80410f82 0xde023803700ba 0x30c2020c2d30521 0x238c2df40478892) (w 0x16e207843280ab 0x2a7202ec3851365 0xf1c47240ff8896 0xbdc60841218bfe)) (q (w 0x884649421585f2 0xb3e11189dc84b3 0xc0e22484791861 0x147c24b8a190bd9) (w 0xbc409b43058bfe 0x227c2c788a6863f 0x163c32d43439146 0x4c00b86a9125e)))) (q (q (q (w 0x7821bec343001a 0x4ca032c54700ca 0x12c40068013002e 0xe3e11c871e86ff) (w 0x296a1d0c0170259 0x163c45d43a3842e 0x11bc44743db917e 0x58410a44258f8a)) (q (w 0x15cc4cc855488c7 0x13fe2ff849709aa 0xc420e3c1c71675 0x16ea282c2bb0436) (w 0x2c45f8454789aa 0x45608b8115015e 0x27c22d0c5ff1631 0xe3c14a46518c42))) (q (q (w 0x27c2018c03102ca 0x5961e8848f0906 0x26aa334c5e10949 0xfac307467d8bfe) (w 0x1ade2ff8a468d13 0x2d920f0c05303c1 0xf4447346e5887e 0x1732389c5ff0892)) (q (w 0xc9238ac5ab0822 0xdcc2e74325805a 0x8e42d9437586ea 0x27c14a471b8486) (w 0xc1204fc24105c2 0x3082182c58f09aa 0x5ac149433b8676 0xa5c0b3838e8ed3))))) (q (q (q (q (w 0x1d2c59547d9852a 0x2df45e5474b8c06 0x2e7a468c4f90fdb 0x2dec2e748df8436) (w 0x13d4472c5cb11c7 0x6e446f491d8576 0x256e06a8baa91bf 0x15ca4aec2310501)) (q (w 0x3443c446278c4e 0x5c3c449658196 0x1e6400687990026 0x4c00686aa92eb) (w 0x4ba4ccc899002e 0x32324d5c017001a 0x1bc60ab84bd0de2 0x122a4d9c55d0b95))) (q (q (w 0x26d603983851736 0x217c3f08439078e 0x174c2ea84650b9a 0x200c00d89b30bfa) (w 0x277600780150032 0x55c16886110979 0x3dc0d187cf0462 0x1a7464c8b7f092e)) (q (w 0x1a7c35286ab0fc2 0x184609e897b1826 0x7bc0d180730ed9 0xf1c24547cf83d2) (w 0x12f424b878112f7 0x8c407b82d093e7 0x20fc3de88ad0346 0x24ac379892313e6)))) (q (q (q (w 0x1f3c32f86610cca 0x234c25e49f3860e 0x209c01b84970f9e 0x1f3e4f98819105a) (w 0x45c03582e91775 0xdc33386451216 0x4940a8815917e2 0x45c36b8aba822f)) (q (w 0x208c3b5882701ee 0x45e3d688191036 0x1a1449980731215 0x67411880f705a2) (w 0x21643bd88ad1126 0x5540a7883f0f7a 0x1f3c08b830702ae 0x54611d8292822f))) (q (q (w 0x68c0ab88d50979 0x20e44438821092e 0x45e08b8707111a 0x2f34332892312f5) (w 0x2104414803702ae 0x45e08b877d1152 0x56602480370ffd 0x3436bc0b704e1)) (q (w 0x5ce0b98611049e 0x23c00b8251022d 0x45e0ac843902e6 0x2c00b8b0702a1) (w 0xc944f68be282a3 0x5cc583861082e7 0x81408b8151020e 0x11942ea85d30ba2)))))) (q (q (q (q (q (w 0x2efc2e584ed09a6 0x8844ee87150b6a 0xc442fe85cd14be 0x113a08bc9550bae) (w 0x5ce5dc815181aa 0x4c0b9824f0dad 0x13b408b80090022 0x2efc2e585cd09ee)) (q (w 0x175c2e885fd0e2a 0x297c18882210b6a 0x45e18889b312aa 0x2c6a0b9c293196d) (w 0x1c940f4461189da 0x125c0ab86d78ae6 0x9cc11886110d3a 0x4b41bf820502e6))) (q (q (w 0x8843f281a30296 0x26642eb87d3006e 0x4c006865b0ba6 0x16942d6871f002e) (w 0x255408b858d096e 0x45e188822114be 0x15cc0b9c4d31619 0x55c37a8727097a)) (q (w 0x1a743428683092e 0x78c0d186110592 0x1c1e1188273006e 0x26643838b890fc9) (w 0xbec06182e30ba6 0xdfc2e8865b025e 0x5c009800d025a 0xbfc0a585b5177e)))) (q (q (q (w 0x2d32383c11705fa 0x3409687070526 0x2efc009871f002e 0xbf417f814b0b6a) (w 0x17ec5124707822e 0x1c1c08b84f90b96 0x16962d285ca822f 0x26d22fdc0c512b1)) (q (w 0x1ebc41c876d08da 0xc1c40c47079082 0xc3c2b14715806e 0x17cc37880c28e4b) (w 0x2d3428e8c110bae 0x170c2ae84d3056a 0x13b434e84970b8e 0x4c00b800d0d3e))) (q (q (w 0x15044cc84b50ba2 0x45c15d82b90a6e 0x32344ec827e8be7 0x273c16846f182ae) (w 0x304454981a3191a 0x11ec3f086a501ee 0x281c06182310be6 0x13b434e84970bae)) (q (w 0x2d3428e855d09ee 0x14dc4cc814b056a 0x4c00b800d0d3e 0xaec2a084b50ba2) (w 0x7f223dc1170572 0x4bc09687e516d6 0x5c0a58013001a 0xaec15c84b50a82))))) (q (q (q (q (w 0x1bc2097c47b022e 0x17ce1188307092e 0x1a742f985d70185 0x11ec09781e31636) (w 0x344cc85d10d3e 0x2d341bf8013002e 0x12d428e85370a82 0xaec15a82b90536)) (q (w 0x100c37e412f822e 0xd8c0c284eb072e 0x130428985770ae6 0x68c2f981e9097a) (w 0x26ec37a8933092e 0x9fc33989a90cee 0x11ee18381570462 0xfd623d85d307e9))) (q (q (w 0x174432d85d70186 0x1a54189869d0a6f 0x2d3414d85b50a96 0x45c15c82bb056a) (w 0x17441fa865a8627 0x2d3414d85b50a96 0x45c15c82bb056a 0xfd42eb883c87eb)) (q (w 0x342538853112a 0x45c15d82b90626 0x214c29b88948627 0x152c1898013094e) (w 0xad45a6829b0b6a 0xc4e08b82b90576 0x227c2e9847b1331 0x22542eb80c30ba2)))) (q (q (q (w 0xc4c00b84a710a6 0x2d3414d85b50a96 0x45c15a82bb0572 0xdfc15a81e30c22) (w 0xc4e08b82b90576 0x1f9410f8a5d1821 0x45c15d82b90626 0xfd60bb827c8627)) (q (w 0x250424545378276 0x1a56062843d16ca 0x1bc65668b6f0ac9 0x1bf609783130442) (w 0x1bf42fe85c30ac5 0x4bc189822105fe 0x182c5464117822e 0x20bc23d88ae825f))) (q (q (w 0xd241578b1b0627 0x211c43488b71142 0xa6c252854b1182 0x32344b8875e8693) (w 0x2c0237ec4970be6 0x1f963c787cf8c16 0x1ffe46b897d1429 0x1e72416c7cf0f41)) (q (w 0x1ffc41686fd0f9e 0x129458d87150fca 0x224e0ac83490536 0x25d406180370f9d) (w 0x5641a48893055e 0x1a9423687e08693 0x1f3e0098017001a 0x1f0c3df86fd0f79))))))))) (q (q (q (q (q (q (q (q (w 0x1bf638a8c6708da 0x20e444385f31041 0x2c6c37e8889111a 0xa6c25287cf055e) (w 0x182c47a46fd82b2 0x1e842f9878c8f9f 0xd222f9c79d0f1e 0x11ec41743498dfa)) (q (w 0x211c43488b71142 0x235c2f984491182 0x22dc45083128be7 0x1f3c460884710d2) (w 0x63438a84cb0be6 0x152c0ac83490566 0x1f12189c29b094a 0x19e4491848b08da))) (q (q (w 0x20bc01b823104fe 0xd26460888f108e 0x23d22f9c0371785 0x319c34a46fd806e) (w 0x20e447a826b106e 0x182c37e878f1032 0x224c37e88449127 0xd2614d83490c16)) (q (w 0x1e3401b89070be5 0x182c224878f0f42 0x17602e84c88dfb 0x28e004800f0145) (w 0x19dc492805d02ee 0x211c45b882f0be6 0x32c437e88c1111e 0xa6c25283490872)))) (q (q (q (w 0x6fc0ff405d829a 0x1ab21a4c009005a 0xc4c49083d700ba 0x20a202ec51d096a) (w 0xefc02e4313903a 0x1c942a0830f0ace 0x17542eb85d3022e 0x3434e405d8ba2)) (q (w 0x1bf644a8013002e 0x137e02e84df0621 0x15cc2f985b70979 0x19844d489270de6) (w 0x125c0ab81e90cbe 0x223c44381a30462 0x222444688391042 0x5c32d45b78e2a))) (q (q (w 0x1c9636a8aba8cb7 0x109c43f478d8d0e 0x24dc491848d0c16 0x7a41a086610cca) (w 0x3540a684c9195a 0xa541498a630176 0xdc3c682d1044e 0x2f9c149478d8346)) (q (w 0x23bc30082270cce 0x1e3423687c50c16 0x1e1a3c6c1a3006e 0x48c3da80bb0dca) (w 0x199c4858069121a 0x182c3ac8601126e 0x3b407b87c50f86 0x18023c6c0370f1a))))) (q (q (q (q (w 0x182c0ab88939782 0x23563e287ad0f7a 0x25c430582311181 0x24cc495875b05a2) (w 0x22ba483c0370cbe 0x20b2490c82f02ae 0x1c4429a87ff17d6 0xb3404b82e90c32)) (q (w 0xc5c1c0838b08b6 0x23bc36a892b0e06 0x182c4828a4b0fe2 0x7a409280211242) (w 0x11b407b89071216 0x68c3c68b1b11aa 0x1e72010c0370a96 0x1efc305846d1602))) (q (q (w 0x179c01b8021116e 0x17442e984a5022e 0x175c0ac8223040a 0x8602e84df043e) (w 0x25e3b683c70e0d 0x84423878f0892 0x5642e985d5022e 0x8626f821f0bae)) (q (w 0xb9447780ef1775 0x221c5f0822705d2 0x53426585b714c6 0x199c48581e900d6) (w 0x68c01b860b0c02 0x220c3ba888f0f6e 0x844448839109e 0x174c25285d5022e)))) (q (q (q (w 0x88c102805d0ba2 0x137c10f85d702b2 0xdc302875a8043 0x7a40228ba880bb) (w 0xdc340438b83de 0x24411782868b6f 0xf945de4681806e 0x1c462ea88708e0f)) (q (w 0x17223c6c597026d 0x2fb23f8c4b70966 0x3232028c05700a2 0x262404140578a3e) (w 0xf243a347ff9832 0x188c22e482d8c0a 0x2356238869a8c47 0x241e23a84710d45))) (q (q (w 0x29da46ac47511a9 0x1872490c4c906da 0x16ea4bdc2a3053e 0x2f5c1ac498984b6) (w 0x4ba4d9cadf09a2 0x26ec287412f88da 0x273e235848e936b 0xd4a395c72b0ae5)) (q (w 0x1ed21a9c61b0d4e 0x276617189eb08f2 0x323a4eec03711d5 0x18ac38749ed82c6) (w 0x245c0eb8c208e1f 0x147c4da805c93e7 0x286626d84bc93fb 0x1dc24c9c4d31325)))))) (q (q (q (q (q (w 0xf1c5464a3b8872 0x29263da8a4788f2 0x297e2f8850908b9 0x2a32532c14d03f9) (w 0x29d61e88a6788f2 0x1732542c62100b9 0x2a862d48a938572 0x273e30283d1139d)) (q (w 0x285253ac60514e9 0x181c5234aa79962 0x20dc01b87730f6a 0x98c1308954948f) (w 0x2b2e0168b709557 0xb1601b82c51481 0x168a56ac46d1709 0x174443e4ad78806))) (q (q (w 0x23ba56fc23115b7 0xdc4ea4ae581f2 0x282e2ea8a0a93ab 0x2b9e2e8887d13aa) (w 0x16da505ca0b0b6d 0xdc50a4ae98462 0x1754097887095e7 0xf4443f87b5025f)) (q (w 0x21ec01b8afb8ee6 0x291c4408837043e 0x65423083d69603 0x134c33885f29623) (w 0x1ab426f887d029a 0x17f443d85d10ba6 0x2a7c1368afb1962 0x20dc01b82fd0622)))) (q (q (q (w 0x28da26fc87f0c16 0x11b42394671878a 0x175457388710d0e 0x20dc17187b51962) (w 0x291c440887f0c16 0xf440974473903e 0x1ed415e8b1110f6 0x137c23983110ee6)) (q (w 0x220440f8837006e 0x4be580887f148e 0x20da239c6090a8d 0x21fc3058cb115e6) (w 0x2c8a097c12f08ca 0x17f428e85cd0872 0x1f7417e85ad0572 0x81410d82170ee6))) (q (q (w 0x2a3226fc11710f6 0x11b45464ae787a2 0xa1a57dc03715e7 0x2e7c060887702b6) (w 0x3cc07781990c36 0x21f411889d50592 0x110c23b86c70d46 0x24ac4938439088e)) (q (w 0x292c3ac88f5151a 0xdc3ed88731096 0xaec3ca877307a2 0xbf417f87dd0f6a) (w 0x45c43d860d05c6 0xb9461c808c9603 0x111c2218477021e 0x2a3450580e10c62))))) (q (q (q (q (w 0x212c520875b11ea 0x183401b87db10e6 0x45c43d83d10f6a 0x70c2e8887d0462) (w 0xae43b987dd0f2a 0x2c0418885050536 0x220409784df103e 0x2a4a070c837148e)) (q (w 0x2b9c3b9410f8b5a 0x45c43d80370c1a 0x220409780e108ca 0x13aa070c837148e) (w 0x4be25e84c106c6 0x19ec11786810b6d 0x9fa26fc0370c02 0x2202151c2a3029e))) (q (q (w 0x11ac2f745b7948e 0xdc0d189de8c63 0x186c52984dc8d03 0x27c2114c22f0452) (w 0x118443d422f841e 0x3e607c871089bb 0x16da388caf914f5 0x2b5c2bb49df8ba2)) (q (w 0x1cd424c8a0b8ae6 0x185c30e868f148f 0x18640d08ae494a7 0x15dc2c8809307da) (w 0xdc52589a90ae6 0x81c3b945918d2e 0x21cc425801f0452 0xa1234bc0430fb6)))) (q (q (q (w 0x7c434b8a9393b6 0x55c01b82cd03d2 0x134c26a84dc8d2f 0x9c0f784bf040a) (w 0x8142304027803e 0x1354011887b03de 0x127425e84c109a6 0x9c142897b0dda)) (q (w 0x1a5c0d0819b0452 0x1f6c439884b10f2 0x271a114c157006e 0x2a4c24ec06901da) (w 0xdc0d182cd03e2 0xa7c01389a289bb 0x9fc14381a10336 0x21cc42582c90546))) (q (q (w 0x9e0ab80370fb6 0x21e401382310451 0x199c33d86f309ba 0x18043ac84df1256) (w 0x9e01b81571496 0x15ca114c9db0be5 0x1bac09b84990b26 0x186407787b489bb)) (q (w 0x66c114815509ba 0x1a0416482a30342 0x174443e823113aa 0x180449589a90cf6) (w 0x21cc42580271496 0x207c41b80370fb6 0x182c2db80e1100a 0x8140f7402790fe))))))) (q (q (q (q (q (q (w 0x1a042e988788453 0x20dc4ef887d0462 0x18340708805103e 0x16dc013811710f6) (w 0x72c0cd81e8804f 0x12740f842a3806e 0xdc300866711de 0x19ec54f85f289bf)) (q (w 0xdc43f860b0c02 0x2a4e3068b588d2f 0xe2c33f80bd0559 0x7c54984d90c8e) (w 0x2dd412b815703de 0xa8c2f982870536 0x23ac333867b0e2e 0x45c43d860d0c02))) (q (q (w 0x21f411886970b6a 0x21cc425815713be 0x207c41b80370fb6 0xb8c2db80e1100a) (w 0x269c06342ad804e 0x207c34b8ada8717 0xbd233fc5b7106e 0x269a17ac68b01de)) (q (w 0x1bb4063861d04ba 0x137431c85910932 0x127404881ed0396 0x26a43ed88731096) (w 0x236c30086671496 0xdc11888ef0eb2 0x276c16240c78c16 0x8c44778503018e)))) (q (q (q (w 0xe2a063c60b006e 0x72c31b861704ba 0x24448580070c1e 0x21cc425895d093a) (w 0x180433d86670fb6 0xdc305875911b6 0x31c43c80f913b6 0x8c401b860b11de)) (q (w 0x164c30e409190fa 0x24c24c85750dda 0x292c4d484dd0b22 0x2a7c52040c7806e) (w 0x66c26e8619018e 0x8c404881a30342 0x5540a785d110fa 0x182c52589a90cfe))) (q (q (w 0x1f6c439884b10fe 0x201440f8837006e 0xab401385b701c2 0x31e56f881e8123) (w 0x2d621c5c6ed148d 0xe2c30e8183030e 0xa1c12b84df0346 0x1f6c43982a304fe)) (q (w 0x19ec3338a4b1352 0xdc47587170c02 0x83c3b941838c1a 0x61e01b849d03da) (w 0x21cc30e82e90f69 0xd9c27442a38fb6 0x72c0e785570aaa 0x191c17a8bc4839f))))) (q (q (q (q (w 0x1cd450580f9039e 0xb1412b82a30dfe 0x1f6c43988ef030e 0x21ec2da85e7103e) (w 0x180433389a9022e 0x292c06388eb0e2e 0x24c4ae40f9806e 0x1264376861b04ae)) (q (w 0x294c12e85730aea 0x3e40d181a10336 0x21f40c18155029e 0x26a433d80c713be) (w 0x21cc4258a4b0c02 0x207c41b80370fb6 0xab42da80270bce 0x21ec30680e1100a))) (q (q (w 0x9e2db8091022e 0x2e8a048c1a30591 0x2eac149827d18fe 0x125c4fe40c782d6) (w 0x2f7c1338a8081c3 0x60e10e8b1081f3 0x2a8a0c3c27d1725 0x66e36385a506ee)) (q (w 0x16b427e83770b99 0x1cc1dc41cf966e 0xab603987728547 0xa4a162cac70a69) (w 0x275a17ac26304d2 0x5845bf4367870a 0x137e36485628717 0xad4276821f14c5)))) (q (q (q (w 0x16461f289b68a6b 0x133a2c9c3e50ae9 0x80402445b78682 0x814034814d03ce) (w 0x18de0dc8c6483cf 0x173a31cc3d1117d 0x245a27dc33f09f6 0x1e0a0ecc1dd03b2)) (q (w 0x191e570848d0876 0x19fe3e2866d16a5 0x11e4462865316a5 0x133a323c6470cfe) (w 0x3314443467f89ea 0x1a5e23586ca8d17 0x16da363c46b14ad 0x4c4d545b7829a))) (q (q (w 0x62c58d46c98296 0x196e44f865a8ddb 0x1e023edc66b11e9 0x4b414949ab80e6) (w 0x23824ebc00d0026 0x28fa4edca3f0906 0x222a4efc3c516be 0x1dd2523c8bf08d6)) (q (w 0x183a52bc78508d6 0xecc22e8459012a 0x1c1a03bc07700ea 0x245a1d9c9d5131e) (w 0x59c5bf40898112 0x263e27685ce8e0f 0x17ac2f7839d155d 0xc8c18e84c8873b)))))) (q (q (q (q (q (w 0xe3e1c78a628647 0x275a549c18f16fd 0x271445b49d78e3e 0x267e4cf8286938b) (w 0x18b254fc71b0b99 0x18fc07d462d8c26 0x185604a80fb8c2a 0x116a31fccc5115d)) (q (w 0x3292551c45d06aa 0x5c3524aaf82ae 0x1a82563c013001a 0x2b5e009800d002e) (w 0x2b6e11883e50aed 0x30824f4c3bf13d1 0x222256fc56303ba 0x442572c8b908d6))) (q (q (w 0x2c144eb4b018b52 0x13ee56984fa93af 0x172a57ecafd0775 0x2d042e74b118b52) (w 0x26f64de81f0962f 0x202590c1dd0ac5 0x29244404b3382ae 0x45c45b4a498ee6)) (q (w 0x1df259bc8b91166 0x1db25a0c8a9198a 0x211a5a3c83f198a 0x2d3641f88430a8e) (w 0xd325a7c22106fd 0x223a5a9c2ff05fa 0x22dc46287c50d5e 0x29343364b59908e)))) (q (q (q (w 0x22fa5b0c8f50ca6 0x22ca5b5c60d0c0e 0x275a5b7c8430346 0x68c5da49d78296) (w 0x2e4623c8a3e9713 0x1ed44408a750ee5 0x125c6464a7590f6 0xc425cdc7bd1727)) (q (w 0x343f04ba98442 0x23d200bc0170026 0x227456b4bad87a2 0x5e442801695af) (w 0x1d825d9c449108d 0x123c1e387830892 0x30ac3364bb5891a 0x1124462466d878e))) (q (q (w 0x23cc5da4bb78f4a 0x2eee48a8a149773 0x1f125d9cbb30f1d 0x11ac3294bbd88f2) (w 0x1f025e0c491091a 0x2eda5e1c8bf08f2 0x22025f3cbb508d6 0x23125f5c7a5087a)) (q (w 0x2f9c5e04bbd977a 0x1e1c5c8879e9783 0x64c58587ec9723 0x2c2e15981410316) (w 0x123424783c511b1 0x22f40d688b697cf 0x296445b41ad8f06 0x1cc3ba4a59917a))))) (q (q (q (q (w 0x304e509865a97db 0x223260ac2f516fd 0x22443ef888b07c6 0x30be427888f0f6e) (w 0x18fe3c1863f10fd 0x16e2619cbbf0e3d 0x1d6446d87570a9e 0x222c10783dc986f)) (q (w 0x179c2358a5715ca 0x114e204845287bb 0x22fc44586971175 0x2b9620984328d2f) (w 0xa5c21b8035174d 0x295c63787b29873 0x2a723d9cbb51782 0x10b62bd8587085a))) (q (q (w 0x31062e584c30b15 0x311e21885c10991 0x311c21784c51795 0xa5464b8c410af2) (w 0x10bc2684c41885a 0x131421b4c5b851e 0x172c62d8a2298bb 0x31042c2857d153a)) (q (w 0x2c84188442d885a 0x13144884a238442 0x88422a833f086a 0x162a590c14715ba) (w 0x16042e54c418826 0xa5414b8c39031e 0x244c46e870898b7 0x295c1ee863898c3)))) (q (q (q (w 0x4ca1eec491091a 0xd3206bc0cf01ae 0x1fb2099c7fb1826 0x1e0231cc2b504aa) (w 0xce41c84c13878e 0x10cc1b784550822 0x4405280a9086e 0x22ea1c8cb1d0532)) (q (w 0x22e2208c8bf1426 0x22f263ac8490346 0x22bc45b89c501c2 0x38642388c51182) (w 0x2e4a383c1410e0d 0x1e043c2876d0a3e 0xe3a646c77d0efe 0xe3e15a898704b2))) (q (q (w 0xc42647cbbd1429 0x2bbc56b42298452 0xcd41bb8b309933 0x298c11c87ed09fa) (w 0x31cc4744b31856a 0x23a63c188f70efe 0xc440a081671289 0x2342652c2b30446)) (q (w 0x2ea2468c2b30282 0x341d04ba985fe 0x266a1d0c0130296 0x1574010499b91d6) (w 0xbf43e682670bfa 0x10dc1b784549953 0x13544cd44558866 0x210c0e0876c995b)))))))) (q (q (q (q (q (q (w 0xffa0e0c847107e 0x3fe054858101fe 0x319c41c4cb79872 0x11f402d85b09977) (w 0x11f615a842c80b7 0x88c278c4f11841 0x30dc24445b1827e 0x114a61bc9051246)) (q (w 0x23ec39c83cb079a 0x135447587cf142a 0xf3654985688797 0x2832229c8d1071d) (w 0x224a47dc033085e 0x13b45e54a0d8346 0x2b41378b12997f 0x2ef45738782998f))) (q (q (w 0x2a045bf4ae7917a 0x83c2ac4cc9930e 0x2dfa665c4d507a2 0x2fd23e5ca630f96) (w 0x333645d88b307b6 0x2fba622c51f1889 0x22c445688a90b1e 0x83c5b14bef9156)) (q (w 0x1b6c5ff8bfc99a3 0x147c3ab4bfd91d6 0x59c0c984ca97ff 0x1b6c3238a4899a7) (w 0x1eec5634cd591d6 0x23a41e88bc2958f 0x23ac39c8a1511ea 0x335c21d8a7499af)))) (q (q (q (w 0x169c2274a758b6a 0x32fc088847d11e2 0xcf422a447d8bb2 0xa5411e85870e3e) (w 0x24545534cd981aa 0x288c2c38c5c954f 0x35466c8295052e 0x288c2ed8aa69447)) (q (w 0x336623e85d90b62 0x336466dc037012d 0x16c423e8a231962 0x321a23ec5d90bb6) (w 0x7742ed8565122a 0x16d461982211626 0x11f40f18be9047a 0xc940838bd29447))) (q (q (w 0xfdc0ba8c878012 0x106406a8c39052e 0x288c66a83f78fe6 0x27023f9c47d03c6) (w 0x10e404b49c1827e 0xdc2ed857d153a 0x288e0f185d917d2 0x257c66ccb47106d)) (q (w 0x211c35b86db07ee 0x21243d784791446 0x27043f980370f1e 0x78c23e8be9047a) (w 0x278428a88cc88fb 0x354227837506de 0x13b408886390826 0x24545dc436f997e))))) (q (q (q (q (w 0x1fce23e836f0bbe 0x187438786ff10ad 0xaa415382f10bd6 0xc0c1f8894311b6) (w 0x1adc2c786dd0dbe 0x1ebc42288471766 0x1e3c3e8883b1092 0x24541b787f3006e)) (q (w 0x12e42a585030bbe 0x10bc227436f88fa 0x233447886390826 0x129465f84ed0222) (w 0x11f41b78cd5085f 0x199c13182288e1f 0x44373824d0453 0x1a40f1807f176a))) (q (q (w 0x93411486008fe7 0x48c034807f0022 0xa5c4a9814d1956 0x78c38780d5052a) (w 0x11f41b785e5163e 0x48c05d80e48453 0x22c0468069021a 0x132c01e83cf1956)) (q (w 0x1bfc10284d309ce 0x236c30e83110b72 0xb8c17886350c7a 0x1b9c36f82a9054e) (w 0x163c35b830307e2 0x21144238bb308f2 0x20d4424876d0f5e 0xdc3c787d11076)))) (q (q (q (w 0x12942f2842f0452 0x152c25c8b1f06de 0x35465b403d88fa 0x8a601b8cd8821b) (w 0x1b6c4af810d1776 0x245454e8439091a 0x1f2c53189631302 0xf423e81e311a2)) (q (w 0x258c643410d8bbe 0xa5c20c87cb02ea 0x26442c842a781aa 0x211441c8847106e) (w 0x123401b86db1092 0x270c1538cb1154e 0x4345f48915044e 0xf423e81e30bbe))) (q (q (w 0x30e45e889ee821b 0x1cc63c42a781aa 0xdc3b6883f106e 0x10e42f282a716c2) (w 0x1f2c1338963153a 0xa9e0f18be91386 0xdbe5db847918d9 0x23ac36d8b61176a)) (q (w 0x163c39586b6879f 0x2114423849708f2 0x2124420883f0f5e 0xa9c1e780370f1e) (w 0x11f40f18be9044e 0x31ea01ec03d021a 0x5cc641410d8a3e 0x1efc176820f0ab2)))))) (w 0x210445c88b30efa 0x2e7 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,981883686357368922),(13,80273610948624),(16,16980517096),(19,117660227911766),(20,127242025229758921382625287),(24,68915671629080378624761991),(27,516155),(30,76171218804135864053006383),(32,57128644887837744104259734),(35,4464634533976249663513),(36,11677450286),(37,2268352339660451890939053325606752926706107784534572679193),(39,124824321182498850242396171),(40,584376614251204040031361687691),(42,4722911475605336424504),(43,109412398870107956040917039),(45,9150688575523980214422),(46,233104854622267),(47,38689869388681037228761117),(50,5111761502068765495178037701197962),(51,3357703778868505321498),(59,7890714018136336801451453955981327),(64,13208386729564038815782),(65,7158165463547801387146),(66,386607293668238145668766643469147292467217),(68,9187564043225173393584),(72,94904624722236330264117295),(75,8634058113475324362799),(79,6936818046012461760659),(81,118761685573767),(86,131953543487662),(95,1089999768255258822),(97,837768498281513018),(99,8523269561548874842287),(100,122406174359331217676034054),(107,1022435325195247754),(109,120408737923126),(112,5111781311528574073260272069755000),(124,5111783787408652626005323712716967),(125,163425615864559321056148537350),(127,616567287619954868033043226803),(134,37783396483988584407441425),(135,139104932790453),(136,1121530463808970936),(138,3166841946425577600608726120151796729356886022),(139,16980582641),(144,4464580474837332598801),(150,873790146729820294),(151,891425031574052344718489354278),(152,873796743799586950),(153,5111781311526360184714158588543032),(155,14905419600110310195234),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(165,107214464712872),(168,977397680795213975),(172,12483674158),(174,119859250946183),(175,10847144907794660253702),(178,38690238422652148917862417),(184,819750800968704134),(185,4103680162532580690536286413952718897846812719),(186,1035923583082487942),(187,1035927981128999046),(188,1035927981531652230),(193,9335137971074227364009),(195,8633913992795529773222),(196,968374537145204799),(203,10035389090458142646279),(205,76473745663680668939780273),(206,2170465435547780508135207559380998),(212,163425616307353245215308726278),(213,10994736881380318609451),(214,614090803668364736526811856956),(222,837765199746654346),(223,1053944578930204810),(224,74962256289192562185928729),(227,2028392006581302911773276692037642),(228,7158160955548516860042),(230,2163974257066530297205737832770177852619148126386273927193),(231,626472924366146514227314466984),(232,5111783787408652626005325860470984),(236,1121528813870096557),(239,8744666513181148037259),(240,71333560125763489681858699),(243,34088149114895),(262,13577348635934796931113),(266,8412566580757278351528),(276,12323460986812502630447),(279,111225787599529898594918417),(282,118211594018951),(283,282280554095039643588122443794),(287,6936818044362321772691),(291,851282596369686674),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(295,1089973376620322962),(298,9187523484988258820246),(300,1121528810917257389),(301,9298249001915302977622),(303,9150675058121249792105),(306,4624869764775942602002249773301894),(309,14429921343),(318,96768768655499),(337,1504246260973297681),(341,1026919682966675598),(342,117653515919375),(352,4464621029224010162193),(353,8486529193589360418918),(354,2515296122368525333366585419956258),(359,132503769112745),(365,139100570378413),(367,968382784086392978),(371,14020088512500382261301),(378,103916131229862),(385,37783396497475194570645529),(386,2535600816706752625042968336105510),(388,1751934893556154414),(393,100953939833753197487767566),(399,1000293334364073782189368819741),(401,15571148995),(402,101167351849095),(403,1116996073896149165),(405,14794739153262386675778),(413,5111781311226231937892171847663784),(417,1135043461781430389),(420,70729023428980979902242951),(422,1116991675178483832),(425,2069018727022511956627962493747206),(426,284756435538809090376894529542),(428,117661167575174),(429,126457260597382),(435,13355929156955450859567),(437,130567825837508035028238344),(439,138555108859993),(442,136903225057464),(446,76171477310752275358351477),(447,124806650757288),(449,138554572652590),(453,73146875104243433854066857),(454,1040449725516931207),(455,75264524637584925044097192),(456,5111781311528352626738805177893014),(458,1040455773099180166),(460,128106460790951),(462,4237315833064222388369022851401518292576829506),(463,1630361895557636173),(464,1026919682631073959),(465,102816686661805),(469,878302542450212950),(470,1085489020191482032),(472,13208337187768711651403),(473,287236849089221411937397956634),(485,21270163250965454835942612282177503294),(486,40214035517578754756249343699296059561),(487,138555109146686),(490,1966289),(491,1053944579802652841),(493,9298249016208954138736),(494,871585958839034552715737497647),(497,3936251688831021646868733900778557884997058589),(502,12470404365078758055954),(503,282280555275775397087943393298),(504,4612208484366902853661),(506,69519950035413760782459014),(507,601708380260260377171670188200),(510,1089990970954121427),(511,1089990970819895442),(517,126034796753829742013726740),(520,623994928666900496128282181688),(530,1117012562744901725),(534,9187573050424830656695),(535,623997044361412297059267444919),(552,16644776150),(553,623997044361412294857291391150),(554,1117010919316668566),(560,1139543212648366256),(561,68915745429567472613580967),(569,13872496542763753201720),(573,163354646046384696539016463816118745096239),(575,121510666379468),(576,16913244378),(577,3023201),(585,4888590608736437943449702925778969),(588,194620672491619),(589,282281160255261575416230772770),(590,1812127759),(591,4612172455569883889693),(592,15705358563),(593,16242229475),(594,16242262243),(621,2454431560583041301546289728946210),(622,549957784193497929607120731413282958934050),(623,5111783787106126014170596113776812),(628,13282196222757367775272),(629,13282196226605859799080),(632,76171219020334484220641449),(633,9187573052624927908041),(637,42041886280970014250817021570335572137),(638,1080992019110232232),(639,20106926480521241346459497879342301232),(640,9150666051479267508390),(642,136901815558313),(651,1504261105521393734),(660,25577393810342749760629556947743772732714110763015),(664,9150670557827942441133),(665,66196621597651586654519430),(666,75264524651093524567433384),(667,4665434584587745759659155688407174),(670,6863008546769201127487),(674,38689869442725882091987006),(675,113643749955257346237980728),(676,1135037413930401964),(685,9187577559523492823249),(696,75264635363083714307678375),(704,134704335896755),(713,13651113095329869389874),(716,78624343506991),(719,13724918087124272185396),(720,1585329197415915537),(721,13724936103172250435636),(722,1139547611231748280),(728,1135039612953878697),(729,1135041812513849524),(731,127558851551271),(761,11437499272096421175334),(764,299615645461891783584133873686),(765,215419702899913913437641719833),(768,28992077886),(775,14351864145614343323654),(776,75264524642109965081100456),(777,14499438098204019736582),(778,205517995937372217347250667526),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,96217066496016),(784,3481969),(785,227808473021303582470382632986),(786,3547451),(787,316950433269082905973854011442),(788,14499591230488700059682),(789,14647165183078376472610),(790,9998432544218889142278),(791,34154847912501202261254158),(792,14020102025498824761404),(793,3514641),(794,3547409),(795,623997044324275582642374926505),(796,9298280542513306984598),(797,3514649),(798,3547417),(799,12323542060403767836719),(800,3416349),(801,3514653),(802,3547421),(803,1585405623943561303),(804,1801474489457229870),(805,1819488887966711854),(806,14499591248083033849922),(807,139100503318704),(808,15680295474736128458800),(809,16912449617),(811,15975159617400802197518),(813,1089970077414260850),(814,3350827),(817,4722645731887884320782),(819,3547439),(820,16242204859),(821,1966161),(822,14630494289),(823,128452353245149422426865676),(824,544997684231471129),(826,153521189446297461233054695446),(829,3547447),(830,299616552599050415966396022834),(831,1121523314097201318),(832,4722848401019082522671),(836,963152110539021030930667094022),(837,100953792421929645110583313),(838,3350845),(839,3187043),(840,3187015),(841,12618090917005437370455),(842,34760011924705551545983001),(843,5111766455642827604703977207947286),(844,2028448957264014187361744988487686),(845,14942313105852063088706),(846,1035908187906162790),(847,1089951383434608754),(848,1080944184179867760),(849,15052993570294320398402),(850,80273610948636),(852,1116972981198831736),(853,1053922586415644778),(854,8744810635517526139046),(855,94905289007702009469853725),(856,136355079839911),(857,3023183),(859,1585333595462426649),(860,22482518078),(861,3514703),(862,3187027),(864,68725584363582),(866,12322906983029065572432),(867,4722929496600848351292),(868,1026919682631098536),(869,38689869393186286190911510),(870,3514711),(871,3383643),(872,3416411),(873,74962330022141614280065170),(874,3514715),(875,2353044269853599608671035514503206),(876,190770636734478),(881,1657386792527913033),(882,103367622207080622914215958),(884,94905288935628472513347613),(886,70126220951324129169359015),(887,3383655),(888,132506990649520),(889,3449191),(890,3481959),(894,1035926881885814886),(896,3383659),(897,3416427),(899,8929264565456276480169),(900,8486475169636828758150),(902,309521584070549423609587621913),(904,616567892931491474929736138946),(905,36574286196909029418278929),(906,102266795712559),(909,9298262511619103187123),(910,126457260597391),(911,1026919683100868776),(913,4464634533977390506009),(914,1932103070188789786),(915,3449203),(923,23287824446),(925,1630361895557619754),(926,2535600817008984079946625629782072),(927,4722848418613416312894),(930,8486331036855090684078),(931,38690238422652148112670768),(933,4612231017210392854588),(934,963870387493060671),(937,62128581705790),(938,9298244509318241714380),(939,4722929496601989447742),(940,28186771518),(941,28455206974),(942,3800425643785501270038),(943,24361566270),(947,4612194984016132931672),(948,1040432681274720431),(952,9187573055923462799573),(964,80273610948632),(966,1000293334991506301463919132706),(969,3122240455364105195389349438561857214248787978),(980,4612194984016132833342),(985,1585405623944298624),(997,599232499111769452597506064552),(998,103366375415984),(999,66526359715902),(1001,837749804301860922),(1003,4722848418062922137614),(1004,69823878640316744065187990),(1005,131949985988670),(1006,963869287847886934),(1008,981864992377716826),(1010,837736057318916154),(1012,118761685704775),(1014,76171514204269010885206196),(1016,16711983320),(1017,2765621828857260046575185671321195719166386214),(1019,1094475325906272403),(1021,1135006073687965820),(1023,7158178974896976429231),(1038,1504261105521393678),(1046,4612194984013313998865),(1075,7932973744041195815046),(1097,4722645732437975711782),(1123,183626025746502),(1124,196819561537603),(1125,196819561537571),(1126,1121528813870399686),(1127,118761685925959),(1128,9298280542513910964393),(1129,2941231),(1130,14942425704639981224002),(1131,136354877718617),(1132,136355548889177),(1133,3449209),(1134,136354006204625),(1135,1058472918575866025),(1136,202317723697256),(1137,76171514217785310546690228),(1138,9298280542513306992820),(1139,4722911482202137690168),(1140,7626810007715158032291760209272848),(1141,27717009470),(1142,1026940026280878283),(1143,4722645738485490991130),(1144,9298244509318174679241),(1145,23690477630),(1146,70374650413118),(1147,131956831207505),(1148,38689869460746876463071270),(1149,14564253847),(1150,13651108582383788974135),(1151,24764219454),(1152,91277699689437103546294314),(1153,131956025983069),(1154,28723642430),(1155,15053106169082238533698),(1156,193521630511121),(1157,91277847263391892245962766),(1158,118209782169742),(1159,1504258905759424519),(1160,132506722082992),(1161,118211527385238),(1162,16913219677),(1163,1121528814205984944),(1164,1044962122311065775),(1165,13023977845517972111420),(1166,9298280542513239851177),(1167,960675626661731354803788120098),(1168,8560329705974331482306),(1169,3514721),(1170,3481935),(1171,3449143),(1172,2892123),(1173,3416379),(1174,316950433453550337364026941469),(1175,1134987379708313724),(1176,2028448957264014187371642338213922),(1177,3481903),(1178,8486475169637500256450),(1179,3449175),(1180,3383639),(1181,1657393389933256808),(1182,38689426536200734446575630),(1183,2810191),(1184,2892119),(1185,3416445),(1186,8929075413172348158118),(1187,1135006074023149614),(1188,14315123807345938333762),(1189,7932924192900087103622),(1190,102814740168794),(1191,96217603424395),(1192,102816082477195),(1193,14430003350),(1194,132503769120943),(1195,2580791),(1196,18136064257745605194104854),(1197,1040449723772100783),(1198,93695994050526330485137430),(1199,3383631),(1200,2892111),(1201,101167352160403),(1202,100615448510488),(1203,9298280537558256320614),(1204,1508763056686546982),(1205,1135004421198839854),(1206,1139547611231748312),(1207,9187528005075795230806),(1208,136351656714294),(1209,1040432130981970062),(1210,98967590600728),(1211,15503745190),(1212,13208413754460270542886),(1213,123617129618052973334986786),(1214,136354877939814),(1215,74962293209726508034556072),(1216,134702658117778),(1217,100617059377294),(1218,16644964481),(1219,16711983288),(1220,7626810005900735780738608136896568),(1221,132505715417264),(1222,136351858475181),(1223,1121528813870317752),(1224,3383667),(1225,132502963200105),(1226,76171219020309195453202601),(1227,8486484158686758821927),(1228,1053941280395296874),(1229,4722911475605067776056),(1230,153521491862228812826698629134),(1231,153521189446292954884379688974),(1232,9298280542513307254996),(1233,2028404384168011861222355525255174),(1234,8966153565944704819334),(1235,1693419988129865753),(1236,3416435),(1237,133048557756431),(1238,91277847263391892178780174),(1239,3039591),(1240,14020376746725965987948),(1241,1040455773099180175),(1242,1914089222441812010),(1243,13651153631026661179442),(1244,8633913992245169733770),(1245,3481963),(1246,11621728015455256625166),(1247,9297996783847455662247),(1249,1135039609732268201),(1250,9150639005139001606187),(1251,10335928343),(1252,14020102025498824900637),(1253,13023977843318680387640),(1254,36574175471424535953604625),(1255,1585335795895197713),(1256,103915594293390),(1257,96218677321870),(1258,11585073225236054728730),(1259,8412544060560386654376),(1260,114855848921102375919116374),(1261,62129655578716),(1262,27717009467),(1263,576522881690468400),(1265,1040450275608289415),(1266,100957333674372041076719688),(1267,13873000983856176635992),(1268,931003753817068189356342779960),(1269,14020088508102268911676),(1270,1121523315976298665),(1272,13577366650333239574576),(1273,623997044324487282614945054891),(1274,8486335539904828006570),(1275,8412692695292619317442),(1276,100616455241779),(1277,14027415752),(1278,4612194984015730008106),(1279,184175781675025),(1280,114852675792881974466011165),(1281,75264635363109006095352008),(1282,129204361674891),(1283,6863008549519725232191),(1284,136905573728361),(1285,921139219441970303187357696050),(1286,38689574110155523146244134),(1287,136904768684201),(1288,96768767614991),(1289,4612231017210124419128),(1290,70374918914110),(1291,4722780864068645797914),(1292,487304456093550977346198510397108112375842),(1293,562999986703908926),(1294,84629271881429188815798289),(1295,247615514018863101733507317766),(1296,127007620407462),(1298,132506990739625),(1299,1508776250088030288),(1300,508957341333929998),(1301,13356005721448725102666),(1302,1121528813870252208),(1303,4722762847470978908182),(1304,2028466291749516060052333485178886),(1305,4169428079804328435734),(1306,581900735574752482063663251626),(1307,4464621029225822355481),(1308,1558314196654440474),(1309,9187573055923462774873),(1310,102816015073326),(1311,23623245916),(1312,4722645736836559159318),(1313,576509136184361030),(1314,1085494518957400233),(1315,1135039062123348061),(1316,1135024762432176190),(1317,27918336062),(1318,576529477686247453),(1319,576529477887787070),(1320,15200693646216236204092),(1321,4125806661722910743014263376384913609589063714),(1322,1121523865061089449),(1323,138553095594000),(1324,5030631863651243921627642732347440),(1325,102816686669997),(1326,16175112368),(1327,63145347830456800377835441619514777626),(1328,15975159621249294188566),(1329,8486331036855090659496),(1330,96768768688167),(1331,576529477149376541),(1332,63145348290971402350547984298977746973),(1333,13208413754460270772294),(1334,3394597274164025352214),(1335,950360688727310483),(1336,1121523315976634537),(1337,1121523315976364201),(1338,623994928667391444565443420222),(1339,8560329705974331408578),(1340,4722645739035850784794),(1341,1121530463808970968),(1342,4722834897367763984401),(1343,1080992019110232231),(1344,5111783787408652626005323712725159),(1345,38689020824942297481789462),(1346,202868284858427),(1347,7302553858654636807934968194465862),(1348,3948017612971569192974),(1349,136123914015001898205888760669593382567946),(1350,70374918848574),(1351,12349472829),(1352,128105722544297),(1353,73148609107194111763841193),(1354,1121528814205984976),(1355,1612380482799722594),(1356,7158142940600452857990),(1357,183631797157902),(1358,136905573990583),(1359,623997043402050974995499638963),(1360,136905506881717),(1361,7017998479299053705291418459914246),(1362,34760233285634986286137366),(1363,9298276025718331670590),(1364,1540278906819895321),(1365,132503299317935),(1366,1666466560019808338),(1367,13208337187767973240879),(1368,2535581007851665260734022372622370),(1369,13208386729564038815814),(1370,75264524642109967228797122),(1371,118761685434451),(1372,1085496718383251629),(1373,1558304301117038618),(1374,136903694131257),(1375,118211594076231),(1376,9187564045974489211056),(1377,12470512451469747757074),(1378,1121515068766748853),(1379,98967590600732),(1380,114852565094406983399596124),(1381,1049465169229701263),(1382,132506990485680),(1383,118761684885575),(1384,104580053358429769665429575),(1385,9335174029561080512725),(1386,1558295504352665629),(1387,1080962878159519856),(1388,8929206035155875692742),(1389,111829881506892948957519927),(1390,1085494518957662409),(1391,9298244509318241558704),(1392,193522637176849),(1393,2535600816102142132265419658395682),(1394,1103500120501665942),(1395,9298276037807188148286),(1396,4722884429816101527578),(1397,127558852821063),(1398,13761568335255637671942),(1399,70376328200254),(1400,916177787583101432530488442964),(1401,576510785451704349),(1402,209465555779672),(1403,75264635363083714307678358),(1404,8560329705974532849858),(1405,576510785451679773),(1406,12323465497003764088846),(1407,1085495067505197165),(1408,9187573055923462537397),(1409,1540287703315832854),(1410,8412544060559849750675),(1411,9187564044322335940742),(1412,921139219441970303187357958226),(1413,9298280512273448837289),(1414,136904768422005),(1415,127008090284167),(1416,1121529913448792245),(1417,136901815623856),(1418,563009332418404381),(1419,108208048306936699987476518),(1420,1585337445162647569),(1421,8560329705972183711912),(1422,8929061901822569136274),(1423,1089998115900416135),(1424,41210956502043482504298925188365738134),(1425,508966137426739217),(1426,136905573728345),(1427,12323397936965059993680),(1428,12323397936965328486480),(1429,14020088512500852293692),(1430,9187505488733838868674),(1431,9298280542513911234761),(1432,5111783787408652625982783657197736),(1433,108203104088588605979025455),(1434,819750800968704143),(1435,1053910490579599466),(1436,76171514204266814009647305),(1437,2028384577127457100133599765872650),(1438,4722888963654916128830),(1439,127008761233513),(1440,12323479010001736622127),(1441,1094493471136735379),(1442,9335174030111171870889),(1443,12323460971412696023087),(1444,119311374639304),(1445,1094493471136465043),(1446,7626800101776549144912080545464376),(1447,1085492316847087784),(1448,62129655578712),(1449,1139547057851531384),(1450,1089990971155439762),(1451,15200693644017212915800),(1452,777502516148493557006649458735),(1453,128104850071694),(1454,84628054112583101765001223),(1455,13023977838920633810992),(1456,138547055755326),(1457,4722875446808048697361),(1458,12618090910408166268950),(1459,12618090910408166268998),(1460,101167352037427),(1461,16913399937),(1462,1139547609419415733),(1463,8855491099955487432747),(1464,1049465169229701254),(1465,4908912633630383511871285630451880),(1466,12617973809),(1467,12348530737),(1468,1121523863249158325),(1469,1135041812513890484),(1470,76171514204269013099806900),(1471,8929061902373466046630),(1472,13651153631026661310546),(1473,73148055835466941607329927),(1474,12765561280206010277917),(1475,16242204843),(1476,264937908971150434294726705166),(1477,3357703783266551832602),(1478,127558852591715),(1479,1085463729074946190),(1480,193530153639960),(1481,109412029912708484048576559),(1482,1085496716772638891),(1483,118210855911559),(1484,4722780864069048614986),(1485,896338105920480744745296322588),(1486,74962293182682366792278184),(1487,1040428282691272873),(1488,73148055835491134084399250),(1489,873796744135131270),(1490,1035946125889290383),(1491,1035946125889290374),(1492,139104395657389),(1493,1040432681274695830),(1494,576522880616480785),(1495,981902926401323098),(1496,8523413684433464967302),(1497,136351924822074),(1498,193530690535516),(1499,138555109113945),(1501,1135026961455448126),(1502,138555109081181),(1503,15369437304),(1504,1585405623943561307),(1505,138554572144733),(1506,29922832695026112912244742),(1507,132503702012077),(1508,128107534688406),(1509,136904768684215),(1510,11142112670088899641361),(1511,1080932637562347579),(1513,824243403734728790),(1514,20106946762926914808466907235166257186),(1515,127008760782983),(1516,56826413423925238221193367),(1517,100615448510550),(1518,117659959222411),(1519,9187577558973266985127),(1520,1072111691360620170398830813226),(1521,873799495061913738),(1522,1121528813870399654),(1523,1585403424383434844),(1524,76170812975766242443280558),(1525,138552827412569),(1526,119852807610383),(1527,63143441566239147381290725659529494588),(1528,16616688715103144019930474951534026758),(1529,85837127803408787347546131),(1530,13651113095330943262770),(1531,1504258906229702670),(1532,13577380161131920097297),(1533,9298276032309361516649),(1534,1135039056083353662),(1535,38690238436166247341850686),(1536,23623245912),(1537,1585337445967921181),(1538,13577366650333306880080),(1539,183626025746446),(1540,3357667750071486357530),(1541,1026919682966675591),(1542,68915929865480813361356946),(1543,579413066993516285054074077322),(1544,8412526042313250930856),(1545,16241279057),(1546,8929075414271926919334),(1547,981886985562701887),(1548,102816149790859),(1549,7158160953349493571718),(1550,1135033558256771143),(1551,56826413423925238221193362),(1552,9298244509318241452204),(1553,851283145722814630),(1554,7932942225440269975638),(1555,3948013093976497405969),(1556,842269348727054478),(1557,119853008789520),(1558,8892204438074592379026),(1559,480520577804869152488502212512459199807551),(1560,4464634533977927442488),(1561,6789212565475876470904),(1562,111225898316026438285582384),(1563,316950433453554853058953543742),(1565,5276250740824702705681),(1566,6862977020473640075402),(1567,3948013093976497332238),(1568,8966135552649935339698),(1569,9335169526511208620205),(1570,73148645725928042867335277),(1571,75264672216062556972400838),(1572,100067235586064),(1573,16912195675),(1574,824254950485901447),(1575,1053927533948952634),(1576,842255603220922431),(1577,37783396492987539472703513),(1578,70729023455956942497243150),(1579,170161290366662387679477983088646499311633),(1580,1745105),(1581,616563660731684940470459637910),(1582,8597223188074167853206),(1583,4169450597800854544401),(1584,74961887286771397369708678),(1585,136354006196424),(1586,9298280541963685331113),(1587,102260823253050),(1588,9150634525731381903510),(1589,623994928445985477490598428826),(1590,16643727388),(1591,136354072313945),(1592,37783396492967195084791825),(1593,1135040155125456912),(1594,9298212957725321977899),(1595,878300895263449260),(1598,1040455770549117063),(1599,96768768532615),(1600,1062978720112394410),(1601,563013731001794589),(1602,139100771778736),(1604,599232500292505206097327055048),(1605,131957033476281),(1606,7342856271450572102912474077323280),(1607,9298275976233999859774),(1608,16617053857904990317674203731435069449),(1609,1121499123834814637),(1610,16913465473),(1611,136901480038566),(1612,72542190779455789396066366),(1613,837736057117794362),(1614,1116994968142667834),(1615,7158165463545855164550),(1616,16643727447),(1617,14362288217),(1618,1090003616478453929),(1619,846824135369770900105581977622),(1620,9335137989765790867635),(1622,38690090848697359949873208),(1623,1135035757280059467),(1624,16644751449),(1625,16711983318),(1626,1103483076057931942),(1628,131953609809974),(1629,119859250438202),(1630,8597218685024632193218),(1631,1121528813870317751),(1632,128649974718551),(1633,1085496714558021774),(1634,1504258906229432337),(1635,9187582062569740214446),(1636,5111783787408652625982233968566452),(1637,111225898316026437949579281),(1638,7505115548279785466268318564147250),(1639,10334953487),(1640,4722875446808048689169),(1641,1040455771018895529),(1642,1135043459901554750),(1643,623996742129952887596410142782),(1644,12323460986812502589487),(1645,8634058113475324403759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c5f089f1179d 0x1e7c21e887a854f 0x1df41e8817288fb 0xf443e041739166) (w 0x27ac44544e78ec6 0x1bfe35782ed0b23 0x1c3e3b683d11085 0x1f02395c4e70dfe)) (q (w 0xa9c37f8763041e 0x8bc42142a78c4a 0x189439582a70eda 0x6041298236845f) (w 0xb4416681e90a46 0xf442ab855907ce 0x22fc56a80f7041e 0x31d444887c71102))) (q (q (w 0x8bc45288490f0a 0x1b3c310894302e6 0x1b8436e86670c4a 0x9cc1ee86e70db6) (w 0x21e20b9c9150ad6 0x250c11781819982 0x1b9c37086dd0c42 0x5cc5f5866b091e)) (q (w 0x17642ed842d122a 0x161c2194173807a 0x10e465880d5052a 0x5920b9c17316c2) (w 0x1ebc421820f08f2 0xdc424876d1082 0x59601e85d902e6 0xfda0b9c03d17f9)))) (q (q (q (w 0x2e42117c0d518b6 0x23ac52486db087a 0x10f441b423797d6 0x8dc0b942a78f1e) (w 0x78c0b2822f007a 0x2d1c15389fe82e7 0xdc3b68843106e 0xf40b2822f02e6)) (q (w 0x26fc14b417383c6 0x2fa411e80d507ee 0x249411483ce845f 0x8bc65884910dc2) (w 0xf40b2866b02e6 0x2934273416583c6 0x10f43da417391ea 0x83c08642298f0e))) (q (q (w 0x1db44208843108e 0x3172086c8490f1e 0xa5414b863901fe 0x19ac24740ff81aa) (w 0xbb42f787511246 0x17342c68229054e 0x3fc5dd843917d6 0xf3c48a803d02ca)) (q (w 0x98c18840ff8bbe 0x8be6648be9015a 0x18842248ccb0ec1 0x1d6c57388d711b2) (w 0x78c07f822f19ae 0x172a07fc165007a 0x315a11bc7ed198e 0x20ec3e888471766))))) (q (q (q (q (w 0x134c11b80371066 0x168437086210ab2 0x210c23c83d1041e 0x21243b687af108a) (w 0x1f021f3c1e3006e 0x22fa1fbc76319a2 0x2934216c78519a2 0x10f43b943f787ee)) (q (w 0x248c24783d10ec2 0x11e417685ef0ea2 0xa9c5f5847d0452 0x16cc262840f188e) (w 0x17342c68cc716fe 0x8dc26983f70872 0xf9c07f84a503c6 0x1f3a1fbc165007a))) (q (q (w 0x1e1446288bf07a2 0x1fcc299417382e6 0xa5c4a9814d0bca 0x32c423c80d5052a) (w 0xfdc0b98bb718da 0x5941f380ff163e 0x332c6464173807a 0x235c46c86211376)) (q (w 0x8bc66b80e10eb6 0x5941f380ff02e6 0x10b201ec1e3007a 0x2f8a070c8bf17f6) (w 0x1f8207fcc9f02de 0xdc49785db149e 0x5ce0e0878e82cb 0x59606581650fa5)))) (q (q (q (w 0x160c5108417067d 0x163426589110ace 0x2d642df85bd09a6 0x1b9c36f862511b6) (w 0x297448a8481091a 0x32c4187829b0bb6 0x176401e82b508a2 0x17c408480668383)) (q (w 0x20e431e894301ce 0x1b743c788490f5e 0x123401b83790dce 0x2a9c009851d03be) (w 0x176c52e897f122a 0xacc157829b0382 0xf415a8cb1061e 0xdc5fe4067802a))) (q (q (w 0xad465885d9021a 0x59403381df807a 0x47c08d8cb1016a 0x2ec06a80cb051a) (w 0x19e01e82b5055e 0x5966588cdb154d 0x10dc22a84c71881 0x9141fd8b430532)) (q (w 0xad42ed81651296 0x5962ec8067007a 0x1a9422480371499 0x1e2435487d3125e) (w 0x5940ba8299048a 0xf415982b503c6 0x336c475416580ce 0x2454117c48d0db6)))))) (q (q (q (q (q (w 0xad465885d90bb6 0xd9c3df43e7807a 0xd9c44843f78f6e 0x1c041fb8a011172) (w 0xd9e36e89430db6 0xf4c26183391641 0x14742b28acd0ac6 0x11521fbc91506ce)) (q (w 0x2b342c383d30672 0xfdc28e82990aca 0x176418782b506ce 0x25c1fbc5db122a) (w 0x24542ec8015091a 0xabc15980130bb6 0xf9c01e830f14ba 0x2eca1fdc06702ca))) (q (q (w 0x4c1fd87b307ee 0xad415785db14ba 0x19c01e830f0566 0xfde1f38165002a) (w 0xfcc28e8c610ad1 0x31a45d387b306ce 0xacc2ec830f122a 0xf9c1fb85db00ce)) (q (w 0x211a033c03d056a 0x176c48a80670fca 0xf415a83e704d6 0x266435787ba80cf) (w 0xf9e00987fb002e 0x144486805903c1 0x189428e83e7028e 0x24543d986e706ce)))) (q (q (q (w 0x17640ef810d0bb6 0xc2c15982b5055e 0x19c0b2803d061e 0x7042c3838c80a3) (w 0xabc00580b5001e 0x3440b78299007a 0x1624266405980a2 0x278c1ab838d1916)) (q (w 0x5bc14c805903be 0x16602880d1007a 0x20dc66c89610c8d 0xd9a033ccd5006e) (w 0xfcc04b88dd15fe 0x2e5c21a84370872 0x31a448a81070f66 0x242ec80670bb6))) (q (q (w 0x28dc3de40678016 0x25e3c387c10f8a 0x19c0b98037079d 0xc3c02880d100b2) (w 0xf415982b50536 0x1ce44f48bbc80a3 0x1664758a1511ea 0x211c3d7858f0605)) (q (w 0xdc3c78849108a 0x2304534888e80cf 0x2d642388c50f8a 0x14414d8067079d) (w 0x4ea01ec03d056a 0x146065828d12ee 0xad422985e1085d 0x2f6c36587e0820f))))) (q (q (q (q (w 0x32e06580bb0d3e 0x109a086c0730f05 0x16fc12d84d315d6 0x236c36d89391862) (w 0x223a0b2c48d0dbe 0x594460887f0d96 0x26ac36582ac82cb 0x6640f581c197da)) (q (w 0xc44170814d040a 0x199c11c82f70526 0x46c05d848d0dce 0x178c48a81071962) (w 0x77e0f1803d0bba 0x1f741a686e5002d 0x2ec0ef89750cb6 0x123436d8939194a))) (q (q (w 0x78c2ee81071962 0xf45e385e3122a 0xd0c113859283bf 0xa5444f888510ea) (w 0x26445e381df0fb2 0x41c658848d0db6 0x178c48a81e30bba 0x6d436441df807a)) (q (w 0xa2409182e100fe 0x1fe15f8395189e 0x25d41a6837d008d 0x1fe252807e808f) (w 0x2f5c14c82dd0245 0x297405d807f02de 0xabc185830f02ca 0x1b6c47581df0536)))) (q (q (q (w 0x32940838cb1091a 0x78c2ee85e1094a 0x59601e85e3122a 0x90419e83ff08a9) (w 0x178c5e382950fb2 0x78613583ce83bf 0x41c0b280d503be 0x5960f1803d0bba)) (q (w 0x29b20efc5e30079 0x30fc4384367994e 0xd9c3b987b510f2 0x123436d89390382) (w 0x62606a81888383 0xb32165c0370595 0xdc16842cd806e 0xb2601b82c885a3))) (q (q (w 0x19221b3c0370c95 0xdc184438d806e 0xf9e01b86e88613 0x242a1d5c0150755) (w 0x225416143f7806e 0xfee20c8c248587 0x247212ac2b104a9 0x181c4e444178282)) (q (w 0x114627c8534885f 0x2342229c6091869 0x29744bf44c7822e 0x14ce19b8b38899b) (w 0x71a29ac1271675 0xdc31141c7824e 0x1626183893c8b07 0x142162c4ad0589))))))) (q (q (q (q (q (q (w 0xdc477405181a2 0x188e30588e68b27 0x1b1a31cc60d16c5 0xdc53c46478c0e) (w 0x192e183899e8c93 0x29a2357c2b50fd9 0xdc62746c7806e 0x1ba64c38a808dcb)) (q (w 0x3e229bc13f0a6d 0x181c50a40f9930e 0x137e52e84de8dff 0x12a395c883185d) (w 0x641d5404b806e 0x1e2601b895c8757 0x242318c6070c61 0xdcc2994091806e))) (q (q (w 0x1f3e30689de8a67 0x7023a3c6050e8d 0x17840ef83cf122a 0x17740838cb102ca) (w 0x70605d81e3007a 0x2fda0efc3c70771 0x2c408c47e5878e 0x1cc544868a8233)) (q (w 0x30c412d8c731682 0x5d231fc9150c7e 0x48c18883250446 0xa5c14a82dd05aa) (w 0x5d414d863e82eb 0x285424686db12be 0x7042f085e3122a 0x177408381651962)))) (q (q (q (w 0x5d20e0c1e3007a 0x5940e080d503c2 0x78c01e85dd020e 0x2f4c21e80ca820f) (w 0x21ea065c0d112ca 0x147c21741658d2e 0x2b5c3fd837d158e 0x34460d41759332)) (q (w 0x17c462283da8383 0x22aa0d6c1ad0bde 0x29620f0c8bd199a 0x23a231fc78307a2) (w 0x1354454468b87a2 0x18fc34589f10ab2 0x22ac02588b28c7f 0x218434bc7ef10f6))) (q (q (w 0x81431f88bb0f3e 0x236c0d682e30622 0x1b3c4c886211286 0x1b7436f872b1272) (w 0x3845fe86db0dc2 0x6b648a8cb1091a 0x2c2c0c789451625 0x6b411b8b310282)) (q (w 0x78c08385dd04e6 0x6b601e85e30bc2 0xbdc4a2816702e9 0x15620b3c5e105f2) (w 0x2a2445947ed95fa 0x1fb633587ed0efe 0xb84147812300d2 0x334c112850103a6))))) (q (q (q (q (w 0x250c0b38311040a 0x1b74395895f0c42 0x12345fe86db0dc2 0x17842ee84a51962) (w 0x1df20b3c5e3122a 0x33442aa81d38a3e 0x10b4370862102ca 0xf440e94165891a)) (q (w 0x1fce2ac855503a7 0x250c24781d30bd5 0x1fcc39087191246 0x2fac23e8a9d0b1a) (w 0x17842ee81650872 0xf42f18915020e 0x2c4c17b801282cb 0x32c0b2820514b6))) (q (q (w 0x178c48a80bb023e 0x17842528a731966 0x6b40b3823709a6 0x78c083803d0bba) (w 0x1fcc3f6888a82cb 0x199c4af862103de 0x10b437386db0dc2 0x11f20e9c069091a)) (q (w 0x296c10281d30f9e 0x48c14b87d9029a 0x32cc11b84d302ca 0x17742f084a502ce) (w 0x178c48a81e3020e 0xa520b2c1ad007a 0xf40b2811b05ba 0x1e0c3b283e282cb)))) (q (q (q (w 0x83c04b87810eee 0x1b84310868b0c7e 0x25e07086df11b6 0x25c45d86970f3d) (w 0x1b3c49c8cb117fa 0x212a04bc6db1322 0x38618a886516ce 0x1404146816f00fd)) (q (w 0x24e40a380e1012e 0x2ff436d872b008e 0x178c252891507ba 0xad41858cb10bc2) (w 0x59414d82b3055e 0xf413981e30bba 0x4c07f407f820e 0x257c54d82de812f))) (q (q (w 0x90433580690db6 0x38648680d5052a 0x38607085e30f65 0x4740828b8307f5) (w 0xa5412080e101aa 0xb7a070c0d5052e 0x38411b86e9098a 0xa5414b82390482)) (q (w 0xad41e740e181aa 0xf40f180e104d6 0x2e8203fc07f020e 0x1fa070c235005e) (w 0x1d8a01ec03d0bba 0x1b2203fc77508da 0xf4461540ff83ae 0x285447a890309ce)))))) (q (q (q (q (q (w 0x5962eb803c820f 0x196c563805f0185 0x1efa02fc0170fba 0x22220b3c7c31736) (w 0x11b4443888d1726 0xdc577416782ce 0x5be11789031976 0x236c0f785b90219)) (q (w 0x18043ac814d0cce 0x17f401b82930b1a 0x8bc2328cbb1952 0x8402f84d30aba) (w 0x17540b78ba90446 0xc441028cb102ca 0x2c8c3b6416f807a 0x174c0b741ad9086))) (q (q (w 0x135431c416f807a 0x211c3b6820f03a7 0x1f6a117c843107e 0x8de1178235806e) (w 0x1c1c64c80370185 0x26440254237846e 0x1adc36d89390d9e 0x211c3c788391976)) (q (w 0x20cc41f88450fa2 0x32c401b8841106e 0xf3428e81668097 0x23d465d8703077e) (w 0x9cc0258a151496 0x17542528a451962 0xbf417f8237061a 0xf40b28cb102de)))) (q (q (q (w 0x17e2ea805e82cf 0xbf4658816502ce 0x59e01e816f05fe 0x2f520b7c5d30079) (w 0x70c29084e109c6 0x83c62f86390e26 0x211c3b6878f0186 0x20cc42287d11076)) (q (w 0x8de01b88411086 0x8dc083c5d5020d 0x32ec2698054846f 0x15642385d50042) (w 0x17c1e6c5410ac9 0x15401b88f5077e 0xacc157830f046e 0xf40b781670536))) (q (q (w 0x2c4a02accb102ca 0x2dfc5ef818b0bea 0x45c15a81410e0e 0x52c582809680bf) (w 0xee428481ea812f 0x1b6c333895f00e6 0x6b448483d10dce 0x8d442088430eda)) (q (w 0x8145bf814d022e 0x1f2c04b82ff0622 0x261c0f1816500be 0x59e01e8055056a) (w 0xa9c01b8a0d0301 0xbfc188820502ce 0x2dfc3e5814d012e 0x15402f82b5130e))))) (q (q (q (q (w 0x17e0f1803d02ca 0x59617e80ad0f99 0x78c0b285d300bd 0x174401e8055022e) (w 0xdc0834055807a 0x17e01e85d7045e 0x41e00880a51531 0x6243ed4167849a)) (q (w 0xeac02f8b1f02ce 0x1542eb81650832 0x2f9a02fc1e3007a 0x31bc2368ad51252) (w 0x2ecc21983d90baa 0x35402f843918da 0x174401e80550bae 0xacc549405f807a))) (q (q (w 0x840b7cc690282 0x35402f85d10bae 0x10d20f5c03d00aa 0x32a435886d308fe) (w 0x2ea414b8b05012e 0x32942ea80d5052a 0x25e01084b30ba2 0x1ac421a8c63086d)) (q (w 0x25c15781670532 0x17440108b1f1792 0x78c02f85d703d6 0x10641d580d5007a) (w 0x2c083405f80aa 0x10641d585d7049a 0x59406a82b5052a 0x78c02f85d1022e)))) (q (q (q (w 0x20da01ec055007a 0x3dc3e34055993a 0x20e423787ae80bf 0x266c5098bfa812f) (w 0x25d421f87dc82cb 0xa6c157834d0266 0x5040c986ae8267 0x2d941a5888682cf)) (q (w 0x147c22941eb884e 0xb9c254849a845f 0x15e28f8057041a 0x7ea106c21b0705) (w 0xa4c14b82d3023e 0x5041c1816116fe 0xacc01e820d0622 0x5345b48626841b))) (q (q (w 0xc142c7851f092e 0x203c40b880d046f 0x204c4088049102a 0xb9e14782e085a7) (w 0x48a065c11b0195 0x7d4065829105b2 0xb9a065c1f3036e 0x80c0b48c510236)) (q (w 0x1f8461d86aa83eb 0x7d403d861f00fa 0x12c18780cb013e 0x32c448a8cd704e6) (w 0xcbc1208130813f 0x47403e806505c2 0x1960d781ff00f6 0x11e14d80470265)))))))) (q (q (q (q (q (q (q (w 0x11c032804b19ad 0x9cc04f87cd0622 0x245401e8383041a 0x147c42140479962) (w 0x12e0d688411092 0x2734458858f1159 0x27e6188c7307b6 0x16fc5fd858f04bd)) (q (w 0xf4436f862311b6 0x27c52b8a471212 0xdc2f1804a813f 0x11c1028cb10fb6) (w 0x178c0b9404b8622 0x1ce434540cb806e 0x4ce47588f50822 0x32e658829b0196))) (q (q (w 0x6b64238037191d 0x12c65880cb0bc6 0x5ac2804047808e 0x83425280470097) (w 0x1db2023c03d0706 0xdc421883f03a6 0x32c64d88368197 0x81466a81d3806e)) (q (w 0x328447a41f58622 0x22f43c1803707a2 0x17840fa884710fe 0xa6c2ef809e83eb) (w 0x11c0fa8cb119aa 0x11c65885e1035a 0xc3c08f8baa813f 0x140428c897303fa)))) (q (q (q (w 0xe0c023809f02d6 0x97a023c20d007a 0x29d204fc99b02ca 0x2b1c1be87fb07e2) (w 0x32c417182f705f2 0x1db462b87ae835b 0x210c41d88330fa2 0x29d401b8849108a)) (q (w 0x127a0d6ccb1035a 0x22dc3e28cd70a3e 0x32c40d688c5117a 0xfc461b41ad85c6) (w 0x1fec56b84790876 0xbe456387dd06fa 0xfc20fac2e305ee 0x1ebc21d825f8b1e))) (q (q (w 0x7d441b8849108a 0x7d666a82e3006e 0x7d4423803715cd 0x25120d6c1ad0bc2) (w 0x6b40fac16b05ea 0xc2c106803d0706 0x25dc0634047808e 0xaa418141ad82d6)) (q (w 0x20243e4858f0c2e 0x83617782f11026 0x7fc144811d05c1 0x297460881d703fa) (w 0x255410f82af099a 0xc241064291859e 0x1eac2c78c830092 0xa4440988170f16))))) (q (q (q (q (w 0x32c4148881504e6 0x162154c03d008e 0x87c14d8cb100ce 0x11c154815912aa) (w 0x8345954067807a 0x204c40b878b0f56 0x25544f389188553 0x12418482a885b3)) (q (w 0x1b7c4a188db05b2 0xaa6139848d0dba 0xabc0fe81af1821 0x20544aa816b043e) (w 0x245415442d99146 0x17842f184a505b2 0x19c01e8cb1059e 0x2e1c4d942a9808e))) (q (q (w 0x5ac10f81fd0402 0xf403382a902b2 0x97c3d54067808e 0x97e4098049102e) (w 0x260c0fe811f0081 0xc2c52e821502c2 0x97c40a4041861a 0x11c01e8cb10082)) (q (w 0x1332020c06705c6 0x127c3d7425f8676 0x2d84154c0371092 0xc3417184cd0a3a) (w 0xc2c02089c31962 0x5640fa804700ce 0x19c185803d0082 0x32c2ed8bba8083)))) (q (q (q (w 0x81402085dd1962 0x1e0c01b8bac808f 0x32c402388bd108e 0xa4a023c0410bba) (w 0x11c025816b0b0a 0x17740ac830f0436 0x23d2023c03d0082 0x147c5a8406791ee)) (q (w 0xdc42088431092 0x210c41f805509aa 0x17742ec8037108e 0x32c45fe41f58082) (w 0x14414c41f583ea 0x6fc159804b0b0a 0x25dc0fe827d018e 0x176402381f502d6))) (q (q (w 0x10401e85dd02b2 0x28042ed8424808f 0x270c5ce825e80a3 0x1db20fac21f12aa) (w 0x21043d78839187e 0x162167c069006e 0x7fc10f82cf1962 0xacc60884cd03ae)) (q (w 0x29740fa829b055e 0x63c0c34059843e 0xb66610825f059f 0x17740ac85db00b1) (w 0x10402385d9007a 0x7043fb8c2c80b3 0x25dc13e81bf0383 0x56410f816b03fa)))))) (q (q (q (q (q (w 0x176401e80590bba 0x562020c041008e 0x11e2ec85dd03ea 0x1bbc02cca970525) (w 0x13fc0fac717044e 0x163c24b851f0aaa 0x2034409880f09aa 0x20440248815102e)) (q (w 0xb9e102830f007a 0x9ac169ca8f05a5 0x104173803d0092 0xc0e2ee85e105eb) (w 0x20c0b4807b07f5 0x6241358241052e 0x20e20c83ab01aa 0xa5c11c816102e9))) (q (q (w 0x5d2182c3a3052a 0xacc187830b00ca 0x1d2406a8305055e 0xc0c020808311d6) (w 0x26641178ad680cb 0x85c10d82050586 0x16ec26a86fc8107 0x1920bacad706fa)) (q (w 0xb4a032c5e10bba 0x20a117c2e7007a 0x30c4a38ad7150a 0x20e10b821b03c6) (w 0x147c27f81f508a5 0x20fc2c7849709aa 0x212442288431082 0x235c03341f5806e)))) (q (q (q (w 0x19c26a87f280cf 0x202033c8eb0e2e 0x230c45c88b117f6 0x35458e814d00ce) (w 0x104113823b03c2 0x292c4d48083040a 0x19e03287590de6 0x19c11dc0d50529)) (q (w 0x10410281f5045e 0xdc416406780ca 0x22f442388b70f06 0x1941028067118a) (w 0x210411b883e80cf 0x7d601b88451086 0xa3c0548abf097d 0x98c5bf824d029a))) (q (q (w 0x1bcc26a823b045f 0x8de17181f50eb2 0xa4c200814d1431 0x125c113822d167a) (w 0x1d2c2f685250a4e 0xf6c45981e11086 0x8dc45d87ef10c2 0x1d244d486f317de)) (q (w 0x7d44758a4b0eb2 0x8bc02c41e185c6 0x125c01b87590de6 0x22e44588bfb1092) (w 0x24c202cc8c3117e 0x53425e84d909ae 0x16541cf819f182a 0x17b42f8850f0b2e))))) (q (q (q (q (w 0x125c3a486f51376 0x22dc4ee805d0a3e 0x228445e88af108e 0x78446087f510d2) (w 0x19418882e300b2 0x14d202cc0670082 0x143c229817d009a 0x1c0431084bd0a1a)) (q (w 0x1ce43a082530dde 0x1cf40e18b4d0cfa 0x163c26a851f092e 0x20ec420883f0186) (w 0xdc42488451086 0x163c22487a0809b 0x23ac39c85bb0266 0x125c3f48a6a80cf))) (q (q (w 0x135403388c31172 0x10e43ac86f30082 0xbd40f1804d0266 0xa6c03282af0566) (w 0x4cc46b88d900b2 0x19417a81e3009a 0x16415982af0536 0x10242cb8930809b)) (q (w 0xbb450085ed073e 0x1fd426c84d70f8a 0x125c28f88a110d2 0x26ec4ee87490386) (w 0xec43d4406780ba 0x1bd44dd850d00ce 0xdc02e851f092e 0x22bc42388b7069a)))) (q (q (q (w 0x13446088c5117a 0x19402c82af0566 0x16601e8158809b 0xdc3c784490551) (w 0x147c041831105c6 0x16401b88491082 0x8f40c4406780ca 0x19e020804d00ce)) (q (w 0x176c171891513d5 0x147c22982050622 0x4ce11e823a8107 0x23244528bb70795) (w 0x15ac26a87590de6 0x1e742248a4c8313 0x1d240c480830f7e 0x13403388eb0e2e))) (q (q (w 0x15c1758be080cf 0x4cc16140578346 0x15ac10280570092 0x221a02bc0370fce) (w 0xb8c4f585db08d6 0x26ec3a480570622 0x17430088eb0c42 0x22c441f88a9006e)) (q (w 0x134032804100ce 0x11bc2ed888680af 0x236452640679402 0x1f044218037117e) (w 0x5ca02bc06500ae 0x19402b80838536 0x24545008c6c8267 0x32b43a485db0a3e))))))) (q (q (q (q (q (q (w 0x134099803711d6 0x32b2099c0570536 0x21043ce80370892 0x15c14d80650266) (w 0xdc5db8cac8267 0xa6c03281331092 0x19c3de405780ae 0xdc28f88eb0e92)) (q (w 0x15c458883f1152 0x192202bc04d00ca 0x222c23780f714be 0x22cc45f82ed0bb6) (w 0x292c36888eb0e92 0x15c42187c1006e 0x1f1202bc04d00ca 0xdc475874900a2))) (q (q (w 0x22f445b851f108e 0x1940268057118a 0xf445af89ce809b 0xfc2028c2050eda) (w 0xc44171874b1766 0x11e42ef883900a2 0x13426a88450b1e 0x19441f88430f5e)) (q (w 0x31cc323877480a3 0xdc27383d105da 0x1342ef8915091e 0x14401b88eb0db6) (w 0x1f0423c874a80af 0x22ec3e0806785da 0x1764028803700ae 0x245458c4051809a)))) (q (q (q (w 0x23ac36d85df0f0a 0x1444248037117e 0x20a028c04d00ca 0x221a02bc05100ca) (w 0x25e445687bd125a 0x10cc21a83d90682 0x7f42ef814d051a 0x5d401e81590366)) (q (w 0x23ac37a84390e72 0x15c01b805d013e 0xabc14d804d0082 0x14418780650566) (w 0x1f0401b806680af 0x19402b88bb1086 0xdc5db816480af 0x15c45f88491186))) (q (q (w 0x1764028829b00ca 0x5041c54051809a 0x1342ef80b480af 0x23ac3a486010c4a) (w 0x211c01b8a4b0da2 0x1342ec805100ca 0x14601e8382809b 0x31a02ec03d102d)) (q (w 0x12c4bb82b319a6 0x1784252805102d6 0x19e02c8065809a 0x256a041c2b30e0d) (w 0x129428c81fd061e 0x104033816b0096 0x19602680650106 0x194033c5dd00b1))))) (q (q (q (q (w 0x161410d8500813f 0x5ac4bb8293018e 0x161406b8298816b 0xacc187804b04fa) (w 0x19404f816b016a 0x31a026c04d0082 0x2052032c2b30436 0x834641409f807a)) (q (w 0x1e2c184858f0892 0xf402487ab1026 0x19c04f805d04e6 0xacc10a829080bb) (w 0x87c52e83ab0ffe 0x10420c804d00ba 0x244448983d280cf 0x87c06a816f0ace))) (q (q (w 0x19c020804d00ba 0x15e159805680cf 0xcfc1f98ae50b15 0x254c63485671226) (w 0x150c356828d0512 0x128416c82b30a62 0x19c2ec85dd008e 0x87c52e81e30082)) (q (w 0xe42023c04d00ba 0x6bc0d981c101aa 0x19406382af1822 0x5ac0fe897704fa) (w 0x17410f8a5d008e 0x175c020c041009a 0x211a026c059008f 0x185a02ec03703a6)))) (q (q (q (w 0x1db410882130582 0x20ec3e8883f0f1e 0xc2402e88471086 0x9cc65887db006e) (w 0x176023804d03c6 0x19c2033c2050195 0x20fc06182db0536 0x19c327878f108e)) (q (w 0x15c0208037108e 0x19e577804d008e 0x11c03382351085 0x2aca033c0410ba2) (w 0x10d43d0879d0682 0x112421c84d501aa 0x235c01b87590de6 0x174c03384490f1e))) (q (q (w 0x27e023804100ba 0x2a3439884770655 0xf4422184471612 0x1e0c3e287a307b2) (w 0x21a421c80d50866 0xdc52589a91142 0x230445b8847092e 0x11c2f3809f115e)) (q (w 0x19c020805d0ba6 0x27e2e8804080bb 0x11b451f89291575 0x27c02e40b581ee) (w 0x20202ec06711b2 0x15c6084067829a 0x310c52e864f0ba2 0x11c02e804d043e)))))) (q (q (q (q (q (w 0x15c02540478082 0x1342e885d7094a 0x12e02080470ba6 0xa640548c5908a9) (w 0xbc09d8359019e 0x134413e8201079a 0x5ac3278c1112ee 0x12cc277804d043e)) (q (w 0x17440108ca5094a 0x10402385d30096 0x1fac42e8ab08083 0x11ac57a8630808f) (w 0x1361e285168097 0x17608080fd0d49 0x223a04fc5d5111d 0x103438440c38bc6))) (q (q (w 0x31e5d383ff066a 0x32e10e816103f9 0x1db2067c11f0391 0x2a453740d7878e) (w 0x29e0538ba68267 0x13420b2c5d51189 0x2c070416f894a 0xc8418e843081c3)) (q (w 0x5d61b8835a82e7 0x62607580b30d45 0x11a029c05300c5 0x429440478a3e) (w 0x18e0668b4a8003 0x32420e0c0b101cd 0x72607380e90162 0x31920e9c4ed15f1)))) (q (q (q (w 0x184427684cb0316 0x7d611589a283c3 0x2242106c5e31079 0x2242115c8b91576) (w 0x1644444405f80be 0xbc0158434845b 0x194c1518784805f 0x8d60ab8662845f)) (q (w 0x295211bc3a70759 0x1fc4501423b89f2 0xa26039801a849b 0xd32146c3c51115) (w 0x182c4e242918c16 0xa66305888e8527 0xa8e5e584f9071d 0xaa63bd81570ed5))) (q (q (w 0x1852157c13f09e1 0x116455d804300e2 0x1b6c4af86cf0772 0xace1c283c7091e) (w 0x19fa160c3c51165 0xe1416042c382c6 0x1d4a160c3bd0776 0x23cc5f342d38872)) (q (w 0x6460c8819a85b3 0xb9e1c286d908b1 0x444276854111c5 0xac62642f5922e) (w 0x22ec08b88c28607 0x122182c60d0c0e 0xc86034807303fe 0x2b1219dc4f9141d))))) (q (q (q (q (w 0x2df419d434d8572 0x45c0a084f90576 0xdc653086f686b3 0x1221c5c23d1865) (w 0xc740e94391843e 0x55c32541d3919a 0xe9e07b8582863b 0xeae1c78b7314c5)) (q (w 0x1f2a1d6c02d02ed 0x32fc54e8a6304ce 0xae460843b1856a 0x2b2c0ff43cb8576) (w 0x175c44043cd83fa 0xae01580e0879f 0x38622184470d45 0xeea1edca9b099d))) (q (q (w 0xec21eec1ef0b6e 0x173211dc23b0546 0x123a1d8c2b1196a 0x13f21f1c3c108d2) (w 0x32d408843f19792 0x76c51643f38562 0x14ec48b41db952a 0x10062eb88c287f7)) (q (w 0x2302204c1a30b25 0x77a182c60b060a 0x10461e3848f12c2 0x24fc34944258bfe) (w 0x5b4628442d97ee 0x114e6148122887f 0x285a22ac0b90155 0x1a45c7447f87ca)))) (q (q (q (w 0x12a61f2845e8937 0x36009800d04c9 0xfac22f42659986 0x55c11886d688bf) (w 0x13b419144bd8bfe 0x13360b9884c898b 0x20fa1fecc8907f9 0xc8c53b44d58bae)) (q (w 0x6a278c4ed09df 0x129227fc0150032 0x13e44b68a71168a 0x10a61f284288a13) (w 0x14a6093812b0a25 0x7f2298c5e110f1 0x21f2261c55f0986 0x18141e745358bba))) (q (q (w 0x11ac2464543804e 0x160e1c281de8abf 0x2c42134c26916f1 0xbe43ee45858572) (w 0xae4188459185ee 0x18144758a508b6f 0xeb40fe45b98a3e 0x175c01343ad83fe)) (q (w 0x18562f188708beb 0x23ac36d8773139e 0x9c30685f51102 0x2a4125461f8e9a) (w 0x188e2f080268153 0x2c62313c46d08b9 0x220423c89f10906 0x1ed443c82050bae))))))))) (q (q (q (q (q (q (q (q (w 0x27d2241c77307a2 0x1f740d785c915f2 0x163443f85050572 0x154c2178ac909a6) (w 0x1b8436e86211286 0x213428f84791632 0x187c18883d10a86 0x129443c83cf004e)) (q (w 0x150c24187730f6a 0x2c62217c0270ad6 0x276423c87511246 0x1dcc21782fb1102) (w 0x21e401385430f6a 0x9c2f080270a6a 0x134c4908566885f 0x13b442687108907))) (q (q (w 0x2cbc55a453590fe 0x150e43f884d0b8a 0x14d42a18af9131d 0x21fc27685f5109a) (w 0x21ea29ac42f10f6 0x2f022a1c42f043e 0xa6c2dd87431246 0x180c2da859112aa)) (q (w 0x10bc43d80271102 0x21ec4268b9f0906 0x178c438821f085e 0x120e013842f10f6) (w 0x1d0c47589230d6d 0x16ec3ca846f0e72 0x21c44aa829b0f6a 0x134c30185e305ae)))) (q (q (q (w 0x120c0d785431842 0x9c29a825b0c46 0x17d4440842f10f6 0x63c61183108907) (w 0x6bc12f8c21032a 0x14d610f85b50372 0xf3409f85e11841 0x14d42a1c21f075a)) (q (w 0x17d4217887b004e 0x178463245358906 0xf2c2c883108c3f 0x21d40dc81af18ca) (w 0x14d443f8543043e 0x17d4217887b004e 0x120e01386690906 0x129229ac69113c9))) (q (q (w 0x2dec4c745438c46 0xe1429845f58222 0x1cc1dc85e310e2 0xefc48286bb0ee6) (w 0x120c402874d004e 0x81415681ec8a63 0x18e64c4887e855b 0x1644188829b0572)) (q (w 0x96c4d845918fba 0x13e40ca887f0622 0x157444084d30b22 0xfac30a425b8a3a) (w 0x1844119887f136e 0x53c0aa8877033a 0x1cc12881ef0b12 0x88c15687730fba))))) (q (q (q (q (w 0x21cc01382050442 0x10bc43d881f1096 0x1804333854310fa 0x20143a687590e4e) (w 0x25bc31c419d8906 0x21c41c2850d092e 0x96c52d829b0bc6 0x159c2b284d30a3a)) (q (w 0x10bc43d8881033a 0x1ce443c853110fa 0x1d6c4dd88eb0e92 0x9c241874d0c46) (w 0xf3a0cec0270bae 0x1774013819d0c0e 0x272c6014027804e 0x8ce2358a8c833b))) (q (q (w 0x20c212dc6b90d89 0x25045b242ad822e 0x299a1e7c43d0922 0x3dc313442f8c0e) (w 0x80c4e981768907 0x150e51386c48a63 0x108a2aec58f0ead 0xbc430b44239462)) (q (w 0x2adc22d458985de 0xb161cb82c48b23 0x2aba30ac75f0a25 0x8c42c946238dea) (w 0x1d8415287828b27 0x211406283ce8c4f 0x217231cc8390f1e 0x18fe18b831b0a1a)))) (q (q (q (w 0x504323c37709f9 0x2a7a324ccc90b96 0x239427e833506ee 0x1c7a325c2390486) (w 0x8e406581fd0432 0x1c6c5928aa48197 0x89c2f185d70fc2 0x90c34f828b0176)) (q (w 0x125c12081310662 0x4c414789770d3a 0x2f6c12182410d3e 0x4c42f086aa8263) (w 0x131c1c741318482 0xcc621e87608483 0x15621c7c34b0851 0x344098442991fe))) (q (q (w 0x32e0db80ca81a3 0x902098cbf51111 0x32c11c82430bea 0x344147828b130e) (w 0xe5432540cb8bae 0x24147828b0bae 0x90606880d50196 0xa2c0b382d50621)) (q (w 0x175c12184a50482 0x103c1ff41678bc2 0x7ec0c9864a8483 0x90c472807b12e6) (w 0x32c147828b0472 0x1732065c0d1036e 0x2392068cb550482 0x3e2120c2b709f2)))))) (q (q (q (q (q (w 0xadc12082970fb2 0x59c11c82430e3e 0x90610f8a5c8473 0x20da121c3c508f9) (w 0x23d401b88431466 0xad45df89d68517 0x6445bf42b78b6a 0xf241dd41918316)) (q (w 0x11f61588b0087ff 0xe540048bd71879 0x262c227455982d6 0x17d6088898f0826) (w 0xd7e1af83630aa5 0x8540d783cb0621 0x26405b464b83fe 0xbf45b68271082a))) (q (q (w 0xddc53f40998b5a 0x8f45508585192e 0x198e64a80408cb7 0xa5a334c60b0f05) (w 0xad40b3cc9702ce 0x19fe27c85668cfb 0x240207fc4b501fd 0x181c2af468b860e)) (q (w 0x1a4601b8b888abf 0x24d2025c6070095 0xc8c57c469382e6 0x5ce0b98cbc8d2f) (w 0x2482151ccbf0545 0x52c00643238646 0x52e65f823a801b 0x293211dc60517fd)))) (q (q (q (w 0x182c0ce46058c0e 0x7463f881d0833b 0x204cc2b90131 0x131c1d540018006) (w 0xeae24980268007 0x32b20dcc1b903fd 0xc1c11a44938c12 0xbd60a282f4846b)) (q (w 0x73a263c6030ab9 0x183457741cf8562 0x600280008563 0x137a001c2b50005) (w 0x15fc218400589da 0x9f4067805a8abb 0x15040b585590bfa 0x87c378405b9886))) (q (q (w 0x198c2fb8041130a 0x1b4424187c4819f 0x77c3c145418d6a 0x4342acc3850c16) (w 0x15061c2860b0a82 0x2d4c327805b1821 0x12402b821f019e 0x2cdc423886b0a82)) (q (w 0x1294259860b111e 0x181c4c285d30042 0x175c2ea85ff0c1a 0x10602086630ba2) (w 0x16e10283f712d5 0x642067c6d908b9 0x6460a08041056a 0xad427a85a50105))))) (q (q (q (q (w 0xadc02040838082 0x20e0418190856f 0x13420c8c5d716d5 0x174402b457f970e) (w 0x17442bf89728b4b 0x73c2b88af711f6 0x169456b85ad16da 0xad4039804905b6)) (q (w 0x1dfc2eb80690082 0x169415b45718bfe 0x15fe02082b505b6 0x3dc1c2866b019d) (w 0x175459b888b1206 0x179c02085b50ba6 0x175c30688430ae2 0x18343e0457196d6))) (q (q (w 0x5ba2b8c5710b4b 0x2db40e7823d11f6 0xad414b8c970282 0x194442041418082) (w 0x134428c89b882df 0xbdc15b423d8606 0xc0e0208c931626 0x73c15b82db0f95)) (q (w 0x10415a819b0106 0xadc2e981408337 0x1620a0c2db02d6 0x10415a8c850ae2) (w 0xad43278c850afe 0xad40a041cf8082 0x73c0cd80830082 0x1662eb857100b2)))) (q (q (q (w 0x20e02c857100a1 0x2e8c19280330479 0x1da45d5867d12ee 0x50602082b502d6) (w 0xaac4c086490761 0x16d45df85d918fe 0x19f4041814100b2 0xc9464b82970142)) (q (w 0x172a0cdc041056a 0x15c13383b10c8e 0x50402c82b51992 0x10433e8c970106) (w 0x73e6078b1280af 0x2efc192819b1816 0x196c33e82b50b6a 0x104041814100ae))) (q (q (w 0x10433e81ce8337 0x8f610b8c76839f 0x327c11e811f039d 0x15c32d819b0bb2) (w 0xad464b82970142 0x15e04181410082 0x1ba42be811f0529 0x1640fb8b1304de)) (q (w 0x50415a805717be 0x2c520cdc0410106 0x274458941cf8a3e 0x10432d82b7042e) (w 0x20c0a0805702c2 0x10e40e8419b8336 0x6c196851f1646 0x4b449786a10d56))))))) (q (q (q (q (q (q (w 0x16bc188820512c6 0x1640cd86e904de 0x1040a082b517be 0x66e041805702d2) (w 0x259434e843d0515 0x19ac58280d517b6 0x3e40a282950176 0x66c2f085d91992)) (q (w 0x50402b816102d2 0xad42da8bbf0106 0x15e02c85710082 0x18641f580f108b5) (w 0x20e44af86cf121e 0x1f44419876d108a 0xdc1b386db0f5e 0xf43358a8d091e))) (q (q (w 0x15c01f857104e6 0x10ba07cc059122a 0x22c441f88f7006e 0x3e602c80f90f7a) (w 0xa5c5d3858117bd 0x10415a80d5052a 0x20fa0a0c0570012 0x20dc15388410a86)) (q (w 0x2a3401b85d91072 0x3e40a089150cd6 0xa2a07cc0590ae2 0x8a20b4c83f054e) (w 0x66e47a8beb085e 0x253c05d8169006e 0x15c401e866b0706 0x50402b810300b2)))) (q (q (q (w 0xc3418140f981f2 0x6dc065816105c2 0xad40b3805912a2 0x32e02b81010082) (w 0x32c66385dd0dd1 0xad407c816717be 0x1292065c0590082 0xec447d84d1140a)) (q (w 0x19410b8c0d0716 0x325c14b8083035a 0x10415a85b5177e 0x32c02b8011002a) (w 0x15c0b5805080af 0x1462b880590196 0x23c42a487450ad1 0x45c15a833306ea))) (q (q (w 0x255202bc04100a2 0x16d45df821f08c6 0x10415a816700a2 0x15c209815080b3) (w 0x1641518b070b96 0xc42f08239052a 0x16d45df816704b2 0x1440208117056a)) (q (w 0x15e03987848063 0xa5453180d50be9 0x16602082b500a2 0x2cdc0ec85d90005) (w 0x89c13186910602 0x152c2da89c300b2 0x212458982e303c6 0x45c15a80570062))))) (q (q (q (q (w 0x12001c04100a2 0x181c01e400583b2 0xe0a6800300b3 0x32fc23e88fb017d) (w 0xad414a874508a2 0x88411182b70082 0x2044b3406580a2 0xe2c12a830509a6)) (q (w 0x16d445c8065051e 0x1bcc0f1854b056a 0x16402b81ef0cc2 0x45c1108223056e) (w 0x534102804100a2 0x1f1a032c03d0bfe 0xc14448835515aa 0xd9403285d90bbe))) (q (q (w 0x22c0ef83bb003a 0x199436886330d76 0x1e1432981ef0cbe 0x1fe4452884900ae) (w 0x81401e80590bfe 0x10408b814d0006 0x2202001c03100a2 0x22c402b842d01aa)) (q (w 0x224408884390ca6 0x177c4c0814b060a 0xa5c05081e30bb2 0xf40018c97056a) (w 0x14408b803100b2 0x3314440401d8082 0x1e1433280d50d76 0xfcc02b805b1162)))) (q (q (q (w 0x152c60a8b7f0622 0x22e442482b5052e 0x104028811700b2 0x884111838a807b) (w 0x14402082b50b6a 0x220460e83ba80b7 0x249406a86530bea 0xb8c02b80910d0a)) (q (w 0x22e401e805b1626 0x45c02c8849003a 0x325c113803100a2 0x10415a8003052e) (w 0x15944fd851a8007 0xadc27b853b0366 0x128c1ac811711ca 0x14410f81ad0bb2))) (q (q (w 0xad4018800302b2 0x914635401d8082 0x2fda01ec12d0266 0x159202cc34b12d2) (w 0xce462c8b950a92 0x13dc54e80d5089e 0x2aac134826f052a 0x2efc0ff89d10d92)) (q (w 0x87c4e189550b6a 0x45c018800302b2 0x16e0288041056a 0xf4c19782370079) (w 0x7742b28acd13f6 0xa5c55582b7003a 0x47c08e807b052a 0x25544e1805b064a)))))) (q (q (q (q (q (w 0xc40018159043e 0x1040288117056a 0x1626280048007 0x10f45f5846b0f2d) (w 0x7620c8491091e 0xaba018c8f31781 0x224201ec1710316 0x1463038041995e)) (q (w 0x16e45f8041180d 0x19c2032c0230c1d 0x95c18f4083854a 0x32e0018026817f) (w 0x19fa06ac0690779 0xf0c48340f9843a 0x93a096c48d0922 0x1cc06740a18142))) (q (q (w 0x50628f8c048267 0x2b6a0a5c3930655 0xc3d641518a16 0x56c2604161854a) (w 0x2c4d2415b86a2 0x285433688f482cf 0x5860b0878682d3 0x1e0c03b83911459)) (q (w 0x110c22486d51292 0x24141df83c10786 0x1ddc3b78a8d142a 0x6a203bc7610eca) (w 0x3d407881c503ca 0x2aec28889f10046 0x1b3c38086210a2e 0x28fc36d86e112be)))) (q (q (q (w 0x1dbc3bf866b0a3e 0xfba0b8c38508f2 0x1bec0788a87092e 0x1b5437a864d1576) (w 0xed4221843d0892 0x24143ad83c10786 0x1dec5468a151436 0x1dbc0b8854b00ee)) (q (w 0x11e430382bf0eee 0x2cba03bc761070a 0x233c1de41a98ad6 0x10e421e86bb0ee6) (w 0x1db403b8a15120a 0x181c22c848307b2 0x1cdc3b0838508f2 0x257c40e40778c0e))) (q (q (w 0x28fc05a86db02e2 0x5c623c877f0cd6 0x145c011862d00f1 0x3c436d895f0772) (w 0xe14604848f01ea 0x15b42ee878080f3 0x250c22c850d0bd6 0x1b6c36e86cf0e02)) (q (w 0x9ac4aa41ad870a 0x10f410a8773038b 0x6b45e0848d01f2 0x1e41df85650a3a) (w 0x31243b6821f0ec2 0x1dac03b8037060e 0x1d943b787790006 0x5c423c86070bce))))) (q (q (q (q (w 0x68403a823480ef 0x245c1d48a2c80eb 0x3e62d88b4e80f3 0x5c64208497107d) (w 0x287a0d0c1a30d15 0x62c30841ad868a 0xd4a0c5cbe5122e 0x8c02183e507d6)) (q (w 0x20741db8abb08b2 0x7461c2895f0d9e 0x23d20f2c03709a9 0x181c59b4235878e) (w 0x2dc413e42398c16 0x7540df84df0012 0x255410f8c65075a 0x1b0c56189e4847b))) (q (q (w 0x116404a861b0d4e 0x65428042459472 0x153c26341958996 0x95647586db0912) (w 0xbac001897b0f59 0x9663d387b90f5e 0xfb2145ca130f89 0x1eb44db82810126)) (q (w 0x72c30e800304a6 0x2bc424c85b90e8e 0x18043ac867b0e4e 0x1ce42dd854709c6) (w 0x252437586bd11d6 0x1114242890711aa 0x11d40b0828b0876 0x1e9c3dc8c4b08e2)))) (q (q (q (w 0x163c2f386090f62 0x94c26e41618f8a 0x16ec2a384e315c6 0x72e296858f0c12) (w 0x95c12c82bf05e5 0x1a8c34d868d0396 0x131c393852d0a56 0x1e9c3dc87590e96)) (q (w 0x163c11d86090f62 0x110422288eb0e72 0x72e0b087c50c12 0x72c475825516ad) (w 0x1f142c7860902c2 0x72e2c6863082c3 0xcfc1b6855d15b9 0x25b419f84f30eaa))) (q (q (w 0x1e4596877114f6 0x94e27684c514ba 0x9561d0837f17c9 0x2f5c59a894f0275) (w 0x219c1ca4259823a 0x13441018033036e 0x80e0db85308067 0x1364351859d026d)) (q (w 0x1c540ac428b89ae 0x2cc2ca840a851f 0xd540788a1f0886 0xf1c48783451546) (w 0x1cc2f08312852b 0x123c36d895f060e 0x115c48a8c49078e 0xc14785e70bfe)))))))) (q (q (q (q (q (q (w 0x2fc4292866e8547 0x16f42cd8a1d0f26 0x17ba155c5ff054a 0x1e4c20182a1017e) (w 0x205459683930d46 0x10c405d84390556 0xf6430c861b0246 0x3c40348341068a)) (q (w 0x145c22c80ed01ea 0x203c1c28abb103a 0x18f4370890f0bc2 0x1b6c367895f0dce) (w 0x200c14786dd1286 0x1f2440088091016 0xa8c3fe878b0f56 0xf1c24786df11b6))) (q (q (w 0x17fc22b89151892 0x2ec205fc5e70006 0x48c2b580d3094a 0x1a40388341048a) (w 0x207428b80ed01ea 0x257c40783851576 0x1f2440086db0d9e 0x31241e3848f0f56)) (q (w 0x179c2ff8457122a 0xc01380bf101a 0xc14785e10546 0x2fc34a8a3c817f) (w 0xa3c15187fd0f16 0x115c48a8c49078e 0x29b205fc0030bce 0x1e3c122c43d018a)))) (q (q (q (w 0xdc40c884507ca 0x852151c46b0006 0x178415142af861a 0x1c8c3c742a38bb2) (w 0x163c06b80031032 0x35e01b8845108e 0xad603481f707b5 0x14c6048379075d)) (q (w 0x9d42b9405381da 0x132401f84950f26 0x33406988fb027a 0xad402981230176) (w 0x134c2e78439165a 0xf543e78a070a56 0x255410282171086 0x17ac171851d0622))) (q (q (w 0x9ac22b84810bde 0x20d441e88331076 0x105c42280031032 0x18f43c780bf01ae) (w 0x1b6c4c8895f0dce 0xf1c24786dd1286 0x11ac01b85e70eda 0x3d408a403f8bfe)) (q (w 0x2fcc53e83470c32 0x84c2f481371562 0x134c5fc89db0422 0x165408885cb1086) (w 0x188401f858d0b2e 0x123c37386e10c8a 0x17fc3b6878f078e 0x2114419883b04d6))))) (q (q (q (q (w 0x176423580d7006e 0xa8c01385e1107e 0x1f4201fc003006e 0xfe01b803f0bc2) (w 0xfc01b85e10f5d 0x34c0ae8122807f 0x14c40dd87d280a7 0xc01b853d00a6)) (q (w 0x2c053812281af 0xa543c740a7819a 0x1b744af86cf0776 0x17fc208848f0db6) (w 0xdc41d87d108d6 0x59c42287af078e 0x33405380690eda 0x2fc01b845701ae))) (q (q (w 0x2a0a053c03f0972 0xdc3c782a7018a 0x206423583c70bfe 0x29c013834b006e) (w 0xdc3b68003007e 0x1acc5fc403f8bc2 0x7540ec83cc814f 0x1ebc1e3807681af)) (q (w 0x210c276883f0a86 0x21042ff84d30ece 0x11ac0018027007e 0x5761358037054e) (w 0x158c0eb849b18a9 0x28aa0b3c2170006 0x1b6c41f8701171a 0x2a0c24485430682)))) (q (q (q (w 0x5740b38843078a 0x281c062846b054e 0x9ac15c80270f1e 0x206405f85ff0576) (w 0xfc42083850006 0x246c2d0415d806e 0x25c188807705c6 0x17fc22b82170f5e)) (q (w 0x210428f815d017e 0x14120b3c037007e 0x6ee0018a070602 0x168214ac2690621) (w 0x27c403b87211246 0x21041e28295040a 0x59c0dd87af007e 0xdc2f380bf02ba))) (q (q (w 0x59e01b8457012e 0x210c10f8adf12a9 0x2fc01b85e702ce 0x8f20b3c15d007e) (w 0x276a0ddc00309da 0x6ec421851f012e 0x115c0ae816709a6 0x210441a80bf0bce)) (q (w 0x127a0aec037007e 0xc4417187af1766 0x147c0ae8167806e 0x6ee01b803f1082) (w 0x1c8449180970b41 0x8143b683c913e2 0xfc42084570376 0x134c09041bb806e)))))) (q (q (q (w 0x1e3c2b18295854a 0x87c0b3876d0a3a 0x206405f81bb1086 0xdc0ae88470006) (w 0x1db44918ae082cf 0x134c2df8743012e 0xa6c2f3821f1842 0x73402181c68377)) (q (w 0x315424f82110426 0x1db459185a1184e 0x1f440f187af012e 0x1c34420851f1076) (w 0x17e41eb82bd04a2 0x17fc4c681bb1086 0x31402a829b08ae 0x9ac01388190f1e))) (w 0x2fc01f8037108e 0x1560b3815d0006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,183),(2,76171514199764861837574320),(3,14794586003383372562438),(6,8412526041763293757582),(9,1026919682631073931),(11,981883686357368922),(13,80273610948624),(14,12987642854852979777616),(16,16980517096),(19,14362787926),(20,127242025229758921382625287),(21,1089990971020664967),(23,118761685377159),(24,1135043454129889342),(25,571996609616832883499799339150),(27,516155),(30,623994626214580098034163835014),(31,129201005617215),(32,1135035763588563019),(35,579393721486876025016562384936),(36,11677450286),(37,563013731203350588),(38,1504264405130108998),(39,124824321182498850242396171),(40,1135035763588603979),(41,981902928750166151),(42,102262970736703),(43,138546786983951),(44,3837386685927330725902),(45,100954604177827253762097166),(46,102814740168732),(47,1135026961186775067),(49,133605160050835),(50,117570655692437422308712458),(51,13208620921142909927527),(58,4722830386070548766731),(59,563008783400542224),(60,1121528813870227632),(63,14630494224),(64,13208386729564038815782),(65,544997684231462937),(66,386607293668238145668766643469147292467217),(68,9187564043225173393584),(72,11585037196439035723823),(76,1139547607070556311),(79,139104864895066),(80,1089973376620322967),(81,118761685573767),(83,12359895052267089690641),(84,1089987120515678387),(86,131953543487662),(90,508965587872342045),(95,95665900970047),(97,136351992184922),(99,73148498570861897797746822),(100,122406174359331217676034054),(101,1753174),(103,3394610781114079592462),(104,9187568539678109270162),(106,183628039012422),(107,616566985941785177053134708909),(109,120408737923126),(112,15052993573043099418649),(124,76171219020334487643259057),(125,163425615864559321056148537350),(127,130304208887976),(131,873796745678708870),(134,136347495292943),(135,139104932790453),(136,1121530463808970936),(138,3166841946425577600608726120151796729356886022),(139,16980582641),(140,85837127663793350608363532),(144,4464580474837332598801),(150,123323420685049545836134466),(151,891425031574052344718489354278),(152,916146359274931756155043266610),(153,27808651518886541430833169),(155,14905419600110310195234),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(160,13577366650333239771216),(165,14795212040019890470978),(168,7504776311902277068290858563330091),(172,12483674158),(173,13208332681419566800903),(175,10847144907794660253702),(176,9150148073742861320220),(178,136354139701368),(180,119855358083134),(183,1052319762415772496972126568496),(184,8634112156672665083962),(185,1049465171511795922),(186,128108541304966),(187,1035927981128999046),(188,1035927981531652230),(192,128657222615129),(193,9335137971074227364009),(195,8633913992795529773222),(196,555387347823282905212107462991795080863752),(197,75264524664630714949877934),(200,16107659393),(202,9150666051479267647654),(203,10035389090458142646279),(205,1135024762432127038),(206,4612231011162810417181),(208,91277847448039477437923375),(212,9298280541962477576307),(213,10994736881380318609451),(214,2089335804690140916767750633963526),(220,1058448728581857422),(222,837765199746654346),(223,1053944578930204810),(224,84628054252211733247762454),(226,1085485720314175551),(227,247606446115881703097323814922),(228,25577393810344079191474197003519500690074068238353),(229,1711502556964544572),(231,4612194984014522048541),(232,68623728024450701290840126407183974434),(233,9187564043226314383574),(236,1121528813870096557),(237,1121528813870252205),(239,183623408033806),(240,623997044324487282064853745838),(242,139103656788031),(243,34088149114895),(245,103371644061172647422779414),(250,156546505472354227302322950545310788698118),(257,69520134529876093897367686),(262,15369723962),(266,8412566580757278351528),(276,14362026012),(277,104581381609640741120475162),(278,940906974040123966614305194044),(279,1504340822328950831),(281,576529477887721534),(282,70374650265617),(283,132505983885488),(284,128651518410858),(285,4612208498113751253054),(286,41875732783973988844782308073533784239),(287,6936818044362321772691),(288,16175112367),(289,131955757359185),(290,3394592767814343778329),(291,851282596369686674),(292,1089973376620331187),(293,1089971177462849682),(294,9187577558973267247304),(295,1089973376620322962),(297,9187573055923462791344),(298,75264524642111064458494120),(300,38386042683235618858463399292886466703),(301,38689574294820702671994942),(303,623996742093032377854448730280),(306,596758131740044746872449204366),(308,136904768463029),(309,14429921343),(318,96768768655499),(324,657601420891381775),(325,4549901937576752113299368082287969705744760866),(326,131956025802833),(327,102266796621887),(328,1116991675178483841),(329,9150639005139001679915),(330,8596727708541870350353),(332,136354072633434),(339,117660227149882),(340,1035927973007777808),(341,6450964474754342832662849329512058871797711620547793715702243963663611585091640311814),(342,1121528810581229622),(343,1026924631440089256),(344,7584022590),(345,2596413376244472341471426259419153),(352,12323506033797517328398),(353,1121523314097250473),(354,307042983687451524422865059874),(356,1414163272303001642),(357,1414163272303001626),(358,1414163272302936090),(359,70730757467960454830981289),(360,1414162721943142426),(361,119304595669054),(364,1117024657573904446),(365,139100570378413),(367,968382784086392978),(371,3948017612972844777486),(378,75264561580636857687212205),(386,16241401970),(388,213859239903278),(393,100953939833753197487767566),(398,31131869222130632009891854),(400,792726997066457103),(401,1044962122311319761),(403,1116996073896149165),(405,14794739153262386675778),(408,5973401616),(413,136905372663977),(417,1135043461781430389),(420,70729023428980979902242951),(422,136903694917813),(428,136905439977641),(429,126457260597382),(431,13577380161132188737607),(437,130567825837508035028238344),(439,138555108859993),(440,13245041498340280549398),(442,136903225057464),(446,76171477310752275358351477),(447,124806650757288),(454,219906553856046),(455,12618090917005437362198),(458,1040455773099180166),(460,128106460790951),(462,4237315833064222388369022851401518292576829506),(463,1630361895557636173),(464,1026919682631073959),(465,102816686661805),(467,27808651491857247890653213),(469,596751783292760995616273383449),(470,8486322025807343861928),(473,287236849089221411937397956634),(485,9187505471139035340972),(486,8597218666330316988586),(487,38689869388680487002906646),(491,1053944579802652841),(494,6775072593529606585017025218076686),(497,193522637168717),(499,11585118278274758623261),(502,12470404365078758055954),(504,8855486620552029077654),(506,69519950035413760782459014),(507,11142315338119512449038),(509,9187564045425672847533),(510,73148498570862451714842824),(511,1504264402646474766),(512,133053457334386),(516,4722848400468722704410),(523,1135044011537260713),(529,465522895143708307142464802077541291606022),(530,414371851876311054),(532,4722875446807511941168),(535,68724845953053),(543,69822365953250156289835071),(553,842269348727013518),(554,64080816882832104068661395),(559,12765664862996902658067),(560,1139543212648366256),(569,13872496542763753201720),(573,163354646046384696539016463816118745096239),(575,38689869393186286123597850),(577,1558295503815794717),(585,4464621029226359275576),(588,194620672491619),(590,1812127759),(591,4612172455569883889693),(592,15705358563),(593,16242229475),(594,16242262243),(596,12765664862997775466522),(606,21436154476303134535663187721095340074),(609,72846377854976078946623658),(610,136905372786883),(614,14497112150),(621,2454431560583041301546289728946210),(623,623997044324478254521815269548),(627,16106790940),(628,13282196222757367775272),(629,13282196226605859799080),(631,1044962122311319752),(632,9187564043226314358984),(637,42041886280970014250817021570335572137),(638,1080992019110232232),(639,13087326224),(640,9150666051479267508390),(642,136901815558313),(644,9335174030110903435433),(651,1504261105521393734),(660,199018785882147),(665,1135044011537080521),(666,117580358841978371581755464),(667,569511057688933808552142848134),(672,9150166083741847871535),(674,38689869442725882091987006),(684,12323542004871249747982),(685,9187577559523492823249),(687,193522435842136),(705,1504261105520877582),(706,136905507012789),(708,117270416639030957860732957),(712,104580053358461655569883162),(713,4722884429266077171738),(716,78624343506991),(719,13724918087124272185396),(720,1585329197415915537),(721,13724936103172250435636),(722,16107184156),(728,1135039612953878697),(729,1135041812513849524),(731,136901815607472),(761,11437499272096421175334),(762,9187564043225508806832),(765,215419702899913913437641719833),(768,28992077886),(770,68725382823965),(775,14351864145614343323654),(776,75264524642109965081100456),(777,14499438098204019736582),(778,4722848421910810181674),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,9298280541960531214505),(784,3481969),(785,15680200893645053157423),(786,3547451),(787,136343267500048),(788,14499591230488700059682),(789,14647165183078376472610),(791,34154847912501202261254158),(793,3514641),(794,3547409),(795,623997044324275582642374926505),(796,599228872334058354347579228215),(797,3514649),(798,3547417),(799,199027308986435),(800,3416349),(801,3514653),(802,3547421),(805,75264044828578176767950990),(809,16912449617),(811,15975159617400802197518),(814,3350827),(819,3547439),(820,16644055056),(821,1966161),(823,128452353245149422426865676),(826,153521189446297461233054695446),(829,3547447),(832,4722848401019082522671),(836,963152110539021030930667094022),(837,11142297321521979711530),(839,3187043),(840,32340979549720044529565710),(841,1035946675981140168),(842,34760011924705551545983001),(843,1044962122311344342),(844,2028448957264014187361744988487686),(845,14942313105852063088706),(848,1080944184179867760),(849,15052993570294320398402),(850,80273610948636),(852,1116972981198831736),(853,1053922586415644778),(854,8744810635517526139046),(860,22482518078),(861,3514703),(862,3187027),(864,68725584363582),(867,7708172398800220013494626989596701),(868,1026919682631098536),(869,38689869393186286190911510),(870,3514711),(871,3383643),(872,3416411),(874,3514715),(881,1657386792527913033),(882,128653263421503),(886,70126220951324129169359015),(887,3383655),(889,3449191),(890,3481959),(894,1035926881885814886),(895,68725651472446),(896,3383659),(897,3416427),(903,131953878245434),(910,126457260597391),(914,1932103070188789786),(915,3449203),(917,58657297095320941465881613340156559423),(925,1630361895557619754),(927,4722848418613416312894),(940,28186771518),(941,28455206974),(942,3800425643785501270038),(964,11437499272096421175318),(966,1000293334991506301463919132706),(969,3122240455364105195389349438561857214248787978),(980,4612194984016132833342),(985,1585405623944298624),(999,62129387044912),(1003,4722848418062922137614),(1006,963869287847886934),(1010,1504258906229186574),(1016,16711983320),(1021,1135006073687965820),(1038,1504261105521393678),(1097,4722645732437975711782),(1123,183626025746502),(1125,196819561537571),(1129,2941231),(1130,14942425704639981224002),(1131,136354877718617),(1132,136355548889177),(1133,3449209),(1135,1058472918575866025),(1136,202317723697256),(1141,27717009470),(1142,1026940026280878283),(1146,70374650413118),(1148,38689869460746876463071270),(1150,13651108582383788974135),(1153,131956025983069),(1154,28723642430),(1156,193521630511121),(1159,1504258905759424519),(1161,118211527385238),(1162,16913219677),(1163,1121528814205984944),(1167,960675626661731354803788120098),(1169,3514721),(1170,3481935),(1171,3449143),(1172,2892123),(1173,3416379),(1175,1134987379708313724),(1177,3481903),(1179,3449175),(1180,3383639),(1181,1657393389933256808),(1184,2892119),(1185,3416445),(1188,14315123807345938333762),(1190,102814740168794),(1192,102816082477195),(1194,132503769120943),(1195,2580791),(1196,18136064257745605194104854),(1199,3383631),(1208,136351656714294),(1209,1040432130981970062),(1211,15503745190),(1214,136354877939814),(1218,16644964481),(1219,16711983288),(1221,132505715417264),(1222,136351858475181),(1223,1121528813870317752),(1224,3383667),(1225,132502963200105),(1226,76171219020309195453202601),(1227,8486484158686758821927),(1228,1053941280395296874),(1230,153521491862228812826698629134),(1232,9298280542513307254996),(1233,2028404384168011861222355525255174),(1235,1693419988129865753),(1236,3416435),(1238,91277847263391892178780174),(1239,3039591),(1241,1040455773099180175),(1242,1914089222441812010),(1244,8633913992245169733770),(1245,3481963),(1246,11621728015455256625166),(1249,1135039609732268201),(1250,9150639005139001606187),(1251,10335928343),(1255,1585335795895197713),(1258,11585073225236054728730),(1261,62129655578716),(1262,27717009467),(1270,1121523315976298665),(1272,13577366650333239574576),(1273,623997044324487282614945054891),(1274,8486335539904828006570),(1275,8412692695292619317442),(1276,100616455241779),(1278,4612194984015730008106),(1280,114852675792881974466011165),(1283,6863008549519725232191),(1284,136905573728361),(1285,921139219441970303187357696050),(1288,96768767614991),(1289,4612231017210124419128),(1290,70374918914110),(1295,247615514018863101733507317766),(1296,127007620407462),(1298,132506990739625),(1300,508957341333929998),(1301,13356005721448725102666),(1302,1121528813870252208),(1303,4722762847470978908182),(1304,2028466291749516060052333485178886),(1305,4169428079804328435734),(1306,581900735574752482063663251626),(1309,9187573055923462774873),(1311,23623245916),(1312,4722645736836559159318),(1313,576509136184361030),(1317,27918336062),(1321,4125806661722910743014263376384913609589063714),(1326,16175112368),(1327,63145347830456800377835441619514777626),(1330,96768768688167),(1333,13208413754460270772294),(1341,1121530463808970968),(1345,38689020824942297481789462),(1349,136123914015001898205888760669593382567946),(1350,70374918848574),(1352,128105722544297),(1354,1121528814205984976),(1360,136905506881717),(1361,7017998479299053705291418459914246),(1364,1540278906819895321),(1365,132503299317935),(1366,1666466560019808338),(1368,2535581007851665260734022372622370),(1372,1085496718383251629),(1373,1558304301117038618),(1374,136903694131257),(1376,9187564045974489211056),(1382,132506990485680),(1383,118761684885575),(1384,104580053358429769665429575),(1385,9335174029561080512725),(1387,1080962878159519856),(1388,8929206035155875692742),(1391,9298244509318241558704),(1396,4722884429816101527578),(1398,13761568335255637671942),(1400,916177787583101432530488442964),(1401,576510785451704349),(1405,576510785451679773),(1409,1540287703315832854),(1412,921139219441970303187357958226),(1414,136904768422005),(1415,127008090284167),(1419,108208048306936699987476518),(1421,8560329705972183711912),(1425,508966137426739217),(1427,12323397936965059993680),(1428,12323397936965328486480),(1430,9187505488733838868674),(1431,9298280542513911234761),(1433,108203104088588605979025455),(1435,1053910490579599466),(1438,4722888963654916128830),(1439,127008761233513),(1444,119311374639304),(1448,62129655578712),(1450,1089990971155439762),(1453,128104850071694),(1454,84628054112583101765001223),(1456,138547055755326),(1458,12618090910408166268950),(1461,16913399937),(1463,8855491099955487432747),(1464,1049465169229701254),(1466,12617973809),(1467,12348530737),(1472,13651153631026661310546),(1474,12765561280206010277917),(1475,16242204843),(1477,3357703783266551832602),(1483,118210855911559),(1484,4722780864069048614986),(1490,1035946125889290383),(1492,139104395657389),(1495,981902926401323098),(1497,136351924822074),(1498,193530690535516),(1499,138555109113945),(1503,15369437304),(1505,138554572144733),(1506,29922832695026112912244742),(1507,132503702012077),(1510,11142112670088899641361),(1516,56826413423925238221193367),(1518,117659959222411),(1522,1121528813870399654),(1525,138552827412569),(1528,16616688715103144019930474951534026758),(1529,85837127803408787347546131),(1536,23623245912),(1540,3357667750071486357530),(1544,8412526042313250930856),(1545,16241279057),(1547,981886985562701887),(1548,102816149790859),(1551,56826413423925238221193362),(1552,9298244509318241452204),(1553,851283145722814630),(1555,3948013093976497405969),(1558,8892204438074592379026),(1567,3948013093976497332238),(1572,100067235586064),(1577,37783396492987539472703513),(1580,1745105),(1586,9298280541963685331113),(1587,102260823253050),(1590,16643727388),(1591,136354072313945),(1592,37783396492967195084791825),(1594,9298212957725321977899),(1598,1040455770549117063),(1600,1062978720112394410),(1610,16913465473),(1617,14362288217),(1624,16644751449),(1628,131953609809974),(1629,119859250438202),(1639,10334953487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8401d84e50311 0x196432e862b01c2 0x2cc34c40978956 0x3a4075806d017a) (w 0x401d84e50116 0x2f4064408b8956 0x402381c90c5e 0x32629681370a56)) (q (w 0xe1c07a806d009d 0x39c05e861917e2 0x22c09b80c90166 0x18d436d84ab0002) (w 0x266412880970356 0x1df43ce821b042e 0x20a43f5885d0f7e 0x1b9c31e852b007e))) (q (q (w 0x78c2ab852d0f9e 0x18844f88037017e 0x115c48a848f0dc2 0x152c33582050bfe) (w 0x11a027c5e70006 0x15d424c83df09ae 0x22d42e5858d0ae6 0x185c45b868f0b0a)) (q (w 0xc3c13a82a1054a 0x26443e784d30956 0x20a42ab852d0db6 0x2664128879d0fd6) (w 0x123c370862113e2 0x8142ff8457122a 0x179c001854b0cd6 0x2fc10d803f042e)))) (q (q (q (w 0x2ce2e788b6812f 0x25c02784390892 0x1b8431089f10f3a 0xc3c3e7848f09a6) (w 0x245401f85ff040a 0x179c2a5866b08ae 0x112413580b2809f 0x71a04bc4390302)) (q (w 0x25407d818505de 0x155c2f88023008a 0x1164294863f0a22 0x250c28b881d1576) (w 0x257c36787010c42 0xdc36d86e10dba 0xfc05f81e30bfe 0x152c3358457122a))) (q (q (w 0x147c1c284ab0bce 0x25c059ca3f008b 0x179c48a803f09a6 0x147c4ed40c988ae) (w 0x3ee2f38457122a 0x250c17781cb0b99 0x9ac36e88b7008e 0x110c22389db0426)) (q (w 0x6042d087cf0892 0xfc07d87bf0efa 0x10e422b85e7122a 0x11407d40478192) (w 0xfc2ff879d091e 0x152c3358457122a 0x3045ae40458bce 0x245405940c98c1e))))) (q (q (q (q (w 0x192059c4570bce 0x28a45cc809501ea 0x1962ff8c091486 0xb042cf80710d11) (w 0x100c351836309c2 0x25639a84ab0a96 0x2e2c07881090191 0x1941bd8387012a)) (q (w 0xbbc0c286170c3a 0x127c59185eb05e2 0x11c2a5866b0bfe 0x1fac41484ab008a) (w 0x257c373863d10ba 0x168436e89430db6 0xfc059877d0f7e 0x115c2f38003122a))) (q (q (w 0x166c1b484e880cb 0x2c402580eb0516 0x1bec30b8589053a 0x184c30786190c36) (w 0xda4558404b8956 0x116c17780e507c2 0x3c45f980af017a 0x1fac4148045008e)) (q (w 0x1b9c322863d10ba 0x1efc2d086db0d9e 0x245401f80b30efa 0x19422b85e70006) (w 0xe1c07a8c08812b 0x11c04a804a815f 0x18f442e87eb1052 0x15440cb852b0a5a)))) (q (q (q (w 0x1684373863500ca 0x1143be8457122a 0xfc05987bf015e 0xc2f3854b0cd6) (w 0x12c150808a8097 0x18f4032852b0aa2 0x1df42d086e70c6a 0x20a43f5885d0f7e)) (q (w 0x115c48a803f0166 0x179c001854b0cd6 0x212025c045008e 0x183c30b85890162) (w 0x60008793017a 0xa445483410585 0x183c01c8071121e 0xb8c17b899917e6))) (q (q (w 0x185c45b83110746 0x9dc13c829d054a 0x19144af80010536 0x14b429582130c7a) (w 0x1f3c37386db0dbe 0x1df42d08b51015e 0x1fac42e88970f7e 0x11c02580fb1052)) (q (w 0x152c335804f008a 0x15448a803f017e 0x622b85e70006 0x255445b8c65055d) (w 0x87c44c829b054a 0x9c15781c48053 0x1e4c45b80c518ca 0x22cc10f80290242)))))) (q (q (q (q (q (w 0xc44b88990efa 0x2d6c128800c8073 0x1cec6108527178a 0x7fc0cc81af0a22) (w 0x2fc2f3821f14ba 0x361c28055007e 0x185c4e3829d0381 0x226c2c4849f0a4e)) (q (w 0x3b4078860f001a 0x207455d80690046 0x2fc05780390a2e 0x115c2f38915007e) (w 0x257c373863d0002 0x157c36d87010d9e 0x1dc3be404580aa 0x2fcc0064047807e))) (q (q (w 0x162428b80690046 0x208c41588290626 0x257c38080450612 0x157c37386db0c8a) (w 0x245401f80bf03c6 0x2bc00084570bce 0x360018047078e 0x1161c28ad10a2d)) (q (w 0x22dc27c82af12a9 0x11444c80971166 0x112421e802704d6 0x1b6c367895f0872) (w 0x12e00185ff091e 0x183c30b85890231 0x19bc07880230a5e 0x1846048a43084a)))) (q (q (q (w 0x2bc006832906f6 0x123c37386450dc2 0x11c1e3804b0bfe 0x15422b89150002) (w 0x362f380bf007e 0x49c095873b0fd5 0xc5428b885c809f 0x1c04027800d00c3)) (q (w 0xf1c24786db12be 0x245401f85ff008e 0x1efa006c4570bce 0x1e9c3d887630566) (w 0x271c15080e880cb 0x3b40788007071a 0x207455d80690046 0x192a003c1350a2e))) (q (q (w 0xdec45b842500d2 0xa401c821f0242 0x1c41488991166 0xec09a817b03c6) (w 0x18f401b8065015e 0x1b6c367895f0dce 0x115c48a83c7091e 0x257c03080030bfe)) (q (w 0xf1c247804b0db6 0xdc0328047001a 0x245401f80bf0bfe 0x422b85e700aa) (w 0xa60c78c22801b 0xa6c1358ca30339 0xabc32589550f46 0x7fc0d78c2116b6))))) (q (q (q (q (w 0x1e1c61f821f00d2 0x1e643ce87610f3e 0x15401f80bf001a 0x156a006c0010bce) (w 0xf4c15e858d06e6 0x51409f83a30bd6 0x159c610851d0752 0xe600185e70ac6)) (q (w 0xaac275803b000d 0xd8c30989c70df6 0x1a403880ed01e2 0x30fc61385170096) (w 0x22cc415879f070a 0x405f81e310c2 0x1b84057800d0956 0x1b3c4af86e70c7a))) (q (q (w 0x1c0402786df11b6 0x11c1e3848f0db6 0x179c48a803700ca 0xc02a85ff08ae) (w 0x87c01c4001807e 0x123c36e89430002 0xdc0328047078e 0x245401f80bf0bfe)) (q (w 0x134c22b85e700aa 0x14cc1e94001801a 0xe8c4c680078bba 0x158c2b38c210752) (w 0x179c018400d8006 0xc62f38c950002 0xeb44aa81af0795 0xc463284ed055e)))) (q (q (q (w 0x179c0068a5d0006 0x97c0c7827c801b 0xc61e681d5037e 0xefc22b89151519) (w 0x255464a81dd0aca 0x8d201cc0010bce 0xfe07b876318da 0x15bc261858b1169)) (q (w 0x116c0cc8a5f07b2 0x159401f82cb059a 0x250c2f785f10a3a 0x1b6c36e86250d9e) (w 0x325400087b30dce 0xfe22b85e7122a 0x2ecc3c782a50339 0xfc40c88470f5e))) (q (q (w 0xe46088aab04de 0x297400180310b62 0x2b7c26982e3001a 0xfd2018c5e712aa) (w 0x35c1d681bf0012 0x2b7c0188c6509da 0x3400185e712aa 0x179c303819a8063)) (q (w 0x115c02980398002 0x11e3038232807f 0xf5c0bb81f9007d 0x75c2b283bf001a) (w 0xf2c00184ed079a 0xe201fc03114ba 0x1f408f8175086a 0x15941df803f1372))))))) (q (q (q (q (q (q (w 0x171c1e681b103ae 0x297400184ed0796 0x27a018c031001a 0x24943008c950ab2) (w 0x211c01b86770cf6 0xa845454039916e 0x9fc14387a3053a 0x228443487f50072)) (q (w 0xb1c45b819f034e 0x211c01b8321105e 0x1ec354808f029a 0x6640fe81ff005a) (w 0x592016c003138a 0x87c45e83d1039e 0x1f1407b888f005a 0x1e0c4e288b7108e))) (q (q (w 0x49c095850e805b 0x72420280e68073 0x223400088c2807f 0xdc42285e30bae) (w 0x123c23584008097 0x223448289231826 0x13e18285e30096 0xc143e18c1315f5)) (q (w 0x13e0278845111a 0x304c21785d51185 0x12e027804b0f86 0x32027c21f0401) (w 0xf14217400d843e 0x1960ea83ac80c3 0xc8a03bc13f059d 0x27ca042c1db09da)))) (q (q (q (w 0x29c1ff408b89da 0x2265108088812b 0x25e3d280010f2d 0x12a04fc5db0095) (w 0xc9c61040a78bba 0x2c6001821f15be 0x2522059c6b90a2d 0x12a05fc46708d2)) (q (w 0x45c3cf40c98bb2 0x1e94305860d0f46 0x183441540d78c0e 0x39e15c827081cb) (w 0x1a52074c60d1115 0x3ae415888b1206 0x3d61a583c7145d 0x1fe484807f0919))) (q (q (w 0xa4c08b860d16dd 0x183411c40fb82b2 0x4662e8804a8213 0x78c07d860718e9) (w 0x48630387fa81f7 0x3ea09ac5d71929 0x181c45841378322 0x45c303886c82bb)) (q (w 0x59e30388a482cb 0xc0f085dd0949 0x181c3c24175992a 0x62617b8120830b) (w 0xc4b886070559 0x4d609a80fa831f 0x3ea0c8cba50245 0x2f640c841978bba))))) (q (q (q (q (w 0xb5418882b90152 0x65c25281e105ba 0x3ec0cc81e30006 0x2a609b8135022e) (w 0x82c30786f9025d 0x1bd403481ef02b6 0x19dc04781231266 0xae413f824b17b2)) (q (w 0x17fc16a83110536 0xb7411385b50006 0x7840ae849702ae 0x694093804b094a) (w 0x664084818f0a96 0x6140b280fb03c6 0x9c09b8135022e 0x3ec2ee80030152))) (q (q (w 0x2a617c8188811f 0x7bc097cccf050d 0x2ccc37b86670cf6 0x48413385cb09a6) (w 0x17fc102830f0442 0x12c16e8227022e 0x55c07d808f0bba 0x63c09a811702ba)) (q (w 0x4ca0c4c109026e 0xb84076865300a2 0x178c4488915030a 0x45c30380fb0332) (w 0x622099c137026a 0x23e09b808f0446 0x3ec054819706b1 0x62609a8137022e)))) (q (q (q (w 0x6240998175011d 0x4dc07d8135022e 0x234c599408f83c6 0x181c41840fb8d16) (w 0x282407d41338006 0x4de06280d6826b 0x161c21b41758266 0x12fc1a08175004e)) (q (w 0x4d4025858509a6 0x249c37982870176 0x4cc34581570cc2 0xae4133811102ba) (w 0xc2ff8c950242 0x8841118205044e 0x271c07681128313 0x21c0468069090e))) (q (q (w 0x37c06e82a117e2 0x1fd43e280bd0182 0x35c31388691142 0x249c319827f0c16) (w 0x197c33086650c82 0x25c410285ff03d2 0x21e1288003022e 0xd5c2eb8107049d)) (q (w 0x25dc2e884a509a2 0x21c0a6815712fa 0x45c4b8822703c6 0xc04781090312) (w 0xc09b8970810f 0xa440018087004e 0x23c0848189022e 0x268a043c2230442)))))) (q (q (q (q (q (w 0xb4417480f301de 0x7b432f892b0122 0x17fc0a78155021a 0x1fd44508869044e) (w 0x19d2046c117108e 0x2343e240dd8bfe 0x25c406e82510212 0x23c1138003022e)) (q (w 0xa4410285d70c16 0x23c0848189022e 0x21e04382230442 0x2daa046c5d10491) (w 0x2b412440dd810e 0x78c00185d10bae 0x922043c0dd010e 0x174413080030bae))) (q (q (w 0x61206ec0870622 0x3ce06e80df80e6 0x76a083c5ff1339 0x5340ab815d0112) (w 0xaec09080f3020e 0x9845b58c950266 0x89c04783110536 0x211a043c0dd010e)) (q (w 0x181c42440898c16 0x23617d808c81bb 0x3ce131800316d6 0x232083c12f0d21) (w 0x41a046c2630006 0x76409041078bfe 0x41a089cc950b62 0x37405282c912ae)))) (q (q (q (w 0xb8c1138003048e 0x5740ab82d50266 0x3cc04681330226 0x23c04382630212) (w 0x32541118c64810f 0x194c1738890811b 0x1732079c0730c0e 0x162083c57b1692)) (q (w 0x7740398565077e 0x41c2c585a90242 0x55c0438003004e 0x134c25c84a10266) (w 0x16664a8adf09ee 0x13dc2bd85c10d25 0x181c1174107992a 0x7c433280510d76))) (q (q (w 0x61404785ff00e6 0x6140798108825f 0x41c2c583d9122a 0x21c2ed8adf00b2) (w 0xc3404684b90942 0x1a4202cc1850616 0x164025823100e6 0x55c1718109030a)) (q (w 0x23405480dd0266 0x13b4134811280b3 0x16664a805902ba 0x13b40f085850949) (w 0x178c028408d8006 0x172c2c684bd01ba 0x161402584970a26 0x1a2c32f87030212))))) (q (q (q (q (w 0x8140f1808d02ba 0x16464a82b90622 0x2da079c08f0266 0x39c2c5840d013a) (w 0x3ec02585a91542 0x12840ae80f309a6 0xae41888205011a 0x424043808f03c6)) (q (w 0x21e02c8133192a 0x7d2046c5db025d 0x1bc03580bd0252 0x7c4142827f00df) (w 0x82c37b86670cf6 0x23402580fb1666 0x6140b2829b01ae 0x55c0e182210622))) (q (q (w 0x13b427c815d0242 0x42404785ff09a6 0x1640998167192a 0x144289409d810e) (w 0x82c03740518212 0x1a2c0f8828504fe 0x14438586670cf6 0x35c23d80dd0bc6)) (q (w 0xc440c281650536 0x70c1108157092e 0xd640f0812102ba 0xc2ff856b094a) (w 0x4242a5808f03c6 0x32542da813302ce 0x232037c08700b2 0x1bc025813302ae)))) (q (q (q (w 0xcfc51d8426811b 0x5342678a210682 0x31433d8937050a 0xa6c06b870b0e0a) (w 0x1e4188802700a2 0x29742ed8567092a 0x78426280f904a6 0x1bc025808d02ba)) (q (w 0x23c0f180030bfe 0x21c02c8133192a 0x181c3e34051813a 0x1be2b585e480b3) (w 0xa42043c60b10d5 0xa62046c2ff05fa 0x175c2ea80890a82 0x1460288109022e))) (q (q (w 0x2761118a910041 0x2b5a079c60d1085 0x163409a40f98c1a 0x153423d84bd0536) (w 0x1c0c289850f062e 0x125c07d865f0956 0x22aa07dc5b50d16 0x1bb426541078c1a)) (q (w 0x3dc2ea80e88227 0x175c07985a50253 0x19ac28b412f80a2 0x13441a085d501d2) (w 0x24cc49281e9029a 0x41c09782d10d0a 0x17fc079823101f6 0x12940258205011e)))))))) (q (q (q (q (q (q (q (w 0x4be2eb80510ba2 0x171c2c8860d1205 0x2ec0ab81071636 0x1b5449387890be6) (w 0x4a416886870d06 0x8c42ea80e90b4a 0xc2e8804b094a 0xaec14d808f03c6)) (q (w 0x4a4168413580a2 0x8c43c486731256 0x169408c814f818a 0x3cc09a80270313) (w 0xc4414d80d70bae 0x1440478003025e 0x14400180e50212 0x14400180e4825f))) (q (q (w 0x63e3068862826b 0x7c05e806b1789 0x7c42b98207053a 0x16340f485f3050e) (w 0x13d426585cb029a 0x5ec118808f0bfe 0xa74162401f8576 0x11ec289850f040e)) (q (w 0x7c083849701f6 0x1fbc44d88610efe 0x4242da8051011e 0x1c9c06b860d02f6) (w 0x1a0c49989bb124e 0x3e411882c90d0a 0x174402584a501e6 0xb8c2f38051011e)))) (q (q (q (w 0x4bc17d82fd05fe 0x2dac0288985026a 0x176c252401f80a2 0x1ae130831080a3) (w 0x2a841a68b2f067d 0xae407c408f822e 0x4be311867681f7 0x27dc2674135850e)) (q (w 0x55c0ae84c5131e 0x5ee08b8133029a 0xa1c11885e101b9 0x4cc00f85ff124e) (w 0x6462d4804b022e 0x2f320cbc6071121 0x6462ff81910cc2 0x1a4a0cec60710dd))) (q (q (w 0x2b3448b833f081e 0x23c09082210a76 0x67400f8b2d0676 0xeca0d2c4b7022e) (w 0x177c303889100be 0x12c18880dd05c6 0x4842d38221178e 0x170c27c808f067e)) (q (w 0x674099801f09ee 0x9c25b858d022e 0x2ae202fc003034a 0x1a54448408f8442) (w 0xaec15c81208357 0x17c04785cf0363 0x64202fc117003e 0x3140c2812102f6))))) (q (q (q (q (w 0x137c06b82050446 0x171420985c1011e 0xc0d2802700be 0x45c0ce8133003e) (w 0xccc227405f896e 0x4d20bdc05f0672 0x9c2ff80dd0462 0x45c09981570006)) (q (w 0x7c2e784d30bc2 0x9c0ba898f02ba 0x5ec08b81b10006 0xf7209ac5a90096) (w 0x1cb43948667124a 0x28d464084950ae6 0x23b41df801f0bfe 0xc74308815c82eb))) (q (q (w 0x8c40ba8199170e 0x173c03985e101ba 0x4cc0f180030ac2 0xce425b858d033a) (w 0x12c00f805f0a72 0xc440c282050b52 0x45c09081b104de 0x8c41b884be82f7)) (q (w 0x178456c80dd0682 0x13b40ae81570bbe 0x17fc0bd84d30b82 0x17c19c8133003e) (w 0x48409a85a90096 0x26bc2ba417b822e 0x10cc1a083d9097e 0x3720c8c04b15b2)))) (q (q (q (w 0x177c2f081910462 0x1704276815d02ae 0x45c099801f09a6 0x12c02f83390b1a) (w 0x2400880c68323 0x5d45c381bd0c22 0x17842ef80dd0462 0x6442b085cf00e6)) (q (w 0x61409a817b0176 0x9bc0258311040a 0xc0d881210b52 0x45c0ce813303c6) (w 0x14e419c84b70b1a 0x16ca09ac01f00be 0xce408b81450bb2 0x4d427c8a2482eb))) (q (q (w 0x7c02f853902ea 0x17c0d885ca80bf 0x3dc5514135822e 0xd3c1a28059122a) (w 0x19e436a819702ce 0x55c2ff8231050e 0x1bd425f88cb0266 0x37411882870cee)) (q (w 0x55c2ff85df0bc2 0x134c099811102ba 0x17c08b81b1026a 0x5d600f80c9003e) (w 0xb8c0cc89bd0595 0x17fc2b28311146a 0xf7c0d6417b803e 0x2e1422e84bf1196)))))) (q (q (q (q (q (w 0x197c33086d10de6 0x37c0bd820503de 0x55c0ce81670bfe 0x37407b81330462) (w 0x2f402c89150bc2 0x177c0cb80d70182 0x14e42ec804b0946 0x574099801f0672)) (q (w 0x134c02f81b10222 0x5d409a81170966 0x2cb409b802681bf 0x4cc001817501be) (w 0x4d42598117033a 0x17c08b81b10b9a 0x9c2fd80d681bf 0x17340cb8b2d01ee))) (q (q (w 0x176402585df0462 0x51c02f819d0006 0x374099815d02ae 0x45c02c82e3178e) (w 0xc440ea8c81074a 0x7c29d8565122e 0x17ca02fc0df0442 0x3742ec804b025e)) (q (w 0x134c0ae81570bc2 0x14ec1108917011e 0x45c06f801f0266 0x2b62097c05f0536) (w 0x177c0cb845718b2 0x12fc1a0812f004e 0x12c2f986770dea 0x171c2f085d901ba)))) (q (q (q (w 0x5740ab805f0536 0x23c48b856509a6 0x4cc06f82210a76 0x17e00f8003022e) (w 0x13ea047c2bb01f5 0x2daa06fc987165a 0x17e00f805f0ba6 0x17c00f85d31929)) (q (w 0x8dc62c833e803f 0x29744aa826d0bfa 0x87c0438acd0aca 0x17fc00f8049130a) (w 0x2554001809d057a 0x17fc00f8049130a 0x664190855880bf 0x26ec1c286690a22))) (q (q (w 0x5342f98677124a 0x224356804b0532 0x25c42eb85d10baa 0x174c084829b0006) (w 0x17c4aa851d043e 0x26142ff801f0092 0x9c59381fa80bf 0x17cc05d80c5029a)) (q (w 0x1ca433d89250f12 0x35c00180e50e5a 0x21e2ff801f0092 0x47408f80ab0275) (w 0x41c63e81ff00f6 0x15cc2ba849707b2 0x16ac2e280b9010e 0xa6c0a2818f0b1a))))) (q (q (q (q (w 0x12410b866b05b6 0x39411885ff003e 0x17ca043c003022e 0x394396867b14ca) (w 0x85c00182db0536 0x45c2ff801f0092 0x10ac22a409d80be 0x47408f82590896)) (q (w 0xeb40ff86970992 0x45c0c785c703fa 0xc28282db028a 0x7c024821700be) (w 0x54425440ab8bfe 0x9c07486d5029e 0x17cc21a85d50cf2 0x7fc0a68399023e))) (q (q (w 0x424072812903fa 0x35c16d829b0b4a 0xc2e48117013a 0x17fc00f8049042e) (w 0x92404380ab00be 0x3cc084804b094a 0x17c0018117028a 0x19ac24540878ba2)) (q (w 0x119416886871246 0x10e42e285fd0252 0x8c40cc82db0b4a 0x141407f85d10096) (w 0x5142ff801f0092 0xc02f811701ca 0x2ec2368590813b 0x1a0c36a89270f12)))) (q (q (q (w 0x175416880e90d0e 0x16940c480270252 0x12406b82db0536 0x39411885ff003e) (w 0x274001805f022e 0x21c0cc85d10096 0x21e02f811701e6 0x1a41c2846d019d)) (q (w 0x26c04ec66b0246 0x39c04c8415016e 0x17c2d681170b4a 0x93c052809c8137) (w 0x4a4074809b0142 0x3e42e8810f0baa 0x141400180f3010e 0x4242ff801f0092))) (q (q (w 0x175c02f81170b4a 0x21e186805f8ba6 0x261404dc0770041 0x12404385d305f6) (w 0x17c04685ff003e 0x1ccc14e85a2810f 0xd1405d869b0f12 0x134c25d8341086e)) (q (w 0x179c06f85cb0726 0x1a1437a818f0b6a 0x12bc18c83d9124e 0x163406b85770806) (w 0x8c434187270ae6 0x12944f68107092e 0x174402589d50212 0x7c02482e30ba6))))))) (q (q (q (q (q (q (w 0x45c07c808f0bfe 0x17c17e82ff010e 0x69c1c48512811b 0xa74505872f0c1e) (w 0x3144ac8789024a 0x234013815b07d2 0x1c9c2bb831901ae 0x1a0c37a89bb124e)) (q (w 0x179c00189d50d0a 0x125c11885b505c6 0x12425289ed020e 0x12c08485ff003e) (w 0x45c17f80f90ba2 0x174c02f82fd010e 0x21c08b85a50252 0x25c408b80e4810f))) (q (q (w 0x3ca043c0870006 0x17c17d8087022e 0x17c17d80870112 0x2daa043cc9500bf) (w 0x7c0248089843e 0x2daa046c05f0bfe 0x15e4042408f80be 0xdd448985c90362)) (q (w 0x28b41e985331316 0x21c02f84ed00f2 0x31942f089c2810b 0x47c04283ad13ea) (w 0xc046808f03fe 0x17c2ff801f0092 0x9bc0904085810e 0x6c418885cd0676)))) (q (q (q (w 0x23c10f808700be 0x2762ff801f0092 0x21402f86370151 0x17fc00f8049043e) (w 0x75404e40a5810e 0xe5c01f409d810a 0x144c28785770836 0x18ec4d488cb0976)) (q (w 0x19e433986f51376 0x66406282810cee 0x16406b816702ca 0x134c0e1829b030a) (w 0x6bc06e82310ac6 0x245c0ae84970266 0x87c28282b901fe 0x25540d881b30212))) (q (q (w 0x7c024805f013a 0x21c04780850bfe 0x12ec56785768153 0x19dc33986f51352) (w 0x374118856309a6 0x57424b8133035e 0x141415c80ff122e 0x6c40d98109043e)) (q (w 0x7c024809d12aa 0x2a401380850bfe 0x17c043808f0006 0x10d438e82008157) (w 0x1e2413f80bb029a 0x8c405480270156 0x2b3414d81330006 0x6c40d780dd122e))))) (q (q (q (q (w 0x141415c80ff00be 0x2744aa821f010a 0x17fc00f8049011e 0x28c29b40a9810e) (w 0x12c0ce8063185a 0x17c0d880030152 0x255415c80ff122e 0x87c042809d0a0a)) (q (w 0x23c2ff801f0092 0xe0401f4063810e 0x24e43678aa90906 0x122c37386db0c7a) (w 0x18c0138beb018a 0x65c48a80310ff2 0xefc054804b0bb6 0x15942b180dd0212))) (q (q (w 0x3fc0e181af0366 0x141414d82b90362 0x1640c2809d12aa 0x5940b3813301ae) (w 0x124001808f043e 0x21c02f85ff003e 0x2b044aa403f810a 0x7c02481d503ae)) (q (w 0xfc04280870bfe 0x2942ec823c80c7 0x18c0d883110bea 0x7c0248003033a) (w 0x2dac043805f0bfe 0x8f2046c08d00be 0x18c12985dd0362 0x2dac0ce85d9043e)))) (q (q (q (w 0x7c0248003011a 0x236043805f0bfe 0x287c01d834506d5 0xf7c0c2890f022a) (w 0xe9c5c283bf01ee 0x24542b2819717e6 0x232c29c85df00b2 0x35c269815d047a)) (q (w 0xc59684df000a 0x59452e803f0872 0x2494312819d02ce 0x1b5432186850dea) (w 0x12c11882c90d0e 0x2140cc8133011a 0xc4405280dd05c6 0x7c02480630362))) (q (q (w 0xee043805f0bfe 0x17d40628b0302b9 0x1b3401d802701ae 0x37411882c90d0e) (w 0x4cc18882e3014a 0x17c00180630362 0x10e40428199010e 0x23c046804b007e)) (q (w 0x17fc00f80490112 0x1f5c447401f80be 0x223a01dc01f116e 0x30a01fc8c50002) (w 0x22dc03487c5187e 0xea02cc5e10f06 0x16403485e3078e 0x212201dc7830bc2)))))) (q (q (q (q (q (w 0xdc60b805580aa 0x17e00f890480b3 0xaa2031c01f0851 0x2c5c3bd408580e6) (w 0x1bcc1da898f010a 0x18143ac842f0872 0x1cc02b8c490ec6 0x45c15c800303c6)) (q (w 0x15e0f180ad003e 0x31243b0844902d1 0x7c08681e300e6 0x284c2ea8784810f) (w 0x1dac31387610892 0xc0f180731892 0xc08680870096 0x15ac252405780ae))) (q (q (w 0x21e00f849080e7 0x16fa044c01f0919 0x7c2dd408d803e 0x27600f8552811f) (w 0x1552052c01f0be1 0x7c2f640a9803e 0x2b600f848e8157 0x268205bc01f145d)) (q (w 0x7c50a40b98ad6 0x33e00f8a428187 0x2a0a06bc01f1481 0x15ac56c40dd803e) (w 0x39600f88ea81bf 0x1d62073c01f0c01 0x7c52540e9803e 0x3e600f875a81e7)))) (q (q (q (w 0x1b1a07dc01f0e7d 0x15ac2994107803e 0x43600f85448213 0x23d208ac01f13b9) (w 0x7c47c4121803e 0x4a600f8b3c824b 0xd0a097c01f1519 0x15ac1be41338ad6)) (q (w 0x4de2b58416826b 0x1a020a7c01f14bd 0x7c57d4151803e 0x57600f889282b7) (w 0x1b2a0b2c01f0739 0x7c5da4167803e 0x5ee2b5872a82eb 0x1eca0c2c01f15d1))) (q (q (w 0x7c5004189803e 0xae2b5802a831f 0xd62063c56b018d 0x15ac17a41918ad6) (w 0x67600f83e2832f 0xff20d2c01f08fd 0x2a8402541ad8ad6 0x6ce00f85928363)) (q (w 0x6ee00f856b0c71 0x18520dec01f079d 0x7c12d41bf803e 0x7600f801c8383) (w 0xd7a068c56b01a1 0x7c0cd41c5803e 0x71e2b58b548337 0x5a20e4c01f16c1))))) (q (q (q (q (w 0x7c16c4169803e 0x2862b580a08397 0x4b20e6c01f0811 0x7c03a412d803e) (w 0x12e129804a80eb 0x2bca0e7c01f0469 0x7c04a41d5803e 0x2ce00f80b2812b)) (q (w 0x3d20ebc01f0d71 0x7c03f40f5803e 0x15e2b58056803f 0x45c10f800512a9) (w 0x1fe03e8052800b 0x2c229803505bd 0x2b7a01ac07d01a6 0x87c52e82150052))) (q (q (w 0x4fc4ca40298bc2 0xea408483d283b3 0x87c2b385630162 0x6bc1e641098bc2) (w 0x297400184ed0796 0x1b6c0ba41db843e 0x76c2f1891501ca 0x255413580a70212)) (q (w 0x20c2014c5d70052 0x16a084c8210002 0xee034803b18a6 0x3345d78001125d) (w 0xec091820303bb 0x25c0c486db12be 0x178c48a81cb0212 0x178400180350cd6)))) (q (q (q (w 0x72e05385d70052 0x89c14182a5007d 0xcc186814d05c2 0x77400a81b71832) (w 0x257c01d8123138e 0x62437386db0cf6 0xc01a8109012e 0x72c2f189150cd6)) (q (w 0x29c01485e100e6 0x178c48a812f0bae 0xee2eb80290cd6 0x27c201fc915025d) (w 0x4445822d16ee 0xa8414e891e836f 0xe4c4a48793038a 0x10e459683df0c1e))) (q (q (w 0x145c22c80f1138e 0x1a4038806d008a 0x21b444880410456 0x1e1445f87c700b6) (w 0x6dc43787f9114a 0x9ac4c380970212 0x1b3c4af86e70c7a 0x250c37086210db6)) (q (w 0xc01f80ad0dba 0x19ac2f189150bc2 0xee01485d70076 0x11644480011171) (w 0x17842f1803f0076 0x29c01485d70cd6 0x11bc392805e8053 0x175c497403b8002))))))))) (q (q (q (q (q (q (q (q (w 0x253402e80ed0076 0xd408085e10d56 0x3ca014c02901fa 0x77c3c240358da2) (w 0x53c166403f8082 0x10607b846f05da 0x26d202dc3c7025d 0x1a4a0a7c0f9092e)) (q (w 0x248c0c441ad835a 0x1240008806836f 0x15441c41c5902e 0x10d40654055806e) (w 0x77615287968397 0x7a62e985d7030d 0x140426581930621 0x1cc048899705c6))) (q (q (w 0x174c07386251112 0x4644108231006e 0x5342ea85d71072 0x8c40ee80d683db) (w 0xdc08c888f1042 0x35e2ea85d71072 0x35a0f7c0bb0006 0x106c20f857713f2)) (q (w 0x10e41a084350196 0x221c24b849314d6 0x222c4448073032a 0x3cc4d480f90dea) (w 0xdc2e98119111e 0x7bc2ea85d71072 0xc41041958536 0x6540a685f303e3)))) (q (q (q (w 0x464073867b0536 0x17542eb8839006e 0x7760ee85f2832b 0x19ec0a680031042) (w 0xdc08c888f01ce 0x7d62ea85d71072 0x223c073867b03b9 0x7d414b8821006e)) (q (w 0x20e408c819503de 0x72a0eec5d50bae 0x15dc21c841d0682 0x46424b849314d6) (w 0x1dc0f681588397 0x221c28084cb0326 0x8c40ee827b0396 0x7d414b882101ae))) (q (q (w 0x1bd44d481ef032a 0x1cc44780f901e6 0x174c44588890232 0x17542eb8839006e) (w 0xfdc107877481af 0x39c33381cd093a 0xb943db4195806e 0x66432a82c90c52)) (q (w 0x7a40fe815f0386 0x220c3ef820502fa 0x46407386250462 0xdc024814d0972) (w 0x57e2ea85d71072 0xd0424e80950ee9 0x168a04ac5d51116 0x100c12e809315da))))) (q (q (q (q (w 0x141c0d385730aee 0x2a404a81b3030a 0x1344269819502be 0xa040a680250996) (w 0x213c03985e70be6 0x16d444588890fbe 0x39c33d823101ae 0x3cc4d480f90c42)) (q (w 0x20e401b85d30232 0x7a012c5d50bae 0xb6c00b810f0872 0x46403989ed0baa) (w 0x17c49180178ba6 0xa6c2eb8839006e 0x12740e6401f8baa 0x9ec00f8159135a))) (q (q (w 0x199c11885d31112 0x20e401b811901ce 0x1eda00fc5d50bae 0x148c30b860f01de) (w 0x213c0f380430152 0x3e431088830fbe 0x2dd41fb4043806e 0x24417182570086)) (q (w 0x18943338155039a 0x19ec143817f0536 0x122021c03701ce 0x132c2698043002e) (w 0xa6c00f8287029a 0x222c4448073004a 0x39c33d823101ae 0x174c08c805f1246)))) (q (q (q (w 0x17542eb8839006e 0x1240c98076802f 0x134c1bb8b3309fa 0x35c44485cb0b9a) (w 0x4c42c680f90dea 0x26a41188017110e 0x20e401b85d301e6 0x7e08c85d50bae)) (q (w 0xfc425d84210195 0x32a012c0bb09a6 0xf641a08421086e 0x52c35f40438176) (w 0x1de06583ed165a 0x135c03b80c50f2d 0x942e480430976 0x265c049804907ae))) (q (q (w 0x7c14d85f30502 0x4c42bb858d0806 0x26a400b8887092e 0x3e4079867b0dea) (w 0x464139823101ce 0x2144441884f110a 0xdc2e9888b1112 0x35c2ea85d71072)) (q (w 0x30a00bc5d503e2 0x210a00fc5fd08ca 0xf1406740258562 0xdc4208843070a) (w 0x1de11881cc8087 0x4ba048c1070191 0x1bd407c40939976 0x2a615e8ba8812b)))))) (q (q (q (q (q (w 0x2a2067c3bf0165 0x4fc0a28273022e 0x4fc0d783ac8153 0x3be078845e81af) (w 0x22451f844302c9 0x3c636d8749015a 0x502083c5e3051d 0x2c34055410f89a6)) (q (w 0x188449d851f09a6 0x50636e89430dc2 0x52e19b84b309dd 0x1ebc3b68c710f1d) (w 0x4220aac8471092 0x184421415f860e 0x3a20b2c8490f5e 0xdfc0a5417d8e4e))) (q (q (w 0x65649480ac8327 0x920a5c4b10295 0x9b412a41a7854e 0x87410c898f14f6) (w 0x72e49180888387 0x1aaa0e6c3e51551 0x3f44a684a9070a 0x254201ac03501da)) (q (w 0xcc22941dd97ba 0x1784039800f02da 0x10fc01a81228067 0x46c11f80d8806b) (w 0xe541d081f3006a 0xc01381dd0296 0x178401980730436 0x10f40bd4033861a)))) (q (q (q (w 0x42404b864b0d2a 0x7448a819b0296 0x8040b1866b0bc6 0x223a06cc003004e) (w 0xa6c3a1808d02ce 0x178c4aa81b7122a 0x297461082af09a6 0x2ec06c808b1962)) (q (w 0x7fc0b1816d006a 0x175c01982010372 0xce001802703ba 0x237c0b180730729) (w 0x64c608403580fa 0xcc18682f7006a 0x22e2f08072806b 0xe8408e806b05c1))) (q (q (w 0xe540b181f903ee 0xd403e808b0296 0x74c0d440338066 0x178c0e2403589e2) (w 0x1f62eb803300d7 0xdc3b683c7010d 0x36610f8a2c8117 0x229a08dc51f029d)) (q (w 0x47644280010bae 0x20f408e80370419 0xefc023411d806e 0x47425a84b30ac2) (w 0x24dc5548798823b 0x5c08c80e907ca 0x209425987dd0042 0xc0a385d7140e))))) (q (q (q (q (w 0x1320a5c1430292 0x12c444a84c90682 0x29ac451404d8966 0xcf406f87f10682) (w 0x12d425b801e82c7 0x13424b81630872 0x174c44c80f9124a 0x281c07486f3002e)) (q (w 0x52400181470bae 0x12cc010889d0286 0x7e0a585d50232 0xb8c0c280f70f75) (w 0x8400b8119003e 0x20f400188250966 0x1043dd401f8bae 0x3cc36880e50e92))) (q (q (w 0x22140738625107a 0x22640018a07013e 0x50c00f87fb0192 0x1e62010c149028e) (w 0x209414d8bbf054a 0x23543c6404d8006 0x125c371819f0ae6 0x177c44c851f0236)) (q (w 0x1f8c253846b110a 0x8c400f87fb10a6 0x8441e81150e2e 0x54c50380e90e4e) (w 0x12cc0a684cb0dfa 0x5240a181470962 0x1fc208dc003104a 0x17cc08d814b85a6)))) (q (q (q (w 0x39c33d8825009a 0x20f40018a070042 0x46e0a481470286 0x46c451813308e5) (w 0x17cc0a684cb0dfa 0x209425984b1009a 0x20f408a8739003e 0x281c073867b0042)) (q (w 0x50c0a48003028e 0x177c02388848043 0x2c6c37e81a11132 0x9041df82050092) (w 0x8444e856114ba 0x20f450380e70cce 0x209425a84b30962 0x50c00f87fb0006))) (q (q (w 0x2212010c149028e 0x1fec01085e3023a 0x5240a38143003e 0x8ec0a58134809b) (w 0x4235804d113a 0x29c2f088851132 0x7c3fd80210bc6 0x7e0a481470286)) (q (w 0x57407380850cad 0x4e00f80128043 0x852026c01f1659 0x7c3644085803e) (w 0x47600f82648237 0xaba099c01f0795 0x7c0e14135803e 0x50e0ec825e803f))))))) (q (q (q (q (q (q (w 0x51e18c831b1701 0x1c9c0d18833014e 0xc6c18b80e9037e 0x134c0584149860e) (w 0x255439c829b011e 0x20044c8821f010a 0x16c40a4858f028e 0x16d405385d710da)) (q (w 0x406740858a06 0x178c308884f01b2 0x9cc18a80a700e6 0x45c43685030b62) (w 0x6fa000c08510d2 0xc6c18b81590346 0x7fa042c833006e 0x6fc35d819901aa))) (q (q (w 0xc5c18a808f80be 0x87c04740cf8636 0x44198037010a 0x618d8317062a) (w 0x87c00283fb0265 0xc6418d88fc810b 0x4064885c811f 0x23e0be808e81ab)) (q (w 0x20ca06ac03701aa 0x217406a80d98bc2 0x23c06440018002 0x25426040d581b2) (w 0x28441de409582ae 0x3e437989250982 0xc6c18b831501d2 0x35401b80d8828f)))) (q (q (q (w 0x1ec423c824481ab 0x175c425886d0f22 0x51c06cc3190052 0x51e10f800110b2) (w 0x51c4198037019d 0x33e06a885d043e 0x33c40083070129 0xc6c18a800110b2)) (q (w 0x28ac2eb886c8003 0xc540eb88c6812b 0x21844008307062e 0xdc04740cf8002) (w 0x20cc06c80ce811f 0x25442e40cf806e 0x33c07c89bb0636 0x4430808f1066))) (q (q (w 0x23c41985e1062e 0x28ac08c886c811f 0x35442e80f91376 0x218418d8317011e) (w 0x206a000c0cf0002 0x24ba000c0010006 0x211a047c0d3019a 0xdc08b8461052a)) (q (w 0x27c08c8058812b 0x2d942ea8c16819f 0x20643c78027018a 0x35601b81171766) (w 0x1db450380950135 0x354135895505fa 0x2064054878f043e 0x22a04ac0cf006e))))) (q (q (q (q (w 0x45c5d980951282 0xd2045c003006e 0x3d441f83fb00e6 0x9ac1d582a7018a) (w 0x11e404f8155043e 0x1e3c3b688490f5e 0x22c02a80031032 0x65c0324035806e)) (q (w 0x55410f803512aa 0x1540018819013e 0x61a01ac0370116 0x134c2ef884100ce) (w 0x29441f851d0ac6 0x255413782e30222 0x87c01a8133140e 0x55436e89430dde))) (q (q (w 0x11e405686db013e 0x1db41e388490f5e 0x22c02a80031032 0xaec4e14035806e) (w 0x15404f8155006a 0xc01b88190116 0x175c10f861e806b 0xb5c1e64055806a)) (q (w 0xc03e85e10162 0x175c014821f03c6 0x255402a80a7027e 0x17840ec4055806a) (w 0xd42eb821f00aa 0x50c01980a680ab 0xce2f08029131a 0x35c2b38079000d)))) (q (q (q (w 0x2554019813303b6 0xd42eb8055026a 0x712003c003043e 0xa3c2f1803382be) (w 0xa3c2eb8003000e 0x41a003c003000e 0x2b201ac0290006 0x1ebc1e2814108f2)) (q (w 0x212413580071086 0xd442082e30baa 0x269a02ac5df006e 0x163c055874f11b6) (w 0x210428f8055108e 0x1c42182e30bbe 0x175442480031032 0x15601b80350f1e))) (q (q (w 0x28fc2ef816f0dc1 0x81433587af08f2 0x1c42180550622 0xdc2ea884904d6) (w 0xd8c0e84035806a 0x174c021808d1082 0x211c5d982a50106 0x1e3c33587d11032)) (q (w 0x28fc36f88db0db6 0x1c4218c1718ce 0xdc001803500b2 0xd140f240438002) (w 0x281c1c989ed1292 0x2842188099009a 0x48c1ec83df0c1e 0x8c22c80ef0682)))))) (q (q (q (q (q (w 0x20741c2851700d2 0x174c42080730dca 0x1b6c4af86cf0086 0x19ac63380af147e) (w 0x305c03f82db0f5e 0x20ec41a826b00b2 0xdc14788430fa2 0x401a80070006)) (q (w 0xca021c5d70047 0xd401180430052 0x17540dd40238006 0x206401380070cd6) (w 0x8c00180370bae 0x1cc59f893a8067 0xd0431085df1082 0x28cc05b86e1107e))) (q (q (w 0x210c33582a7010e 0xcc02c8849000e 0x8c013878f018a 0xd600180371032) (w 0x43c26440378bc6 0xd042f08073008a 0x1d7406e88870e42 0x6f407581cb0356)) (q (w 0x25c48a80c5087a 0xd433580370212 0xc01180270066 0x8e0538007800e) (w 0x1c001809f00b1 0x1c08c40238046 0x175c03540078046 0xf1c19840238052)))) (q (q (q (w 0xa6003819b0392 0x39a019c00700bd 0x316405c4035800e 0x1c0724037945a) (w 0x11621e80868087 0x2ca02ac0070241 0x1c24280bf06c2 0x1c21740598002)) (q (w 0x19600381a480bf 0x9fa033c0070509 0x1c143406b800e 0x1fe00380c280f3) (w 0x3a2041c0070d81 0x1c079408b800e 0x25600380f8811b 0x186a04bc00701f5))) (q (q (w 0x419540998002 0x28600089488137 0x432052c0011561 0x1c02440ab800e) (w 0x2be00084da8093 0x492058c0070f51 0x1c09440b3800e 0x2fe003812e816f)) (q (w 0x1812061c0070dfd 0x1c15840cf800e 0x35e00080e081ab 0x66a06cc0070381) (w 0x1c0e440dd800e 0x396003816881c3 0x18a073c0010259 0x1c0b04063800e))))) (q (q (q (q (w 0x3ae00381ce81d3 0x752030c00700c1 0x1c01040ef800e 0x3ce00381a68043) (w 0x16a07ac00702c9 0x4078405b800e 0x9600380248003 0x53a023c007008d)) (q (w 0x1c04940f1800e 0x24e1a48186800f 0x2fa01ec03d02f1 0x7644e140f9877e) (w 0xaa4059877a81f7 0x1bd404a40b38efa 0x7c01b40818102 0x534035401f89da))) (q (q (w 0x3a43e040378536 0x71c21b406b8f8e 0x3bc4444095886a 0x22e4006888881d3) (w 0x10ca006c5d70bc6 0x26e2077c3f9019a 0x2600480a3005e 0x3ec00f8177009d)) (q (w 0x1efc03088b3043e 0x2407786ab00f6 0x27c2ea85e31172 0x10e40c08449116e) (w 0x1df2004c79d0006 0x26004801f81d6 0x222403f846d0f7d 0x3fc1d6402f8012)))) (q (q (q (w 0xc402581b10ac6 0x31940068b3700de 0xc2a5821f022e 0x1efa006c8b71112) (w 0x3445983c501d2 0x10e40c0879d0892 0x7a004c009005e 0x39c59b400d8302)) (q (w 0x2f4071809901aa 0x8c42f980790182 0x22a404f815700ea 0xc41488970fd6) (w 0x178c42085b50f3a 0xd433d80430db6 0x78200fc0090092 0xbe001811700a2))) (q (q (w 0x18c052820914a5 0xa742e784d311c2 0x8c43c4829b0542 0x40c594809f0176) (w 0x111c0778b0f0d56 0x30041e284390886 0x7c25c802f1166 0x1c5c35d89a90cf6)) (q (w 0xcc04680350db6 0x20a444b87eb0086 0x1242da879d0006 0x178c420800d0012) (w 0x3a41e3877c8013 0x26004800d8f7e 0x3406785d51171 0x1efc00488b70892)))))))) (q (q (q (q (w 0x6bc02440098f3a 0x20840558826801b 0x31449b81ea803f 0x145a00fc01f0116) (w 0x12b4470402f959e 0xe6c04e40318956 0x45438b404b8a42 0x11c424404f8062)) (q (w 0x2b4c06f40519072 0x1d622681a880df 0x2ab203dc1730b91 0x1fe349824d07b2) (w 0x4ac3f589fd0ff1 0x157c1464099824e 0x273c4214087810e 0x27641c876d1092))) (q (q (w 0x92015c02b00a5 0x2af403340539766 0x20c0ab80010872 0x20fc3c783c308d6) (w 0x10c41d80511092 0x1a92000c0350cf6 0x14649786a100c2 0xf6426980b11611)) (q (w 0x28e2da807b0b92 0x163405b802f15e1 0x26c35e87310146 0xe7c03f835d0142) (w 0x1c3c51f8439080e 0x20ec4218171004a 0x1c9c01989230d76 0x106404687030116)))) (q (q (q (w 0xbe0238820804b 0x2863c283e70ee9 0xf4445f83e71115 0x139c04e82310142) (w 0xd405f89230c4a 0x63a04ec9150066 0x1e14050c51f08f2 0x1845db40a587a2)) (q (w 0x177c04e406180d6 0x2d400b406b8ba6 0x14c63688d9002f 0x19ac03580550012) (w 0x9601280f280a7 0x8a428b834100dd 0x1ea037c4390f6e 0x32c2bb858d07b2))) (q (q (w 0x221c02284970262 0x175403780b50f2e 0x248c35d80250462 0x10e404587270066) (w 0x1754003402580aa 0x111c29a40078cd6 0x1e1c1c28059008a 0xcc49186bb0f6e)) (q (w 0x175400b8055017e 0xc401284b9000e 0x1ac02187170012 0x240a003c0530cd6) (w 0x19ac05f80070baa 0x1fc19a80b8800f 0x1ef4058849709a6 0x178f8e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,343046002743168783593600090277036064890902),(1,183),(2,1121528813870055599),(3,1139542659603259447),(4,1917034),(6,102815948431406),(9,98967590600843),(11,4125980907731111303783369905229024403372245020),(13,80273610948624),(14,1585405621929959504),(15,69521278227975674916429849),(16,1035927973074952234),(17,14429937710),(19,14362787926),(20,16913186903),(21,981902928750108787),(22,9150639005135377096731),(23,981884782714159158),(25,428),(26,432),(27,1396217600518053938),(28,199018853261347),(29,563008783400542234),(30,76171219020307546051502214),(31,12323560077001569042446),(32,940939013525403961419945697309),(33,413),(35,8389353552),(36,1425454),(37,13577312603838975025229),(38,1121515618656944322),(39,7584129083),(40,1135039057291722886),(42,720976),(43,815248847051022351),(45,753681),(46,102814740168732),(47,8389263389),(48,9298276037806315675737),(49,62129386946608),(50,517964540790104090),(51,1396146674501730326),(53,1080993115668373559),(57,15705333875),(58,9298280541962410467443),(59,4243233054552609906714),(60,1396146124410372118),(62,8523359635189950996526),(64,517972787999858726),(65,8389353560),(66,1121528814138876079),(67,1585399024860504152),(68,23623073880),(69,420),(70,416),(71,1135025313731919996),(72,940939013525899367274561101853),(73,8633913992795529773191),(74,8043748798918967836787),(75,58830046847058),(76,1135035756541599779),(77,1805998431794724936),(78,9298239996919433551927),(79,1794162),(80,14020088508102268641309),(81,33984039044767004586132069933040241446742624206928),(82,114857250531368508412354589),(83,1532018),(84,139104395567159),(86,23623073872),(87,299613227610234533879222730786),(88,563012083009781840),(89,70730646769448071912087568),(95,753744),(97,8389361752),(99,69521278376613707965841523),(100,1925234),(101,1753174),(104,9187460449436949430387),(107,1837523629521862681),(108,481941791085092944),(109,120408737923126),(110,16913186896),(112,2064472),(114,1785944),(117,720913),(119,120411020517523),(120,517973337956999210),(122,138554572750906),(124,1712220),(125,9298244509315154444457),(137,8560329705972183736494),(139,16980582641),(140,2072690),(141,98967590625448),(142,72846451475293346767110286),(155,1135044010798555251),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(168,481918149437308975),(173,50033148256285),(186,23624351836),(187,1035927981128999046),(193,9335137971074227364009),(194,517946946456313882),(195,8633913992795529773222),(196,193530959954138),(197,75264524664630714949877934),(200,136905372278899),(202,23287529552),(206,23623065677),(208,91277847448039477437923375),(214,69521278381153046150840435),(217,517946396431958042),(219,235862157623514),(230,12618090910408098897945),(239,183623408033806),(240,623997044324487282064853745838),(276,14362026012),(289,131955757359185),(324,657601420891381775),(356,1414163272303001642),(422,136903694917813),(429,126457260597382),(439,138555108859993),(455,12618090917005437362198),(458,1040455773099180166),(470,8486322025807343861928),(529,465522895143708307142464802077541291606022),(610,136905372786883),(614,14497112150),(639,13087326224),(644,9335174030110903435433),(705,1504261105520877582),(716,78624343506991),(731,136901815607472),(761,11437499272096421175334),(762,9187564043225508806832),(776,75264524642109965081100456),(782,15089887040847405711394),(786,3547451),(809,16912449617),(819,3547439),(821,1966161),(829,3547447),(841,1035946675981140168),(861,3514703),(870,3514711),(871,3383643),(874,3514715),(889,3449191),(897,3416427),(915,3449203),(964,11437499272096421175318),(1010,1504258906229186574),(1021,1135006073687965820),(1131,136354877718617),(1162,16913219677),(1169,3514721),(1185,3416445),(1190,102814740168794),(1194,132503769120943),(1209,1040432130981970062),(1225,132502963200105),(1227,8486484158686758821927),(1241,1040455773099180175),(1255,1585335795895197713),(1298,132506990739625),(1304,2028466291749516060052333485178886),(1354,1121528814205984976),(1373,1558304301117038618),(1415,127008090284167),(1421,8560329705972183711912),(1428,12323397936965328486480),(1433,108203104088588605979025455),(1464,1049465169229701254),(1483,118210855911559),(1495,981902926401323098),(1497,136351924822074),(1505,138554572144733),(1522,1121528813870399654),(1551,56826413423925238221193362),(1590,16643727388),(1591,136354072313945),(1628,131953609809974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x15cc398858d0145 0x22c422384970136 0x5c02f84770f4a 0x10e4203808b0e4e) (w 0x1545e1806101ba 0xa7430e4017817e 0x1e943c2821101ae 0x134c05880630096)) (q (w 0x1e414d817f0b9e 0x40c59480bb0f12 0x3bc00b8b0f00a2 0x8c4027809900c2) (w 0x3d406e809d1786 0x2fc02a8439000e 0xcc35d80090cd6 0x10c38b80350cf6))) (q (q (w 0x5e064800780d6 0x1eda012c0070231 0x1f1c3b189cf013e 0x28404f88908063) (w 0x10c3a480a502b6 0xc601989230062 0x22fc020809f1115 0x1d2407a80310f82)) (q (w 0xd402186d50c4a 0x2400380250066 0xdbc0ba4007802e 0xcc491801781c2) (w 0x2242018c5d3004b 0x265a022c7a5039a 0x12403387890002 0x47c2e6811d0536)))) (q (q (q (w 0x10d4207834d0176 0x10e42668693035a 0xc01a80e10cf6 0xd6c0c884190a06) (w 0xc403a85df0056 0x32a000c5d3000e 0x3242e980010052 0x145407c8a948003)) (q (w 0x4dc2ef8b1b122a 0x174c01884ed010a 0x1c00180010192 0x3c410289928003) (w 0xae0d181a11666 0x1e143b180410ee9 0x1db45d980ea8063 0x11dc14f80ae8083))) (q (q (w 0x101c0cf802d0102 0x61416488d718da 0xefc171803900aa 0x28942b389550a3a) (w 0x5dc5b885f30306 0x87c0c38093029a 0x19ec05480090006 0x23438180350c4a)) (q (w 0x8c4019892302ea 0x400381170082 0xac08587bc805b 0xb4024807702a2) (w 0x1bcc01a86670012 0xcc49181750116 0x1c08b80410462 0x31b4075402b8002))))) (q (q (q (q (w 0xac08c402d8ec6 0x1ebc1e3805e8057 0x1a4a01cc8490eda 0x125c03a857707b2) (w 0x10621c87bd0452 0xbb40858653017d 0xd431281b30592 0x3ec1d6404b8462)) (q (w 0x68c024821f0006 0x12c020404f8332 0x22c39380e10462 0x245402d80308083) (w 0x10c3a480350c4a 0x10404f80318072 0x248c01c8017009e 0x1c01580330daa))) (q (q (w 0x31ba015c0010012 0x175407240418baa 0xb40ba846d0082 0x1c08b80331246) (w 0x2f9401b8004805b 0xc039823103c2 0x1b5433d8031013e 0x9401980350072)) (q (w 0xac003802d0012 0x5ac02440018002 0x1e0f18224800b 0x1842012c9730091) (w 0x78c0f0402b83c6 0xc60f1803c805b 0x44a01ac1e30315 0x11b455d403783c6)))) (q (q (q (w 0x400180da8073 0x1b3c4a18090807b 0x1b9c36d86dd0c4a 0x174c41883c7015a) (w 0x20a401e882108da 0x43b587ad1032 0x17c418403d8006 0x1dac1e387ad0baa)) (q (w 0x2aea020c0030002 0x208407b846d032a 0x1dac01e83c70082 0xc00088190f5a) (w 0x63402685f48003 0xac01b853f0a12 0xae27684cb006a 0x1e6a017c02f1061))) (q (q (w 0x1e6a01ac7610fca 0x201bc797071e 0x178c000403d8bae 0x12617b80008083) (w 0x2025c5e10001 0x404000404d820a 0x14607e8000809f 0x2029c0a70001)) (q (w 0xbe4000400d801a 0x1660da800080ab 0x202dc94d0001 0x174000405f983e) (w 0x8e011800080bb 0xba000c07d0001 0xf40c4402f9972 0x18602080430db6)))))) (q (q (q (q (q (w 0x3b402e803b00b5 0x21c401c87b48077 0x10f400f403990f2 0x48c0348034803f) (w 0x10400f80330d76 0xda01ac023004e 0x9c00f80350176 0x10401180330d9a)) (q (w 0x1943cb403580a6 0x9c00f803d122a 0x8c01a80ed0082 0x17a01ac00300a6) (w 0xf4014403780aa 0x1560118029804e 0x9402580731365 0x140118001001a))) (q (q (w 0x6029803500aa 0x252002c0490b6d 0x11c5d7400d86ae 0x16640918041011e) (w 0x90c04340258002 0x1b340178045003a 0xb2017c0271246 0x72015c0010056)) (q (w 0xe5200ec761078e 0x252016c03d0062 0x10400580d3172e 0x144026800c8017) (w 0x10f43cb400d81a6 0x1b54044803900ca 0x46a018c0331246 0x16409b8007000a)))) (q (q (q (w 0xc0a28036806b 0x1c0028012806f 0x1e09b8035006e 0x9400381b70065) (w 0x401e80410cd6 0x1c0158060800f 0x1e02580730006 0x1043358915017d)) (q (w 0x160c5d74025807a 0x1200dc2890036 0x16408d8021040a 0x30a010c0030332) (w 0x34401f86930872 0x4c15c800500ae 0x6c48a8021006e 0x1d40c88041018e))) (q (q (w 0xf401986bb0012 0x4003804b004a 0xcc491803d002e 0x3342cc8122800b) (w 0x1600080050022 0xc019803d005d 0xc0168000800f 0x7c00e401180e6)) (q (w 0xf402080070022 0x1401380430db6 0xa4005804b0006 0x12c00440058006) (w 0x4ec01e87fb0076 0x1440278139027a 0xf1c0594007800a 0x245405f80950682))))) (q (q (q (w 0x34069804b007a 0x13402880030002 0xc2000c007000a 0x401e89150096) (w 0x14c00280ed009a 0x2001c00f0003 0x640004005802a 0x263ea8000800f)) (q (w 0x21ba005c8550001 0x77c27f400d807a 0x21441c280330d76 0xc025885f0082) (w 0x20c006400f8002 0x421d804110a2 0x108c2428096801b 0xd2c06c83c31462))) (q (q (w 0x3443584c510b6 0x1b340208851033a 0x12c42f80331246 0x4004800b004a) (w 0x14144800e8013 0x22002c0070006 0xe140ef807100da 0x1aec27f804110a2)) (q (w 0x14011884d0066 0xc000804b10be 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h39 h48 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4020,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z354,Z4123,Z354,Z354⟩,(R Z1364 u59 59),(R (R Z2378 u78 78) u112 112),Z3591⟩,⟨(R u79 Z658 79),(R Z1551 u78 78),Z2699,Z3801⟩,⟨(R u18 Z974 18),Z1860,Z2948,(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1223 96),Z2185,Z3335⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1402,Z2537,Z3639⟩,⟨(R u79 Z761 79),(R u98 (R u65 Z1694 65) 98),Z2756,Z3831⟩,⟨Z1037,(R u34 Z1924 34),Z2990,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4060,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1273,(R u48 Z2235 48),Z3452⟩,⟨⟨Z520,Z4165,Z520,Z520⟩,Z1448,(R (R Z2620 u55 55) u59 59),Z3704⟩,⟨(R u82 Z907 82),Z1746,Z2794,Z3862⟩,⟨Z1075,(R u48 (R u39 Z2013 39) 48),Z3111,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z262,Z4095,Z262,Z262⟩,(R u82 Z1316 82),(R u125 Z2321 125),Z3539⟩,⟨Z574,(R Z1494 u95 95),Z2664,Z3761⟩,⟨Z948,(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128),(R (R Z3895 u72 72) u76 76)⟩,⟨Z1126,Z2071,(R u127 (R u125 Z3165 125) 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4026,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1186,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨⟨(R Z375 u16 16),Z4128,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1369,(R u48 (R Z2456 u47 47) 48),Z3596⟩,⟨Z677,(R (R Z1574 u15 15) u32 32),Z2710,Z3808⟩,⟨(R u18 Z986 18),(R u39 Z1868 39),Z2958,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z113,Z4045,Z113,Z113⟩,Z1236,(R (R Z2196 u47 47) u59 59),Z3343⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1414,(R u34 (R u18 Z2551 18) 34),Z3654⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1724 34),Z2763,Z3839⟩,⟨Z1044,(R u98 Z1943 98),Z2995,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1283,(R u48 Z2242 48),Z3489⟩,⟨(R Z538 u15 15),(R Z1469 u61 61),(R (R Z2641 u119 119) u123 123),Z3718⟩,⟨(R u82 Z914 82),Z1754,Z2804,Z3873⟩,⟨(R u18 Z1083 18),(R u39 Z2021 39),(R (R Z3118 u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,(R u82 Z1325 82),(R u48 Z2331 48),Z3546⟩,⟨(R Z590 u16 16),Z1508,Z2671,Z3765⟩,⟨Z960,(R u34 Z1815 34),(R Z2911 u128 128),(R Z3900 u72 72)⟩,⟨(R Z1151 u55 55),Z2080,Z3195,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,(R u98 Z2154 98),Z3318⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1388 u95 95),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3610⟩,⟨(R Z692 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3816⟩,⟨(R u82 Z1007 82),(R Z1901 u103 103),Z2968,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,Z1424,(R u98 (R u82 Z2577 82) 98),Z3675⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2776,Z3847⟩,⟨Z1052,(R u39 Z1959 39),Z3015,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1288,(R (R Z2272 u76 76) u112 112),Z3496⟩,⟨(R u79 Z555 79),(R Z1473 u61 61),(R (R Z2646 u119 119) u123 123),Z3735⟩,⟨Z924,Z1766,Z2872,Z3878⟩,⟨(R u18 Z1095 18),(R u48 Z2031 48),(R u127 (R u125 Z3151 125) 127),Z3985⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4114,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1337,(R u48 Z2341 48),Z3572⟩,⟨Z625,Z1520,Z2680,Z3786⟩,⟨Z964,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R Z3905 u72 72)⟩,⟨(R Z1155 u55 55),Z2089,(R Z3201 u61 61),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1212,Z2170,Z3325⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1393 u95 95) u123 123),Z2511,Z3632⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1668 1) 34),(R u125 Z2744 125),Z3827⟩,⟨Z1023,(R u34 Z1912 34),Z2977,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z146,Z4055,Z146,Z146⟩,Z1262,Z2223,Z3428⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4161,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R u96 Z1433 96),Z2594,Z3684⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2782,Z3858⟩,⟨Z1064,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3092 u59 59),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4091,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨(R Z562 u76 76),Z1490,Z2654,Z3756⟩,⟨Z936,(R Z1794 u103 103),(R Z2884 u55 55),Z3883⟩,⟨(R u82 Z1113 82),Z2064,(R u127 (R u125 Z3161 125) 127),Z3992⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4119,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1347,(R u48 Z2345 48),Z3578⟩,⟨Z638,(R u96 Z1528 96),Z2691,Z3793⟩,⟨Z969,Z1852,(R u125 Z2943 125),(R Z3911 u72 72)⟩,⟨Z1167,Z2103,(R u125 Z3212 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4021,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨⟨Z356,Z4125,Z356,Z356⟩,(R Z1365 u59 59),(R (R Z2379 u78 78) u112 112),Z3593⟩,⟨(R u79 Z659 79),(R u63 Z1566 63),Z2700,Z3803⟩,⟨(R u18 Z981 18),Z1862,(R u125 Z2955 125),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1226 96),(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,Z2538,Z3641⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2757,Z3833⟩,⟨Z1038,Z1929,Z2991,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1274,(R u48 Z2236 48),Z3456⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1450,Z2624,Z3706⟩,⟨(R u82 Z909 82),(R u39 Z1751 39),Z2795,Z3863⟩,⟨Z1076,(R u48 (R u39 Z2016 39) 48),Z3112,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4096,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3540⟩,⟨Z575,Z1500,Z2665,Z3762⟩,⟨Z950,(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),(R (R Z3896 u72 72) u78 78)⟩,⟨Z1129,Z2074,(R u127 (R u125 Z3166 125) 127),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1188,Z2140,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z378 u16 16),Z4129,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1370,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3602⟩,⟨Z681,(R u96 (R u80 Z1644 80) 96),Z2719,Z3809⟩,⟨(R u82 Z997 82),Z1872,(R Z2962 u123 123),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,Z2198,Z3361⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,(R Z1415 u32 32),(R u34 (R u18 Z2557 18) 34),Z3660⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2767,Z3840⟩,⟨Z1045,(R u98 Z1944 98),Z3003,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1285,Z2252,Z3491⟩,⟨(R u79 Z550 79),(R Z1470 u61 61),(R (R Z2642 u119 119) u123 123),Z3719⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),Z2859,Z3874⟩,⟨(R u18 Z1087 18),(R u48 Z2025 48),(R (R Z3119 u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z303,Z4100,Z303,Z303⟩,(R u82 Z1328 82),(R u48 Z2332 48),Z3553⟩,⟨(R Z591 u16 16),Z1509,Z2673,Z3773⟩,⟨Z961,Z1824,Z2912,(R Z3901 u72 72)⟩,⟨(R Z1152 u55 55),Z2083,(R Z3198 u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1201,(R u98 Z2157 98),Z3319⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),(R u48 (R Z2461 u16 16) 48),Z3611⟩,⟨(R Z693 u16 16),Z1659,(R (R Z2726 u55 55) u61 61),Z3817⟩,⟨(R u82 Z1009 82),Z1905,Z2969,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,(R u96 Z1425 96),(R u98 (R u82 Z2583 82) 98),Z3680⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2778,Z3848⟩,⟨Z1053,(R u39 Z1962 39),Z3016,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1293 18),(R (R Z2274 u76 76) u112 112),Z3498⟩,⟨(R u79 Z556 79),Z1478,Z2647,Z3738⟩,⟨Z926,Z1770,(R Z2880 u55 55),Z3880⟩,⟨(R u82 Z1103 82),(R (R (R Z2059 u72 72) u103 103) u112 112),(R u127 (R u125 Z3152 125) 127),Z3986⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4116,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1341,(R u48 Z2342 48),Z3574⟩,⟨Z626,(R Z1521 u32 32),Z2681,Z3787⟩,⟨Z965,(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),(R Z3907 u72 72)⟩,⟨Z1156,Z2093,(R u125 Z3208 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u96 Z1213 96),Z2172,Z3327⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1394,Z2512,Z3633⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3828⟩,⟨Z1025,(R u34 Z1916 34),Z2978,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,Z1264,(R u48 Z2229 48),Z3437⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,(R u96 Z1438 96),(R (R Z2615 u55 55) u59 59),Z3686⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2783,Z3859⟩,⟨Z1065,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3093 u59 59),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z244,Z4092,Z244,Z244⟩,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z567,(R u125 Z1491 125),Z2655,Z3758⟩,⟨Z937,(R Z1795 u103 103),Z2897,Z3884⟩,⟨(R u82 Z1115 82),Z2065,(R u127 (R u125 Z3162 125) 127),Z3995⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4120,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1349,Z2361,Z3579⟩,⟨(R Z639 u15 15),(R u96 Z1530 96),Z2693,Z3794⟩,⟨Z970,(R u39 Z1854 39),(R u125 Z2944 125),(R Z3912 u72 72)⟩,⟨(R Z1176 u95 95),Z2106,Z3221,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4023,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1182,(R u34 Z2126 34),(R u63 Z3266 63)⟩,⟨⟨Z365,Z4126,Z365,Z365⟩,(R Z1366 u59 59),(R u48 Z2446 48),Z3594⟩,⟨(R u79 Z660 79),(R u63 Z1568 63),Z2706,Z3805⟩,⟨(R u18 Z983 18),(R u39 Z1866 39),(R u125 Z2956 125),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1231 u72 72),(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,Z2539,Z3642⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2761,Z3835⟩,⟨Z1039,(R u98 Z1932 98),Z2992,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1277,(R u48 Z2240 48),Z3458⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1453,Z2630,Z3708⟩,⟨(R u82 Z910 82),(R u39 Z1752 39),Z2799,Z3866⟩,⟨(R u18 Z1077 18),(R u48 (R u39 Z2019 39) 48),Z3113,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4097,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1322 82),Z2329,Z3542⟩,⟨(R Z587 u16 16),Z1506,Z2666,Z3763⟩,⟨Z951,(R u34 Z1803 34),(R (R Z2909 u119 119) u128 128),(R Z3898 u72 72)⟩,⟨Z1132,Z2076,(R u125 Z3175 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R u98 Z2145 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z379 u16 16),Z4130,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1375,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3604⟩,⟨Z688,(R u96 (R u80 Z1646 80) 96),(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨(R u82 Z998 82),Z1877,Z2965,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,Z2200,Z3384⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,(R Z1420 u32 32),(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2768,Z3841⟩,⟨Z1046,(R u98 Z1948 98),Z3004,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4082,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1286,Z2257,Z3493⟩,⟨(R u79 Z551 79),(R Z1471 u61 61),(R Z2644 u123 123),Z3722⟩,⟨Z917,(R u39 Z1764 39),Z2870,Z3875⟩,⟨(R u18 Z1089 18),(R u48 Z2028 48),(R (R Z3120 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4101,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1329 82),(R u48 Z2333 48),Z3560⟩,⟨Z618,Z1510,Z2678,Z3774⟩,⟨Z962,(R u98 Z1826 98),Z2920,(R Z3902 u72 72)⟩,⟨(R Z1153 u55 55),Z2086,(R Z3199 u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1203 u32 32),(R u98 Z2158 98),Z3321⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1390 u95 95) u123 123),Z2488,Z3613⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),(R u125 Z2731 125),Z3823⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2971,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4159,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,(R u96 Z1427 96),(R u98 (R u82 Z2586 82) 98),Z3682⟩,⟨(R u18 Z885 18),(R u98 Z1736 98),Z2779,Z3849⟩,⟨Z1057,(R u39 Z1965 39),Z3071,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4089,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),(R (R Z2275 u76 76) u112 112),Z3500⟩,⟨(R u79 Z557 79),(R u125 Z1480 125),Z2652,Z3739⟩,⟨Z934,Z1780,(R Z2881 u55 55),Z3881⟩,⟨(R u82 Z1107 82),(R (R (R Z2061 u72 72) u103 103) u112 112),(R u127 (R u125 Z3153 125) 127),Z3990⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4117,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1342,(R u48 Z2343 48),Z3575⟩,⟨Z627,(R Z1526 u32 32),Z2682,Z3789⟩,⟨Z966,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),(R Z3908 u72 72)⟩,⟨Z1158,Z2094,(R u125 Z3210 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2174,Z3328⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1397,Z2513,Z3635⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 (R u65 Z1689 65) 98),Z2753,Z3829⟩,⟨Z1027,(R u34 Z1917 34),Z2984,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,Z1265,(R u48 Z2230 48),Z3439⟩,⟨⟨Z515,Z4163,Z515,Z515⟩,(R Z1444 u76 76),(R (R Z2616 u55 55) u59 59),Z3697⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2788,Z3860⟩,⟨Z1070,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3094 u59 59),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z249,Z4093,Z249,Z249⟩,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨Z568,(R u125 Z1492 125),Z2656,Z3759⟩,⟨Z938,Z1799,Z2898,Z3885⟩,⟨(R u82 Z1120 82),Z2067,(R u127 (R u125 Z3163 125) 127),Z3996⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4121,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1353,Z2363,Z3582⟩,⟨(R u79 Z656 79),(R u96 Z1539 96),Z2696,Z3799⟩,⟨(R u18 Z971 18),(R u39 Z1855 39),(R u125 Z2945 125),(R Z3913 u72 72)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2111,(R Z3229 u128 128),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4024,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1185,(R u34 Z2128 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z374 u16 16),Z4127,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1367 u59 59),(R u48 Z2449 48),Z3595⟩,⟨(R Z669 u78 78),(R u63 Z1571 63),Z2707,Z3806⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),(R u125 Z2957 125),(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1410,Z2541,Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),Z2762,Z3837⟩,⟨Z1043,(R u98 Z1942 98),Z2994,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1282,(R u48 Z2241 48),Z3488⟩,⟨(R Z534 u15 15),Z1464,Z2636,Z3716⟩,⟨(R u82 Z912 82),(R u39 Z1753 39),Z2800,Z3868⟩,⟨(R u18 Z1081 18),(R u48 (R u39 Z2020 39) 48),Z3117,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4098,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R u82 Z1323 82),(R u48 Z2330 48),Z3543⟩,⟨(R Z588 u16 16),Z1507,Z2670,Z3764⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),(R Z3899 u72 72)⟩,⟨Z1135,Z2077,Z3177,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1192,(R u98 Z2151 98),Z3317⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,Z1381,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3606⟩,⟨Z691,(R u96 (R u80 Z1649 80) 96),(R (R Z2722 u55 55) u61 61),Z3813⟩,⟨(R u82 Z1000 82),Z1898,Z2966,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,Z2205,Z3392⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,(R u96 Z1421 96),(R u34 (R u18 Z2561 18) 34),Z3672⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2773,Z3842⟩,⟨Z1051,Z1955,Z3007,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z218,Z4083,Z218,Z218⟩,Z1287,(R (R Z2271 u76 76) u112 112),Z3495⟩,⟨Z554,(R Z1472 u61 61),(R (R Z2645 u119 119) u123 123),Z3733⟩,⟨Z922,(R u39 Z1765 39),Z2871,Z3876⟩,⟨(R u18 Z1094 18),(R u48 Z2029 48),(R (R Z3122 u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨Z306,Z4102,Z306,Z306⟩,(R u82 Z1332 82),Z2339,Z3569⟩,⟨Z624,Z1519,Z2679,Z3784⟩,⟨Z963,(R u98 Z1827 98),Z2922,(R Z3904 u72 72)⟩,⟨(R Z1154 u55 55),Z2088,(R Z3200 u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1210 96),Z2166,Z3323⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1392 u95 95) u123 123),Z2499,Z3620⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),(R u125 Z2735 125),Z3826⟩,⟨Z1021,(R u34 Z1911 34),Z2972,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4160,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,Z1429,(R u98 (R u82 Z2587 82) 98),Z3683⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2781,Z3854⟩,⟨Z1063,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3086,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4090,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2276,Z3517⟩,⟨Z558,(R u125 Z1482 125),Z2653,Z3741⟩,⟨Z935,Z1792,(R Z2883 u55 55),Z3882⟩,⟨(R u82 Z1109 82),(R (R (R Z2062 u72 72) u103 103) u112 112),(R u127 (R u125 Z3154 125) 127),Z3991⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4118,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1346,(R u48 Z2344 48),Z3577⟩,⟨Z628,(R u96 Z1527 96),Z2690,Z3792⟩,⟨Z967,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),(R Z3910 u72 72)⟩,⟨Z1161,Z2102,(R u125 Z3211 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1217 96),Z2179,Z3333⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,Z2525,Z3637⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 (R u65 Z1692 65) 98),Z2755,Z3830⟩,⟨Z1032,(R u34 Z1922 34),Z2989,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,Z1267,Z2233,Z3445⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1447,(R (R Z2619 u55 55) u59 59),Z3703⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),Z2793,Z3861⟩,⟨Z1074,Z2011,(R Z3096 u59 59),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z261,Z4094,Z261,Z261⟩,Z1311,(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨Z573,(R u125 Z1493 125),Z2657,Z3760⟩,⟨Z940,(R u34 Z1800 34),Z2904,Z3886⟩,⟨(R u82 Z1121 82),Z2070,(R u127 (R u125 Z3164 125) 127),Z3997⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4122,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1363 u59 59),(R (R Z2377 u78 78) u112 112),Z3585⟩,⟨(R u79 Z657 79),(R u96 Z1541 96),Z2697,Z3800⟩,⟨(R u18 Z972 18),(R u39 Z1856 39),Z2946,(R Z3914 u72 72)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2115,(R u63 Z3236 63),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
