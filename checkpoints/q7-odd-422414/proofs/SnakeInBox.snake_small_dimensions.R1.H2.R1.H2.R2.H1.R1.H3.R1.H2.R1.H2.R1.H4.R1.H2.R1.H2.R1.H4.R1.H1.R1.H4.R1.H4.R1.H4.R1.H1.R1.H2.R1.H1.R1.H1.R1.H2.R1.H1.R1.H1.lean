import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 7046897705) (lf 14832738507) (lf 134156727763122)) (node (lf 96216999387271) (lf 3288719405) (lf 6241853525) (lf 3326245)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 123709890977997) (lf 3244381)) (node (lf 10551960966121102983190) (lf 1433759) (lf 66528037642281) (lf 86871619387416))) (node (node (lf 11208351879) (lf 32438747488267) (lf 1504253957554880526) (lf 66527500640313)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3359031)) (node (lf 828750302635262088) (lf 3825655833) (lf 778331) (lf 3178857)) (node (lf 18143888220177) (lf 14228750536) (lf 1630362445917470762) (lf 128653330300956))) (node (node (lf 9597722763) (lf 1053937981860438154) (lf 132506252353737) (lf 1056889)) (node (lf 7748434236364146507923) (lf 133602810945683) (lf 66526426882073) (lf 3506497)) (node (lf 87421711769747) (lf 1116994424628740248) (lf 123709823778976) (lf 3178869)) (node (lf 123705863905425) (lf 5973286983) (lf 1639371844329504812) (lf 136351119769646))) (node (node (lf 1171471) (lf 15906218125) (lf 12470512453668838203410) (lf 3547567)) (node (lf 47832447000599) (lf 93091568025198314593337364) (lf 12765570287405265141786) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1612345848116297766) (lf 3506559)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 132506990739664) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15906513101) (lf 66528306159669)) (node (lf 783713206245908614) (lf 62125695688721) (lf 16443416787) (lf 3162411)) (node (lf 6715326495144419672198) (lf 12416639155) (lf 123709890928797) (lf 3490145)) (node (lf 88521357615255) (lf 4094042145) (lf 136905372803303) (lf 123155503644696))) (node (node (lf 13356032135) (lf 10994520702001000833034) (lf 6510223433) (lf 13872528070709319761976)) (node (lf 5570224147) (lf 1466419) (lf 118211594469526) (lf 3506487)) (node (lf 50029859676187) (lf 3825639449) (lf 778271) (lf 3457387)) (node (lf 2214797329) (lf 6912925767) (lf 130307900334251) (lf 100066161770526))) (node (node (lf 10403045515) (lf 7315234859) (lf 1080987069898653896) (lf 3162371)) (node (lf 117108525703317) (lf 837769598330101906) (lf 66526963769417) (lf 3227973)) (node (lf 120407060603027) (lf 33539064487963) (lf 63229100089443) (lf 3252619)) (node (lf 1482921) (lf 14027399367) (lf 132507057627309) (lf 123157516910646))) (node (node (lf 25840603766799) (lf 26941189316623) (lf 133605361361107) (lf 3522845)) (node (lf 30238650327047) (lf 12685090997) (lf 120960977617050) (lf 3408215)) (node (lf 121508719730829) (lf 4094074909) (lf 128108608413863) (lf 86871082516496)) (node (lf 127004935774343) (lf 129207314768011) (lf 1990771) (lf 1753174)))) (node (node (node (node (lf 2617368583) (lf 1982578) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 8707854109071898132620) (lf 136905641320629)) (node (lf 97316511015053) (lf 7583703081) (lf 16443416725) (lf 3457327)) (node (lf 101715094462613) (lf 12282388647) (lf 1008927827197264028) (lf 3260771)) (node (lf 720663361889681550) (lf 1441222253529727008) (lf 136904835915945) (lf 136349643374616))) (node (node (lf 900812294115631238) (lf 102815948431499) (lf 7583965201) (lf 16712106168)) (node (lf 10403094675) (lf 32439284424723) (lf 118211594469526) (lf 3506491)) (node (lf 50029859659795) (lf 8120639513) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 88521357631633) (lf 127008023060679) (lf 129758144512170) (lf 123155906297886))) (node (node (lf 13624369291) (lf 11879686315) (lf 50033618231379) (lf 3260675)) (node (lf 954862087519248530) (lf 1089973376620322962) (lf 103972048137830297449857048) (lf 3162443)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 133606435250403) (lf 3187075)) (node (lf 30239724216359) (lf 14027399305) (lf 62129722695729) (lf 136351656640566))) (node (node (lf 2080497675) (lf 1360113478899384334) (lf 133605361344659) (lf 3473695)) (node (lf 84023517546404981246148614) (lf 16443220149) (lf 53332555817045) (lf 3178841)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 127558852591782) (lf 119856431841296)) (node (lf 819750800968704134) (lf 1679437) (lf 1666395641519685682) (lf 136354072559706)))) (node (node (node (lf 4765048839) (lf 1400875) (lf 5033746447) (lf 134706416484532)) (node (lf 7674566190327676371080) (lf 132503030849705) (lf 48934106488855) (lf 3162419)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 6510338135) (lf 3424615)) (node (lf 53328528793629) (lf 178126521466952) (lf 1117020816129196200) (lf 102265050841116))) (node (node (lf 2885804043) (lf 129204361715851) (lf 62128917192721) (lf 1056863)) (node (lf 14161207443) (lf 11289920813158069854226) (lf 66526963769431) (lf 3375425)) (node (lf 50031738707987) (lf 136901614280857) (lf 123709890896033) (lf 3539313)) (node (lf 123705863954577) (lf 117661167575174) (lf 1941613) (lf 136350046027806))) (node (node (lf 95117487743115) (lf 11879686285) (lf 63227757748243) (lf 3350935)) (node (lf 17044108140551) (lf 7852171315) (lf 50033349713947) (lf 3440975)) (node (lf 6862900449933387776138) (lf 12550824107) (lf 1892455) (lf 3383707)) (node (lf 56628540203047) (lf 7181279307) (lf 13577380161132188794928) (lf 123157785346106))) (node (node (lf 3154239495) (lf 11879702695) (lf 1744981) (lf 3195173)) (node (lf 118208171548823) (lf 31339772796967) (lf 53332555702301) (lf 3473755)) (node (lf 18144022454295) (lf 1532079) (lf 62129454243881) (lf 131951059927056)) (node (lf 3288670247) (lf 6241787981) (lf 134706483585203) (lf 131956428636256))))) (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 11879653543) (lf 15906480331) (lf 133605831098546)) (node (lf 711647915559436422) (lf 3288719401) (lf 7852466261) (lf 3162407)) (node (lf 118208171532423) (lf 1396146674501828630) (lf 123709890977949) (lf 3342685)) (node (lf 10551960966121102983182) (lf 102266796621982) (lf 13282160193960348811304) (lf 100065759117336))) (node (node (lf 13355835527) (lf 58827831894059) (lf 1712209) (lf 13872528070710125199448)) (node (lf 1204243) (lf 1080961229026328744) (lf 12617996332616565440534) (lf 3408183)) (node (lf 1269787) (lf 8120639543) (lf 6376087583) (lf 3211625)) (node (lf 2214830105) (lf 1630279) (lf 1630362445917274154) (lf 131951865233436))) (node (node (lf 10403029131) (lf 1417261) (lf 123709085524113) (lf 8657969249)) (node (lf 29139004497941) (lf 133603213631667) (lf 66526963769429) (lf 3522881)) (node (lf 87421711769739) (lf 1116994424628641944) (lf 15101198496) (lf 3277173)) (node (lf 725166411895472272) (lf 7047028807) (lf 132507057873101) (lf 1425454))) (node (node (lf 17043571204107) (lf 1433647) (lf 120410953392339) (lf 3383707)) (node (lf 30238650327059) (lf 12416622771) (lf 121510733439179) (lf 3277139)) (node (lf 121506840682651) (lf 4094124085) (lf 1612345848116068390) (lf 3539327)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 132506990739632) (lf 1523770)))) (node (node (node (node (lf 9799024774) (lf 1917034) (lf 9799024774) (lf 9799024774)) (lf 12416589993) (lf 14027432077) (lf 1675403390463148084)) (node (lf 1187857) (lf 3288702993) (lf 14295916693) (lf 3244331)) (node (lf 1253401) (lf 101717107957927) (lf 123709890863261) (lf 3514795)) (node (lf 10805829787) (lf 3825606689) (lf 132506789404873) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 10994736874783114616842) (lf 7583965257) (lf 136905641238713)) (node (lf 3422773267) (lf 32439284441139) (lf 14430126230) (lf 3522871)) (node (lf 32437539397643) (lf 8120639541) (lf 1843297) (lf 3178861)) (node (lf 6509830169) (lf 5839052807) (lf 130307900137643) (lf 102265185058846))) (node (node (lf 11476787339) (lf 4094042157) (lf 1008921229187940496) (lf 3187075)) (node (lf 117110136348821) (lf 1089973376620331187) (lf 53332287234073) (lf 3293509)) (node (lf 102814874558603) (lf 33539064422427) (lf 194620672491619) (lf 3375481)) (node (lf 1482925) (lf 15638012103) (lf 130307833036972) (lf 126456051843126))) (node (node (lf 2080514063) (lf 25841409253391) (lf 133605361377491) (lf 3359007)) (node (lf 47830836371463) (lf 12416622741) (lf 120960977551514) (lf 3424599)) (node (lf 6936696433977169445004) (lf 11658617006051033448476) (lf 127558852821190) (lf 95667175669776)) (node (lf 127005875364007) (lf 128657491853515) (lf 63228563054643) (lf 123159932829786)))) (node (node (node (node (lf 4764852231) (lf 2031736) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 5436432455) (lf 134706483601589)) (node (lf 97316511015049) (lf 7583703057) (lf 1098999269653364884) (lf 3506479)) (node (lf 101715631349911) (lf 12282388631) (lf 995415378645057692) (lf 3309923)) (node (lf 1318945) (lf 1441222253529661472) (lf 136905372803273) (lf 1245208))) (node (node (lf 900812294652502150) (lf 129205167038635) (lf 62128917192781) (lf 136905574121656)) (node (lf 14161191059) (lf 63225878470707) (lf 53332287348821) (lf 3522875)) (node (lf 32437673615371) (lf 136901614297269) (lf 106390194929471084095537184) (lf 3375473)) (node (lf 123705863954589) (lf 118210990497927) (lf 129758144315562) (lf 126454441230366))) (node (node (lf 13624500363) (lf 12684992683) (lf 63227757764691) (lf 3285391)) (node (lf 1237015) (lf 1482805) (lf 1794139) (lf 3293515)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 15705358563) (lf 3219847)) (node (lf 56628003282983) (lf 15638012041) (lf 62129454063665) (lf 1490998))) (node (node (lf 3154239499) (lf 1360112928808026126) (lf 981902380739747986) (lf 3490079)) (node (lf 87421443301523) (lf 16443154581) (lf 53332555817037) (lf 3359067)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 127008761233574) (lf 123154966773776)) (node (lf 1035927981531660455) (lf 5436448843) (lf 1666395090623021106) (lf 1785946)))) (node (node (node (lf 10134560903) (lf 32438747504683) (lf 1504253957957566534) (lf 136355885252788)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 47834326425623) (lf 3277107)) (node (lf 720660063086346376) (lf 1515577) (lf 794719) (lf 3457383)) (node (lf 2214846489) (lf 1679561) (lf 1117024664621220008) (lf 119857237147676))) (node (node (lf 5033287691) (lf 129205167022219) (lf 132506252353741) (lf 25636634718)) (node (lf 12013756563) (lf 11289920815357093109778) (lf 53332287348761) (lf 3408193)) (node (lf 50031738707979) (lf 136901614182553) (lf 15101296848) (lf 3359091)) (node (lf 88521223381137) (lf 126457260597382) (lf 62129722712141) (lf 1294366))) (node (node (lf 95118293082253) (lf 15906250925) (lf 63228026183699) (lf 3449251)) (node (lf 30238650343447) (lf 4094107701) (lf 12765570287955625001034) (lf 3457359)) (node (lf 8043618171440365453450) (lf 12550824091) (lf 57731273482279) (lf 3408255)) (node (lf 56628003266567) (lf 7181393995) (lf 13577380161131920359472) (lf 126456320278586))) (node (node (lf 3154370575) (lf 11745452199) (lf 5973385299) (lf 3227941)) (node (lf 118207768879239) (lf 31339772796951) (lf 12839352759550854397980) (lf 3490139)) (node (lf 18144022454287) (lf 1532063) (lf 66527500755017) (lf 136349106503696)) (node (lf 3825541159) (lf 7315529805) (lf 133605898215603) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 1884262) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 13758980237) (lf 2007157)) (node (lf 783705509597364358) (lf 3288719377) (lf 7852499029) (lf 3211559)) (node (lf 118209782210711) (lf 1396146674501730326) (lf 121510733455517) (lf 3318163)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 13282196222757367775272) (lf 102264782405656))) (node (node (lf 11208417415) (lf 58827026554891) (lf 6510223437) (lf 13872528070710125199416)) (node (lf 1812127763) (lf 1080961229026328720) (lf 118211661586583) (lf 3424567)) (node (lf 17044376608779) (lf 66524279136297) (lf 778327) (lf 3342697)) (node (lf 2214830097) (lf 5839069255) (lf 1630361895557480490) (lf 136349911810076))) (node (node (lf 11476770955) (lf 3288703019) (lf 132505178546321) (lf 1056881)) (node (lf 86321931657363) (lf 133602945163411) (lf 53332287332377) (lf 3547567)) (node (lf 120407194837147) (lf 1531963) (lf 123709823778976) (lf 3309941)) (node (lf 160532187676712) (lf 7047094345) (lf 132507057873069) (lf 102266795671606))) (node (node (lf 17043571204103) (lf 26941189349415) (lf 133605092925651) (lf 3211543)) (node (lf 47830836371475) (lf 12685058227) (lf 120960977617098) (lf 3342675)) (node (lf 86322065875085) (lf 4094124077) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 127005338443943) (lf 120410282221707) (lf 132506990543024) (lf 119861129461846)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 15906611405) (lf 1675405039931916340)) (node (lf 44533509398543) (lf 7583703085) (lf 16443482325) (lf 3309867)) (node (lf 48929945346069) (lf 101717107957911) (lf 1008927827197329612) (lf 3539297)) (node (lf 10805829783) (lf 1441184869865881632) (lf 132506789404841) (lf 128653061865496))) (node (node (lf 84122371432583) (lf 10994736881380184383498) (lf 7584096337) (lf 16712106216)) (node (lf 5570256915) (lf 63225610018867) (lf 118211594469526) (lf 3359035)) (node (lf 50031738724379) (lf 3825541145) (lf 53332555800657) (lf 3244397)) (node (lf 6509830161) (lf 6912794631) (lf 129207851638955) (lf 117658348077086))) (node (node (lf 13624270987) (lf 7315267629) (lf 1080978823225868432) (lf 3195139)) (node (lf 954848893111279762) (lf 1089971177462849682) (lf 66526963769369) (lf 3342661)) (node (lf 120407060603019) (lf 32439015923739) (lf 194621209362531) (lf 3424633)) (node (lf 12081004712) (lf 13490512009) (lf 131957301805228) (lf 128655075131446))) (node (node (lf 3154255887) (lf 1360113478899417126) (lf 120410953375891) (lf 3408159)) (node (lf 47832447049751) (lf 16443187381) (lf 120410617757850) (lf 3490135)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 127558852821158) (lf 100065222246416)) (node (lf 127005338427527) (lf 119860459298954) (lf 1666395641519816786) (lf 126458467762266)))) (node (node (node (lf 2617434119) (lf 15637749897) (lf 5436432399) (lf 136905641074869)) (node (lf 114909770817677) (lf 91882494582086001678942224) (lf 1761367) (lf 3522863)) (node (lf 101715631349909) (lf 100617327796375) (lf 1008927826794610844) (lf 3342691)) (node (lf 18144022470673) (lf 1441222253261226016) (lf 136905372803241) (lf 86871887822876))) (node (node (lf 1138699) (lf 129204227498123) (lf 62128917192777) (lf 16712007864)) (node (lf 10403111059) (lf 63225610002451) (lf 66526426882133) (lf 3277117)) (node (lf 50029859659787) (lf 136901614297257) (lf 106390194929471084095471648) (lf 3457393)) (node (lf 88521357598865) (lf 127007083520135) (lf 1062978719843958954) (lf 128653464518686))) (node (node (lf 7453250302387237781643) (lf 15906218155) (lf 63228026216531) (lf 3293443)) (node (lf 17044108140563) (lf 3825639475) (lf 51133398278219) (lf 3359055)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 16242229475) (lf 3416479)) (node (lf 56628540153895) (lf 1663051) (lf 13577380161132188991568) (lf 117660227125306))) (node (node (lf 25840603750407) (lf 97318524510375) (lf 1089988771796639890) (lf 3522847)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 53332555816989) (lf 3391835)) (node (lf 8117414157133615890572) (lf 103916332482716) (lf 1908841) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 6241755211) (lf 134706483716307) (lf 126458870415456)))) (node (node (node (lf 13355786375) (lf 58827026571307) (lf 1504253957957566478) (lf 2039929)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 12617996333166656897094) (lf 3309875)) (node (lf 828750302635278484) (lf 3825655861) (lf 6510338079) (lf 3506535)) (node (lf 2214846481) (lf 1745097) (lf 1925227) (lf 123155772080156))) (node (node (lf 2885902347) (lf 837765199746654346) (lf 123709085556881) (lf 8658034801)) (node (lf 14161240211) (lf 133602945179827) (lf 66526426882121) (lf 3440961)) (node (lf 85231410240267290920763402) (lf 833265998702641304) (lf 123709823778976) (lf 3391859)) (node (lf 123705863938201) (lf 1646665) (lf 62129722712109) (lf 100067235512366))) (node (node (lf 112710479126669) (lf 12684992653) (lf 12470404365078758055954) (lf 3482023)) (node (lf 47830836387863) (lf 7852204085) (lf 12765570287955625000986) (lf 3490127)) (node (lf 8043618172539877081226) (lf 12550758555) (lf 56631493189671) (lf 3441023)) (node (lf 56628540137479) (lf 6107521035) (lf 132507057856721) (lf 128655343566906))) (node (node (lf 87420906365067) (lf 792729753094504590) (lf 6241820755) (lf 3260709)) (node (lf 118209782161559) (lf 31339772698647) (lf 12839366271999003951132) (lf 3539291)) (node (lf 18144022421519) (lf 1499311) (lf 66527500754985) (lf 1179664)) (node (lf 3825606697) (lf 7315628109) (lf 134156727894226) (lf 1835104))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 14832771277) (lf 66528306159701)) (node (lf 783713206245908618) (lf 7583703087) (lf 14832804051) (lf 3309863)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 121510733389981) (lf 3375457)) (node (lf 10551960965571011592206) (lf 4094107681) (lf 13282196226605859799080) (lf 119856968712216))) (node (node (lf 13355901063) (lf 58827831861259) (lf 7583965261) (lf 13872528070710125068344)) (node (lf 3422740499) (lf 1080961229026295952) (lf 14430126278) (lf 3473719)) (node (lf 32437673631771) (lf 66524279136281) (lf 6376054815) (lf 3391851)) (node (lf 6509830173) (lf 56630687899719) (lf 130307900334283) (lf 1277980))) (node (node (lf 13624254603) (lf 4094009387) (lf 132506252353681) (lf 1056865)) (node (lf 99516339658901) (lf 133603213598867) (lf 66526426865689) (lf 3178821)) (node (lf 102814874558611) (lf 33539064487979) (lf 1859683) (lf 3342709)) (node (lf 1417385) (lf 7047159881) (lf 130307900154029) (lf 119858981978166))) (node (node (lf 1140973575) (lf 26941189349391) (lf 118211795902611) (lf 3244315)) (node (lf 47832446984211) (lf 16443154611) (lf 990912328639266970) (lf 3359063)) (node (lf 121508719763613) (lf 4094124061) (lf 128108608643271) (lf 85771570872336)) (node (lf 127005875314855) (lf 129206375243915) (lf 132506722107568) (lf 131955757547606)))) (node (node (node (node (lf 1543626759) (lf 1966192) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 14832738445) (lf 136905641320661)) (node (lf 79724190736521) (lf 3288670225) (lf 14832803989) (lf 3359023)) (node (lf 84122774184073) (lf 12416639143) (lf 1008927827197329564) (lf 3162467)) (node (lf 10671579287) (lf 1441222253529727024) (lf 136904835915977) (lf 131951596797976))) (node (node (lf 110511187435657) (lf 129204361732267) (lf 6510223377) (lf 136905574121656)) (node (lf 10134659219) (lf 63225878454323) (lf 14430027926) (lf 3391803)) (node (lf 32437673615379) (lf 8120639529) (lf 53332287299617) (lf 3342701)) (node (lf 88521357631641) (lf 12027736550504451858438) (lf 129758144512202) (lf 119857371365406))) (node (node (lf 11476885643) (lf 7315365933) (lf 1728595) (lf 3227907)) (node (lf 954862087250813074) (lf 1089973376486105234) (lf 66526426767385) (lf 3211591)) (node (lf 120407194820755) (lf 1414163272303001642) (lf 194621209395299) (lf 3449251)) (node (lf 1368103) (lf 15638077641) (lf 1974385) (lf 131953610063926))) (node (node (lf 25840603750411) (lf 1360113478899417102) (lf 133605092909203) (lf 3440927)) (node (lf 47832446984199) (lf 12685058197) (lf 1810525) (lf 3539287)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 127005875298439) (lf 128656552321162) (lf 1666395641519816754) (lf 131956025983066)))) (node (node (node (lf 4764917767) (lf 8560118009301034123400) (lf 5436399631) (lf 136355885498580)) (node (lf 6493974569610265067656) (lf 132503030849709) (lf 48934106587207) (lf 3211569)) (node (lf 101715094446217) (lf 12282290327) (lf 6510338139) (lf 3408231)) (node (lf 2214846493) (lf 696393) (lf 1080992019110232232) (lf 100066027552796))) (node (node (lf 1812062219) (lf 129205167055019) (lf 53331750363153) (lf 136905574121656)) (node (lf 12013723795) (lf 63225878437907) (lf 53332287348809) (lf 3350935)) (node (lf 50031738740763) (lf 136901614297241) (lf 106390194929471083827036192) (lf 3482023)) (node (lf 123705863954585) (lf 127008023044231) (lf 129207784521898) (lf 131951999451166))) (node (node (lf 86321394720907) (lf 12685025453) (lf 50033618214931) (lf 3326211)) (node (lf 30238247673875) (lf 4094074931) (lf 51133398212635) (lf 3408207)) (node (lf 120409073868939) (lf 12685107371) (lf 16242262243) (lf 3359103)) (node (lf 30239724199943) (lf 6107537483) (lf 13577380161132188991536) (lf 119859250413626))) (node (node (lf 2080497671) (lf 11879702699) (lf 1089990970819895442) (lf 3178789)) (node (lf 87421443301511) (lf 1499191) (lf 53332555767837) (lf 3440987)) (node (lf 1302559) (lf 1532087) (lf 66528037642343) (lf 128652524994576)) (node (lf 1035927981128999046) (lf 7315497035) (lf 134706483716275) (lf 128657893703776)))) (node (node (node (lf 10134610055) (lf 58827831877675) (lf 1504253957957533710) (lf 66528306077785)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 12617996333166656897046) (lf 3391797)) (node (lf 828750302635278472) (lf 3825655849) (lf 6376087639) (lf 3539303)) (node (lf 6509830175) (lf 1745101) (lf 1630362445917470794) (lf 126454307012636))) (node (node (lf 5033385995) (lf 1053944579064430763) (lf 132505178579089) (lf 8658034785)) (node (lf 14161436819) (lf 133603213615283) (lf 48934106505241) (lf 3473729)) (node (lf 85232590957988797898440714) (lf 1116994424628740264) (lf 15101296800) (lf 3424627)) (node (lf 123705863938193) (lf 5436416071) (lf 1639370194860736556) (lf 131953073193006))) (node (node (lf 918828892453732493) (lf 15906349229) (lf 12470512451469814947858) (lf 3514795)) (node (lf 30238247673863) (lf 7852236853) (lf 12765570287955624935450) (lf 3539279)) (node (lf 1286173) (lf 846779546229620890) (lf 1612345848116297798) (lf 3473791)) (node (lf 10846928735012546469894) (lf 7181262859) (lf 132506789224625) (lf 131953878499386))) (node (node (lf 87420906365063) (lf 1450033) (lf 7852433491) (lf 3309861)) (node (lf 118208171532435) (lf 30239992635415) (lf 123709890978005) (lf 3178845)) (node (lf 17044242358287) (lf 1499295) (lf 66528037642313) (lf 85772107743256)) (node (lf 7046832169) (lf 14027432139) (lf 134156727894194) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1daa40ac46b094d 0x106a3b5c293050e 0x19aa40bc42d0a36 0x206635c866b8eb2) (w 0x60240dc7590d71 0x1984361481d826e 0x1c643a7866e8d87 0xe5432f86c0903f)) (q (w 0x1d3c3a648218ce6 0xe52411c6bd0e9b 0x4dc3ec48258526 0x20a62a8856a904f) (w 0x14da347c7590d1d 0x188a415c19f0a3a 0x19ac383482d8aee 0x198c3ab863a905f))) (q (q (w 0x20c63ac87568cc7 0x14dc419c63b0e0e 0x1ab63ac86ac906b 0x159441bc65d0e35) (w 0x20c6418874a9073 0x8242cd483b8c76 0x20fe3ac8732907b 0x1cb2420c6610ce9)) (q (w 0x16fc33d872d8e92 0x16fc39686c89087 0x76413645bf8732 0x21162fa85ae8e5b) (w 0xe52423c68f0e65 0x1d8431d4849850e 0x18ec33087629097 0x1cdc33846758cea)))) (q (q (q (w 0x3b440e484d8d22 0x1e8a427c519033e 0xd9c3cd485186ce 0x3ec25748538722) (w 0x215e09b818290ab 0x1dca42cc22304dd 0x176a42dc19f033a 0xe5429b885d8c42)) (q (w 0x217e35c87070e66 0x1a62430c2c70015 0x71415c86770ea2 0x1a6619183008573) (w 0x12ba431c2ed0c35 0xf241dd48658792 0x21a6426818290cf 0x1ae2435c2e30591))) (q (q (w 0x7ac2b6486d8d5a 0x1c26385870890df 0x1d7c36dc7370db5 0x21ce220854290e3) (w 0x1a4c36ec70b0db9 0x196e32d86a48d27 0x2a352c82f0a69 0x1bca417c149029a)) (q (w 0x21d638386f38eb2 0x1aba358c65f0d61 0x1ac437d46af8eaa 0x21de32387fc8d63) (w 0x2a417c82f0fad 0x21ee0a388798296 0x1964366482f905e 0x18ea43ec6810732))))) (q (q (q (q (w 0x1974348475d8eba 0x220635f827110ff 0x220e29485250f59 0x1ae4350c7590d41) (w 0x1baa443c305110b 0x1d6437346eb8e9e 0x222632d866e8dcf 0x18ec34887370ebd)) (q (w 0x1a52445c2710d23 0x1b9c38346958cc2 0x197e32f86728dcf 0x19ce3e483230ff5) (w 0x19f415d86530d35 0x1a6e36383988ca7 0x19660e286590d01 0x1c1a340c0b909d1))) (q (q (w 0x11b4255488d8d1e 0x224611b85b2911f 0x16c2421c8430389 0x1d6436a48938aa2) (w 0x1bd244bc707112b 0x226e37488998eaa 0x1b6c338489d89ba 0x22861b387a6913f)) (q (w 0x18ec1c9881b0ead 0x206e41081848eaf 0x612410c5490f69 0x179a451c271109a) (w 0x17242f0486790ce 0x229e23384aa914b 0x22a610182090bcd 0x17942f183cf0b31)))) (q (q (q (w 0x1d8638587609157 0x1cd2456c6750309 0x7241a048af8cba 0xa141ca43418686) (w 0xa1444083948687 0x113c27648818c72 0x1cfe3a7873e9163 0x172a39dc7590e75)) (q (w 0x179c2f187598812 0xcfa45ac2131167 0xa8219fc1c70396 0x8140f948b78416) (w 0x22060ec888083e7 0x22e639e87550d45 0x22ee08180ff0015 0x22f61c8886d06a1))) (q (q (w 0x19dc45fc7510c91 0x894460c1c50006 0x181c31348c3843a 0x1cf63aa873c918b) (w 0xa463c22304e5 0x2a324c64b0c92 0xc8c3c8464b829e 0x88c3e048c98642)) (q (w 0x146c3fe47c18fc2 0x12a61d184a89197 0x1592330c6610d65 0x197435346b383b2) (w 0x13c02885b6919b 0x12c02685b6919f 0x234619183948097 0x1afa36ac83f0da9)))))) (q (q (q (q (q (w 0xd9c45e465d8cba 0x197439a483f8c72 0x22f615987d88cbb 0xc0a41fc2b3107d) (w 0x1ca2442c391110a 0x233438d47298e6e 0x233615983508e37 0x1c9a469c2230b45)) (q (w 0x15242d247278eaa 0x235e330834e91ab 0x15ba423c84704dd 0x1d44370456f839e) (w 0x1d4436846e18d8e 0x209631c88248da3 0x1efe3df82850ef1 0x1efa46cc263050e))) (q (q (w 0x15d4316476b8ed6 0x236e23584ec8f7f 0xe8238cc74f0e31 0x1004274474f8a02) (w 0x237e1e7853a91bb 0x17842f2820f0b31 0x238e0d9854091c3 0x1862472c4870741)) (q (w 0x239e316863505da 0xa923a7c4ff0e9d 0xc12152c2a7038e 0x18d2153c5630e36) (w 0xcf238dc31b0aea 0x84c2cb48e985c6 0x1762475c62d0c62 0x22fc3634847908e)))) (q (q (q (w 0x2302363c3990006 0x186a45fc2ab0562 0x121c29f42f185e2 0x11041d048ed8956) (w 0x150c203853e91df 0x21f643e81c491e3 0x143e287839f0a21 0x17f2288c46b0955)) (q (w 0x11a427488f3891a 0x23de28184e891eb 0x84e31682130c61 0x13b2329c6530389) (w 0x1d5433648dd91ba 0x18ec418862691f3 0x23ee41985329063 0x136c47ec8990eb5))) (q (q (w 0xf7436348ff8c76 0xf242b8490187ae 0x15442fe4903879e 0x139402883ee920b) (w 0x22240c2490789d2 0x10342e549098606 0x16941a685f29217 0x243e2528492921b)) (q (w 0x244600e83cd0065 0x14da489c5890bcd 0x1bd2373c4a10dce 0x137c40e86f591f2) (w 0x114436348f9826e 0x1d7c31d491588ae 0x179a39bc7370ebf 0x10ec47749178aea))))) (q (q (q (q (w 0xf6c09484de91df 0x178412d890a9233 0x49c0c0490b8bce 0xe8423183ec9237) (w 0x247e21685d8923b 0x732490c42d0a69 0x10b42ea49238b8a 0x249e2c6856c924b)) (q (w 0x10a429b492983ce 0x24b610181f49257 0x1d8631d87610dd9 0x18ea497c6751039) (w 0x1b341cc475b8eb6 0x17340f489268d9b 0x17743164927839a 0x1efe3df855e9263))) (q (q (w 0x150a376c70b0dd9 0x2411e49338382 0x1d8a49bc2c9126b 0x18ec1aa89398cc2) (w 0x24f61dd84a69277 0x1d8c355c6c50d55 0x12aa49fc63b0606 0x18c2013c4a7004e)) (q (w 0x1b542ea4941866e 0x24f236ac42d102e 0xe8c253493d804e 0x251619a86349287) (w 0x14ea416c83b1059 0xe844a3c409081a 0x21d643a85349293 0x252e09b819f09ba)))) (q (q (q (w 0x127239ac7370e69 0x3b40c047378752 0x253e2bb855e929b 0x18d24a8c3d50b6d) (w 0x254e2c8856d040a 0xe624aac3090bfd 0x20cc29846c98d92 0xa41dc4957885a)) (q (w 0x256e2b589598ada 0x20f62b5883d0ae5 0x18b24aec5890c59 0xf542d9495f8912) (w 0x4dc1aa49618432 0x2596104859692c7 0x137a4b3c5470abd 0x1b2c1cc4969826e))) (q (q (w 0x180c173861a8d97 0x20ec314496b8bfa 0x93612685be9077 0xe622dfc6110c01) (w 0x1c2c37d43998dc2 0x1bee0ab84ec8dc3 0xc0a385c9390c75 0x1c2c1a8493981da)) (q (w 0x16bc02983ec8e17 0x23f426e496d8b62 0xea420d48fd8c76 0x25c61d4881692df) (w 0x10044b9c3ff0a75 0x25de2c485e092eb 0x60a438c8710c75 0xc841ca497980d6))))))) (q (q (q (q (q (q (w 0x25f624682f092f7 0x2072415c6471055 0x190c36a481d8a46 0x146628c86e68dab) (w 0xa373c64110bd 0x195c00146558caa 0x193632680028caf 0xa327c64f0005)) (q (w 0x19dc0e240038ca2 0x19de33c81c48ca3 0x71233cc67b0389 0x19fc0e2467b8cfa) (w 0xb8634f82e0838b 0xb8231dc7630c75 0x1b1433442e18eaa 0x19f63a8870e8cd3))) (q (q (w 0x1a2233fc7510d05 0x1d4c32646838ea2 0x19de3a986768c9b 0x19e2327c7490c9d) (w 0x1d2436446798e92 0x1a7e39887108d13 0x19ea001c7310005 0x1c14369467b8e62)) (q (w 0x195638286548d8b 0x195a364c7050d95 0x149c4a646578d6e 0x1b2e29188f88d6f) (w 0x1b4e25e84b50d91 0x25ba382c8990eb5 0x226436b470f87b6 0xc36186886a8e23)))) (q (q (q (w 0xe42398c3db09c1 0xf6c47f474986ce 0x11cc05f85fe8ea3 0x1d5620685e48ea7) (w 0x21f2365c3db0d95 0x1ae23b1c57b0afa 0x195434e485f8cc6 0xd9c09383508d3b)) (q (w 0x23fe355830291f3 0x23ca4a6c1290d6d 0x122430148f3890e 0x96c2e5496f8bfe) (w 0x195a4bfc5e10bce 0x26060c280eb01ca 0x18024c1c60f12b9 0x6fc2a049858c36))) (q (q (w 0x262642f8394930f 0x1b924c5c6750301 0x1624485498d8cae 0x26461ff84e4931f) (w 0x264e280853b08d6 0x241a258c3b70961 0x1b8438e499588d2 0xf6c1d4855f09b6)) (q (w 0x266642f8390932f 0xe424cdc6db0841 0x9542e6499d9032 0x12ba4d0c5b7133f) (w 0x6a41ca49a381a6 0xeac1d28900934b 0x19dc39185828757 0x54e0a984ea8e47))))) (q (q (q (q (w 0x13a24d3c0b50015 0x19742ed49a98246 0x2c4067465d872a 0x129a058c17502e2) (w 0x205c26d83a3089e 0x16ba4d5c8950de6 0xe6422f49ad8802 0x26be03b86c68733)) (q (w 0x136a4d8c0f90955 0x196439749b3889e 0x26de0d58390936b 0x12bc25380b908ed) (w 0xec42c5856a8173 0x26ee1d8856a9373 0x12ba4dec0fd095d 0x15444dc49bf8762))) (q (q (w 0xf2c1e485e09383 0x271607c84ae9387 0x25aa4e3c3b710a9 0x15442d749c98aa2) (w 0x18a416e860a9397 0xec42b842dd8c46 0xfe41fa841a8c47 0xec007865687f3)) (q (w 0x15aa4e6c41f0836 0xfa427549cf8746 0x13ea4e9c14d13a3 0x16ba344c6890e02) (w 0xf82380c5c307c6 0x275620f841b0076 0x12c2202c4050131 0xff412644b1820e)))) (q (q (q (w 0x9362bb85d50bb6 0x167a4ebc3a3095d 0x1c924ecc3fd07ea 0xec425349db8cb2) (w 0x94e129823c93bb 0x15b24efc14d11b5 0x25b24f0c5730796 0x278e2a889cb0802)) (q (w 0x12ba4f2c3b7095d 0x1a940c049e78766 0x27a635c83948d4b 0x27ae27580bd08e9) (w 0x26ca4f6c8ef0a75 0x113c24e49b387aa 0xe741e480b893df 0xe6c2c5897e93e3))) (q (q (w 0x27d622785f093e7 0x176a4fbc3d509d5 0xe824fcc4310526 0x267a4fdc5070a0a) (w 0x267e2d785b7081a 0x8aa4fec6050c5d 0x279233cc6790d16 0x40c257468b8206)) (q (w 0x20ce419853493ff 0x2754368c6d10d35 0x15ac01481f093ab 0x280e4a98a018ada) (w 0x16244ae848911cd 0x18d41878a00940b 0x14d2503c56d12a6 0x3942514a09833e)))))) (q (q (q (q (q (w 0x164c1d04a0b88b2 0x171c027823c941b 0x26ea507c5af0b6e 0x41c4f249bb8b1e) (w 0x284624688e6820f 0x239a509c58912ba 0x24f250ac39d0b26 0x170c2f04a1791ca)) (q (w 0x212c3848a089433 0x82c0e64a09885a 0x27ae4f584e49437 0x281a50ec14909d1) (w 0xf3c4734a1f8b12 0x1a0c1144a21873a 0x81419e4a238ca2 0x1d7439f85ec944b))) (q (q (w 0x28a6035881a944f 0x26c2515c5750ad5 0xccc3184a2d889e 0x28c612882a0945f) (w 0x23ac2cb81c90c31 0x1cde22a87368b2f 0x1cda50cc8ef1431 0x184451747378ec2)) (q (w 0x281e2a88a068ec3 0x2ec184835b0591 0x1392517c60105c6 0xe82519c40d0806) (w 0xafc3004a35880e 0x1d4c2fe4a378c22 0x28e62a889ba8ea7 0x1a5a51dc2550479)))) (q (q (q (w 0xe8251ec2950cee 0x27ec2754a3f8912 0xa3414886589483 0x15f40ea85609487) (w 0x291e0768184948b 0x17f2524c3a30abd 0x29362328a4b8c1e 0x179a527c46f0955)) (q (w 0x3b440e4a518416 0x295617282c894a7 0x1d1252bc40111c9 0xacc4424a598d92) (w 0x296e0f78570910b 0x18d250ec4711439 0xe5252ec5910676 0x1ae429b86290ba6))) (q (q (w 0x1d7433187090e9a 0x5040c845d39096 0x298622a849c94bf 0x226e26d889b0945) (w 0xe82358c6b106a5 0x19841a94a63891a 0x299e21685da94cb 0x4b426e4a69915e)) (q (w 0x20f62a8883c94d7 0x1a0e32886830459 0x16da536c3310fa1 0xf6c26f4a6f8aa2) (w 0x4bc099865694e3 0xa04141865094e7 0x4c409a865494eb 0x142c28483a094ef))))) (q (q (q (q (w 0x29ee1fd85c094f3 0xca61b183290721 0x29f614082830389 0x227653084551139) (w 0x298627580bd09c9 0x169253fc1e50ad9 0x100c1f64a8187b6 0x2a162db8a838b62)) (q (w 0x212a52cca5905b9 0x8344884a878c8e 0x7da544c099013a 0x15444d041f78412) (w 0x18442ff49a19396 0x148c0c142bf857e 0x28443164a8b8252 0x165e2cb88e69423))) (q (q (w 0x112a546c5b90bb1 0x221c1ca4a8f87fe 0x2a4e05b800a9523 0x13b427584871469) (w 0x2a5617382c8946b 0xe4254bc6030bfa 0x11ac3014887910e 0x17f417386029533)) (q (w 0x91c4604a9b88d6 0x2a6c1648602953b 0x5443254a9b88d6 0x18e446488868c97) (w 0x2a461908a90910f 0x15ac2b9820903e1 0x2a860d48824953f 0x2152551c88f0015)))) (q (q (q (w 0x28ec2d74aa58046 0xec41d04a3b8b6e 0x76c0e988c0954f 0x76e15985f083a7) (w 0x9b22f8c73d0be1 0xacc1804aa98d2a 0x25ee143897a9557 0xd3a556c3cb095d)) (q (w 0x8c2b9426584ca 0x121c23a40218042 0x2abe0ec87f488eb 0x245a558c5890ad9) (w 0x164c2f049178846 0x16c420185b69567 0x1b403d8768956b 0x2ae603d88ac956f))) (q (q (w 0x1dca557caaf0f91 0x14042754abb8862 0x49c3d1450187c6 0x16c255ec7df0f6e) (w 0xee454f4abf8b8a 0x11a41bc83ed000a 0x2afc47583a1149a 0x21ac11985b7156a)) (q (w 0x84c31882e3039a 0x29362ff85fd017e 0x1ecc3d883a90da9 0x216a36ac7ad0f6e) (w 0x206a560c1930142 0x1dac01580d310ee 0x220c18d8ab7010e 0x1f3c52387e68057)))))))) (q (q (q (q (q (q (q (w 0x1afc33588af0bae 0x2422561c3950d72 0x1f3c3f38ac581da 0x1ff43238ac3050e) (w 0xc6c015809b00c2 0x2b040f988830f86 0xde429d800b0daa 0x1d4c27183e906f6)) (q (w 0x17f405f886b0552 0xae2dc83d50bfe 0x206c0f9c645101d 0x1eec4658ac10ed6) (w 0x150c05087c3156e 0x2ab419e80d30226 0xf4c18d837b06f2 0xf4c1e7802b079e))) (q (q (w 0x29341ce858f0796 0x16dc2d8826104b6 0x21ac1198abf0aea 0x84c31882e3039a) (w 0x17fc2fe80bf0c5a 0x150c0b185128057 0x10b420e42e38a76 0x220e32189248dab)) (q (w 0x1a3246bc8d70c75 0x8a611489258caa 0x218a526c3a90f65 0x46a431c5ff12de) (w 0x27841dc40318062 0x2b0e2a885729583 0x11ca563c5510ad9 0x13d43d34ac9890e)))) (q (q (q (w 0x2b361cf844a9597 0x2b3e3d284cd0efd 0x2b463f884cd0f0d 0x106a569c8ef0bcd) (w 0x266c37c4ad587b6 0x1fca4cdc4db0746 0x1d8c4024acb9596 0x23c42894ad78c12)) (q (w 0x15243e54ad98a7e 0xf741eb891495b7 0x8de11b8a8495bb 0x2a161cd839d0a25) (w 0x14fa56fcacb0ff9 0x9c0844ae1950a 0x110c1d04ae38956 0x8bc55f443d887a))) (q (q (w 0x64c2118542845f 0x2b361ce8acc95cb 0x175a573c8f30a75 0xa7c0e64ae98aee) (w 0x23bc4f94aeb853a 0x16242f149f3873a 0x566028815895db 0x2bbe3ad889914e1)) (q (w 0xe82578c6950ddd 0x1c1dd4af3888a 0xaa05cc4770172 0x16824aac55112aa) (w 0x16442b64af58446 0x2be6237800a95ef 0x9c257dc3e90015 0xaf40154afd8d26))))) (q (q (q (q (w 0xde45014aff8bfe 0x2c0629d88ca9407 0x7ae0f583770479 0xe82581c7470c15) (w 0xc5c2574b058b1e 0x2c2631a87b8960f 0xdce1b981cb06e9 0x6ac32383211311)) (q (w 0x152441c875e86eb 0x226e22a889a9073 0x298a585c3cf0b35 0x150c478853f079e) (w 0x17e405f82ce94c7 0xea42b140bf85ce 0x2c361ed880a859f 0x2c3e25383cb1279))) (q (q (w 0x1eb2588c3bb095d 0x111c55b47ad81fa 0x2dc1898a949627 0x25bc23284ab0bfa) (w 0x2c562ca88b2952b 0x2c5e25383cb0c69 0x216c3b481ad0f61 0x2c6621687ce90b7)) (q (w 0x299e331873314cd 0x29a63218a690ce1 0x48258dc5030a7d 0x1ec0c24121818e) (w 0x25a62918968963b 0x1c3a48cc5211231 0x14a44bc470f8a42 0x148e291885692f3)))) (q (q (q (w 0x291a42bc5271415 0x14745434a0b8a4e 0x24863218920948f 0x1cda4dbc647136d) (w 0x71c58a47378a42 0x20b631e882c950f 0xc624abc64312ad 0x181c56b41eb83d6)) (q (w 0x2606293898095af 0x2224cbc525132d 0x1b52043c087000a 0x146c49040898a36) (w 0x2486322897a8dab 0x1d424abc51b12ad 0x147c44e47518a42 0x147e28f889a913b))) (q (q (w 0x1d5a126c63d0499 0x186c2ff489b86ce 0x15444ac497b92de 0x15242b049599052) (w 0x16f42dd887c962b 0xa42b481f6963f 0x15a6217877c83ef 0xfb2590c39b0b95)) (q (w 0xea44024b2387fe 0x16665908598964b 0x2c862b689e10b35 0x2c9e40285771025) (w 0x16c42d780530479 0x2cae34281de9653 0x24522c2c9db0b09 0x2ad42e643a7874e)))))) (q (q (q (q (q (w 0x2b042b949db8b62 0xf4e1e980329583 0x18623d6c7ad0f01 0x91c5114b2d8912) (w 0x1ad633d86b4965f 0x1892598c48d0b2d 0x11ac2fe4b338aee 0x2cde2358026966b)) (q (w 0x1b3237dc3e90df5 0xf3c31a4b399486 0x2cae33b8b2a9677 0xc0a2ccc5991165) (w 0xcd40e64b3d8566 0x1b7421043358666 0x14c46d4b3f9096 0x19d42914b41809e))) (q (q (w 0x49c3cd467580d6 0x2d160c185231687 0x1faa5a3c5891401 0x4dc5a14b4987b6) (w 0x2d2e47280269687 0x20ca153c1d9054d 0x133447d4b4d8c7e 0x232c3ec87850c7e)) (q (w 0x2d4631f8834969f 0x2d4e09681370f29 0x1cc256ac52115a9 0x4a43cc47318a42) (w 0x76406d878a96ab 0x9bc349841c96af 0x2aa6554863a8d27 0x7644014b5983b2)))) (q (q (q (w 0xf2440a4b5b8fa2 0x2d7e076830496bb 0x9c413680391539 0x2d8e54984aa96c3) (w 0x9b25b2c07b0f61 0xa1c1c94b678432 0xc840cd839096d3 0x2db6158830696d7)) (q (w 0x2dbe07a80fb0015 0x1419c83330211 0x1742864b718012 0x76a5b9c16f02d6) (w 0x298c31a41db88aa 0x7643ff4a638c62 0x2dd613888590f9a 0xa8a5bbc20b0545))) (q (q (w 0x2de604e8099041a 0x2dee3c5819b0f65 0x18025bec3231311 0x2dc25542c38586) (w 0x2e061d4841e96ff 0x272358c6b109bd 0x26da5c1c26104b6 0xfa42db49b78662)) (q (w 0x24ae264892a970b 0x2e1e2b583c912b5 0x5aa5c4c01503c1 0x841dc4b8b80ae) (w 0x1682010c9e10ae6 0x4cc3244b8d8e52 0x18be2c4862e971f 0x2bda5c8c42d1069))))) (q (q (q (q (w 0x15d42b64af783ca 0x2bb412a88b29727 0x2996532863a9167 0x26625cac1bd0a7d) (w 0x16ca5cbc51d033e 0x10f25ccc5c307c6 0x2e6e2a1853f0a12 0x2e76301896f08e5)) (q (w 0x2e7e42586e11231 0x19225d0c43d0a85 0x86413e4ba381d2 0x2ce25d3c1cf174b) (w 0x1bd448c4ba98866 0x2e925d6c9791757 0x13d45354baf80c2 0x183623f860c9763))) (q (q (w 0x18d25d9c67f0ca1 0x152a5dac33b0b2a 0x111c2a24bb78e2a 0x27d630289f48a8b) (w 0x2cca5dcc59315a5 0x13d44194b338c7a 0x15941e185869777 0x111c2a143c38ac2)) (q (w 0x161e20683a08acb 0x2ef619281d10601 0x19445c7c12f171d 0x2e8e0718ba2977f) (w 0x230246bc22311ad 0x18342f94bc183a2 0x1d1c2a5860d8bde 0x2f0e32886590cfa)))) (q (q (q (w 0x7142a586090bdd 0x1bc32a4bc58e26 0x86c1364bc780ea 0x2f2e0c985429793) (w 0x14fa2a2c1b90a89 0x111c4c34bcd8326 0x2f46426826e979f 0x2b025cbc647172d)) (q (w 0x96c2d94bd38aa2 0x17245064bd584a2 0x2bca2e4c5e50bce 0x17262e4843f887e) (w 0x1072579c223069d 0x73c18c4bd780da 0x182a5ecc0d304e2 0x2f6e31286290906))) (q (q (w 0x17024dac9b50b81 0x11142f34bdd87ee 0xa1c3ab4bdf8b16 0x2f8e18d863497c3) (w 0x15243ad87270b49 0x2f9e39283c297cb 0x140c4c34be98cb2 0x2fae03d8522930f)) (q (w 0x234a5f6c1bf0a85 0x70429f48d387b6 0x1424477854297df 0x2fce191879697e3) (w 0x234215dc69d0575 0x199c09f469d850a 0x2134139413f8c9e 0x2ac15d48d1830a))))))) (q (q (q (q (q (q (w 0xe525fac0770577 0x1ad41b54bf7851e 0x1ad6022817286d7 0x18c22e3c5c70b65) (w 0xea43594bf98bea 0x2ff618e865097f7 0x4fe0388077027d 0x17e62fc85fb0055)) (q (w 0x2ffe12f825715d9 0xe9425b84290a31 0x146611985c6874b 0x171e217842d0ef1) (w 0x1ea2600c5910ae1 0x29b43c14c0380f6 0x8cc55f47839192 0x29b606e8b1c9193))) (q (q (w 0x222a39ac7350bb5 0xea441c488b83b2 0xc8c3b64c0583b2 0xa1c48f4c078ef6) (w 0x13e427b86cc923f 0x76457e8b8089ef 0xcbc1b281c489f3 0x18d257ec6c90656)) (q (w 0x3b43e34c098b12 0xce40e647e58fca 0x30361f984de9817 0x13cc3ad88331132) (w 0x304617381cc981f 0x5b2609c1370f89 0x31c08c4c1580ba 0x1f063e08808982f)))) (q (q (q (w 0x1d9a078c66501e1 0x31c08e466586ce 0x19041438b7c823b 0x29dc072898a9833) (w 0x2f8260dc075178e 0xacc3854be18c8a 0x193c333813c983b 0x1d9a327c0ad027b)) (q (w 0x18c2333c1a7035a 0xb3a60fc3390c22 0x12e431442cf83b2 0x29d2610c6470646) (w 0xe432a4c238cfa 0x2fce5f987a4984b 0x309e19c833b0399 0x30a615984550be5))) (q (q (w 0x226e32381a71135 0x9761b8825d02d9 0x25da615c13b0ca9 0x4e46154c2d951e) (w 0xe8c51588828273 0x28ae22986c69107 0x5fc32b8c0f0d99 0x30ae037807502fa)) (q (w 0xe9e24f83a70941 0x1d14366857b05b9 0x23ec60d865709e2 0x1bc1d3817d01ca) (w 0x198c3a584b900ea 0x3032037c75d0dd6 0x13cc47d853102f6 0x1d6c383889900de))))) (q (q (q (q (w 0x258a037c4b90cc6 0x9440e643a78446 0x76458a4531841e 0x258e09381828af7) (w 0x1d42606c1f11641 0x88c4034c1b889e 0x148c3dd4c2f8fbe 0x1ec3d54c318fc6)) (q (w 0x6660cc891a9867 0x211e10c85b9108d 0x30d63b781270ecd 0x30de0cf81ab0f01) (w 0x1f8261cc3a91001 0x13344094c3b899a 0x30ec3c24c3d8f26 0x1e4c25d87e89877))) (q (q (w 0x1e9c03d8a8a8977 0x5c424780ce987f 0x121452c4c4182d6 0x30c661887f294b3) (w 0x310e3f181370fe5 0x66661d8199159d 0x1432567c4030bc9 0x88c4054c45880e)) (q (w 0x8ec2db4c478fc6 0x312e083800a9893 0x1d2c219843514b1 0x198c5a888fb105a) (w 0x4a43eb4a598aee 0x15dc39a4c4d8f32 0x246c40e879a8e6b 0x79c107856c9237)))) (q (q (q (w 0x21a6434826e841f 0xe7c1f1899f13d5 0x2d3e5a787e0989f 0x25c04e83d10065) (w 0xf4e10a83d298a3 0x27e25c0c5251701 0x145c5d849f98c8a 0x212632288488a2f)) (q (w 0x2ba228dc51b1255 0x149c562492b8c7a 0x2b161ce8bb88a4f 0x29b2574c1bb1735) (w 0x14743524a6d8a4a 0x1a962948ab88a3b 0x2cfa55cc5251809 0x18fc28d4b3f8a42))) (q (q (w 0x29c62908a708a37 0x1a7248fc645123d 0x19045be469d8c82 0x172614e85c896fb) (w 0x19d25d8c701189d 0x9540e646758a42 0x301609687a69773 0x2a2a627cb271075)) (q (w 0x1fcc3d38069032a 0x1df20cac7bb0efa 0x97c4ed4c5380da 0x1f5425c87d898ab) (w 0x16662cc88aa8fab 0x1fa2455cc4f101d 0x2012627c7fd0972 0xe8c4d14c5794b2)))))) (q (q (q (q (q (w 0x1eec035877c9347 0x2b845ae854298b3 0x316e235893c95c3 0x10f262ec46b09c9) (w 0x27741d048ed91da 0x1e9c4b187ba93bb 0x40f149638fc6 0x633b82b90d0a)) (q (w 0x20343f384b90ff1 0x1f563ea87e08573 0x1f9e5a98b430f5d 0x1a4a061c0c305c1) (w 0x40444742e187b6 0x1a4e2168b808203 0x9b2103c20703e9 0x6ac3c24b43850e))) (q (q (w 0x318627788fa98bf 0x14bc1438b270bb5 0x20b430386c898c7 0x10cc21a8365038a) (w 0x2d445f088051022 0x67c1bf87ba905b 0xcac407882d18cb 0x1f0c3f188ab065e)) (q (w 0x93c43e482d86ee 0xcac37385d70866 0x21245f08621065e 0x130c33187330d72) (w 0x318c310c2870992 0x20b440786630e66 0x315a416c37d0f86 0xdfc3d9487d8bd2)))) (q (q (q (w 0x315c2bb8a6698af 0x1f0c143887d033e 0x20b6407837d105a 0x14bc0cf873518ad) (w 0x20b43e18621050e 0x462297c80f06fa 0x1fa208cc0c50376 0x26a310c4b90956)) (q (w 0x1e02103c92d040e 0x66606980fd0332 0x1e0461d881d15a1 0x2e12416c0d301fa) (w 0x262c3d6487d8472 0x6ec0b547ad81a6 0x69c0cf8794925b 0x2b460cf87b294cf))) (q (q (w 0xca441d83650ec5 0x198c35c8331136e 0x1d5c57e83948ec7 0x198c35c808d086e) (w 0x6ec0178098811b 0x7140078c24886f 0x14be2978812936f 0x10d423d82d51671)) (q (w 0xe4447d8c0f0e16 0x226c0968bbb0a2e 0x198c35c836709ea 0x2b5228bc84b0dc2) (w 0x217c1a147118e22 0x11dc1ce8b1090bf 0x92c1c8489b8956 0x13cc4088ad7072a))))) (q (q (q (q (w 0x23ec41d88310d72 0x135c5324ad78cc6 0x2bd42d289b5049e 0x2014195832f0a92) (w 0x311c4088ad71016 0x13cc3ad87270fc6 0x41441649b591f6 0x2fda44dc89b105b)) (q (w 0x13cc0464ad7865e 0x1f8c3be8c3109e2 0x212c47d8b510cbe 0x1eec0378c30811b) (w 0x202c1d387ba80df 0x24bc0538c2a95fb 0x197c57e87bb1862 0x2bf631d86611096))) (q (q (w 0x212c32f8beb0f75 0xddc3f187c306fe 0x10041f64b1186fa 0x2e161be87c29673) (w 0x202a588cb110fe5 0x20144088c4717ca 0x23ec27784eb07aa 0x2f9658883770f86)) (q (w 0x13a42278b250939 0x212c47d86ed09de 0x11b457d4bf78fd2 0x2fdc63084e909d6) (w 0x29225f2cb1117ca 0x3f451384af0c3e 0x204440587930a92 0x1c64276844f100a)))) (q (q (q (w 0x23544054a498eba 0xf544028811188e 0x13343ad87271492 0x13b246ac4b90fd2) (w 0x12e43f4810115f6 0x1e4c21b85689493 0x14541d088330846 0x13ac025804509de)) (q (w 0x13342958a3b0b6e 0x118c00583e90e02 0x1fa408088d51492 0x1f0c2aa8be50972) (w 0xdf42978b1106ee 0x7d645481f4886f 0x1274454cb250fd1 0x1fa425c884b0dda))) (q (q (w 0x10dc274844f08d6 0x14144b548d59622 0x292408281990aa6 0x197c3f4846b0956) (w 0x23ec42584b9099a 0x13bc588843706ee 0x20b43f4410591aa 0x66625c84cd0c42)) (q (w 0x226a21bc9b50fe5 0x13340cc87e9017a 0x212c32f84370972 0x14bc2e783770f86) (w 0x2a0ccc37d020a 0x29920aac15502ae 0x10de3f188a1188e 0x48c0a684cd970a))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a484cc905b 0x5560aa8123105a 0x662266c82d0015 0x258a0aac10502aa) (w 0x1a5c14a87bb178e 0xb541978677038a 0x1c2c1c8808b048a 0x22842b48a650eae)) (q (w 0x20d43f186b90cbe 0x53c0a486631096 0x233c091800b0146 0x40400541498aaa) (w 0x233c0a484b90fd2 0x173c0aa83771622 0x5262aa81050a5e 0x1ba0a7c1f50631))) (q (q (w 0x2c56588050286 0x23ec31d88410bd2 0x1fa425c87c30fe6 0x2ec05e860280df) (w 0xdf42a9806f02ab 0x1be1bb8149020a 0x2640ba81170631 0xd8415481bb040e)) (q (w 0x24ec04687930f5a 0x13c40a1876306a6 0x1f8c4028c4709de 0x198421180430092) (w 0x303c00588fb086e 0x1f0c091863b106a 0x4141bb84950fe6 0x2bf43f1406f80de)))) (q (q (q (w 0xddc3e187f306fe 0x55403784c90986 0xdf42a98149020a 0x1bc1bb84cc80df) (w 0x5242a98155020a 0xc6c0a7406f820a 0x23641a88310846 0x13bc27288a913dd)) (q (w 0x12e43ae88fb0dd6 0xe7449e41178fd2 0x45c23584e50a2a 0x13c0a685b30b86) (w 0x414295800b00a2 0x2c440a4806f0a5e 0x1884302808c80df 0x2ec05a80bd0c02))) (q (q (w 0x524082852f00de 0x6ac3b2406f86fa 0x3194037408d835a 0x2ee479850c80df) (w 0x1fa2082c4591455 0x27b42cb41178a4a 0x14a43dd41499196 0x2bca0bac37f029f)) (q (w 0xcc432e41999142 0x23aa0fac6390aee 0x11bc30142078c1e 0x19943b74295858a) (w 0x139221bc391104a 0x118c49e44cd87ca 0x14a6245811a8a4b 0x165e1cf840313d5))))) (q (q (q (q (w 0xeea21bc639086d 0x14843f946218796 0x199614382708a43 0x15c2266c4cd120d) (w 0x162c1d88697960e 0x241c1f484e48ec7 0x209631c88848f5b 0x15ca416c991120d)) (q (w 0x22164f283b7004a 0x232c235882d0a75 0x25ac52b899e9137 0x2cc447548a991e6) (w 0x258e0de8a8491ab 0x13ac4c8c18b029d 0xa4c21881f4936b 0x22841bd87e283eb))) (q (q (w 0x6943b249eb829e 0x17643048b1e93df 0x16042bf8627118a 0x1afc32e874d115e) (w 0xa4c55084310d7a 0x203c408880b0efa 0x53c0dc81930c72 0xab434c46bd9196)) (q (w 0x23160c484e88e9b 0x28ae465874f1601 0x23160a788c50955 0x2652515ca2b0a41) (w 0x6a43b34995873e 0x3fc5274a498346 0x1dfa579c14f1597 0x2bcc00549ef93de)))) (q (q (q (w 0xec40c684ae95e7 0x1b44404afb829e 0x2bf60c68aac9103 0x1df43e988810f85) (w 0x53c0dc819302ea 0x1e0c1c088051196 0x2bec0ba814f036e 0x203a440ca2b1196)) (q (w 0x5444e841f583ea 0x232c440854293a3 0x144408b4881822e 0x28ae290814f031a) (w 0x1d3a580caa71029 0x53c2908a1115fa 0x27e43e74afd9196 0x2bf408b4b118eda))) (q (q (w 0x232c29d8a2b1102 0x15b41018a869103 0x150a515cb470b12 0x53a440c8cb1102) (w 0x14fc4654a878702 0x2c7e0db853e95fb 0x24f2598c14f1196 0x2f964c18b4788ca)) (q (w 0x162430a833d0c69 0x19725fbc95d12a6 0x108c31c8293164e 0x5d408587831102) (w 0x29e429f4c0f8352 0x11ac3a7882c984b 0x148444088cb16ba 0x11043a7853e905b)))))) (q (q (q (q (q (w 0x2312615c8811196 0x23bc615874f08c6 0x2204465880f0882 0xf242534c2b8a42) (w 0x221c2b78c0e98af 0x27ac4e280d30f26 0xf24432877d034a 0x1d3c21e87a7079e)) (q (w 0x53c46584ff0a06 0x5d43e985211102 0xab41b480c28adf 0x16f42dd86cd0cb2) (w 0x22bc2c0861f0bb2 0x131c35d86bf0cba 0x1af455084cf0526 0x6e43d387930efa))) (q (q (w 0x18e40c981b3036e 0x2204211814f1196 0xc8c408880b0b9e 0x2bf2061c1750fa6) (w 0x204c06185570ade 0x2882061cc2b105a 0x232c440874f16ba 0x11345fb83a0898f)) (q (w 0x12ac0c484e712ea 0x2cc44408175127a 0x53c263853f0372 0x26d429f41899196) (w 0x62423183a107fe 0x226c2ab88811442 0x232c0618521098e 0x1d3c4ca40c3822e)))) (q (q (q (w 0x1d3c5ae81168313 0x203a267c8cb1102 0x220446584ff11de 0x2a4413687bc89cf) (w 0x7341528217039e 0x2c17a8a87046a 0x16cc16880cd0432 0x138c23680d30206)) (q (w 0x5d431c84a710ca 0xf3c47780c3029e 0x29243a783d10792 0x140c44084ff087a) (w 0x22bc54687931196 0x1ae435f82930d1e 0x139c52484370efa 0x22042118639087a))) (q (q (w 0x5d41a087830f26 0x13fc30b850306e6 0x148426781171196 0x14842638116819b) (w 0x154454b40cd819a 0x2cdc5794217927a 0x45c0618c5d07d2 0xe82136c0cd0a42)) (q (w 0x232c57d89910a02 0x152a152c4630186 0x1c542f988ef03ea 0x195c39d844f08c6) (w 0x48c09586b909d2 0x20fc1c880d701be 0x20441b382b3104a 0x1f4c3be87a70fc6))))) (q (q (q (q (w 0x64c0d981b91026 0x22040a788cb0c72 0x33429080c30b3a 0x5d43c1826d022e) (w 0x1e4c06688cb0a7e 0xa9423181488187 0x220429f8a21118a 0x30c13681171196)) (q (w 0x53c1bd80cd0a42 0x14fc24389b08187 0x35e59880c2819b 0x3e406b88650e9d) (w 0x30c440814f1196 0x47c17580d08187 0x30c08b40d18236 0x29244f740c38a42))) (q (q (w 0x37e5be87cc81af 0x45e3c281a30f31 0x1fcc623806d05c1 0x4ae061880b0efa) (w 0x1f5c3ee871114e1 0x53e31e880e8293 0x5d64058a710fe5 0xfaa0facc050fe5)) (q (w 0x37c409426d8802 0xe3435c868f10b2 0x1f8206fc0c31142 0x30c06f87c516fa) (w 0x29240d2877e81bf 0x37e3c1828501be 0x7e011801f095d 0x1d9a152c06b0ecd)))) (q (q (q (w 0x522168c19d032e 0x1eac3eb87990252 0x1ebc3a887b48293 0x30c09b84dc85c3) (w 0x36c1908a2885eb 0x6fc3c2876f0526 0xd060618193037a 0x113c40e86f505e9)) (q (w 0x1eec3f984a701a6 0x64c53c83cb155a 0x13bc47785431216 0x7c1dd43738a12) (w 0x64c43b8534871b 0x6b429a43bb8186 0xf4606187fd10ee 0x1f343ff807b1115))) (q (q (w 0x1fda21bc0c30f6a 0x67c3d744c7833e 0x131e26387b4899f 0x30c1ed8b530d61) (w 0x1ebc0cb879a89cf 0x14860cb87a08a03 0x1e322b7c19b0efd 0x30c47d45818356)) (q (w 0x29e40d988728c2f 0x103447985128c3f 0x1ac231cc9e30aa2 0x7d462383db1142) (w 0x1f0c277880b0fe6 0x187c06183450702 0x17942ca8a308c7b 0x100450c88e10b66))))))) (q (q (q (q (q (q (w 0x144c29c81b9128e 0x18e449e848715b2 0x187c32ec381150a 0x88c273461f8c7a) (w 0x242c0fb827c8c7b 0xdf425784470536 0x1f0c03080d30efa 0x148c36589790432)) (q (w 0x22840cb84e70c7a 0x1bf442087a70f76 0x7d4277880b14e2 0xe0a0fbc61f0fe6) (w 0x9dc31881cd0666 0x17942ca85f504a2 0x286447085af0b66 0x144c29c89470802))) (q (q (w 0x18e449e848715b2 0x187c1a28a8503ee 0x2dc2df881283ef 0x1f4c57181cd16fa) (w 0x30c13f837d0532 0x7244a2898489cf 0x139c1c182a10626 0x2c3c4e188670b8a)) (q (w 0x113c25584a7004e 0x25e4336889905ea 0x1fcc3dd877d026e 0x14244e0834509de) (w 0x21cc0df81bd0326 0x7dc30f837314f2 0xa8603e800a83ef 0x10342e58b4b1706)))) (q (q (q (w 0xe7428643738bca 0xb945c544e78736 0x1804005818f0592 0x121c247848d0956) (w 0xdcc203850d1696 0xdfc56584e70a1e 0xdce308895c831f 0x2343c481a90ee5)) (q (w 0x85e5658216811b 0x16fe10c827f16b1 0x15a43be82850255 0x306c49e412b868a) (w 0x113c4d887928c3f 0x63c13f875106ea 0x4ac0d8837f0fa6 0x1ff428784ef1016))) (q (q (w 0x1f0c0fb88770fe6 0x4ae06183450702 0x16cc2f285bf1009 0x1434203840d13c6) (w 0x1f4c10b848714ae 0xe043e1812b06fe 0x7dc43b84e7068a 0xf443be412b8186)) (q (w 0x1df20c7c7fd0ad2 0x85e061856917ae 0x30c0ec869104e5 0x16fe26787ea87a3) (w 0x278c2a8840d0175 0x18f6243893c8177 0x1d52336c41512d1 0x260c6224691880e))))) (q (q (q (q (w 0x2bbc3fb46b1931e 0x103447046bb8186 0x1afe28686bd880e 0x30c2365c70502e9) (w 0x20cc42088990cda 0x1fcc1a2863b0eb6 0x2512336c0c30f76 0x67c33646f58b2a)) (q (w 0x7dc3fe84ef10ee 0x2682095c12b0f76 0x7de06189c91366 0x642336c4430a85) (w 0xe3607c84af071a 0x14242858b050c59 0xec42fa856a8e23 0x2dc186473b8b1e))) (q (q (w 0x18b42b385fc861b 0x12343dec4a70eab 0x64c56c4825890e 0x18e40fa86ca905b) (w 0x4ac407864509de 0x7dc40546cb8186 0x30c3ad87511132 0x7dc39d871083ef)) (q (w 0x142c53c89dd089e 0x1fcc27786cb0a12 0x1b2e095880f0c8a 0x30c0cf887512d1) (w 0xe5419087d28e77 0x1c3414986c306fe 0x6c41dd87930efa 0x1cec3dd8193035e)))) (q (q (q (w 0x1ff4216880b07b6 0x26aa0d7c7f30c8a 0x3e43c943bb8186 0x1b5403e81ab0322) (w 0x6bc1dd8707031e 0x2b2c345800b0286 0x202c1ed873b0f76 0x143c3fe80bb085a)) (q (w 0x19143f984ef0d96 0x29aa0c7c12b101e 0x1e9c49e844f0e0a 0x19143f984ef150a) (w 0x30c0c7812b101e 0x1df40df866c835f 0x2c9c331873313f2 0xeee061880f0c8a))) (q (q (w 0xa4c3c986c31349 0x1df44e2831b0c76 0x150c21e83c91676 0x142440786450366) (w 0x63c0d78a790776 0x1df21ddc0c30256 0x19140c981bf0cea 0x1df40ce86748cdb)) (q (w 0x1eec3368543087a 0x1fcc0d785090776 0x6be095880f0c8a 0x13743c981230719) (w 0x20cc44c81930356 0xe3606184ef0eb6 0x113c1c6894b0f75 0x139c3fe893d085a)))))) (q (q (q (q (q (w 0x19143f984ef035e 0x30c0c7812b101e 0x63e0a788128257 0x1f220d7c1970add) (w 0x10b43f7438d86fe 0x154c60d896a8777 0x110c499456f9016 0x19b61d988548887)) (q (w 0x1fda33ac0c30cc5 0x65c3d845818b02 0x180a365ca670f3a 0x1c162558a97016e) (w 0x46a39dc29b17bd 0x194241fc0c501ea 0x69c3cd48558656 0x219e143838e8f37))) (q (q (w 0x27842578025153d 0x48243ac5510762 0xe52090c2c910d6 0x30c3ab48818f06) (w 0x221e32088128eaf 0x1e9440489190f71 0x1f4c35c8b7d0de6 0x30c2778783072a)) (q (w 0xdec1bb869104fe 0x144c443812b0fc6 0x226e2878ad90326 0x1eac3b781291759) (w 0x204a462c7dd0f32 0x1a4413f87d316fa 0x70446280c306ee 0x2b640c9889b036e)))) (q (q (q (w 0x143c09584ef0a26 0x1dbc03680de9137 0x4241c0837b0f86 0x98412c85e281bf) (w 0xd64043805500be 0x26c40a4837906b6 0xc4c211844701be 0x2dc1d1856712fe)) (q (w 0x12ac253893d1526 0x12344798b4b0c02 0x13bc44d839f090e 0x143c1368a850256) (w 0x21e061899880bf 0x203c3e98c191025 0x2eac61f40df8186 0x4263d3880b0f76))) (q (q (w 0x6bc3c081a30f29 0x202c5cf87ba8293 0xddc06f41af8186 0x4ac3f183790f86) (w 0x65c3dd405f80be 0x20b402f42618f4e 0x24fc3cb405f8a1e 0x221c1bd81af17e6)) (q (w 0xaa43f182c30186 0x1234255860101a6 0x4ac277805f090e 0x6be35e8a1680bf) (w 0x37a161c12b0fc5 0x22443e183770326 0x6bc289840d0802 0x17c31c863d0586))))) (q (q (q (q (w 0x18e431e8ad9150a 0x17e02f8a850a1e 0x1fca06fc1970f4d 0x24643dd405f80be) (w 0x202a0d7c7a71016 0xdec08443138c3e 0xde43e187f30326 0x2b6409584ef0fc6)) (q (w 0x143c5428be50213 0xde43f1435b80be 0x42441282068bc7 0x143c02f8a8506b6) (w 0x1ec09488688213 0xd6e06187a70f76 0x9fc13b87c30fe6 0x19742d986910432))) (q (q (w 0x144c206893d14ae 0x18e431e8ad90326 0x143e2878a850212 0x19763ba81d90ed9) (w 0x143c35ec84511d5 0x18f452b8513081a 0x17c0848639127a 0x2dfc571405f950a)) (q (w 0x142c4f983a08213 0x19c327450f8a12 0x107426d8a71006e 0x14d438388950de6) (w 0x1da406183db085e 0xde416140678f6a 0x18e651687508a27 0x1084254c44f0951)))) (q (q (q (w 0x193e06183db0ea2 0x12ac257844f1335 0x10941cc46f38186 0x1a9423d80a90992) (w 0x204c3a888fb1066 0x125440587bb0ffa 0x143c43b85e909de 0x17c161837b0f86)) (q (w 0x143c35880c30a26 0x1eaa1ccc7f300be 0x1f640cf8c5f0c72 0x18e643b84ef0fba) (w 0x1ec403d89430841 0x1d4436d844f06f6 0x13bc3fb83db0ebe 0x1f0c287863910ee))) (q (q (w 0x4409e48258186 0xe8c18280350842 0x129c06980f50016 0x30c61b84ab004e) (w 0x1b6c2278a71015a 0x1d7c3a888990cb6 0xf6c191875b0eba 0x67c3da87b90f52)) (q (w 0x20941bd813d8186 0x18e443b815f09de 0x144c1cc812b0a1e 0xe6431c837700be) (w 0x18e6095805f0a1e 0x1f5c3f5837b099d 0xe6428786b10c72 0x15ba1ccc05f0256)))))))) (q (q (q (q (q (q (q (w 0x154c47984ef110e 0x164c4bf44cf8732 0x143e2858a7911de 0x139c27788770625) (w 0x23cc02f84cf0a1e 0xc4e3f983990aa6 0xe66284850b13b9 0x48c1b0821906bd)) (q (w 0x197c0c3838f04de 0xc8c14386b910fe 0x198c3af884b00f6 0x20243da87cd100e) (w 0x13bc3e1837b0ea2 0x30c2fd844f110e 0xec425780d306ee 0xe661bc8a790732))) (q (q (w 0x142c44384ef03ed 0x14241cc896b089e 0xe6635287ba83ef 0x1b6c216864f100d) (w 0x1d7c41980d300f6 0x1ff409e83990f76 0x221c0af84ef06f6 0x1f8c0fb85e30f86)) (q (w 0x30c095805f0626 0x4f609587e306ee 0x29e20fbc42d100d 0x1c444ee85f51376) (w 0x30021ccc5090a16 0x9c43041e583ca 0x7b42b944cf8c06 0x9041af41ed876e)))) (q (q (q (w 0x29745718009028e 0x21e40b54147839a 0xcf4089811101ea 0x14342078147038e) (w 0x1ef431a848d0bee 0x129c1bb856706f6 0x1f8c51b84ab004e 0x4ac02f83990a26)) (q (w 0xf6c0fb4111827a 0x51e0618421083e 0x159c0e68b71095d 0x8c431682130c62) (w 0x21ec005835f06f6 0x60c03387b083ef 0x1bf442d8ab71082 0x48c0b184dd0132))) (q (q (w 0x1376061815f09de 0x84c31881cb0679 0x6c26e835f0482 0x1a2c4f2801f01f6) (w 0xddc3e1800510ee 0x1434203840f03ee 0x11bc24385fb0bea 0x144c3f18111089e)) (q (w 0x4ac02f813d0732 0x2adc40d80668037 0x101c06980a111b2 0x2ddc108850d0956) (w 0x18d424685f50636 0x21dc0958c370426 0x30c3e184ef0ffa 0x16440af837b14ba))))) (q (q (q (q (w 0x59c0b4812b0fc6 0x6c1b7836d039a 0xc4c02f83990fc6 0x6e289813d0256) (w 0x51a033caf9099d 0x8c402a806110e2 0xe8c43d8067039a 0x21dc3fe8a9f12a6)) (q (w 0xe643f182bf081e 0x1f8c1bb88850186 0x144c00d88f30a1a 0x17c095813d0732) (w 0x6e3f9831304da 0x19e21b8287100d 0x34c20e8ae51639 0x1be437988410db6))) (q (q (w 0xb8426d807b0dfa 0xf242a140a18186 0x42425381bd01f7 0xf6c050844f0c06) (w 0xde43e1837b00ce 0x4ac3f18a790aa6 0x13bc02f83130036 0x4ac3f1837703e6)) (q (w 0x28243dd40a18626 0x30c0f9880f0ffa 0xdec30f80668223 0x13bc28987c303e6) (w 0x284273812b0fc6 0x1f8c1bb83130036 0x224200dc7f30256 0x136a033c40d0802)))) (q (q (q (w 0x42422785fb12a2 0x1a92050c0c306be 0x217c3b4876d16ae 0x28410c82730f06) (w 0x1d6c3af889910fe 0x6f40df80c3156e 0x1f0c443819302ce 0xdec43a887305c6)) (q (w 0x13bc1bb8a7911de 0x142428982c30036 0x22a2050c05f0a16 0x1e3a09ec55110ea) (w 0x36c46c814795d2 0x76403d83051116 0x20043e787b70646 0x15dc58841698186))) (q (q (w 0x306444087cb15d2 0xa1c33187330d72 0x6743d941f78186 0x108c21e87350eea) (w 0xa1c0fb81930a86 0x63c3ae865b02d2 0x1ec33241698186 0x5a43dc880d16b6)) (q (w 0x30c0c7875f10fe 0x4f428482c306f6 0x1f0c02f801b0142 0x28616183770a26) (w 0x2ec273863d0d7d 0x44209ec01b0142 0x4f4161837b09de 0x171445b40a18142)))))) (q (q (q (q (q (w 0x2acc5628635037e 0x446477859310e6 0xe5418d8bf9162d 0xfb4347899f0d72) (w 0x2adc10c823b04de 0x58c0df835f11b2 0x7cc285819302ce 0x52c1b7835e827b)) (q (w 0x25b41f685cd04aa 0x18b425385f5133e 0x4f42a183cf0792 0x4441bd87c30a16) (w 0xb0c1bc850914f2 0x3ea088c05f0036 0x17e408484a712c6 0xb0c53c837b0222))) (q (q (w 0x3ee02f801b0142 0x3ee07d83770585 0x67c34886d50fbd 0xe042d987ab04ee) (w 0x426200840d09de 0x1a442d9827f16cd 0x24f2088c401081a 0x764088813d8d7a)) (q (w 0x100420681090f86 0x1a5438387db0fb2 0x4ac3e2863b0cc6 0x2ec31e850d0142) (w 0x3ec43b84e70036 0x64c4c441098186 0x21dc18d82eb16e6 0x73430886310186)))) (q (q (q (w 0x16541ab835d1462 0x178428c85b304fe 0x100420684070d22 0x1f3a033c50d00ce) (w 0x23aa088c80103b2 0x4f20a5c93d0bea 0x1034050805f00ce 0x18f428681090802)) (q (w 0x6c07d84e70176 0x143424688ea80bf 0x1d840e6406789ce 0x1a442f08bd50b2a) (w 0x1434203840d0802 0x2ec27380a10c7a 0x42600d805f01f6 0x67c137888d0da9))) (q (q (w 0x16d43d58c330432 0xa1c277814b06fe 0x10043ef837d0f86 0x1f640848067081a) (w 0x2ec27380a10256 0xddc07d805f0036 0x17e3f9801b80be 0x1d72033c06b0edd)) (q (w 0xa4c40d40a18186 0x2df205dc0c300d6 0x6943b440fb8186 0x67c3dc41098f2a) (w 0x30c47e412b8ff6 0x4261688108827b 0x17c49e863d0171 0x1840e7827c8173))))) (q (q (q (q (w 0xe540c2830504fe 0x30c36188410d56 0x58e06181808297 0x12720b3c0c30309) (w 0x30c29b41698186 0x61606185328303 0x61a0c1c0c30305 0x30c26f41878186)) (q (w 0x7de06184da831f 0x1282118c0c30a69 0x30c25142418186 0xb0e061849e84db) (w 0x1b9a168c0c309c1 0x30c20e42e18186 0xc4e061841e85c7 0x10821abc0c30835))) (q (q (w 0x30c456435d8186 0xe6606188a286db 0x2422207c0c31035 0x30c49f441b8186) (w 0x107e0618830883b 0x1d6a210c0c30c75 0x30c42544378186 0x127e061875e893b)) (q (w 0x24ea250c0c31399 0x30c4c544a38186 0xfe606183f8899f 0x20d226dc0c313a9) (w 0x30c53544dd8186 0x1386061883889bf 0xdd2284c0c3144d 0x30c41943758186)))) (q (q (q (w 0x143e0618b448a17 0x2d42289c0c30e15 0x30c5a645198186 0x14d606188d68a67) (w 0x2aa229bc0c31775 0x30c445456f8186 0x13e606184f88b6b 0x30622f1c0c314c9)) (q (w 0x30c5f045f78186 0x187e0618c1c8bf7 0x21a231cc0c314b1 0x30c455463b8186) (w 0x198e06188d08c9f 0x20ea332c0c31235 0x30c58e46b18186 0x1be061806e8d7b))) (q (q (w 0x14ba35fc0c310bd 0x30c5c8452f8186 0x174e06185d28dcf 0x145a379c0c3125d) (w 0x1ec5c240c38186 0x2e63a780b88a2f 0xc8415346f99426 0x1c4637682408e17)) (q (w 0x1eea39ac30910d5 0x18440e6475b82c6 0x184450d475d8ea6 0x164c12d862d0c6a) (w 0x1e4a3afcac51566 0x3b406e87d3066e 0x59c4a682a48f7b 0x113c13686ef1082))))))) (q (q (q (q (q (q (w 0x64c0e181150926 0x24e40388bf4822b 0x1aac0b3881d02c6 0x113c13686ef1082) (w 0xcf416982eb0926 0xc6c3e98115037a 0x4563dd81930752 0x19e0b3881d00cd)) (q (w 0x115c25f80111201 0x9042b18b8106ae 0x1bac38c86db04da 0x1e4c033866f0ce2) (w 0x1ef408a833706ee 0x18c410984790f76 0xea4307862d0aea 0x1f0a033c53f0326))) (q (q (w 0x38415381158702 0x6dc3c9837f0fa6 0x18c418d857500ce 0xea431684470846) (w 0x14ec3f48983100a 0x14fc1ce8be50c1e 0x13a2033c81113da 0x19c3f98469145e)) (q (w 0x20444f6860f0c62 0x21040ca87c280cf 0x1d7437e85c9052e 0x6563f98553035e) (w 0x18b42f0860f0b0d 0x1c7c47f87d2835f 0xc6c3de82a90612 0x151c31886010abe)))) (q (q (q (w 0x906479860f090e 0x86413b835b0f85 0x1a4413f81950b66 0x9041d089470802) (w 0x1fa43f984ef0752 0x20440338a790326 0x15d42a187bb100a 0x19c0d785890b2a)) (q (w 0x23a430041959022 0xa9630784870c62 0x1f0c07083a90e15 0xdfc1c087930fa6) (w 0x16244028195036e 0x19c40881af0aea 0x20443af85430fd2 0x1fcc03388110036))) (q (q (w 0x23cc38c89668037 0x6561ea83570db2 0x21ac00380f30061 0xc241ac87bb054a) (w 0x121c2d986010482 0x20143188213091e 0xc6307862d0aea 0x654018855311e5)) (q (w 0x24c440285750752 0x183c4c187e90c5a 0x111c29c88ef17ca 0x204400d84230882) (w 0x96c0e6401b80ce 0x11045628ab30416 0x164c31686350c22 0x19c408801b0e9e))))) (q (q (q (q (w 0x10ec2ee896c8037 0x58c40e8b548063 0x3ce035816680cf 0x4520cac9a30625) (w 0xde43e141af850e 0x131426586cc8417 0x906176833c8427 0x2e12152c3a30625)) (q (w 0xff42ec42a796d2 0x10cc38387330462 0x18c42c98a3e8613 0x1ec189433d8c6a) (w 0xc641bb80be86b7 0x13cc11840bf8c62 0xffc2244319884a 0x10ce44f83128803))) (q (q (w 0x59a249c1270305 0x10b40c044bf97a2 0x540fd8a9c898b 0x9c413780a5007a) (w 0x210434a81670306 0x164c2f344cb85b6 0x161e44b82308a73 0x96e4bb825b1225)) (q (w 0x16122eec5c515d9 0x132c1c942018402 0x2fa265c6c3072a 0x12ac31a83cb12ca) (w 0xe3a05fc337095e 0x19540e2831d06c6 0x7440eb821b0442 0x1b0c34a827104de)))) (q (q (q (w 0x1c2e03d81868b0b 0x61c38fc65f0939 0x15c0a1816c8ebb 0x206e0e4859a8ebf) (w 0x2d7a40ec2230945 0xb42412c66f0cb6 0x115409e482d9132 0x20ce21183569063)) (q (w 0x265a41ac5491011 0x6dc3dd48398a92 0x21dc07080ed0f26 0x15544a385ae9077) (w 0x6c2f4853b1426 0x211643b888703e6 0x4343e989410f25 0x1bac0b088cd04da))) (q (q (w 0x1bf437b86690cc2 0x1e9c0fa84df113a 0x6c3f984551142 0x43643b888703e6) (w 0xa141378af104d9 0x1df462987d301c2 0x6dc0dc837f0f26 0x150c0c98c3f0f76)) (q (w 0x14ec50988050752 0x6c3f484550bd2 0x210443b888703e6 0x1f4c41d826d0dde) (w 0x16dc3e1821906ee 0x123408687e3046e 0x64c59c88450742 0xea42aa84ef0a86)))))) (q (q (q (q (q (w 0x2a142f48a13100a 0x1fa43f984550a76 0x21dc44381f30036 0x43430281da82c3) (w 0x1ba439e8c490fc6 0x20ec28f826d07aa 0x6c3f984550326 0x6e643b888703e6)) (q (w 0x12341d089471359 0x1f4c1bb87e3021a 0x64c54281610372 0xea42aa84ef0a86) (w 0x17a429d8a13100a 0x221c0f988770036 0x28543a7410d8fd2 0x6c2f4853b021a))) (q (q (w 0x43644381f310ee 0x14ec0868a1514f1 0x7cc43b801b0bd2 0x20e4405410d910e) (w 0x164c3a787f308aa 0x13bc3f4890b0aea 0x17a429d8a13100a 0x221c0f988770036)) (q (w 0x21040c1410d821a 0x24c44b641618dbe 0x284c3a7848d0aaa 0x10ec443801b0bd2) (w 0x7cc08688ef0882 0x227c35e41b990ee 0x1f0c3dd883b06b6 0xddc1bc837b0fa6)))) (q (q (q (w 0x64c08684230fd2 0x76e43b81b90a7e 0x13a4091818b0eb5 0x9b422784550fe6) (w 0x64c44381f30036 0x1b7c42088770a7e 0x26a20c5c6d90dd6 0x1ef40c187f3067a)) (q (w 0x1f0c3dd8c530a46 0x20ec3e9837d06fe 0x221c36f88410316 0x43421d84470fd2) (w 0x21dc29f819303e6 0x108c18981db0fc6 0x1f4a0c5c1b9021a 0x73c18780f3104a))) (q (q (w 0x30242b8831b0f7a 0x64c3f488870b12 0x62c1d181b90a7e 0x434223877d00d6) (w 0xea4402887703e6 0x1df43f4806b0316 0x21dc0f9810d088e 0x15c430a8a2483b7)) (q (w 0x20142c4895d1812 0x1fa444383a30752 0x21dc0f9810d11de 0xe0462987c2846f) (w 0xdfc11b818b09bf 0x111c0ed87bb036e 0x6e429f81f3021a 0xacc3e9418b90ee))))) (q (q (q (q (w 0x113c1bf87e30be6 0x1d3c48387bb02a6 0xd5c3f9806b07aa 0x1b7439e8ad50626) (w 0x15242af871d0e2e 0x15d42c488050752 0x108c3f488870036 0x111c3be84410876)) (q (w 0x202c43b81f3021a 0x257c48341538316 0x110421d88870e9e 0x21dc0f9810d11de) (w 0x1eea0dcc1530316 0x1f4c1bf86350f7a 0x9b4277853f1076 0x1b6444c86eb03ee))) (q (q (w 0x11541ed8ad50dae 0x7cc00d81b90fe6 0x108c3f48877110e 0x54c0c5880b021a) (w 0xea44ad88048373 0x62c2ab81530372 0x6c2f4810d0882 0x1fa443b888703e6)) (q (w 0x21dc22384de821b 0x74c114415383e6 0x92405582d9075a 0x157c2b0890d007a) (w 0x2a042cf85ed0be6 0x1c9c39e871905a2 0x152436b86d91132 0x54c3dd40ab87b6)))) (q (q (q (w 0xf6c05582e300d6 0x2014223877d0846 0x15d423187f3089e 0x285449e84890c5a) (w 0x7cc477801b0bd2 0x2ae443810d10ee 0x24c4055896d1015 0x155449e84630912)) (q (w 0x43400d85e9142a 0x7cc477843b110e 0x10cc07940ab90ee 0x6343dd415380d6) (w 0x129c06983a302a6 0x64c0558a050956 0x221c086801b0bd2 0x7cc223877d0846))) (q (q (w 0x284c31e40ab90ee 0x285447780ab0a7e 0x21dc00d85e9021a 0x14ea055c1f3110e) (w 0x43450a80ab0df2 0x7cc443801b0bd2 0xacc3ef401b90ee 0x43619c86368157)) (q (w 0xc1a0a9c19b14d9 0xe04042418b8566 0x2c3c31640858322 0x6e600483ec831b) (w 0x25e20e9c0370c91 0xb8a0edc2e3113e 0x16244ad416182c2 0x14ec21182e283e7)))))))))) (q (q (q (q (w 0x8de33a89e88453 0x2dd43ed85b50f89 0xeb622a826c8493 0x6c3ec87490f39) (w 0x199403387d68867 0x16bc1ff896c80cf 0x137e27782308913 0xb0a28fc8af093d)) (q (w 0x2172161c4c101ba 0x130624f8237115e 0xd722b8c6ed04d9 0x126e36e81870936) (w 0x9b22f8c5f1086d 0x18de16881870832 0x206040802d013d 0x1272332c8731849))) (q (q (w 0x58c32f86698036 0x1f0a36cc0d30daf 0x16342f340818102 0x1bbe062816c8dd3) (w 0x185a37bc6bd0415 0x159c31646f98036 0x7240e582a28dfb 0x1c5e03d81828547)) (q (w 0x90631682410c69 0x8da316c729093d 0x194a38ec645050e 0x13d40c7465385ae) (w 0x1c8e0ff87228e53 0xf0a3adc1bd0cc9 0x1b7424e42f985f2 0x20e645b8c088f7b)))) (w 0x162431a82ed12b9 0x1077 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,129),(15,14429577351),(16,1040455773099180175),(19,14430126215),(21,9187577560622870315190),(24,72846451650959024357851345),(37,129207784038539),(47,133605495619799),(51,86446239720617418101612566),(55,74961887142613322904313953),(64,62870636594534725597585454),(66,48362899542837422277607558),(67,70372771168288),(68,1504264404458881038),(70,123155504037921),(80,3440768),(85,8855274888140710928435),(88,544757697290793403921059741836),(92,1035951624186159304),(93,38689795444047965348610065),(95,75264487744112170787610774),(97,38689795628727987542949917),(102,8302003224197909962905),(104,64078972100324597892792456),(107,85772108693537),(111,10469253151),(120,118477903405421912725274630),(121,1288047087694561297),(125,66524144861216),(128,120410953146515),(130,34759827421229969580310534),(131,127008022913159),(132,86871888756769),(134,1121530463204581529),(136,8855473083357954695207),(138,1302574),(139,837755302798901281),(140,55616380669045303061651592),(142,6789217058629136621718),(144,460568707343608968540253733000),(149,1117015863494377505),(156,1824007880823758854),(158,576511335945879578),(159,27202970903268690162237455),(163,8855450551618137620504),(164,86871888822305),(165,8782716688778993129001801920798742),(167,16107184249),(169,1288077325338140697),(170,133605830647955),(172,7490215850328657715346),(176,2951812335760220307470),(177,1288047087694594070),(179,1288047087694561294),(180,1540279456911474758),(186,1558374128561127450),(192,12987084341976047943712),(193,1288047087694594062),(194,12987084341976316444704),(195,1288046537603203086),(196,8966171585845403492552),(197,11437499272096353927190),(198,1121530463070642386),(199,1558296054712582170),(202,1504320478410629134),(204,11585257898659300130863),(215,10671235121),(220,119860459298963),(226,222104838832168),(233,1751915099662180358),(237,24181246654547724758818830),(242,1121523314097250473),(245,571983915489858026226276548746),(246,1040455773166362759),(249,9187564043226314358984),(250,119857236893723),(251,1558296054712647754),(256,36271648864101102483046444),(259,9187573055373639852232),(261,1531950),(263,1040455771018895529),(265,1837521980254421017),(267,1504281446889111599),(276,1504325985364426766),(279,1085496717980590253),(280,12987084341976316379168),(283,70372502667296),(288,1121523862779265176),(292,6125867125761287662362824324538382),(294,7464226349789387355817909219360840),(297,851282595832750218),(301,1121528813870252205),(302,544750745893543643508466991252),(304,10604478497),(306,94902890714777104454901799),(310,1540278906820018198),(330,1094498968694874259),(336,716152614832693382),(337,131953543487662),(338,183631797157902),(339,11806740436282249805856),(348,9150666047630171045977),(349,34456525915544701768908806),(351,1121529913046163637),(353,12618117929806504124441),(359,13208337187767973240879),(360,1558295504352788506),(366,931043344366741608341088960596),(368,124523824041332732282142752),(369,183623811153934),(376,136355885252797),(378,12765561280206010277919),(380,59822521210098784730594229708680224808),(388,124524082295749764014538784),(390,102266997989527),(393,183623811121166),(396,12987084341976249245728),(404,11806492700365566509081),(410,136901614297260),(414,1121528812528042168),(415,136351858475181),(416,4564002723181297100501241697853471),(417,11806492698715896414225),(427,183623811153990),(429,1504246260704862239),(430,183623408467982),(437,2250764014361208225820),(438,576478346570022926),(441,1121529914053157045),(442,53330005327897),(454,123155973406774),(460,14508844000472858901004302),(466,4722803379867155169302),(467,94904624852840169098043423),(469,3357699280767241740306),(470,12618090910408099020822),(477,1080983763846643793),(481,891425031574052344718489354278),(488,4722830383870988599310),(489,128103306305670),(508,183624683593798),(512,1080987069898645704),(514,62871706699349633019265160),(519,38687692479194765440761870),(525,16926990841650492131688462),(526,576491542320398358),(527,576527280542253112),(528,3539072),(537,96722330548270654896406560),(539,3408000),(542,123709286916241),(543,132505379938449),(545,123708548259985),(570,1089992620221554834),(580,1062978719844090065),(585,10551803340134145040398),(589,1062238995113066030127984623630),(590,3506304),(591,3473536),(592,15090940898555117887506),(593,576493191252230170),(596,118207566995527),(600,1040449725516931207),(605,117657945514073),(607,14508844018487257410486286),(608,38690090848689662831493152),(610,12987084350772745011232),(611,1053965468711075873),(613,130870942555965100591931406),(614,1053963273782313099),(615,576478346570055702),(621,826975986097646090927729082438),(622,576514084523606048),(623,12987503193784427610144),(624,4722884455657577693222),(627,123160135155913),(635,1837521980522823709),(636,31133049948863736691679246),(640,981871590655082529),(644,576524531696156754),(645,576514084792041504),(647,86446239585456102966550542),(648,133605361377430),(649,576493741612089370),(651,12281176079),(652,544988887132012576),(653,1585333595798052896),(654,316941969902744220258676195350),(655,3022976),(656,1053928081825472543),(657,10551947470165694996494),(658,1035948325248606408),(659,26296202859679909463449614),(660,7859263322892843270280),(663,9150666050926625685601),(664,128105185681579),(665,544988887400448032),(666,4722848401019082522671),(667,4722803382066648186909),(668,1121528812326690992),(674,1085491220019667089),(690,132506251952273),(692,9664471121),(695,576487143736950822),(696,1932092074401251350),(701,108203104088588605979025455),(704,1053965468308422689),(706,1072094761824330511264897974286),(707,12359895043470191624224),(715,8929291605748087439565),(716,74962293200719305290121384),(730,4722830383871055749134),(735,1008926173902356513),(739,131951059804241),(740,1121528812594897041),(745,38690090848694061414940704),(750,9187564045425672847533),(753,576493741612023834),(760,576524531696025650),(763,544997681010171936),(764,9187573052623585460403),(765,62126433886240),(774,112443752355270242096021554),(779,576514084792107040),(783,4722884429816101527578),(784,128108541304966),(785,1044962121573015718),(790,2973824),(791,1121530463808970936),(795,7018560560291902968519430714376214),(796,316949224269467305101740408864),(797,14508844018487257410519054),(798,1035949424760234184),(804,213856219643910),(805,120407194820742),(806,216055242899462),(807,74962256289160680576843832),(808,213308745809960),(809,34456636623030742931537938),(810,222652312666118),(811,224851335921670),(812,224853617901608),(813,3449143),(814,8486322008206566809616),(815,3514655),(816,3547451),(817,14206428078128464511811598),(818,132506251952285),(819,85771571437601),(820,428),(821,3383583),(822,118210990121095),(825,1117015865104793657),(826,3383424),(827,216057524879400),(828,32038452888361113923944458),(829,220455571390504),(830,3187043),(831,3186983),(832,990912324880752787),(833,32038674276311596202786826),(836,3431499767861029175324),(837,127008022716551),(839,3383599),(840,132505983885488),(841,12322934004627232448526),(842,3547439),(843,1044962121572991159),(844,1396182408629731366),(845,213310893555784),(846,11806461172968749006865),(847,3285347),(848,3383607),(850,576486592974413846),(853,3547447),(854,3383611),(855,3416379),(856,576527279736946744),(857,13208332681418425950255),(858,66497856824778177679360139),(859,10551929453568162258970),(861,70730425165314363635752986),(862,1288055334098952214),(863,576491541783379985),(865,3547457),(866,3318091),(867,3099395317538511470598),(868,222656742391880),(869,123155906789409),(870,224306009833544),(872,181974812164168),(873,1824024375511933004),(874,1585329197751697440),(875,17594266632214),(876,83015275634714),(877,3481935),(878,3514703),(880,3514715),(883,576522881220673568),(884,1085494517749383337),(885,3449175),(886,3514711),(887,66496823744058005826723980),(889,4722776342873476685846),(890,136905372393641),(891,1288132299912896534),(892,53332488683552),(893,1058466323049701515),(894,1121530463137849543),(896,1085496717980950733),(898,8966135551550222188726),(900,3514721),(901,1288055334031802390),(903,12322906983029065572432),(904,1932092624492609558),(907,1288055334098952218),(908,3449191),(909,16710967353),(910,62126165450784),(911,2351232),(913,33853797224871843798065196),(915,3416427),(916,12765583798203610013722),(918,11142297321521979711530),(920,1558304301049856026),(922,102266997989522),(923,4722884453457749278807),(925,1085494517279613073),(926,3416435),(927,3449203),(932,11806492700365767835677),(934,11437526324480443850790),(935,123709890977992),(936,576519582350270546),(937,9003105606939157643476),(938,9187577560622601748679),(939,70372771102752),(940,130307833077932),(941,132506251927705),(942,576477796478664718),(943,66496823753066854013345931),(944,136905506611381),(945,1085494518219350199),(949,131953073455153),(961,136351656902713),(973,981870487184031777),(982,990912328639283339),(990,2744448),(991,13208990287230585815110),(992,9150639005139001606187),(1002,9150593984536695742522),(1010,8043744286519219970071),(1011,981871590654828571),(1034,133605361377478),(1035,1504264404458881094),(1036,2629919),(1037,1117024664621220021),(1038,4722848400468722704410),(1039,2941215),(1040,8633787858466026315806),(1041,3088705),(1042,10588822942266880737311),(1043,8264979067335235330075),(1044,1094503917638443206),(1045,1585320401054597151),(1046,1878051077896093722),(1047,707150362641645626),(1048,4722884447410435317786),(1049,183632468197446),(1050,9150638968851158327395),(1051,3481959),(1052,75264524642083026509332624),(1053,136905372786869),(1054,74962367014719950362837190),(1055,7932820613957418115208),(1056,3547423),(1057,4021867631414115401768),(1059,586835264922934209310628372494),(1060,1441214006924009504),(1062,2482463),(1063,86441775180671684450902047),(1064,1080949679992578107),(1065,792347517355773034457127649312),(1066,1747463179698798632),(1067,12618090908207934595091),(1068,11142315338119512449038),(1069,123155906691105),(1072,1094477525801844870),(1073,1117026313418776754),(1074,118211527385238),(1075,11806492730052850417711),(1078,2629947),(1079,1044962122311065775),(1086,1058470171944280203),(1087,3481903),(1089,111229698818183583327068231),(1092,2547999),(1095,120410952876179),(1097,1094504467595583658),(1098,3383631),(1100,3416411),(1103,2744607),(1104,10469482555),(1106,1085495067505434797),(1107,118211795402899),(1112,120410080493651),(1113,75264524655624065786445995),(1114,8892384587557446713513),(1115,833263249520951440),(1116,3039543),(1117,118208171532426),(1118,8264979077780931534899),(1119,17833685210871661313736710),(1120,1918659564040838266886),(1121,32340684347767820887670790),(1123,11142315338119445266446),(1124,1085496717980688557),(1126,11585073225236054728730),(1127,129207784136843),(1129,13355929156955450859567),(1130,9187568551774012547272),(1132,131951059410991),(1133,1094495120404332698),(1134,120410617782426),(1135,128108205932745),(1137,1013430876397363357),(1138,121510196510920),(1139,136905439903956),(1142,8302003221998886633617),(1143,132506252378321),(1144,15101173920),(1145,133605831188693),(1146,1094498968963555482),(1147,1013430326775750810),(1148,1414162721943052317),(1152,3357685765020355543046),(1153,127007620407462),(1154,1099011915513651410),(1155,1053963273782313164),(1157,1085496168627806416),(1159,73752592532275843088703636),(1160,109412682498185),(1161,1121528813870252208),(1162,27506272503542194532073478),(1163,132502963167313),(1166,7933050323380293140618),(1167,1657386792527863855),(1168,11806425144171730042905),(1169,1085497818096238760),(1170,164378196393990),(1171,71637378225854510466957447),(1172,1085494518957400233),(1173,13577348635934797389872),(1174,56825306493165181198278796),(1178,837765199746654355),(1179,56221766037669437796352171),(1180,11437373169657520209951),(1182,126458267320520),(1184,136905573720217),(1188,130307229122760),(1191,13208413754460270772294),(1193,136904701657257),(1194,9187577560622870356153),(1195,62128917282904),(1196,8966176093294126874824),(1197,1044962122311319752),(1198,136905574195431),(1200,129758143275051),(1204,12765561280205473407007),(1205,1117026313418997970),(1206,1062978719844090060),(1207,133605831123122),(1208,12322934004627232448586),(1209,123709823754443),(1211,1121528814205984976),(1212,1288047087694594065),(1213,1117026313418735794),(1214,136355885326525),(1215,1085496168627699916),(1216,123623216985036756824997898),(1217,1121529914053157077),(1219,1013430326641533073),(1222,186368428949510),(1225,1094498419207758029),(1226,1094503367077224661),(1230,1292603465826500640),(1231,1080993118353596618),(1232,8966198612941531087050),(1233,14428987415),(1235,85222285721734),(1239,25390246441282633329664010),(1240,118211594150041),(1243,15717659162145441464860687),(1244,1085494518957662409),(1246,118210789040281),(1247,127008023060630),(1248,8966203116541158547657),(1250,118210788843673),(1251,127008022667399),(1252,9150679564477508780242),(1253,1094504467595583690),(1255,127558852821063),(1256,1058466873409265803),(1257,1058466873409249419),(1259,14429634631),(1260,1630361895557636173),(1261,1080993118353195178),(1263,8966104026352293486731),(1264,127008761258150),(1265,8966180598543021744346),(1266,127008022642823),(1267,118210990096519),(1270,132506252443860),(1272,1089990971021205705),(1273,1085496168560730313),(1274,1666466566462398514),(1275,120960977158219),(1277,121510733349021),(1278,136904768422005),(1279,118210788843655),(1280,8560329705972183711912),(1281,9187523510829667803318),(1282,1121529364297343187),(1283,9187573052624995147950),(1285,10551929453568162258958),(1286,1121528814004502732),(1287,71032730754029767500349595),(1288,136905439903965),(1289,1121529364297343197),(1290,136905439977673),(1294,1094495670428213395),(1295,1121528813870399662),(1296,136905439715529),(1297,17531343052985563827470346),(1301,75264524655623515695136942),(1305,130306826453197),(1306,986403230916870298),(1308,9187573052624927908041),(1309,8670987639222433071242),(1310,33851841631294956146851856),(1312,986399382491603098),(1313,224857711607857),(1314,13208413748962376736809),(1315,28723388447),(1316,85771570913305),(1317,1121529913046376658),(1318,1035914781552861214),(1319,133605092409491),(1320,1085495067505270953),(1321,86441553801713007995387935),(1322,851282596369686674),(1323,121510196502728),(1325,1044962120432017543),(1326,136904701190297),(1327,5903674262249538740366),(1328,120960977551507),(1329,136904298660000),(1332,1292595222442418224),(1334,10551929449170115747865),(1335,1094503917571096746),(1336,1558304301117038618),(1337,1842004685268148230),(1338,213308745850927),(1339,1824007878944710662),(1340,123709890822301),(1341,1639371844329545772),(1342,222104838873135),(1343,1044962122311000233),(1345,8670987648019666911370),(1348,62871485144761566481203340),(1349,10551947455322220896270),(1351,1008921229120831632),(1354,1094498968695120058),(1355,8966135548799832473746),(1356,1094498968963571890),(1357,73450582456316567458594962),(1359,8523413684433464967302),(1361,986406525961584774),(1362,118207768813703),(1363,1040449725651321031),(1365,11437499272096421175334),(1366,128107534688406),(1367,8486511180284925698087),(1368,1121528813870399654),(1370,129207784546474),(1371,86871082655759),(1372,38689869460746877603864623),(1373,1008885488952279121),(1374,8855274911783164182555),(1375,1085496717980573866),(1376,1040455773099180166),(1377,1094503917571063974),(1379,1094503917638443174),(1380,995415378779332754),(1381,133605092483219),(1382,123159598211216),(1383,1085481873164558512),(1384,1035914782559707169),(1385,1085495068646342832),(1386,1504261105521393734),(1387,11806492734449621663761),(1388,1013429777154179228),(1389,8486321992267675230262),(1390,3357699280217485934598),(1391,123159933321309),(1392,8966131047949990625436),(1395,1094498969366208720),(1396,123705595469969),(1397,132503232192657),(1398,1121528814205984944),(1402,13355929156955920621615),(1403,1121523315976298665),(1407,9187577560622870315189),(1408,8966158071747718054092),(1409,1837532977048485940),(1410,1121524415823773900),(1411,118210789040295),(1412,1044936279223894046),(1413,1117024664621293736),(1414,15704219723),(1415,128108541436114),(1417,8892344068353730928655),(1418,13208386729564038815782),(1420,1080963972637270070),(1421,123709756276893),(1423,123709823377561),(1424,9150666051479267508390),(1425,119860794843274),(1426,15435751495),(1427,136354877808745),(1428,8707921672960638042284),(1429,16322417233370934451429382),(1430,134706416476340),(1431,18438258805648117498970122),(1433,13872496542763753201720),(1434,1099011914909573335),(1435,133605361377415),(1436,121510666264714),(1437,136903225057464),(1438,11437499272096421175318),(1439,576510785049116686),(1440,1094495120404078731),(1441,1360149213027319846),(1443,1094501167718375624),(1444,1008926170479853643),(1447,74961665795205130460020768),(1454,1094495120404390089),(1455,11437373169657520111647),(1456,6125438744705404038538038238920710),(1457,968389380619190406),(1458,1008893184392421391),(1460,11806492730052850343968),(1461,11806492700915456532505),(1462,11437247068317056942099),(1463,118207768879242),(1465,4543799557155107736773363735101585),(1467,1080965627274182828),(1468,594274089419844137426158207116),(1469,1035914785915191329),(1472,1504258906229702670),(1473,8744693534779314937998),(1474,1499182),(1475,1044962122311319761),(1476,10847144907794660253719),(1478,1914089222441812010),(1479,1751932692720738310),(1481,127008760971369),(1482,123709823361177),(1483,53330340937759),(1484,1085496717511073962),(1485,123705796829329),(1486,8966135553199758000274),(1488,123709286514833),(1489,1751930493697449994),(1490,792729752825872427),(1491,792729751214448679),(1492,34155733450810477590773809),(1495,792729752825061391),(1496,8929282601847367581901),(1497,162181455118376),(1498,136905372278937),(1499,224307486441571),(1500,130304208887976),(1502,11437526291494759424041),(1503,17833574498879822037737478),(1504,136189122091238943172161781766),(1505,7504788693721075031186426613301288),(1506,8195009592078595304595239553302568),(1507,1823983689688825871),(1508,11142099159290017587238),(1509,15101198369),(1510,15101296673),(1511,1085491220019650705),(1513,8966176092743229816966),(1514,129206173704365),(1516,747771401068381957083908726798),(1517,931043344366741608341088698420),(1518,1639371844329496620),(1521,16712007737),(1523,1010267275345448851108805279782),(1524,7261399777570449922909246547361830),(1525,10551947470166701637663),(1526,123709018054801),(1527,123709823328401),(1528,1085491220086784157),(1529,1116992773615460380),(1531,75264524642109967161540760),(1533,13208332681419566800943),(1534,1747427995192492072),(1535,1121528813870096557),(1537,819741997224288271),(1539,1116992772810154000),(1540,136905372786872),(1541,1121498023584923801),(1542,614090803558139169737283010694),(1544,134702188298408),(1545,6863008500583537827867),(1546,66498483964537087903039633),(1547,55617266144289887205113992),(1551,136905506594969),(1552,13872496536165609562167),(1553,195166803992623),(1554,123708481208477),(1555,136901614207129),(1556,111829881506892948957519927),(1558,616566986052654815771297906832),(1559,8855491099955487432747),(1560,10552519497145815138318),(1561,837756396002205711),(1562,6862891436128740794384),(1563,86871619936289),(1564,1080990361923018823),(1565,9150422813660022513722),(1566,136349643186265),(1568,465519862336850895076083253388),(1569,119859249930267),(1571,128655343083563),(1572,1058470170803527819),(1573,1040449723704688778),(1574,8043618171433854951451),(1575,123159664599129),(1576,435805674616520401644369838214),(1577,9664061455),(1578,8855504637700055998634),(1579,118211594559689),(1580,10604380175),(1581,1094501167986827464),(1582,1094495670428688586),(1583,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302422c01b10a5 0xd4c01c800f043e 0x127432f84cf0306 0x1b321a9c4370d5e) (w 0x76a425c4b3096e 0x1ef438741db80d6 0x10ac21386cc8e1f 0x10ae0968728884f)) (q (w 0x1272394c01b0ead 0x214e1d487118e22 0x2152220c4410e9d 0xe4c1c8828b051e) (w 0x13940ac84e890bb 0x217e05c853a82b3 0x10da3a4c1970e91 0x18b42d244378036))) (q (q (w 0x21a619187e08c5b 0x2112435c01b046d 0x1f7a422c7d70a02 0x128a438c7ef026e) (w 0xd8c0e248738566 0xd945df818290eb 0x2104074831d063e 0x10841b682370eae)) (q (w 0xd8c32848778036 0x21e60bf8ba306a2 0x133c20e8b8f17f9 0x108433088bf10f2) (w 0x118c48348798036 0x1c403b887890f7 0x21dc1b2831f1103 0x19d435c8393072a)))) (q (q (q (w 0xffc56748778036 0xffc202488589d6 0x1a0605a8680880b 0x1312152c2a5095d) (w 0x1ec1ae48879876 0x1e240cd87b09117 0xea41d6488d986e 0x2246143880e875b)) (q (w 0x1eca44bc89f1115 0x2aec3fc489b80f6 0xf3c20045c78b8e 0x1402c8c50879f) (w 0x1e9c24987ba80b3 0x1c7c29144018fc6 0x1c7e55b83988a47 0x80244ec9830b91))) (q (q (w 0x1ac3b6489f878a 0xccc308862e9147 0x22a619b86348667 0x2672455c44f02d1) (w 0x12e40c248ad8036 0x22ae1d488aa830b 0xfba457c5950bcd 0x19145b443ef80ae)) (q (w 0x1d7e0d8875e918b 0x1ba262c6430989 0x10342cb406f8c7e 0xc2632183088b2f) (w 0x162320c64115ad 0xe741034059838e 0x18f61ce863c840f 0xa9a05dc6450175))))) (q (q (q (q (w 0x191c2e942a78c8a 0x53e0a7864e8ba7 0xe4a061c1a70185 0x19ac35c83938036) (w 0x1874037464582ce 0x2ee0ce80ba80df 0x2fa321c6430dcd 0x18740a740bf81fa)) (q (w 0x30e32380c2829f 0x2bb4489889d0eb1 0x1b0438484c48c8f 0xc8c3d4464f9092) (w 0x1d6614087228dcf 0x20ca44ec5f5094d 0x111c3be483387aa 0x2d2409b81da9197))) (q (q (w 0xffc1f541db8fd6 0x76e0ed877287ff 0x602186c30d0c01 0x1f6225dc4950976) (w 0x183c3aa48d198be 0x235e2e6896c8eab 0x12242f285310bc1 0x1f1a298cab50b86)) (q (w 0x5d22f0c78701b6 0x5ba470c7bb1886 0x4dc398416f84ba 0x143c626818284bb) (w 0x11bc16386028e63 0x126024815c858f 0x1ec43fb81db0fb1 0x1c004808282bb)))) (q (q (q (w 0x76e58687f28107 0x1b2a15dc2d50575 0x1ee2365c19302e2 0x21a43e248e98dce) (w 0x1f3c191880c90d3 0x127432f871691d7 0x2adc46c863a8e2f 0x46607a81188c77)) (q (w 0x30247dc07b0f6d 0x22843f140c181ea 0x10402481729143 0x5a61d481688093) (w 0x11d6275847509d9 0x23f62d78bb90b6d 0x27404d81bb1221 0xd54159881091ff))) (q (q (w 0x94e12985b286ab 0x1a9e35386db1115 0x199c3ce81a50ee5 0x199e1f489de834b) (w 0x23f23b9c42d0fbd 0x22ba483c55112a6 0x184457f48af8532 0x12ac4d384e89213)) (q (w 0x3174235802707d2 0xb40da811a921b 0xd5c1fa84da836b 0x244648488fc89b7) (w 0x19e248cc76b0ead 0xd3c01e891b848a 0x2cdc3f4492f86a2 0xa2427c49318972)))))) (q (q (q (q (q (w 0xbac08d428980da 0x197c24d42eb823e 0x24ce11185e28937 0x1f1a49dc19d0ee1) (w 0x65c3d1493f9826 0x126c41649438f6e 0x1ec1ed84370cd2 0x20ac25b84f68937)) (q (w 0x236c02f482d8462 0x4b41b385e2928b 0x251e2f48a14825b 0xc7c53a8bc90ca1) (w 0x1cc1e8494b863a 0x39c5b6494d8442 0xfcc1fd859e92a3 0x2bb4204891287e7))) (q (q (w 0x5562a8815492bf 0x25ba4b1c4650955 0x14c24b2c46516c6 0x69c3c445318e02) (w 0x68c3ce47898efe 0x1f6a3c4c7890356 0x1f324b3c7dd0a92 0x12e426e47cd95b6)) (q (w 0x2616111872c92eb 0xd72471ca7911c5 0x6c3de49898dba 0x1a36346822c9317) (w 0x16da221c4430e9d 0x1eda2dbc5af108e 0x1d923bcc779033a 0x211e0cd819d0eb6)))) (q (q (q (w 0x6424c7c19d0ef9 0x5c207bc07f01ee 0x2402b80cf05de 0x147e28f85da819f) (w 0x1a614280690995 0x1eba4c8c5030a79 0x66c3dc47af9276 0x1a4210493b8f22)) (q (w 0x23b6476854280d3 0x130614384c10a31 0x180228ccc550b61 0x6422d8ca5512fa) (w 0x2a5a4bec14300fa 0x26e24cbca9f094a 0x25fc1d083c9113a 0x260c4ae83a11472))) (q (q (w 0x18c244ec58912be 0x119430784ab061a 0x1654528863492ff 0x266e1ce8b469333) (w 0x2a4cecc571279 0x237408180ff02a2 0x25f24d2c46b0a22 0x1bf4253497d8362)) (q (w 0xc3618686328dfb 0x18ce23589a502b1 0x1d561d08755094d 0x1c1625385670e09) (w 0x129c3828567058d 0x1f041c087b88e0b 0x58c0328b8e934b 0x6fc5cd406582ce))))) (q (q (q (q (w 0x14fc2208542837f 0x269e1948bbe8883 0x137427884290d99 0x1c2418c82130c2e) (w 0xcb411b4213893a 0x2a416842378506 0x12743708131099e 0x13bc2c382e2865b)) (q (w 0x127627684e907aa 0xf5438384df09c9 0x48c0c181610cd6 0xfec4214161893a) (w 0x133c1a4830287f7 0x127621086ab01b6 0x18da193c3270609 0xc4a22bc45701ca))) (q (q (w 0x16245c344df8932 0x162445944ed84b6 0x185e1e287228b0f 0x18de2c48b871225) (w 0x133c04383490839 0x4dc0c344cf8036 0x26a65ff83709167 0x1d924d5c783010d)) (q (w 0x11944ce49ad850a 0x2b524cec53b13da 0x2d743a747bd8f7a 0x6c4d549b380be) (w 0x19d600d86749357 0x1ae035819501e5 0x15ba0cacac31021 0x1a6a4dac5e30712)))) (q (q (q (w 0x1d7a278c4f109e6 0x25fc1d040cf819e 0x25fe02e8a8889e7 0x99615982651555) (w 0x26ee28385051601 0x6024e1ca991021 0x1b6c1ad41818c7e 0x36c3c9463f8ce2)) (q (w 0xf0e39083c28ce3 0x2042301c6031021 0x22fc1a741898312 0x151c2f586028e43) (w 0x1cfc5e145eb889e 0x27564f18810939b 0x22ca4eec0ed0fd1 0xf7c2d248b380f6))) (q (q (w 0x6c4294227844e 0xa2621882888b4b 0x1d5a218ca4f1021 0x6c3ef88511286) (w 0x96c1b981cc8eaf 0x1c5e00d871686e7 0x219a429c19d0ee9 0x6c28f48678036)) (q (w 0x96412b80b08a3f 0x1da40cd876484b3 0x6a40ce87808ecb 0xc44ac47658eca) (w 0xf7416847698aa2 0x4c422b43dd826a 0xeae1d582e288af 0x184e4e486131209))))))) (q (q (q (q (q (q (w 0x7f4159831d125d 0x224e44988108f03 0x2042482c5511211 0xaf4408446b88d6) (w 0xb061608810857b 0x2042308c6111021 0x17f440845ff8bfe 0x180630088108bfb)) (q (w 0x18622a8c5511021 0x218440846198bd2 0x155e2f4855690c3 0xe522fac5f51021) (w 0x6c1c743958036 0xb362f482cc871f 0x189a23bc5e908ed 0x6c31446278036))) (q (q (w 0x189600d86248c53 0x2042232c4651021 0x11c4408446988d2 0x11be237881088e3) (w 0x17522ecc01b0bb1 0x6c2eb45d58036 0x8c600d82308baf 0x2042165c5e90595)) (q (w 0xb14408460f8c1e 0xe4600d8390858b 0xdb22edc01b0bb5 0x6c207436d8036) (w 0x236e46d8810881f 0x239a2aac5e90aa9 0x23d440848e78bd2 0x24be4b5881091eb)))) (q (q (q (w 0x204220ec01b0839 0x2724408496b9326 0x260e4c188109327 0x20424e0c9c11021) (w 0x6c20f48299052 0x108600d8420883f 0x127a050c01b0141 0x6c3a8449f8036)) (q (w 0xb7600d82dc8ea3 0x2042251c01b0945 0x25bc40848f391e6 0x27262f48a1292df) (w 0x20424efca391021 0x205440849cb9396 0x278e5038810902b 0x27c24f4c5e91441))) (q (q (w 0x1d4c40849eb8bd2 0x1d863b088108ea7 0x204239bc01b0e6d 0x6c194483d907a) (w 0x27be50e88108653 0x20424f8ca9b1021 0x6c26e402b8056 0x26864d0881089bb)) (q (w 0x284215fc2bf1021 0x6c27049f98bd2 0x25564aa881089c3 0x2042284c01b0a11) (w 0x218c4084a0795ce 0x25ee4bd881090c7 0x20424acc9591021 0x2cd44084a09966e))))) (q (q (q (q (w 0x142e00d850a9423 0x204228ec01b0a39 0x2a5c4084a13952a 0x285e5a08810942b) (w 0x2daa289c01b0a25 0x14444084a198036 0x286e00d8b3e8a23 0x204229ac01b0a69)) (q (w 0x6c5ed4a1d973a 0x14de00d85369443 0x15ba512ca6f1021 0x6c1a1456f8036) (w 0x16d600d85b48687 0x178a352c01b0d49 0x6c1d245e38036 0x289e00d8ab8874b))) (q (q (w 0x18e230fc01b0c3d 0x316c40846398036 0x28b657088109453 0x2ec2358c01b0d61) (w 0x6c35f4a2f8bd2 0x81e10388108d7f 0x2042297c01b0a5d 0x6c3794295852a)) (q (w 0x165e2f485968de7 0xf4202fc05f1021 0x265440843d18036 0x28c662e8810932b) (w 0x20420a5c01b0295 0x6c09e4a379602 0x28e65658810827b 0x204246ac5e911a9)))) (q (q (q (w 0x6c1a045f98bf2 0x28162f48a048683 0x132a18cc01b0631 0x6c41844cb8036) (w 0x161600d85849063 0x2cb2124c01b0491 0x6c3a44a3f8bd2 0x21ce00d88728e93)) (q (w 0x20421a9c01b06a5 0x6c4434a4f958e 0x217600d885c910f 0x1c3a316c01b0c59) (w 0x6c0c2470f8036 0x1d7600d875c830b 0x12ea388c01b0e21 0xccc40844bb8036))) (q (q (w 0x191e32388108667 0x20422f8c01b0be1 0x17a423a4a4b9496 0x2436486881088eb) (w 0x20424a2c9451021 0x24244084907920e 0x246600d89189213 0x21a096c01b0259)) (q (w 0x6c40e40878036 0xd562f48354903b 0x2042291c01b0a45 0x6c41645e99262) (w 0x199e3338810905b 0x2042163c2c71021 0x6c4a649119222 0x18ce31988109263)))))) (q (q (q (q (q (w 0x1a211bc01b046d 0x6c49940698036 0x5560aa88109267 0x1aea2d8c5b11021) (w 0x1d5440846bb8036 0x130600d84c08eab 0x2042109c01b0425 0xc34408494d932e)) (q (w 0x25964b28810861b 0x16da4b1c9631021 0x6c4d345b78036 0x227644e8810932f) (w 0x20424cdc99b1021 0x6c24e47058e0a 0x58600d8160893b 0x25d2196c01b0659))) (q (q (w 0x2f4c40849758036 0x26764ce8810934f 0x20423dec01b0f79 0x6c4da49b39366) (w 0x13ce27988108037 0x20424dac9bb1021 0x307c408437386e6 0x1da63b488109377)) (q (w 0x2042309c6131021 0x110c5f74811920a 0x214642887de8887 0x1ff245ac1c71169) (w 0xc840434905987a 0x1ad602786b494a3 0x295624f85491719 0x175a52cc5771629)))) (q (q (q (w 0x2ea22ebc5d9113e 0x6ac3c94435886a 0x1f7c32187d8913f 0x299e159841c94cb) (w 0xacc40e4a6b8642 0x1804302841e903b 0x61e03b818694df 0x2c6a540c8a306d9)) (q (w 0x19d435c4a858366 0xdec1b8438f871e 0x10fc5bb4a8784ae 0x2e6a546c0970132) (w 0x95c1b84a918326 0x2a4e34a842084af 0x21aa29cc29b0a71 0x140c02f4a958636))) (q (q (w 0x2a661bc8a00952f 0x18d24d2c9a5069d 0x2a7613f8a9b952a 0x2a863cc81a70fb1) (w 0x22f620e850b1179 0x1d0c39282f90c19 0xc7418f867b0cb2 0x1894411839085f3)) (q (w 0x9fc39446258646 0x65c09487168cf7 0xc0c5c483008253 0x2aa635584209047) (w 0x129a559c37f0fa5 0xe241324a899512 0x2ae60eb830684cb 0x27c44e180b70a21))))) (q (q (q (q (w 0x1efe2a387be816f 0x114e22984850a11 0x1042284c8ab09d1 0xa6c4af48ab8b86) (w 0x4ee09d887293e3 0x282165c2e50595 0xd945e142e58e7e 0x257417681cc9577)) (q (w 0xa6414b8ac39812 0xa661918390852f 0x14fa0f9c94703e5 0x12e42e94ac580be) (w 0x10d42854ac78646 0x2b2e38e87de886b 0x204a2b8c5710cd1 0xa1c2ed4acf989e))) (q (q (w 0x2b5e62186d695ab 0x1802271c4e31591 0x43c063861b0242 0x31e0b8816b091e) (w 0x18a2087c47700bd 0x141c0874121959e 0x101c485448f873e 0xc9e07083268c03)) (q (w 0x11822ccc8b50b31 0x15c423d80ad131a 0xdc03b83a90b4a 0xc4a056c36d0dae) (w 0xbf443543ab8756 0x11862238bec85fb 0x28441d0848d1219 0x11ee2a889c10e02)))) (q (q (q (w 0x1a0a30dc837093d 0x11a45254683848e 0xaf443181ea916b 0x17c4ce41eb8396) (w 0xf8c48e84e890c7 0xd6454188fc9217 0x17f43018a1505ce 0x1c00288290412)) (q (w 0xb9e0ca81ef0aa2 0x281c2fc80311079 0x20a42a8839d12de 0xc44f284728063) (w 0x7bc003802505ce 0x17c46f41ef832a 0x9ec5098ab50742 0x2a7c414819506f2))) (q (q (w 0x11ca173c1ef0aa2 0xfb40048a150062 0xde413d8a25156a 0x7bc2a88a9f032a) (w 0xc44301403185ce 0x25ba173c1950aa2 0xc40ca85510622 0xde4583847286f3)) (q (w 0x24018819505ce 0xe8452b897285cf 0x163c48883110c06 0x25ea104c2090aa2) (w 0x82418b831103d6 0xc441481950aa2 0xb1400541eb85ce 0x2a0c512420992de)))))))) (q (q (q (q (q (q (q (w 0xc4173820903d6 0x264a018c55103de 0xe844f0830b0c6a 0x264a0f5c551156a) (w 0x11cc0f58a151406 0xec41f68009143a 0x2ad451283a10796 0x18c20f5c0310aa2)) (q (w 0x7be0f5860f12aa 0x17340e3859b12b1 0xfb400283b88413 0xc455a8a2508ca) (w 0xb162a881eb073a 0x1eec589889702cd 0xdec29d80d30326 0x28543e184ab0a7e))) (q (q (w 0x24a42c68a7f0772 0xe8c55f8c11124e 0x2ad451283d51126 0x25bc479839d0062) (w 0x184c2a885fd03d6 0x2852173c1ef058a 0x2c842cd83151532 0x173410481c70956)) (q (w 0xe7455a889305ce 0x7bc2a881eb12de 0x2ad451281b9058a 0x275429d41b98aa2) (w 0x281a0f5c5510912 0xd6450941ef8aa2 0x25bc4d081ef0ed2 0x16ac2a8839d073e)))) (q (q (q (w 0x28020f7c1b903d6 0x8262a881c9057a 0x82447e81e70591 0x7aa0f3c551149e) (w 0x24d2104c1ef1292 0x30445008a1d06ee 0x2b4c3a9820304ea 0x27841e583b11342)) (q (w 0x16ac01885510736 0x7bc0dc81eb04aa 0x4d40c140318412 0x10f429d413580e2) (w 0x7ae21f85e48373 0x21aa0f7c8ad02c5 0x17ca101c293033a 0xe52104c55f0952))) (q (q (w 0x1c8a12ac1831032 0x9d631486270c12 0xe82162c3e30741 0x6fc3b242e788c6) (w 0x121c255430b8292 0xe2421a43118a1a 0xa34148836b09ea 0xc5e2a8897a862b)) (q (w 0xe821acc1bf0ef9 0x25944c94379937e 0xf2e2a8800908de 0x10d6164881b03cd) (w 0x10d44bd81c91819 0xe6c55a84030472 0x154450a846506f2 0x10d64f283cb0016))))) (q (q (q (q (w 0x10d21bcc96306f1 0x170c00584031892 0x27941e583790aa2 0x2adc2db88708807) (w 0x26c2e388d90c76 0x79c10782150d96 0xc44bd81cd06e2 0x1eec3e185510096)) (q (w 0x9cc42687308137 0xbcc36586b500f6 0x2c842ff81cf05e2 0x1eec04d81c9057a) (w 0x1f0c2e1840306fe 0x272c2048045128a 0x14c11c82350476 0x27941e5800b009e))) (q (q (w 0xde455a8219073e 0x241a022c0310aa2 0x15441bc83e71212 0x71c49b4045808a) (w 0x293c160827b03e2 0xb1c14a87050c06 0x2794022800b08de 0x14442a88379156a)) (q (w 0x23144758086808b 0x132a029c6750d72 0x1f4a04dc42100f6 0x17dc40941e781f6) (w 0x1922107c7d303e3 0x2e8a10ac07900e6 0x1eda11ac717007a 0xd1c3ef823506f6)))) (q (q (q (w 0xb5c53a821504e6 0xc1418080fb014e 0x1f3c088880d11d6 0x21fc050865b041e) (w 0x297a107c053093e 0x8dc32c42398362 0x18142ff42138426 0xfe436342378552)) (q (w 0x286c0fb82d1006e 0x115425e84b51202 0xb440e986f083ef 0x74e48084d106ba) (w 0x239a0c0c4b90301 0xa56489823b959a 0xaf609a8ba309e1 0x137437c865f0852))) (q (q (w 0xf043de42c18cd2 0x58a178c52d09e2 0x188a179c3031112 0xedc0ca4303955a) (w 0xd6a012c9e5004a 0x214404341959316 0x197c133849286f3 0x1edc33487570bc6)) (q (w 0x250c42887a30fbe 0x7f44db84928797 0x1d5c32f82af048a 0x1b5c28985e306f2) (w 0x1e8c3ef87b70cd2 0x1f0a157c94310a2 0x105c26e43798e2e 0x3b41b644038e22)))))) (q (q (q (q (q (w 0xabe55e82ae882f 0x12aa21aca9310b1 0x1a945c2448981ea 0x12d62a488068953) (w 0x10941d483f90a15 0x195c343884b03c2 0x4cc03b84030caa 0x1b7435286d706da)) (q (w 0xe2c13244d18cd2 0xe0403087c30b0a 0x1be2132c1930322 0x13540b444f59096) (w 0x19a436e83aa89ab 0x14b607f80448757 0xeaa109c3290425 0x76419343ab8846))) (q (q (w 0x157e07a8430864f 0xde22cdc4ef1061 0x146c15e437986fa 0x43e0878ac8857b) (w 0x12212cc1cb04b1 0x1a43b340498012 0xe4c1a5826e8b57 0x1b0c34a81830bfb)) (q (w 0x182633484210cbe 0x188e42d88470211 0xc1a314c1270bc5 0xd4c405463b856a) (w 0x12dc259868886a7 0x1b6c285882b07f2 0x1ad633a8707093e 0x10a416f824b0e45)))) (q (q (q (w 0x107c3588b9710d6 0x1fa416fc19f12ea 0x13a2363c7d30646 0x67c3fe46cb88d6) (w 0x23c2382c7bb0de3 0x6fc3fe47118326 0x263c3dd80df033e 0x296a3a9c7bb01bf)) (q (w 0x186c58a4757876e 0x1d9e09187168c37 0x1102201c40306d9 0xa5c14a4769836e) (w 0x54c3c242958b12 0x215c09f41538f56 0xf2a40cc3ad0752 0xf41a843cb957a))) (q (q (w 0x51c3fc481b869e 0x250c3bc819f0336 0xbec36b41478f6e 0xe433c42fb8a26) (w 0x144c439852306ca 0x19e618e831f0566 0x1eaa3bcc5511429 0xe1c1a7483d833e)) (q (w 0x108432d8661167a 0x582423c2b30142 0x2624334484d885a 0x2ac3e748518752) (w 0xc6c2ba8b088157 0x19d4435851f05c2 0xb6c1e3820090e3 0x1c1c1c98395098a))))) (q (q (q (q (w 0x19ac0b148898d72 0x233443682989127 0x197c38482bc90db 0xb8c1fa850a857b) (w 0x225e33486dd084a 0x2222374c29f0dd1 0x17662ed85d9049e 0x4c1e0864909e1)) (q (w 0x4c426b835705c6 0x19340784357826a 0xb04261869a81e3 0x19a432f81351746) (w 0xd940fc8a3c89af 0xa6407d869906c6 0x22b606d86a489e3 0x231610d82211181))) (q (q (w 0x237e3b781a10f31 0x178c10d8221117d 0xd46210866106a2 0x1e82479c05f0a81) (w 0x28020d0c7770342 0x193436748fd8aa2 0x29e44f58a968d9f 0x34429484aa9203)) (q (w 0x241e49987f681a3 0x1f621f2c3e51481 0x11da21ac7f7086a 0x6b43fe44778a52) (w 0x11dc013491d8efa 0x51400384af003a 0x40c5528191034a 0x305c16444778326)))) (q (q (q (w 0x22942e347358e6a 0x73462983130846 0x17d44bd833b0c56 0xcee33486dd0742) (w 0x108c2e383d51155 0x154c629831306ba 0x46c0b2833b0bfe 0x1cd401382eb023e)) (q (w 0xedc00e86690dba 0x69400381930746 0x19b44b183a100be 0x1dd40d687f48237) (w 0x11dc08d84ae85d7 0xe043e181a5028a 0x2a940c8837b06fe 0x2e208dc1930206))) (q (q (w 0xcee3368b1f0d16 0x15e416b80a716c1 0x158c1808305185e 0x1ffa1aec1d90e5a) (w 0xe3c1ae87ed0f7a 0x28434a86ab0e32 0x108c13f8bd50842 0x25c202833f0b92)) (q (w 0x5141d08a8d0132 0x14a41d181650636 0x12bc0da811f01a2 0x64400680071362) (w 0xcec08d802d0cda 0x1f4c1bd83810f86 0x64c0818aa506fe 0x27c2058096805b))))))) (q (q (q (q (q (q (w 0xb6345802c813f 0x3460c98c250119 0x46e468881d0b01 0x5960d0881d11bd) (w 0x23b40b289e701a1 0x1f4c016811b0f26 0x644091837b06fe 0x40c00f83810f86)) (q (w 0xecc47140d18326 0x140a284af1646 0xb404680d70206 0x140688a3b0322) (w 0xdec1c0868b0aaa 0x46e0c98103003e 0x12bc591897f07d9 0x23b43c4814502cb))) (q (q (w 0xdec0688a3b0236 0x155400f81910702 0xb408180050326 0x140b2401f8d16) (w 0x23b40168789028a 0x64c081807f0322 0xd84499858081a3 0xa8c11e80b10b66)) (q (w 0x174204809f04b2 0x1f0c0c98449073e 0x9a04fc8d10f12 0x10fc04f40b188ca) (w 0x2c41d0805d0132 0x3444ff801d0766 0x48c3c4814500be 0xe041bd819111da)))) (q (q (q (w 0x40c002819300fe 0x14fa00ec01f005a 0xb4046801f1366 0x23ca03fc01d0326) (w 0xb400e808d003e 0x7c288819300fe 0x2b443fa401d8206 0xb641e87d8803f)) (q (w 0x2f3200ec01d0ea5 0x42203fc7050a06 0x1fc04fc1490886 0x223a058c70500ff) (w 0x10f452440d181fe 0x64c29f854309fe 0x12ac07c88f70f26 0x192a08dc01d0c96))) (q (q (w 0x740054165803a 0xf2451a41a181a2 0x64402684af0a86 0x2e8406b41b581f2) (w 0x2c6c0c981a1036a 0x64c08d846302ca 0x5960d080b08237 0x12c19f88b70b31)) (q (w 0xc4c2aa811f0b8e 0x1b741d183b1079a 0x2ab433489c511ce 0x18402684631482) (w 0x14440c884ab12fa 0x64c1c080f906fe 0x25f40698a6a8097 0x154a08fc793011a))))) (q (q (q (q (w 0x199c2828507146e 0x1f4c08f86cb016e 0x59402588d106fe 0x642025c0b10236) (w 0x1e240d280f90542 0x64c068801d0096 0x2c432580b10236 0x26c43c4404b803a)) (q (w 0x2c6025815b017a 0x2f633086ab04c9 0x28c08dc4211472 0x2c41bf87d30016) (w 0x1e2407c8aa1003a 0x231422d85f28163 0x233c0e881d70a8e 0xd8c1c387a11556))) (q (q (w 0x284355873f034e 0xacc30f88730842 0x5d208fc123103a 0x170c3348adf0dc2) (w 0xe842088b8316f2 0x1e82017c099005e 0x178c4998c2f0186 0xe8420485b31142)) (q (w 0x17c0178865087e 0x12c3cd811f12c6 0x1f4c1c087c31542 0x10c028812306fe) (w 0x2c403e8191009e 0x64c3c480f9034a 0x10242d98906823f 0x17c01788650742)))) (q (q (q (w 0xe043e1804b0c3e 0x144091837f0fa6 0x1f40c8804f0086 0x1e2407c81a50162) (w 0x47c3ce83670326 0x187c4b1402f9542 0x47c3ce8367005e 0xdfc0c887d30246)) (q (w 0x69407c80b100fa 0xbe0c987891542 0x284c23285511279 0x3e43c9832114ce) (w 0xdfc3e9897d01a6 0x2a021c7d9073a 0x14645d804f914e 0x10e017801d0086))) (q (q (w 0x15411f825100b1 0x25f403e805701f2 0xfac02880558286 0x740c983810086) (w 0x10e1cf802f0096 0x13e45d801d009d 0x13c4be80f9113d 0xca021c043005e)) (q (w 0xce04c809d041a 0xca027c143019d 0x13c28684e7080e 0x3e445d807d00ae) (w 0x1bba019c01d0326 0x64c00580518282 0x2c602e897d003a 0x1f7205ec0bd0841)))))) (q (q (q (q (q (w 0x94c05e87d70ea2 0x24b416580c1089e 0x2c0518141018a 0x13bc59c805f081a) (w 0x7444f83810162 0xcc4be837f0fa6 0xbc02e804b0086 0x2c02888d08163)) (q (w 0x50408d40518326 0x2c1bf87d30146 0x20fa05ec97d003a 0x23440288239011e) (w 0x740c980bd0016 0x12c021803312fa 0x12c058850d005e 0x2f43ec40338086))) (q (q (w 0x17a047c02f0066 0x1e4c027832114ce 0x23c06980f91176 0x1f4c02180330fb2) (w 0xbc025819306fe 0x64c0a080848067 0x3e400e800b003a 0x123c4d8401d811a)) (q (w 0x3e400e80090622 0x97c1b84043811a 0x1040b6817105de 0x10c04680f90322) (w 0xcc00e81430096 0xa92042c02f0326 0x108c03086690dba 0x10402680850822)))) (q (q (q (w 0x3e40c981430322 0xbc021801d011a 0x2362026c0330096 0xbac2da827f0bce) (w 0x27144328aad0762 0x5b4064804d0742 0x6443e980610082 0xe040a187c306fe)) (q (w 0x23407c8193003a 0x12c01780330086 0x14fa017c711003b 0x219447240339202) (w 0xcc06b80f91362 0xbc2a181930a7e 0xbe00e804b0326 0xc843d18287071d))) (q (q (w 0x1e4c22387d30346 0x64c1bf8b9b1142 0x7401783810f86 0x740c9843d019a) (w 0x7600e8bcb005e 0x1eaa017c7e70c3d 0xba020c799032e 0x982021c7d31142)) (q (w 0x1132026ca91003a 0xe1c533408591e2 0x64c019408d8c3e 0x7402681090096) (w 0x1eec0ce87768097 0x740258704809b 0x23e0698a668097 0x1942058c27d0f85))))) (q (q (q (q (w 0x12c5e540bd8522 0x1f0c1be87d28097 0x7402587048183 0x12e14d87c2803b) (w 0xd7a062c05f163d 0x2c6c01940c9859a 0x1c140c9854304c2 0x301c0ce88e88067)) (q (w 0x741bd8032819b 0x19d435c8212803b 0xf4410a86508067 0x21ac1b283470506) (w 0xc0415882ab010e 0x33e55481d9003a 0x204a06bc9d70ac5 0x1c6406b85750c6a))) (q (q (w 0x33c18d83230142 0x1f0c005810303b2 0x33e1bf87d30702 0x2c067868b1009) (w 0x3052067c37b0fc6 0x5b206bc3ed1672 0x2ab41d0805d081a 0x40e21f81eb0bce)) (q (w 0x28ec124827f1122 0x2cc210869501ae 0x10c4255855508ce 0x6c406887c306fe) (w 0x3fc11c80610282 0x17ec1b08b7281af 0xe043e1801d101e 0x119c0a081b101a2)))) (q (q (q (w 0x4644d540d18166 0x7341b082e91392 0xa7c14e816d02d6 0x34408180930122) (w 0x7423784670166 0x8e40a081b106fe 0xe0406780d701fe 0x33c07f84ab06f6)) (q (w 0x18d410882408123 0x177c120409387a6 0x24c04b8099053e 0x13bc5338b4e8127) (w 0x3e43c180d3003a 0x2acc048897d06fe 0x122c027409786f6 0x43a027c1b10ebe))) (q (q (w 0x13c243809708d6 0x2444be80f90012 0xffc4fd86ca809f 0x241bf877900aa) (w 0x25f407c8a890286 0x1560d8807d00ae 0x7427788bd0fa5 0x25f407c878301a6)) (q (w 0x25e1bd837f0122 0x2a1c02cc05906e1 0x5c4065807d0362 0x24f402a80970ebe) (w 0x2a242118445087e 0xe041bd81b1009e 0x3e402b814300fa 0x6c4049809112fa))))))))) (q (q (q (q (q (q (q (q (w 0x15c03e800506fe 0x13e048897d01f2 0x240a182571881 0x15c0d8897d01f2) (w 0x50c02b8c4100b2 0x3e40d8800900fa 0xa8c628405592fa 0x3e402780550392)) (q (w 0x1403e897d00ae 0x6c41bd83810122 0x1562658420809f 0xc6426b4057850e) (w 0x16633a87070de6 0x144203ec6571095 0x245c358409181a6 0xe7451b409389ba))) (q (q (w 0x10aa04cc755012f 0x1072059c5370826 0x1b243a2860b05b2 0x4400984e08197) (w 0x39424c84a08027 0x3460f287c2819f 0x17aa06bc0ad0fd9 0x7645fd83070552)) (q (w 0x3fe0c38adc81cb 0x1fd2081c3650725 0x2142084c5a50806 0x4140388183007e) (w 0x1b6c1fc842902d2 0x137407588410dd6 0x1084050849f0df2 0x1a1a01fc3a90b4a)))) (q (q (q (w 0x4660f0810f8caa 0x1e0208dc8270fd5 0x50659e811f870a 0x62a08ec3390239) (w 0x50443b414381da 0x174c3db415b81da 0x1f8a0b2c7b911d2 0x5a63f987d314a6)) (q (w 0x15c40bc859b0a79 0x224a0b5c4550326 0xee20b6c6b901a6 0xa6c0f541758736) (w 0x68625c84028317 0x208a0d1c0ed0fa5 0x33c42541a59766 0x291c44b84dd0dba))) (q (q (w 0x3b43b688a3085e 0x6d64128a0a819f 0x7862a786570e29 0x63a0f2c0ed0d49) (w 0x21a106c50b082a 0x130c4d742119142 0x9fc26b809306da 0x21a43f0886b0a36)) (q (w 0x4dc098893f0632 0x197c09a87090236 0x146c26b40938cd2 0x1c2418c87e10f8a) (w 0x2e8c17841318cd2 0x1f4440482138582 0x8e6334865f026a 0x1f4a11fc2b309e1))))) (q (q (q (q (w 0x1b5c1068813057a 0x1ff4334865f0306 0xd8c31281e2841b 0x29d434285830c0e) (w 0x192432687250d9a 0x92614180150cae 0x19541f080171115 0x9cc1a68bc50d8a)) (q (w 0x4c609887d8802f 0xdf4106837d0125 0x30c2049c4371132 0x197c04987c300f6) (w 0x5dc38281770cd2 0x1d6c33840938fe6 0x5dc37980430fa6 0x4dc38b87c306fa))) (q (q (w 0x188a021c0930fc6 0x10c106c1930aca 0x117a021c09302ee 0x11f400186e302d2) (w 0xf6c12e8a71065a 0x1dc3e1837d1016 0x1f8c09b852317d6 0x19a444c865f026a)) (q (w 0x24c0218031086e 0xe0498177041a 0x10e422875b0bc1 0x1e1a128c4610ee1) (w 0x5dc280819b0eb6 0x1a4128873084a7 0x946334865f00f6 0x1f1c1918043099d)))) (q (q (q (w 0x1b0c12887c306fa 0x1f5c3f882530842 0xe0bb80930006 0x34c07680450fd1) (w 0x19041b288748087 0x24e324865510ba 0x2e12128c3c504e9 0x4dc1bc42538982)) (q (w 0x9665d1865084af 0xd941b180390522 0x128c43b85230de6 0x1f4440682b30a26) (w 0x1324160425f826e 0xa4443c405980b2 0x5fc02b8b8484fb 0x1f7c150c3790952))) (q (q (w 0xaf612b80030547 0x3ea160c003101d 0x9f61b287d304fa 0x1dc13e861f0fa5) (w 0x97c160852300e2 0xc15e87e3026e 0x10e4170425f8fe6 0x5dc0a3427d8526)) (q (w 0xb3612f80030597 0x1f0c5b28bd90e15 0xe2c28982a906fa 0x67c0bb831b070e) (w 0xb8621088410d2a 0xd1c32b8bb70be5 0x1c2c433826f01d6 0xdf43e18b65050e)))))) (q (q (q (q (q (w 0x1fa42ac817705c2 0x210434a86c3033e 0x232170c01d0842 0xb843e982e981da) (w 0x1cf422b825d07ba 0x10dc42086ed0dc2 0x46c22a84210cd2 0x1fa40bb802d0b7e)) (q (w 0xb3412f801d033e 0x152c22984fc859b 0x192432b86ff0e2a 0xdf43e188b301d6) (w 0x156422b825d07ba 0xfd437684211082 0x115433486e105a2 0x4dc00e87e91062))) (q (q (w 0x97c3f18197033e 0x1ebc574878685c3 0x5dc170850105d7 0xb36166825f0336) (w 0x3b43f181370119 0x299a046c01d0fd2 0x2343eb87f10646 0x1fa416687d301da)) (q (w 0x1bca046c25f003a 0x22242ed405980b2 0x1b741ab425f885a 0x19a4321850b1082) (w 0x1f6421683790842 0x94c3f842cd84ae 0x94e16687eb0776 0x107426182d70629)))) (q (q (q (w 0x190c09880fb010e 0x21a43ec87c50fc2 0x1f4402182388263 0x113c12e880a8473) (w 0x25d43f480450956 0x34c21686d50472 0x1b8433a87070de6 0xd8c05e42398cd2)) (q (w 0x21c4358ba306ca 0x1c411c86730f92 0x94c09885230de6 0x2f6001808d0582) (w 0x12bc34483a307f1 0x130c3f480d306ce 0x133c04386dd0992 0x19a43218ac70a16))) (q (q (w 0x1f1c1dd83230fae 0x94c05e87f10fd6 0x1fca05ec2c10006 0x3a40874131857a) (w 0xcb4329841d1046 0x17dc1ed828d0522 0x21a43ee80fb0532 0x1aac36187e10f8a)) (q (w 0x8e62108841026a 0x195c37281a308bd 0x974538832d08fa 0x1bcc03b880b07b6) (w 0x4d411c81370a46 0x19a437084211082 0x2f401881310fe6 0x2f604685590582))))) (q (q (q (q (w 0x4c63b78ae90f09 0x6740bb8261005a 0xfb211cc0bd0336 0x269c5128ab5000a) (w 0x9c413781cf0432 0xa1c03d84210d2a 0x15441be87f90f86 0x94e0cf801d0062)) (q (w 0x5dc263849b1709 0xaf609b801d0fd2 0xb0649d8ae90ef5 0x9840268ae90f19) (w 0x126c026c19b02ee 0x94c15e837d0f86 0x1fa40018239026e 0x8e605e808d003a))) (q (q (w 0x8e4129c2eb0b7d 0x2f40cd817704c2 0x73c00389a68473 0x1aac1548b5f143a) (w 0x15443398421083a 0x1f4c076808d0062 0xaf605e801d0fd2 0x1c0c27e854d13b1)) (q (w 0x195432b847d0e26 0x1d740c3825d00e2 0x46c26386bb08ae 0x3b4130815f005a) (w 0x108442087e90fa6 0x1c9c33486e10dda 0x46e00e8177086e 0x66c0ce813104c1)))) (q (q (q (w 0x8e415e811b02ee 0x156404680bd033e 0x29bc24b87bc8263 0x195c227847d084e) (w 0x5dc470807104ba 0xac400886690dc2 0xc8c20e8b5f0552 0x1d74165804d1026)) (q (w 0x156408d8131026e 0x1fa43e980ed011a 0xaf400e84210d56 0xc05e819f0472) (w 0x66c0bb826104a6 0x92400b4003817a 0x19a436e8133025e 0xa0c210869506da))) (q (q (w 0x146c44b87170502 0x1b0c2fe86750e0e 0x1ec3fe84210d2a 0xdf43e18379002f) (w 0x10dc39e87e31026 0x167400184d30ab2 0x79c409404d8b9e 0x2f6492822a811b)) (q (w 0x19a442086dd00d5 0x22e4411411b8842 0x2a8a098c687178a 0x195401a818793ca) (w 0x34c07180e90262 0xa3c293841b0fd2 0x1df415983230516 0x204c00185590fa6))))))) (q (q (q (q (q (q (w 0x167402687e3011a 0x1dea046c17718b2 0x1cf400b422b80d2 0x8ac00bc717086e) (w 0x134c2ac87e3011a 0x2362e7859d0006 0x8ae4e9890b1481 0x48c12a8baf06a9)) (q (w 0x1e9c18189fb0456 0x23e40e780d30fd2 0x1ab434c8b3d1272 0xacc1ca86b90d42) (w 0x2aa4555422b8646 0xd941b18a3d03f2 0x8e6191808b0b9e 0x7e412286550261))) (q (q (w 0x1a6459e834f002a 0xa6435c86a10d5a 0x1564099812f0472 0x4c619182b30b3a) (w 0x60c1aa80710179 0x1aa4351865f0d5e 0x3a451e81f91556 0xbcc1b2836301c6)) (q (w 0x1674115813110da 0x1f0c14d808b0b9e 0x5c3e983230566 0x1f8c409859d09a6) (w 0xc2e7804d011a 0x1ccc12f404d8ab2 0x23621684c08117 0xdf43e18813002e)))) (q (q (q (w 0xc8c3e941318ab2 0xacc1b181a48457 0xa4411587d3010e 0x10840f386ab051a) (w 0x204c407842d0982 0x167426985590262 0x4c63f1804d0006 0x692115c2a10ff1)) (q (w 0x8e61b283630522 0xacc2fb829910ee 0x1aac11587c90ce6 0x1fec33a84210d72) (w 0x1343f181310ff2 0x1b7c044404d8ab2 0xa1c2db84cb07aa 0x4c609183788113))) (q (q (w 0xa0416f8b8f10a9 0x1c5c30480eb0506 0x8ae25c807b0806 0x1564409837d0f86) (w 0x11ec3f485cf0fc6 0x204a129c04d0006 0x1fa412981a30342 0x94e026800308f6)) (q (w 0x1ec406842d0111 0x12e4321822a8113 0x264a12ac7e90457 0x9542a8846b1426) (w 0x15641be87c30112 0x1f8c02685510006 0xa44440408984a6 0x95643b836d051a))))) (q (q (q (q (w 0x40e35c81030115 0x9763e882551019 0x2dc3f481a30342 0x154400182530112) (w 0x1363fe87e3009a 0x1392044c07b00ad 0x1d8c3a789ed08c6 0xfa40808c4a8343)) (q (w 0x49c0b682a684a7 0xec43d288a1095e 0x1f84001874f0a06 0x1ae4335849282db) (w 0xd9c3e182a700f6 0x5b44e987a506fa 0x1f8408081070016 0x6844068003009a))) (q (q (w 0x406001804d04a6 0x7ba083c13109d5 0x49c3c980d30662 0x1e9c45089bd095e) (w 0xc3a785030762 0x13408087e3020e 0x40600182530006 0x2b4a098c76709d5)) (q (w 0x140c2c588a10cf6 0x4c40b6c74f09fe 0x8a2098c37d0f86 0x5b403d86690dba) (w 0xdf43e1813107aa 0xde2098c04d0006 0xc28187a7024e 0xc02687e3020e)))) (q (q (q (w 0x5b62118990820f 0x1e8c3c782e30376 0x374143876b0dba 0x1a943048669024e) (w 0x145c1be87c30e2e 0x4c408087e9009a 0x1f8c001810707aa 0x1e9c093886c81bb)) (q (w 0x1b62080c8a10fa6 0xec43d384af024e 0x41e001874f0a06 0xc8c53380d3030d) (w 0xc08087d313a6 0x204c02687e3020e 0xad409f410181ba 0xdb420e815f020f))) (q (q (w 0x21a407682110dae 0x133a098c4d30f8a 0x61e076813f8646 0x4043f481310fa6) (w 0x40600180dd1026 0x13fc4cf84e31325 0x9e456941318aa2 0x1d3c27f858b13c2)) (q (w 0x11a40aa87788343 0xe0a0aac55111ea 0x5542a889ed0342 0x21c4c388a08343) (w 0x21a405d876f087a 0x1f4a05dc0030fbe 0x68405d825d027e 0x2dc3f481a302aa)))))) (q (q (q (q (q (w 0xc08080dd0aa2 0x1bc4026c04d02ee 0x19cc0768a668177 0x263c02640dd8fa6) (w 0x1340cd87928203 0x4fc2818bee827f 0x1340bb809f0202 0x1dba026c0bb0006)) (q (w 0x2ee3e980cd14ce 0xdf43e1807b0801 0x3360bb86690cbe 0x1f643ef842d0a65) (w 0x23343e941018fc2 0x21c3308bf3024e 0x4fe3f188a10842 0x6143fe41a1819a))) (q (q (w 0x1fa433a87071026 0x7be02685571372 0x1c1c40786d50ff9 0x6844fd81ef0cea) (w 0x68637884ef0006 0x53427483e505cd 0x43c0f141ef8016 0x4bc42c81f9002a)) (q (w 0x1ec35288c70266 0xbdc2ac801706f2 0x204c5c284210d2a 0xc3f185cf09a6) (w 0x1e9415988f8802b 0x1f4a00bc7e10fa2 0x10bc08d410f8532 0x78e11f87d28237)))) (q (q (q (w 0x225c099812f0491 0x1ec35288c70e2e 0x1ae428d811b03c6 0x28432d86750e0e) (w 0x1ff40f384210d2a 0x156440588130fc6 0x8a602680150b9e 0x8ac4ba842f03c5)) (q (w 0x28432d86750d72 0x1fa440987e30ffa 0x15642e780150452 0x40c347826e802b) (w 0x20343e0807b050e 0x78e3e187e10ff6 0x2363ec808d0fbd 0xa1c4038249118d))) (q (q (w 0x182444b8133025e 0x1ec1bc86a50a36 0x1c1c21086950ab2 0x2d9402b42298cea) (w 0x23411487f9047f 0x5dc1be87c303c6 0x8a600a804d0ab2 0x12bc23683b103dd)) (q (w 0x3b43f481ed0956 0x78c00b825501a6 0x15643f087d1101a 0x78e21086610aae) (w 0x7be27b83691485 0xfc40b883ef09d5 0x1e6434481bb105e 0x1dbc1b081ed03de))))) (q (q (q (q (w 0xa643ea84810f86 0x146c443827d01f6 0x1f145328101011a 0x155c26987d90fbe) (w 0x23633a87070d72 0x19fc5c787171045 0xd8c07481f90ca2 0xa642678aab06ca)) (q (w 0x1f3c47580ab01f6 0x28432d86750d72 0xff444183f88203 0x4fc0af868882e3) (w 0x1b54321848102e2 0x155c00184d30a36 0x1b7433a87330e0e 0x156402681010cd2))) (q (q (w 0x5c611c8298827f 0x19cc2fb80fb0566 0x234080813f0f92 0x28435c865b03c6) (w 0x156400a82290cea 0x560d0804d0006 0xe2c0e78b930241 0x1f0c03d8435118e)) (q (w 0x1d2c0cf855706fa 0x7421086950cea 0xb406e87e8811b 0x67c046801d02ee) (w 0x54016812b098e 0xd3a00ac04d02ee 0xbec3a4408d843e 0x19d435c812706ce)))) (q (q (q (w 0x40628887e881bb 0x686069813f81da 0x26d44f784cd0015 0x1dfa0f1c46b0962) (w 0x49c198851101fa 0xc4508379010e 0x78c3f18813002a 0x3f600a8003009a)) (q (w 0x15641be822b0f85 0x204c3f180fd0fd2 0x10b440740fd8ffa 0x7be03d816103c7) (w 0x107a114c177047d 0x14d400082d9159e 0xe241c582830502 0x1f0c5b28435118e))) (q (q (w 0x1a5417b855906fa 0x131c0cf801d0842 0x1340bb80fd005a 0x133a000c813002a) (w 0x2463e983230122 0x59a07ec7230d61 0x1564363422b81d2 0x204c3f484b90002)) (q (w 0xc3f180910473 0x173c0008813002a 0x4060698100847f 0x1f4a11fc23f0ff9) (w 0x2443f48239158e 0x204c00a80030fc6 0x151c11340918002 0xd8c0e280b70caa)))))))) (q (q (q (q (q (q (q (w 0x3a407187e90e4e 0x10dc043828d0522 0x1fe443b8255030e 0x1fdc3ec87c90ce6) (w 0x134001823f0122 0x1bc40008813002a 0x428180cc8003 0x10ec43d40158006)) (q (w 0x2e12048c53b13da 0x137c1b640cd9626 0x5dc29d8423019a 0x1e9a066c6690dba) (w 0x1e4c1bc875b024e 0x33435883310fc6 0x2443f4895b0aea 0x155c40989f3002a))) (q (q (w 0x56001804d0002 0x5dc3ef8c3300ad 0x17f45c78a748123 0x22442fe40cd8306) (w 0x1f0c048807b0306 0x197c34a801506fa 0x19d433484210d72 0x6243a789ec802b)) (q (w 0x2244304418993e6 0xdf43e1809100f6 0x54000804d0312 0x2c6c3d340158006) (w 0x40018193032e 0x10f43be4015802a 0x41c36b41898a82 0x57c533841d06da)))) (q (q (q (w 0x22840878016820f 0x41c5ca8670802f 0x140c3e988130646 0x108435c8661002e) (w 0x400184d30cea 0x4042674017802a 0x1f4c4098323030e 0x5400180170fc6)) (q (w 0x4061918812802f 0x299c083c4430f09 0x66c3e981010176 0x1fa40768177033a) (w 0x5c00a87d3003a 0x1dba00ac0030002 0x26540c440bb820e 0x5dc1308503033a))) (q (q (w 0x400b8193002a 0x18a2000c04d0006 0x2e943e1400386ce 0x148c1d3887300c2) (w 0x108433082b3026e 0x5e19480f0802b 0x1b5428d84c30499 0x5c2078c42d0c86)) (q (w 0xacc07d83230bee 0x19d435c88010f96 0x1fca083c0a10cb6 0x5a087c7e304ae) (w 0x4cc09780cd10a2 0x1a9438b807b07aa 0x15541be87c31476 0xbdc34a86690cbe))))) (q (q (q (q (w 0x1bc0068805000a 0x204c33a86b90842 0x19445c78978800b 0x7740fc81d9147a) (w 0xa6434c836306ca 0x79c40287d30566 0x173c3f180051026 0x19a432f86750d72)) (q (w 0x1ff400080a10cb6 0x1c1c39980f0800b 0x2014409880f0cea 0x1ff400280010b3a) (w 0x1cac14085c0800b 0x1c5c03d8b8f0c12 0x311c57a862d07ee 0x1bc006837d0f86))) (q (q (w 0x201440585490b9e 0x1172006c4370e4e 0x11fc32c80150dca 0xd8c1b281cf01c6) (w 0x107449c85f30bde 0xa645558a4504fe 0x1f4c0f382b30646 0x1aac38c873f001a)) (q (w 0x10842a480a10d86 0x1f8c40288131016 0x2412006c001000a 0x563218acf137a) (w 0x484069844f0959 0xacc191841d0be6 0x253c1d180150fa6 0x202c4078549164e)))) (q (q (q (w 0x19d43a588051026 0x34050873f0e32 0x1ff400280010fc6 0x16845ee862c800b) (w 0x1cbc3a3860d068e 0x1cfc1b183650cb2 0x7e430d400d8142 0x21c435800d03fe)) (q (w 0x1d6c3c540158a92 0x18c0c140178f3e 0x36406a89970caa 0x7143288a3d00ca) (w 0x1be147835880cb 0x19403484610ef9 0x1e4c198886b00de 0x22841b183650eb6))) (q (q (w 0x19d435c87e30b9e 0x246a032c6690cbe 0x100400182670072 0xcbc3c9875b0f4e) (w 0x21c394832b0662 0x5dc334865f00ca 0x14409859d0fc6 0x23e415b835280df)) (q (w 0x1e4c3ad87a7024e 0x21c1958331065e 0x1f8c210866100ca 0x196409800500de) (w 0x24ac2ed824f07f5 0x15dc195832f070a 0x1bc101835880df 0x201433a87331142)))))) (q (q (q (q (q (w 0x302037c59d101e 0x1403782990bf6 0x433a86b91026 0x77a002c065101e) (w 0x19443428b8f0e2e 0x64191832f0cee 0x1be3f1836506c6 0x3061f985bb0ba9)) (q (w 0x290c24183c10d99 0x1bc435814f1666 0x1f8c33a874b06c6 0x202c2a4894f14b2) (w 0x203c0508719100a 0xcbc1468b2a80df 0x1ca414c85fb0656 0x64060806f010e))) (q (q (w 0x202c2a48a59129e 0x20144078b27000a 0x1ae439987190e4e 0x433a80a1086e) (w 0x2b2002c0651026 0x13bc284401981da 0x5c3fa4065830a 0x1be07684ce802f)) (q (w 0x154c24486670015 0x1be449789050bd2 0x11ac36584ef0a0a 0x2b3c03240c18a56) (w 0x48c29580c10fd2 0x19a437686750e0e 0xb0c3f44065900a 0x1e4c27486cb089e)))) (q (q (q (w 0x1943fe875b0a06 0x19a437681270f4e 0x310c09187e31026 0x31a032c001000a) (w 0x2c0dd85b1008e 0x144446d80f50a5e 0x17a43be846b0d96 0x18e413e8acf120a)) (q (w 0x11e40788050a56 0x1fa4428817f0159 0x140c27586cb07aa 0x20143d380470ffa) (w 0x49c409867500ca 0x462184d30fc6 0x21e2023c123000a 0x21dc0388291051a))) (q (q (w 0x18e031809280cb 0x1ff2049c04706f1 0x1fcc02f80590a7e 0x18c3c9877d0376) (w 0x38c06d87e90f4e 0x24c3e9816901ba 0x1b5c00786b90cbe 0x1fcc29186750cd2)) (q (w 0x1f8c02380051026 0x34c09f87d280b3 0x1404986d700c7 0x1f0a002c059008e) (w 0x13bc48640478316 0x18f428a40598daa 0x285c33381591732 0x7da049c46b0012))))) (q (q (q (q (w 0xea422b83ad01d6 0x1bb436e865f0e6e 0x7c060c6690dc2 0x1fa40bb812b0002) (w 0x5dc2df8005003a 0x5f41d540c7800a 0x115c39b816b0902 0x1fc41d48831075a)) (q (w 0x1bb432f87e91006 0x33600e86690dc2 0x1e7c06acae916f5 0x5dc063819710a6) (w 0x1fca078c001000a 0x743f480f10182 0x140638c43019a 0x12f448a40c18002))) (q (q (w 0x5f403b80710b4a 0x743f482d110a2 0xf5c36982dc818f 0x1d2c09e818f08a2) (w 0x1c4c33486e10cea 0x1352066c69f0e86 0x3341fc80c70da6 0x1b8437686dd0e26)) (q (w 0x743f483a90cd2 0xf6c1fc80c6819b 0x743f483a914e2 0x3c63788004818f) (w 0x98400080d510a5 0x356078800502ee 0x5dc130819d0581 0x9b207ac00501e2)))) (q (q (q (w 0x5ec1d4885109b2 0x1bb406a87e902f2 0x4ae002801d0cd2 0x153a09ec1770419) (w 0x1b8436e80c7019a 0x15dc592894f0cd2 0x5dc00e87e9028e 0x4ac09e80a10e32)) (q (w 0x30407880d501ea 0x3063f98001000a 0x1392063cb1b013d 0x9b422789911066) (w 0x5b45c040cd8a06 0x64c1d480cd02fa 0x1bb436e801d0fd2 0x5dc04f80d50cd2))) (q (q (w 0x16060800501e2 0x96c48982951071 0x3062c4823a813f 0x304066ca9d1225) (w 0x2b0a060c0050b12 0x33206ac25b0dd2 0x2540b940cd8b12 0x19c4d4812302de)) (q (w 0x34c17684910dae 0x28142558c0912ba 0x272421f86690cbe 0x11543f94095800a) (w 0x1cfc4ae86050bda 0x1fa45c385470142 0x162406080cd012a 0xa5c45b4095800a))))))) (q (q (q (q (q (w 0x2e1c27689131812 0x254c49140c18b12 0x20442a8853112da 0x3c64cc8372819b) (w 0x1207ac6110219 0x1ac3be410d81e2 0xe5435c866b112a 0x302418d889d04fe)) (q (w 0xcdc38484ba80d7 0xa5c1ca83830d82 0x4ae604831b04fe 0xc3c3e980ed15ad) (w 0x4ac4af844b1206 0x574604806b0fd2 0x3340bb810d0846 0xe0a035c005012a))) (q (q (w 0x1ba414d81cd0666 0x2540bb825b1226 0x10fa086c06b000a 0x254035810d1306) (w 0x3c032406b800a 0x1dc03240958a46 0x1c0c44b84fa821b 0x4f614883948257)) (q (w 0xa1c5f5866b0205 0x156430e837d0f86 0x1ff43f1880f0fe6 0x310c04a86d6827f) (w 0x203c3f187f30fa6 0x1ae0358005027e 0x8aa04ac31f0279 0x1d840e6413d80ee)))) (q (q (q (w 0x266c2b485c90dea 0x170c2c984f2827f 0x53e21f85e50bce 0xd54180827f174d) (w 0x1f0c159867910ee 0x4dc03087170fa6 0x1984050865b0a46 0x16743f187f30842)) (q (w 0xa6c0a74159821e 0x266c08d876f029f 0x115c03e810882bb 0x4f40ae87e901da) (w 0x1bb43708319026a 0x19d433487070cbe 0x1df203ec7d70f8a 0x4264cd814f0236))) (q (q (w 0x35a0aec84f0fa5 0x19a432f815d0fca 0xe0c03e81090fd2 0x14087806b02ee) (w 0x194407407d82b2 0x148c00787d301af 0xa92084c7e30de6 0x1b7406987e500ca)) (q (w 0x1fbc334825501d2 0x1f8c08483bb0f8e 0x84a03ec10f00fa 0x202c3e988e1026a) (w 0x19a4379865f0dc2 0x4263f987e302ee 0x1f63fe810f00fa 0x43e4e48a0509d1))))) (q (w 0x5664ae8a3f0955 0x3c42fa842302c1 0xe8c34b415d92ba 0x27a0b5c6df06b6) (w 0x21040b5842301aa 0x48c3e1807b0306 0x27e2c4810f06fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,32438411845661),(2,16644522015),(6,7342529416892083051267020760244264),(9,517972787932028935),(10,7342529416892083051269769405071392),(11,8892366527523834789912),(12,34458186293667914557161503),(13,2176927492972508094490),(14,1761313),(15,1035951070201561121),(16,1040455773099180175),(18,1058472920454586482),(19,14430126215),(21,9187577556224219463794),(22,1008908581716049953),(23,65892287042749350055206967),(24,1058472921126355058),(25,29319808698814392116183065),(31,34760417780097321145729055),(32,837756402578964513),(33,8671010108833265868823),(34,1058472920454709362),(35,1085497266796634158),(36,4462669911486872341406305186078859),(37,132503030603822),(38,1117021915707818015),(39,1008924524702572689),(40,37222846472652203017199228823227809825),(41,9150666024530091565088),(42,216198622784774158),(43,508932598563856398),(44,871580820129452313877412585504),(47,121510666362994),(49,986388381602930711),(50,34154331367629545684459526),(51,86446239720617418101612566),(52,25840670990353),(53,8523404688229593776159),(55,3209999211993493667871),(62,1008926175780929567),(63,123709756260385),(64,62870636594534725597585454),(65,86871284777103),(66,8855450580209131323536),(67,4026990624),(68,62125561348127),(69,1020098864315165366542005534752),(70,11585037196439035723821),(71,680106769611423799),(72,8855274856800267272223),(73,40047760308797574811592441452232269938),(74,1441214006856851488),(75,8523382168583398826098),(76,75264155653179249926963314),(77,26391433445407),(79,41377110001515992673089551093664579615),(80,420),(85,8855274924974552252467),(86,34458186293667913013649430),(88,792727004046802990),(89,104575662474882325978284061),(91,8338914727845095194738),(92,1035951624186159304),(93,8302021223746166259728),(94,32038231518424478720802822),(95,9187559539076192723097),(96,9187564043226314358928),(97,508960090314203165),(98,8302016736096236544114),(99,1013430323420315681),(100,465521978768795551508016021619),(101,289712426678033318798936170518),(102,9187564045425673191538),(103,55011437891655850558480407),(104,1121523314097201198),(107,72537726140394021981380614),(110,265742616732360733),(111,10603470879),(114,886458763679773548573985464342),(120,1121528813870252146),(121,1288047087694561297),(122,1121523862712033394),(123,5903674260600472608903),(125,66524144861216),(126,2454448891441507397899174631841836),(127,5800994478028726754402922395811862),(128,16643465271),(129,1020098864315165366542743765024),(130,34759827421229969580310534),(131,594280738806770214743078035488),(132,70730204065641536843677727),(134,4169229903275091025935),(135,9187564043225844105331),(136,8855473083357954695207),(138,1302574),(139,837755302798901281),(140,30829305680793252013359110),(141,968327248346341393),(142,9187293788211378331798),(143,777461105199508220569635397678),(144,113648177637759674756169784),(148,50030933434397),(149,1010188391939495726933248016398),(150,50031738830877),(152,41210936229538910693161489344259833970),(154,1288079523354763275),(156,1824007880823758854),(157,4243160996958571937803),(158,1288059732145463303),(159,616566985831221806746783457361),(160,6369444173131509738296707431907350),(161,93695994163116321102151711),(163,131951999451169),(164,86871888822305),(165,1072108970797892674968132771862),(167,5050916749440526446031913398444146),(169,86445059002893715791888431),(170,71032915284526946693070962),(172,75264524642103917632733299),(173,52178486666293328809162313106964348959),(174,41377110001516899366999351218611150862),(176,66196436693305051794628622),(177,1288047087694594070),(178,614090801750051959004069101598),(179,1288047087694561294),(180,86446239720631715443769375),(186,117661503119494),(192,12987052816778589241376),(193,1288047087694594062),(198,1121530463070642386),(202,43985163116575),(204,11585257898659300130863),(208,986350994248163351),(209,100061396852759),(210,6287799533827022899667315317899304),(215,10671235121),(218,26296202859673312393682958),(220,123709823811729),(223,15100780689),(226,222104838832168),(233,31608697295080418924138855075098418329493780447238),(237,15705260107),(240,4206335084793312657414),(241,16106922065),(242,391843407305375775),(243,100063678693408),(245,1085497266796888209),(246,1040455773166362759),(247,72543629796591286482108447),(248,1116954833686224928),(249,9187564043226314358899),(250,119857236893723),(251,57495885442121480643095490468843241478),(256,36271648864101102483046444),(259,1121528264047370354),(260,7505377983404543734616880419979314),(261,1531950),(263,9150666050926557913120),(264,102265050824736),(266,213858165866511),(267,1504281446889111599),(275,1630361895557357579),(276,8264650304559484502047),(279,1085496717980590253),(280,1585320401323032608),(282,117570065311063619425001495),(283,124252666609715),(288,1121523862779265176),(296,511804786755282130628301400631031204552748),(298,4169229903275091025942),(300,16624648679265192862998538),(301,1121528813870252205),(303,8357263916845346266568618412441632),(304,10604478497),(306,589421237993840665280265473181736889491474),(310,1540278906820018198),(314,62476170258213150600719049684406378540),(324,4169428079252425007121),(331,1121528813869998255),(332,1441218405239021600),(336,100612897505311),(337,8855274925520482205727),(339,1441252493656293408),(343,72542412077327681185513490),(348,9150666047630171045977),(349,34456525938062699905761286),(351,1121520564580032626),(354,1058466323184050376),(355,1017931725836279922),(359,13208337187767973240879),(369,183623811153934),(370,371),(372,34759827313132031034253338),(378,12765561280206010277919),(380,61484056204830836598152633370943086636),(382,247724370401951767),(388,15200626076826045120544),(389,123705662570529),(390,75264635327069211141005426),(395,9150643533478043730034),(403,93696215596118192817561625),(410,136901614297260),(414,1121528812528042168),(416,557129238669591922963502260255),(417,1441182670238515217),(424,18136064257743956060880902),(428,15100780560),(429,1504246260704862239),(437,2250764014361208225820),(438,17594266599438),(442,53330005327897),(444,100607461679130),(454,123155973406774),(455,4026990640),(456,175925887434784),(460,14508844000472858901004302),(466,436896997509955606),(470,12618090917005437362198),(481,960749673774033640112840310822),(485,8855274911783164182575),(487,1080992018707652811),(488,463901001343385614),(498,8080597252170094690443),(519,2066251526631850164238),(523,391843406298734606),(526,30790016974870),(527,66528238829624),(528,432),(537,96722330548270654896406560),(539,416),(543,132505379938449),(544,132506252435616),(545,123709756219537),(565,120410953375858),(568,120410684416114),(570,8080637785666051260531),(580,118211594100883),(585,10551803340134145040398),(590,18438295717155610491609113),(591,424),(593,32438948806682),(602,8855491060922825105507),(607,14508844018487257410486286),(608,4464621025927287398432),(610,1585329197751664672),(611,1053965468711075873),(613,15975096566455256473614),(615,2176968032515577339926),(616,1967609150954179441790372647452690),(621,826975986208353579167042306118),(624,517972787932479526),(634,15052980063894223028256),(636,31133049948863736691679246),(647,86446239585456102966550542),(648,120410952876146),(649,32989308665882),(652,1080993118353334442),(653,1585333595798052896),(654,29319845686869884500394006),(655,62129386946608),(656,1053928081825472543),(658,1035948325248606408),(662,8671010164365583343730),(664,1085496717980836020),(666,481918149437308975),(668,9187564030580252598417),(674,1085491220019667089),(680,129208120270962),(682,15436898419),(683,15705333875),(687,118207768846450),(695,26391433527334),(696,47834259308566),(701,108203104088588605979025455),(706,130868396936808676827742222),(707,9187564044875917033643),(715,1067473522573025395),(725,5756032695184392445980),(730,463901001410535438),(735,1008926173902356513),(740,1121528812594897041),(747,7464223873909382567510261274902572),(748,68462706006797076615730139628048875552),(749,1657386792259289136),(750,9187564045425672847533),(760,63779392602162),(763,544997681010171936),(764,9187537010630480781426),(765,62126433886240),(768,1085496168627806413),(769,124258908258418),(772,2176931999320511864846),(774,112443752355270242096021554),(775,136905641074802),(777,9150643533480057020530),(779,33853797224876791600390188),(780,134704402956403),(781,517972787999858726),(783,517946946456313882),(784,128108541304966),(787,1693419988130136120),(790,58830449360938),(791,1121530463808970936),(793,544759813907214513786699530354),(795,9187564043226314358960),(797,11437499269896189689875),(799,1292577078218448927),(801,62128917250080),(802,2213825479221526577166),(803,75264524655623512339390578),(804,213856219643910),(807,4169401058204483706912),(808,213308745809960),(809,34456636623030742931537938),(810,222652312666118),(811,224851335921670),(812,224853617901608),(813,3449143),(814,8486322008206566809616),(815,3514655),(816,3547451),(817,14206428078128464511811598),(818,132506251952285),(820,428),(824,83566574952471),(825,1117015865104793657),(826,413),(830,3187043),(832,120960977133715),(833,32038784983802034270830602),(836,3431499767861029175324),(838,14905446625006609326090),(840,132505983885488),(841,12322934004627232448526),(842,3547439),(844,1396182408629731366),(845,213310893555784),(846,11806461172968749006865),(850,25840670990358),(851,1400660170740457503),(853,3547447),(856,66527433523256),(857,13208332681418425950255),(858,240187571662398897767567319068),(859,10551929453568162258970),(862,1288055334098952214),(863,30789479956497),(865,3547457),(871,179771359182854),(872,181974812164168),(874,1585329197751697440),(875,17594266632214),(877,3481935),(878,3514703),(880,3514715),(883,819742001720664094),(885,3449175),(886,3514711),(891,1288132299912896534),(893,1058466323049701515),(894,9187577554025263587538),(896,1085496717980950733),(898,15033679905),(900,3514721),(903,481941791085092944),(907,25840670990362),(908,3449191),(909,16710967353),(910,62126165450784),(911,391232575514785414669884710934),(912,6368825186185023938097789209231366),(915,3416427),(916,4026925088),(918,11142297321521979711530),(920,86446239720617418101612558),(923,517970588104065111),(925,1085494517279613073),(927,3449203),(934,11437526324480443850790),(938,75264155635162102235725938),(939,1044962121572868231),(940,33853797224871843798065199),(941,132506251927705),(946,86871620321313),(947,85215305531423),(948,1085491219952558233),(953,1080966171660525626),(956,71032915243979706371031154),(982,990912328639283339),(983,981871589849776161),(991,13208990287238907355206),(998,8634112154473641828406),(1032,1121525515335147634),(1034,120410953269362),(1035,1504264404458881094),(1036,56826829551951517878063400108383453199),(1037,1414163272303001611),(1038,4243233054552609906714),(1039,2941215),(1040,8633787858466026315806),(1044,1058473471284658290),(1045,1585320401054597151),(1046,1010265461108056599134906605597),(1047,707150362641645626),(1050,9150638968851158327395),(1051,3481959),(1053,136905372786869),(1056,3547423),(1057,4021867631414115401768),(1059,4243016879570600337430),(1060,1441214006924009504),(1061,1837521980254511180),(1062,66196436765371991681392654),(1064,56630687907854),(1067,12618090908207934595091),(1068,11142315338119512449038),(1069,123155906691105),(1071,1035951623783448776),(1072,842271545871089778),(1073,8892366595151988711538),(1075,1441214007192518703),(1077,3758489632),(1079,1044962122311065775),(1080,47756739275831658301095966),(1081,517946396431958042),(1083,265742617806110751),(1084,1196798353319429846262175928238086),(1086,1058470171944280203),(1087,3481903),(1090,8892321555856307388570),(1093,1504242962169978911),(1094,123155906756641),(1096,16106528815),(1099,53331481591822),(1101,1035914782559297551),(1102,9187564043225575850098),(1104,12483526717),(1108,136904768413849),(1110,247723820176367641),(1111,1121528812326477993),(1112,120410080493651),(1114,1121520566727778418),(1119,17833685210871661313736710),(1120,1918659564040838266886),(1121,32340684347767820887670790),(1122,17833574512392270791196678),(1123,11142315338119445266446),(1124,1085496717980688557),(1125,132506252353552),(1127,129207784136843),(1128,1008908581313396769),(1129,13355929156955450859567),(1130,9187559539076595515507),(1131,8855495625552462184620),(1132,131951059410991),(1134,120410617782426),(1137,1013424278790725789),(1139,136904768651379),(1140,1116992773749678110),(1143,132506252378321),(1149,1080950779504091151),(1150,71032952232041246404968562),(1151,515043206896254627164032450700),(1156,1121525514999603314),(1158,1058466873409724530),(1159,73752592532275843088703636),(1160,9187537018878160076914),(1164,1080959577744703520),(1166,15033565217),(1167,1657386792527863855),(1168,11806425144171730042905),(1170,164378196393990),(1176,463903200903553035),(1180,11437373169657520209951),(1184,136905573720217),(1187,136905372541043),(1189,117276946601783268303298598),(1190,38386042735230309766337391595998986354),(1192,11437373171306787553299),(1193,136904701657257),(1195,62128917282904),(1196,8671014676764995158130),(1198,136905574195431),(1200,129758143275051),(1203,8634112156672665083962),(1204,12765561280205473407007),(1205,1013430327111688306),(1206,1062978719844090060),(1208,12322934004627232448586),(1210,544988887064903712),(1211,1121528814205984976),(1212,1288047087694594065),(1216,123623216985036756824997898),(1217,1121528813870293106),(1218,91277847448039477437923375),(1223,9663946783),(1225,9150643533480191475826),(1227,6490517163392830109954608512311302),(1228,136905372598441),(1229,126458267345010),(1230,8892366595152122929266),(1231,1080993118353596618),(1233,14428987415),(1234,6369290704535133238451958136061982),(1236,9187564043223831101620),(1238,684626311486234648),(1241,1013431426623348850),(1245,136901345615986),(1249,1017933926738837618),(1251,127008022667399),(1252,1121528813870358643),(1254,8539191583507310222807736428888104),(1255,127558852821063),(1256,1058466873409265803),(1260,1630361895557636173),(1261,1080993118353195178),(1262,117651435413527),(1263,9187537021627811831922),(1264,127008761258150),(1265,9187537022178641166450),(1268,136903225057395),(1270,132506252443860),(1272,9187564043224904753297),(1273,1085496168560730313),(1274,1666466566462398514),(1275,120960977158219),(1276,136904768725107),(1277,121510733349021),(1278,136904768422005),(1280,8560329705972183711912),(1282,1121528813870276723),(1284,120410952753266),(1285,10551929453568162258958),(1286,1121528814004502732),(1287,71032730754029767500349595),(1292,1441184869798633497),(1294,8338910223695174844530),(1295,1121528813870399662),(1296,113652751966364216383176756),(1297,17531343052985563827470346),(1299,4243233078744013266991),(1300,1035948325248499826),(1301,75264524655623515695136942),(1302,8302003217600840171634),(1303,8670987648570161209459),(1304,990912328974811250),(1305,130306826453197),(1307,8523382168583935721586),(1309,8670987639222433071242),(1310,33851841631294956146851856),(1314,13208413748962376736809),(1318,1035914781552861214),(1319,1058473471284396146),(1320,32989040082969),(1322,517973337956999210),(1326,136904701190297),(1328,120960977551507),(1329,136904298660000),(1332,1292595222442418224),(1334,10551929449170115747865),(1337,1842004685268148230),(1338,213308745850927),(1339,1824007878944710662),(1340,123709890822301),(1341,1639371844329545772),(1342,222104838873135),(1344,6715263390865579827222),(1346,123709756268701),(1349,10551947455322220896270),(1351,1008921229120831632),(1354,12415533088),(1355,1013431426622922866),(1357,136904767307808),(1359,8523413684433464967302),(1360,1008908581581832225),(1363,1040449725651321031),(1365,11437499272096421175334),(1367,8486511180284925698087),(1368,1121528813870399654),(1369,1302582),(1370,129207784546474),(1371,86871082655759),(1372,11437229051170372370439),(1373,61479228978963046655519744161149763624),(1376,1040455773099180166),(1378,1013429777355505778),(1381,8855274856800871374880),(1382,123159598211216),(1383,136354475982937),(1384,1035914782559707169),(1385,1085495068646342832),(1386,1657386792259289135),(1388,1013429777154179228),(1396,123705595469969),(1397,132503232192657),(1398,1121528814205984944),(1402,13355929156955920621615),(1403,1121523315976298665),(1409,1837532977048485940),(1410,1121524415823773900),(1413,1117024664621293736),(1415,128108541436114),(1417,8892344068353730928655),(1420,1080963972637270070),(1421,123709756276893),(1423,123709823377561),(1428,8707921672960638042284),(1431,18438258805648117498970122),(1437,136903225057464),(1438,11437499272096421175318),(1441,1360149213027319846),(1455,11437373169657520111647),(1456,6125438744705404038538038238920710),(1458,1008893184392421391),(1463,118207768879242),(1473,8744693534779314937998),(1474,1499182),(1475,1044962122311319761),(1479,1751932692720738310),(1483,53330340937759),(1484,1085496717511073962),(1485,123705796829329),(1488,123709286514833),(1489,1751930493697449994),(1498,136905372278937),(1502,11437526291494759424041),(1504,136189122091238943172161781766),(1505,7504788693721075031186426613301288),(1506,8195009592078595304595239553302568),(1507,1823983689688825871),(1511,1085491220019650705),(1514,129206173704365),(1521,16712007737),(1523,1010267275345448851108805279782),(1524,7261399777570449922909246547361830),(1527,123709823328401),(1528,1085491220086784157),(1531,75264524642109967161540760),(1533,13208332681419566800943),(1537,819741997224288271),(1540,136905372786872),(1541,1121498023584923801),(1552,13872496536165609562167),(1553,195166803992623),(1555,136901614207129),(1556,111829881506892948957519927),(1558,616566986052654815771297906832),(1560,10552519497145815138318),(1561,837756396002205711),(1562,6862891436128740794384),(1564,1080990361923018823),(1569,119859249930267),(1571,128655343083563),(1572,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc60485dd0669 0xdf43e1807b0c12 0x1f404f81f30aae 0x302204fc0050fc6) (w 0x267c27540d58636 0x176c265873882d7 0x2e140b6c07b050e 0x5be2ba880f085a)) (q (w 0xfd41f084810da1 0xb8c41582310782 0x1b7c386803506b6 0x213423684cb0016) (w 0xdf43e1807b050e 0x5bc3ab81e3101e 0x1f42ce809f09a6 0x5c604f880e82df))) (q (q (w 0x1f0c0b8842d02d9 0xd6a0b6c57506fa 0xa1c26586df139e 0x1f0c03d880f085a) (w 0x5bc0b6855710de 0xa445e1416d813e 0xd8c1b283490116 0x18742ce880f054e)) (q (w 0x1ae404f87e30ab2 0xde4050873f0cea 0xff42d1408b800a 0xd2c344880b07b2) (w 0xa9c36a84b3096e 0x1ae4269880f0c86 0xde409386750e0e 0x10dc393808b0fd2)))) (q (q (q (w 0x27c3f1807d02da 0x25e1cd80968117 0x1f0c03d815d143d 0x5341f2409f86fa) (w 0x1ec02b880e829b 0x27c1be87c302bb 0x22e03e808b000a 0x48c13f86911109)) (q (w 0x1f0c03d87170c12 0x251c29283a106fa 0x1f404587e3000a 0x5b6425803e813f) (w 0x201427789f710a1 0x4cc4c0816f89ea 0x1ec38b88970246 0x19a432f837d0f86))) (q (q (w 0x1f43f1809f0fd2 0xa84400409f8116 0x1e3c06c899682e3 0x182414382830502) (w 0x2fc03d87170d4a 0x19d435c837d0f86 0x22c04f82a3000a 0x3ac539816c817f)) (q (w 0x197c44b836d0306 0x109435a40d98cd2 0x5dc157816d02be 0x19a437683a910ae) (w 0x10b441686b482bf 0xea433a870702be 0x36403b80710cae 0x19a437683a910ae))))) (q (q (q (q (w 0xa8c05f87e902e2 0x22c03e84d3013e 0x2fe1d18814813f 0x11ac0b0813f03dd) (w 0x29cc0b740d980f6 0x1a9444b812301d6 0x1f8c06c87e90e2e 0x141be87c300f6)) (q (w 0x22e03e809f0116 0x27e41d80d302b1 0x23a045c08b0ff9 0x302441d81590636) (w 0x23e3f180050fa6 0x3b443b86bd0281 0x7cc2ab87d30b3a 0x108432f865b0cc2))) (q (q (w 0x23c3f486690142 0x2c3a047c0050fc6 0x1dda06cc635067a 0x20b2075c65d118e) (w 0x206432b8105084a 0x12dc42b857100e2 0x3b450586b7027a 0x1f6c3e2803f0752)) (q (w 0x1bb432f86750e0e 0x7ec268403f8cd2 0x1adc0a18939025e 0x19a432f82b301da) (w 0x1ca2038c0a10cb6 0x7545978a23048a 0x29542cf861b07be 0x7342dc857505a6)))) (q (q (q (w 0x22bc0f585c90bce 0x4fe21f82630536 0x1a9414182350785 0x30cc0ec83d10136) (w 0x1f744b3813f0f86 0xe8408d87010ede 0x18740bb87db0f8a 0x155405087190b9e)) (q (w 0x87c17c413f8a4a 0x201452a8549002a 0x202c050873f0e32 0x1df414d81eb0b72) (w 0x18741d087010fa6 0x23fa0a0c5550b9e 0x1742ca86210046 0x57e3cb88e7095e))) (q (q (w 0x202c11183d11009 0x34c075843f02be 0x1a9403d827f024e 0x5043e1809b0e2e) (w 0x4fc21086950236 0x251c29283a10e02 0x1c43e9409b8aaa 0x1c9c04d87e9007e)) (q (w 0x1f4002808f086e 0x1764394403f8116 0x60a047c6750e66 0x197c09e806514e6) (w 0xd9443c409b8cd2 0x15c2fd813300ea 0x19d435c8095103a 0x26c240812a81d7)))))) (q (q (q (q (q (w 0x1c1c32186d500ca 0x197c09e80dd0cea 0x1eb4005409b8cd2 0x12ac013848d0d02) (w 0x239a013c4630dfa 0x1f4a013c027160a 0x26c407411b8116 0x46c04dc4d30fc6)) (q (w 0x1f8a095c07d007e 0x26c3e9413f80e2 0x28c44f88c2c8137 0x1d5430083831466) (w 0x154404b846b0b12 0x13bc3194141816e 0x48c41780b50a3a 0xc343078a3711ba))) (q (q (w 0x282440a80d30ace 0x2dc23584d30a22 0x282400540b58ee6 0x203c032884c82bf) (w 0x11ac334865f027a 0x5dc3e98141016a 0x14095808b00fa 0x1cec4ac8646816b)) (q (w 0x2a020a0c5890536 0x161c0a540cf819e 0x108460482970636 0x304067855101da) (w 0x22c0bb83830282 0x2d43f480050256 0x1dc06b87e28183 0x3043e980ed06da)))) (q (q (q (w 0x1de04580b50fd2 0x26205ac1fb0231 0x2a9a04cc46b12d6 0x30625584af08c6) (w 0x2cf409780b5060d 0x183c31840b58566 0x35e42c880a819f 0x15440aa87010741)) (q (w 0xe412380bc8233 0x3c30f887301c6 0x4be0d086a4817b 0x1d418382bb0609) (w 0x1a320a5c03703b2 0x16d401e82450caa 0x38c074817f07a2 0x58c0a58166807b))) (q (q (w 0x2f3a0a5c8410d56 0xeb43eb416197e2 0xa243b741638fb6 0x3cc61a416d8fb6) (w 0x5be334865f0dae 0x10b436a83a909b5 0x11d20b8c4b70966 0x5ce004815107d2)) (q (w 0x12220bccc290fe5 0x1a04255417b88da 0x4c082417d88da 0x6343f48693096e) (w 0x17bc2f98605089e 0x1b54410822713b2 0x1ecc3db82b30c86 0x19a438486dd0f56))))) (q (q (q (q (w 0x10dc39380a10e7e 0x3bc0728570820b 0x2fec498895103c2 0x1aac2ce81d90752) (w 0x5fe05087190842 0x8220c2c54b0be5 0x20841598b3d01a6 0x1cfc38c84210d56)) (q (w 0x140c51641878142 0xb3a0c4c90d1452 0x1f7c3ed87e10aee 0x39c07781f68317) (w 0x1f5c0b187370752 0x19a437086ed0dba 0x776131823c831f 0x1f0a0efc2630705))) (q (q (w 0x9dc3e141e384f6 0x7be13189e283d7 0x283a0fdc2631401 0x98c51d420384c6) (w 0x8361318a9e8413 0x2ca2109c22f0f85 0x21f43e1421f84c6 0x8ae1318a2a844f)) (q (w 0x1f0a117caf70f85 0x98c48c41ed83da 0x8d6131894c8463 0x1f0a11cc2970f85) (w 0x98c47e423b8a72 0x5060a087c2847b 0x1fa20a7c14f0f85 0x30a42a8423f803a)))) (q (q (q (w 0x5d41f642498a8e 0xd3a0bac209041a 0x39c460424d918a 0x94e00287ba849f) (w 0x16602c81710fd1 0x2fea0b8c11504a5 0x1aac38c895103c2 0x22fa0f0c4210142)) (q (w 0xc1434c87e901de 0x1df449881d9009e 0xa0c35588a1100a 0x3ec21080870502) (w 0x94c3f181710d7e 0x1841e842578646 0x976091834d0322 0x97400d834706a1))) (q (q (w 0x1a6418280d301de 0x108435886ab0afa 0x64c3f1880503b2 0xd42131c323047e) (w 0x12e4131426784ba 0x94c12b8115047e 0xa0c13342578ffa 0xe3c18080d301de)) (q (w 0x98e21086ab060a 0x1d9212bc2571025 0x150c13084470eb6 0x8de11b830084cf) (w 0x151213bc5f702e1 0x22840d9877d17e2 0x203c19186bf010e 0x94c12b817104ee))))))) (q (q (q (q (q (q (w 0x3bc0fb87f284ef 0x2cf4555855d01ce 0x1084355818f02f2 0x1cfc33486e10dba) (w 0x156c35841f78142 0x63c0fb8aab02f2 0x108405086ab0e7e 0x2aac0ec880482f3)) (q (w 0x63e21086ab0fc6 0x97400d822103c1 0x34c077818b0037 0x94c0ec8301060a) (w 0x1c6421086ab0326 0x1674191818f0142 0x201413b823f02e2 0x1e143b481788317))) (q (q (w 0x62c12982571556 0x1aac19381d90646 0x9dc11f81710842 0x5e400d87e282f3) (w 0xc0418280d301de 0x16740ec84210d56 0x9dc11f819304a6 0x204c402832302e2)) (q (w 0x5e605e81828037 0x18d431889f5161d 0x25440778b608317 0x1a0a0c7c1d9060e) (w 0x1f6c2da872d0072 0xd940c78bc283c3 0x1c7416d81e10566 0x1ae414385fb012a)))) (q (q (q (w 0x108435586950cea 0x24920c7c0a10e7e 0x3c123822d014e 0x2aac18083050072) (w 0xe60ec85b50e5a 0x2aac1b181d11785 0xe43ed82b306ca 0x78201cc28710ce)) (q (w 0xa1c2fd8095063a 0x19d435c87df1596 0x19220f0c4210d2a 0x16d44a88307001e) (w 0x86c5e1865103b2 0xc7c18e881b069e 0x8fc1438039070e 0x15d44fe400f8566))) (q (q (w 0xe8c22785630be2 0xc1c06984af0956 0x28438c84210d56 0x1f6409587aa8073) (w 0x5e2116c11503ef 0xd8c0748651171e 0x2e5c43584cf0496 0x1ff20bcc4211082)) (q (w 0x4ae08a87bb0256 0x63c0ec80390fd1 0x187438e831b100a 0x63e0f0880f0566) (w 0x4ae00d859d0256 0x203a125c1150e0a 0x1a5433a86b9001e 0x1cfc21086610d56))))) (q (q (q (q (w 0x39c132400f8142 0x1984355823f01a6 0x1c5422c818484bb 0x61632c86510c92) (w 0x92c007c00f0fc5 0x6c30e859d0256 0x14fc4f488d48257 0x7043b7424b8a86)) (q (w 0x294439487850526 0x92c0e0c3411142 0x6c09587df0f56 0x310c05e86d68497) (w 0x108442087bb1862 0x1e9c1498358817b 0x1eec40780dd10ee 0x1e4a125c12b0496))) (q (q (w 0x6cc0db88a114a2 0x92e08a824a836f 0x67413bcb9b0edd 0x1060c987ab0082) (w 0x8fc3dd8c4305d1 0x9ee020807f04f3 0x4ae08a824b0256 0x6c095859d031d)) (q (w 0x18742ce812b001e 0x164321400f8036 0x16743fe8805101e 0x19a436e86750e0e) (w 0x1f43dd405989a6 0x63e00780590257 0x70405681890fd1 0x3c17b84d300c6)))) (q (q (q (w 0x1fa2056c7df0fb6 0x9da0c4c0ed158a 0x7040c4806701e6 0x3c3ef87ab015a) (w 0x19e2108841031e 0xbdc0318255101d 0x2b63dd8067001e 0x203c618813d00c9)) (q (w 0x2b403384211082 0x19e08a80658f76 0x1df202cc00f00b1 0x1e9c03687e9009e) (w 0x1fcc06185b502fe 0x164402880f1122 0x167403387fd03c2 0x1e3a02cc065001e))) (q (q (w 0x17ec1188a510886 0x16408a8a851142 0x3143c9406780ca 0x203c0bf89210fd2) (w 0x45433a86b9100a 0x16408a81e100ce 0x166007859d00ca 0x162032c7bf0055)) (q (w 0x2582033c1150e0a 0x247c4b88b430b72 0x1f643ed87df03b2 0x108434a86750e66) (w 0x16411f86690dba 0x5fc402406d80ce 0x8fc007806d015b 0x25a2033c06700b2)))))) (q (q (q (q (q (w 0x3b409b82f501fe 0x29e43d783bd0f76 0x2e6c29f84ef0a06 0x8fc0c982610082) (w 0x19a437084211082 0xac3078ba080db 0x1f7c0b68bfb0a8e 0x1c6411f81930fb6)) (q (w 0x16403681150142 0x3c00d806705ee 0x3c0368115015a 0x3e0338059047e) (w 0x3bc32482210275 0xc6c01c87e912a2 0x76455583071296 0x1aac34a88050fe6))) (q (q (w 0x18d201cc2b30842 0x1eaa02cc0cf141a 0xe8201fc7d9007e 0x1ff2033c9470a4a) (w 0x19c3f487bb00e2 0x6c01f85550e02 0xfa036c705001e 0x3c036859d017a)) (q (w 0x62a036c1150e0a 0x157c0af4071984e 0x6440240938126 0x30e3f480198f76) (w 0x3c08a84d30126 0xdd43c9409380da 0xc8424e8a18818b 0x19d435c87bb0f26)))) (q (q (q (w 0x4543f18093019f 0x732049c1150256 0x26ec5da860f0b92 0x28438c82f700ca) (w 0x7c42d888d0752 0x1b408a8093047e 0x77a032c01b001e 0x24e032806d85ee)) (q (w 0x2aac4a882151295 0x1a5440281d910a2 0x1f8c079c4210d56 0x1fa40b9820907aa) (w 0x155400d870100ce 0x19e0498065001e 0x6c03380390fc5 0x2fc359406780ca))) (q (q (w 0x28438c80b70a8e 0x2fe402809385ee 0x1afc4cc843f0ef9 0x3642e2831b039a) (w 0x266c484853112da 0x106414285b481b3 0x1e9c02782170efa 0x3642a386b30166)) (q (w 0x1b8436e88050fe6 0x1f8c05087190cd2 0x3c17b80bf03be 0x1ff400d806500ce) (w 0x2fe05687e28167 0x2cc3f4806700ca 0x3665fd87da8167 0x183c575843f0bcd))))) (q (q (q (q (w 0x1dbc2ba802b1212 0x3640d682cf0a8e 0x1c6400787d90fb6 0x8fc17b801b0142) (w 0x2b403280670166 0x19403380b3047e 0x14fc0d988a080cb 0xc6c05c80cf0722)) (q (w 0x1ae40c5894700e2 0xacc050873f0cea 0x1984355815a80cf 0x7d430f40718842) (w 0x6dc22086651142 0x19c3f480710f76 0x19400d859d0fc6 0x19e00785550426))) (q (q (w 0x111c038c6bf0ef9 0x251c0c5885f0636 0x822059c0a10e7e 0x3cc1ea806d02e6) (w 0x19415980b30fd2 0x19c3f18555001e 0x19c3f180390036 0x18c0b740678036)) (q (w 0x26740a7805f0a06 0x24c02f40639336 0x18c3dd406d933a 0x134c00c4063822a) (w 0x45417b80630fd2 0x6c007806500ce 0x24e0b487ba8033 0x210403187e90032)))) (q (q (q (w 0x45403282f70842 0x6600d8067001e 0x1fa2031c06d1009 0x1f8c00c8063015a) (w 0x66032800f00ce 0x6403281150081 0x228408a802e8083 0x640c984410082)) (q (w 0x64c332800f00ca 0xbe00780650032 0xf1c56c847903a5 0x115407080ef01ce) (w 0x19941d482cf0e6e 0x18743ed87d702c6 0x1b8437686dd0a56 0xe405087190cd2))) (q (q (w 0x64c220823f005e 0x6c00780650032 0x98405f81148037 0x64c11f801b0cca) (w 0x3e00780650032 0x1ee43d884b902c9 0x3c02687ba8033 0x7e40d2401b822a)) (q (w 0x21ac555836506c6 0xacc21086ab010e 0x195401b8872805f 0x2ef42c281c504d6) (w 0x39c1b283631556 0x8fc1c786ab01de 0xa1c1598421083a 0x1b9c3db87ab0e3a)))))))) (q (q (q (q (q (q (q (w 0x1f7a01cc2f70f72 0x10600d87e10bee 0xc7c18e83651399 0x203438e85fb0142) (w 0x6c2fb880e80c7 0x167402082b300c6 0x10600d800f0ab2 0x21cc1c4826b0b09)) (q (w 0x2aac13281230a26 0x1aac33080d301ce 0xacc11f8421083a 0xe419187e300c7) (w 0x104007804d0036 0x195422c85f280cb 0xc1c33e81d70a96 0x86c12e81c50ca2))) (q (q (w 0x144c1a7881b0246 0xc7435586610e7e 0x10840508387063e 0x1943f082b300c6) (w 0x167401c8041047e 0x6c007804d0ab2 0x48412889748073 0x1df402787e9159e)) (q (w 0xa0445087bb0ffa 0xc8c07d82990d3a 0x1ae42e7801b0ab2 0x3c02686750e96) (w 0x1df2020c0391026 0x22843dd81b702c2 0x3c02682990d3a 0x10433a86b91026)))) (q (q (q (w 0x2ae201cc0390036 0x18c3dd404181de 0x612033c32300cb 0x19c409406d8436) (w 0x13401c801b0fc6 0x14b411a401b801e 0xe62a88025008a 0xae4140836301f9)) (q (w 0xc8c38e80fb010e 0x25d41e286b080cf 0x1c7403387f90572 0x175a033c3230fd2) (w 0x1f7a056c3651086 0x1fa425c80670c9e 0xe42ac83230ffa 0x6c3dd82f7022a))) (q (q (w 0x2ce409800f009a 0x7ec0e482c9062d 0x4644c9858b08e2 0x1eec08a855102aa) (w 0x185c61040b9809a 0x1f8c1b187fd12ea 0x3ec3a580870502 0x1fa42ac86750646)) (q (w 0x1343dd81150072 0x3c00d80b30b9e 0x14ea059c81305ee 0xed40f488291616) (w 0x2c1f183a113c2 0x11c409889d10412 0xc40aa80b91326 0x1eec08a80390166))))) (q (q (q (q (w 0xbdc0078551009a 0x1aac11b40398036 0x293a026c421083e 0x13435881cf0aea) (w 0x1ff411f84b90aa2 0x3c00d80390646 0x4c429f404d9026 0x55405c899308e2)) (q (w 0x64c00e804d0062 0x3c17b801b0072 0xe62ac802e8037 0xba026c321005d) (w 0xb9412440b397c6 0x4fc3ec40b98fd6 0xc7c5e140bf8f56 0xacc1a78365005e))) (q (q (w 0x3c2ac859d017e 0x1cfc21086610c3a 0x10ca070c01b0142 0xc6c40789fb102e) (w 0x18c400580af121e 0x3843f481ed0182 0x3c1d083a3044e 0x19a436e86750d72)) (q (w 0x20456040af8036 0x64c00e885b111a 0xf3c1d08615015e 0x15b42b989e105a6) (w 0x78c0f583d5039a 0x87c2d78115045e 0x6c4ed85cd0432 0x233c00540af801e)))) (q (q (q (w 0xa44e4810f02fa 0x1624558856b03e6 0xa6007801b015e 0x233c10181ed0015) (w 0x28bc0b5899f14c2 0x3c014870107c6 0x17cc09188b08053 0x28439f82b310e6)) (q (w 0x386143808e815f 0x2fa077c7df0ee6 0x4fc3fe40bf805a 0x16b405740f38f76) (w 0x1312057c5470432 0x1ff44078817092e 0x19a436e86750e0e 0x28439f82b30be6))) (q (q (w 0xc7418f824c81fb 0x10843308063070e 0x302c31840638566 0x22342f7860514ba) (w 0x45405f80f30566 0xa401387e90a8e 0x6c050873f001e 0x17cc22c8062817f)) (q (w 0x1f8c15980fd0082 0x5cc0ee85b307aa 0x1aac39f80bf03be 0x17342a384210142) (w 0x6c01480270fd2 0x7da013c2f7001e 0x27242724063805a 0x3ce2d380bf940a)))))) (q (q (q (q (q (w 0xe840e6861512b9 0x2bb44f4844b053e 0x3c00d802712ee 0x3c00d802701e6) (w 0x2bc3f140278052 0x9c1f180290b66 0x17cc159822c815f 0x7422780a10e7e)) (q (w 0x151c05785971466 0x2aa079c0270052 0x1ccc39f85f3123e 0x113c3fe86750142) (w 0x3cc05785b91466 0x9c014854705ee 0x6c01383e3017e 0x4540164027801e))) (q (q (w 0x1f8c2ce80bc8053 0x9c057c1150157 0x18e08a8062817b 0x2f405fc1150e09) (w 0x1ff4081880e817b 0x10840178661023e 0x2fc05740f38cea 0x25418e8aba815f)) (q (w 0xacc407871d0bf6 0xd3c40d806c81fb 0x1941c3831d063e 0x1aac330873f0082) (w 0xacc11f84210142 0x167407e87e280db 0x1ae430e800f0ab2 0x6c050873f0cea)))) (q (q (q (w 0x5dc03687e281ff 0x2f407f810f8e0a 0x3fe00785590b3a 0x4666048a5d1815) (w 0x3e607c8a050955 0x1e4c06282810065 0x1fa412481f28067 0x1cfc3dd803301f2)) (q (w 0x1ff43f980a100d6 0x9c00d800f0fc6 0x2342019c0bd01fe 0x67c036406b8232) (w 0x1ac05c85590b3a 0xcc00e823f03e6 0x3c01380ff017a 0x6bc04740278036))) (q (q (w 0x1f7c3ec877303ee 0x10b407080f28067 0x167401987fd101e 0x3c00d861d0ab2) (w 0x186454a862e8067 0x177413f829d159a 0x3c00d803304b6 0x27e2019c0270396)) (q (w 0x147c02d80510aea 0x514143876f01ee 0x2a8403181ad02e6 0x1f643b9802d11a2) (w 0xb600e81930fbe 0xc7c020881b0309 0x198439f8387063a 0x108405080650d56))))) (q (q (q (q (w 0x8fc2ce819f017e 0x156401687fd0566 0xcc01382430036 0x2a3c5ea402d801e) (w 0x96c2ee89e9053a 0x9c007801b005a 0x15642ce810f015e 0x2ea013c033001e)) (q (w 0x22843948a510526 0x1f7c3d581c11636 0x15640268792805b 0x47a019cb1b037a) (w 0x108401787290cc2 0x167401680331142 0x2ac013800f0ab2 0x3f2016c2f703be))) (q (q (w 0x19d405086b90e7e 0x167401687e3022a 0x6c007861d0ab2 0x124041800a805b) (w 0x169c27280b10046 0x81406881c30b52 0x2bb40e68119045e 0x1a460482390bba)) (q (w 0xe2011c7ab0ede 0x111c4d480230636 0xbb447384910a76 0x281429f895d1812) (w 0xb42c4802713f2 0xc6c038800f0036 0x30244fc853b088e 0xb400d80270b12)))) (q (q (q (w 0x6cc1084023801e 0x302429f831b0046 0x3c016858913f2 0x9a011c01b004e) (w 0x212016c02304f6 0x64c2a18b9b13d2 0x108c2ba8ad48067 0x2c7c2a189f9022a)) (q (w 0x19d43998033022e 0xb2019c1930fbe 0x5dc019806d022a 0x3c2ac859d005a) (w 0xb6011801b004e 0xb42c489f90a7d 0x6c01380230326 0x1dc3ec4023801e))) (q (q (w 0xdb408687f8804f 0x1eec013804300ee 0x2b2013c00f0046 0x1c7404a830906c6) (w 0x1ae440788910bf6 0x9a016c6750e66 0xb40774027822a 0x15642ce80270ffa)) (q (w 0x9e007801b0c3a 0x1eec0de804302dd 0x90408a85430886 0xe842c781ef170e) (w 0x2644a9891107c6 0x1544013803102aa 0x8c17b800f0036 0xb62e6821e804f))))))) (q (q (q (q (q (q (w 0xce08a8705004d 0xcc0188115018d 0x3c01180270326 0xfa40a8816a8067) (w 0x8f40e3802c8073 0x8241f183a10b1e 0xb62a881550072 0xb241cf81cb11ad)) (q (w 0x15443bc8a1d08e6 0x1c00481748073 0x77a003c5510072 0x740198007005a) (w 0xbdc007801b004e 0xf2407840078046 0x20a4298860f0742 0x1c2c488110056))) (q (q (w 0x3c00d80230aa2 0x15dc0c3400785ee 0x23a400c87b70fd2 0x143dc87b30f56) (w 0x1ed2004c00705ee 0x2400387b1020a 0x1d042a4860c8013 0x2e3c09980b5063a)) (q (w 0x210407686b71272 0x1cfc15984210d56 0x26c3fe400f8142 0x2200cc7bb05ee) (w 0x26382801900fa 0x2200cc1071005 0x12d44004009822a 0x9540c589dc8037)))) (q (q (q (w 0xbc3d980190636 0xacc17b801b0a92 0x3a00cc0a10e7e 0x1eec50581430022) (w 0x1aac420818d0fd2 0x18142f9844f0842 0x1cfc40580190bde 0x94c30e82b30142)) (q (w 0x3e08a87e3000e 0x19d435c82991349 0xacc00384210cc2 0x6745cd87768033) (w 0x6e0c987b50a42 0x3c004811500fd 0x2413c87e28013 0x2aaa004c115001e))) (q (q (w 0x14d40ec8985070a 0x202c007c8050566 0x1aac00480238fc6 0x2600384210d2a) (w 0x9e09980110169 0x50c0768a0b0d6e 0x408a88e8805b 0x62ac802f05ee)) (q (w 0x1b5a019c0770ff9 0xacc183836d004e 0x34c3dd84210d56 0x18142f8844f0956) (w 0xbc18d82b30c62 0x1fa401687ba804f 0x15643f18001004e 0x108435588410012))))) (q (q (q (q (w 0x9e3828001822a 0x9840ce8b9b0ef9 0x9c016c1930f76 0x202a000c1150002) (w 0x2443d5402781d6 0x1eec013880e8073 0x9e00380010fc6 0x21242fb825f0ce5)) (q (w 0x1ccc35c8559050e 0xbdc02983650cea 0x19c02788d88087 0x10c3d1880d01f6) (w 0x156417b805306ce 0x10c30e825e8087 0x1ccc00485590ffa 0xd9433a880f004e))) (q (q (w 0x202c15988910a6a 0x2600080070fc6 0x243c98503163d 0x7140eb81390fe6) (w 0x203c04a89211686 0x14d40cc836306ca 0xacc4058223103a 0x19d435c80270fc6)) (q (w 0x421086610d2a 0x39c5e04009800e 0x211c5a1836306ca 0x88c40e8535006e) (w 0x10434a880b01ae 0x1c21086ab0566 0x244078287047e 0x1a22000c7e30002)))) (q (q (q (w 0x88c46985a307b2 0x216407382148013 0x16ec2e880cb0d36 0x107c2bf84850012) (w 0x1c9c21086950d62 0x2625c8957086e 0x203a013c1150f75 0x204a01bc17103e2)) (q (w 0x69c080823f0012 0x1f8c003880b02e2 0x1ff440780370002 0x134c05b80c28013) (w 0x417b807d0083 0x9c0bb80070aa6 0x9e3fe802700ee 0xa1c40589851009))) (q (q (w 0x1f8c2108695101e 0x40a021c007004e 0x2430e87e30cea 0x9c14380430ab2) (w 0x1072004c7fd101e 0x22fc1c38363049e 0x247c03985bd0e42 0x2d0c06b81d103ae)) (q (w 0x202c111880f1122 0x1a5433086750e66 0x1f8c05f823f0842 0x263fe8009000e) (w 0x26cc28180930fd1 0x1e9c0de85430a7e 0x1f8c00082f701ba 0x33c21088410012)))))) (q (q (q (q (q (w 0x454013c7e30f76 0x12659d80848087 0x1e4c18d8ae90a86 0x248438e88a1036e) (w 0x1ae400480270bf6 0x203c02180370cea 0x9c0168008804f 0x6a43c94037822a)) (q (w 0x29425140438efa 0xec45f8649083a 0x194438a854d0c5a 0x2d0c00881d10cb2) (w 0xd94623898510b2 0xa1c433880b06c6 0x19d435c87e30002 0xdc00384210d2a))) (q (q (w 0x46080880f0003 0x418d819314c5 0x203c00880270012 0x2601081908003) (w 0x1cb2008c96701b1 0x1fda010c21d0502 0xbc0ea801502f2 0x1c9c21086ab1556)) (q (w 0x23417c4027886e 0x10843308549001a 0xacc21b87270e32 0x3618f80a10e7e) (w 0x202c0b8800f0fc5 0x1c21086ab0d2a 0x45401f8000806f 0x9e01387ba8077)))) (q (q (q (w 0x9c006c00d1009 0x9e30e85cf1016 0x10dc3938015005d 0xec08a8026802b) (w 0x8c01b80070002 0x1c21086950d56 0x8fc0088028804f 0x1c0508719004e)) (q (w 0x3c05f80268023 0x108434a86ab0022 0x1992007c0071016 0x3400a40118366) (w 0x42e782530c3a 0x45400387e31016 0x34016800e801b 0x1a54011400d822a))) (q (q (w 0x3400384210d56 0x1ff40208108801b 0x34003855305ee 0x1d6c3d3400f8f76) (w 0x1f8c00080dd019e 0x454007c00f0f76 0x22fc4a58300802b 0x25444988079042a)) (q (w 0x154c17b80b70fd2 0x840ec86ab001a 0x1f8c40589850506 0x20141e884210d2a) (w 0x8e00a8007188e 0x1c3c10a872b14f5 0x13c3f4895111a6 0x8c3f9812d0f4e))))) (q (q (q (q (w 0x841e882850efa 0x311c402898503b2 0x1aac34a85cf1016 0x1c21b87270842) (w 0x400780150fc6 0x1fcc09687a68043 0x462380230022 0x3c00a87e3000e)) (q (w 0x11c4005400f8042 0x2042e58a33029a 0x10fc02385c90476 0x22341308193116a) (w 0x172a008c85b0096 0x1845c1809d00ba 0xf6c21188510bca 0x12c00885bf0e1e))) (q (q (w 0x154c130885b003e 0x454405823f0326 0x3c003800d0002 0xe2c131400d84ae) (w 0x20144c281d90712 0x1c14008c23f0326 0x1a5440587e3001a 0x3600780070842)) (q (w 0x34007819304cd 0x5608a800d8002 0x108434a80111015 0x5400780070fc6) (w 0x6c4004400d801a 0x1df40e780d3009e 0xc8c34e8699167a 0xacc45081231026)))) (q (q (q (w 0x342ab8019103a 0x202c21086ab000a 0x5c400386750d72 0x602004c7e304a6) (w 0x1d1c3f48a210c2e 0xa0c3be8659009e 0x1ff41b288a106c6 0xc8c14c81e70d3a)) (q (w 0x156400085cf05ee 0x1d2c38386b9001a 0x1f8c00488130cea 0x238a004c25302e2) (w 0x1a74450877d088e 0x244f988130532 0x1ae4006817104a6 0x2600380010cea))) (q (q (w 0x74435881ff0add 0xe5c581400f864a 0xaac14087590cb2 0x182a008c535071e) (w 0x1c943a38583072e 0x441b283630cb2 0x2b3c6108627001e 0xc8c33a874b0ffa)) (q (w 0xc8c3f180650446 0x1400685590b9e 0x5c411f801d0002 0x204c00480071016) (w 0xa144658542801f 0x238c22380428023 0x441c788a10eb6 0x3c4f981930f76))))))))) (q (q (q (q (q (q (q (w 0x141918009000e 0x204c000800d02e2 0x50408a885a800b 0x1564059803a8013) (w 0x1400680010b12 0x3c00e81f2801f 0x1400680070aae 0x1bc3dd400f8002)) (q (w 0x9fc44e87e9022a 0x14006800110d6 0x1406a87e3001e 0x22008c00d0002) (w 0x340078011003a 0x1df2004c0050002 0x21ac1a1827f0c8e 0x19d435c822b0aae))) (q (q (w 0x34000800901aa 0x3e003800505ee 0x3d43b78aeb0c8d 0x16243ec88d1035a) (w 0x4004822b0aae 0x1c00282f7001a 0x4643c94011801e 0x1ff448e81ab053a)) (q (w 0x4457a85b915da 0x3c40584370e4e 0xbdc004822b0a8e 0x1400680070002) (w 0x2fdc08981588013 0x18dc6048ad31076 0x8ac29f82390b12 0x1417b85571392)))) (q (q (q (w 0x4003800d0012 0x260c47780f0800f 0x340028007001f 0x1dfa000c0090002) (w 0x43e940058926 0x21c2004cb85000f 0x1edc3d8842d050e 0x3600480070116)) (q (w 0x1c6c28f4011822a 0x13043e882870e3a 0x43e780111632 0xa1c260808e8023) (w 0xdfc0084015885a 0x34000838d001a 0x81c02f81b8801b 0xe430487ba8023))) (q (q (w 0x340df88d9156e 0x2243ca400d8012 0xf2c01c85fb06ce 0x1c1bf8009001a) (w 0x1c1bf8252801b 0x29b403d80048033 0x76382800c800b 0x25045f7848d1741)) (q (w 0x64c00e8b9b0292 0x400687d30032 0x150c19b8048803b 0x640c9885b0eca) (w 0x74000800d0fa6 0x660008ab2801b 0x408d400d801a 0xb544bc8a3c803b))))) (q (q (q (q (w 0x144c420824503fa 0x108400180870e52 0x1f143cb812706ce 0x2e1400685cf0002) (w 0x600e800d0eb6 0x30cc3b784430e61 0x16aa001c00d0eb6 0x1ec249850f0886)) (q (w 0x1ca442082850006 0x743ad88a10842 0x27e2000c00d0002 0x217c54b80038b26) (w 0x217a00fc00d0a76 0x118c47789ed0006 0x108c00f4003801a 0x197c03d81950e62))) (q (q (w 0x34c25783a30cd2 0x94c00e80090d4a 0x7c001846a803f 0x94c35280d30956) (w 0x26b2001c01d0012 0x145368609037e 0x54c334865f00f6 0x4002c6690cbe)) (q (w 0xc3f4801d0012 0xe01980018f76 0x34c1d1863f02cd 0x108c58984ab094e) (w 0x244e4853b140a 0x3412980010006 0x7400287e8803b 0x162400480071152)))) (q (q (q (w 0xc006800104a6 0x41298003001e 0x1c12000c7bb001a 0x40c982610cca) (w 0xd14000c019001a 0x1611980008007 0x2003c8610001 0xd7c000400982ae)) (q (w 0x3e1bb8000801b 0x200cc20b0001 0xdbc000401d86f6 0x8615f8000803f) (w 0xdaa011c6fb0001 0x312400040278006 0xb646480008053 0x2017c2c70001))) (q (q (w 0x32400040338dee 0xde001803c8003 0x52a01cc0030ca5 0x1f342f940038006) (w 0xee07180a70152 0x263a01ec8351005 0x6d201fc261037e 0x1cb444d40418646)) (q (w 0x60a021c28704de 0x16d201bc36d006e 0x28c5b0404780f6 0x610c826b0002) (w 0x10a024c8fb006d 0x4021c49f10fe 0xd8418e805700ea 0xa1c2fd871d012a)))))) (q (q (q (q (q (w 0x127c43f86750d72 0x12e60180568003 0xc02000c7bb0002 0x122026c2ad063a) (w 0x203a024c7b70b3a 0x32000c0190002 0x1e7a027c2190a32 0x76432e8aaf037e)) (q (w 0xaa402740518032 0x67402883071686 0x1554076819f032e 0x127c43f87d3047e) (w 0x1eec00c80a10cb6 0x6c263404f828e 0xc7c15a80751186 0x1345a1830704e2))) (q (q (w 0x65c0ce805116be 0x640768287033e 0x127c43f87d3047e 0x138200dc0a10cb6) (w 0x1ecc3da81d9149a 0x8fc00c804f0036 0x600081470fa6 0x7344568bb50f15)) (q (w 0x6403d8036809b 0x146334865f0b3a 0xde334865f006d 0x144402405380f6) (w 0x71202bc7d30f76 0x8742a48655148a 0xdc01d80e9044a 0x127c41b836d07a2)))) (q (q (q (w 0x196c0ec874d0e7e 0x16e00c807b0142 0x7fc112865717cd 0x16d41e8803b01d2) (w 0x1584050873f06da 0xee24f883703b2 0x16c01e880900f6 0x1eec40280190b9e)) (q (w 0x402b87d3007b 0x64028804c80b7 0x1554000805b005a 0x152401d404d8f76) (w 0xee2e7807b006e 0x1eec40280190c3a 0x1f4c000805b009a 0x1461c585b4809b))) (q (q (w 0x2b440cb819b002d 0xc1403d8050802f 0x8fc3e980ed03b2 0x5c00c80a10cb6) (w 0x1ed2000c04d0002 0x43dd404d944e 0x1460e589da8003 0x2004334865f0091)) (q (w 0x155402882190086 0x1f3a021c0190002 0x10c024c7a90096 0x2a42f940438032) (w 0x4c46182b5060e 0x15e41438b430b6a 0x1ed441081d90af6 0xb4c0ae87b30f6e))))) (q (q (q (q (w 0x196c24f883710fe 0x10c02480a10e7e 0x9ba009c0010032 0x18ea021c49f10fe) (w 0x74412c404981c6 0x9c41b6821d044a 0x1ec24f887f0086 0x472021c2d30032)) (q (w 0x1e2c092879f0376 0x60c06980db1746 0x12e334865f06da 0x12c1348049178d) (w 0x1a453e8a750eea 0x4169803d0086 0x64050865b0026 0x10e02b87ff0f66))) (q (q (w 0x1ed42bd85751535 0x127c41b85b500f6 0x15c01e80190086 0xa045f440498026) (w 0x12401d88210506 0x4169803d0c3a 0x127c41b80130b9e 0x6402181d900ae)) (q (w 0x11c00b40018fa6 0x43e987bb0032 0x196c1c58b5e8027 0x6400b81d90142) (w 0x1eec00087d3047e 0x13c00040138026 0x6c40040178026 0x400980170f66)))) (q (q (q (w 0x5c00d80008077 0x8fc0098147009a 0x1f4c00c80170076 0x600c87670002) (w 0x4e09187170031 0x1eea00bc0e504d9 0xbf413840018002 0xee20b87e88037)) (q (w 0x6a01ec6a50031 0x10841b686951122 0xdb2021c7bb0032 0x17ca023c03b013e) (w 0x864227827305fe 0x1c045cc88dd0a8e 0x28439f84210d2a 0x12606980190182))) (q (q (w 0xa6401382ad1789 0x1fcc409812914ee 0x48c14082830092 0x1a5439f81830036) (w 0x284074865f0d86 0x641b686690842 0x11c01d859d0ab2 0x1ec3dd80430002)) (q (w 0x6200dc7bb0032 0xd45d1402782ba 0x130c4e3869b0016 0x1e4c2ac851b04ea) (w 0x110c3fe403581b6 0xfc446e846d006a 0x1e4c06985cf0182 0x1b3c1d7403581b6))))))) (q (q (q (q (q (q (w 0x222c1718135077e 0x1df201dc1db0fe6 0x3ec34e8281006a 0x19a438480190646) (w 0x19d43a584210d86 0x1b742ac88130076 0x3a407180191416 0x197c0c1812306da)) (q (w 0x1fa400c822b0cd2 0x155c334865f1416 0x64000802700f6 0x63e987bb0036) (w 0x10b435289a30329 0x600780008037 0x9e3c884430ef5 0x32000c0df0001))) (q (q (w 0x1eea006c005003e 0x5433940018002 0x5610785590e3a 0x200bc3a9002d) (w 0x1ec2074001803a 0x24442c782c4803f 0x1eea01ac953047a 0x19c43e94043807a)) (q (w 0x1eec4468047807a 0x12418580468093 0x11e00e800f0f76 0x7341cd859112b1) (w 0x1544010800511ae 0x860008862800b 0x62001c0030841 0xc00c4017802e)))) (q (q (q (w 0x23743aa40038002 0x126000809708d6 0x3c00c88b50069 0x1a01ac0010aa2) (w 0x11ac4e180250046 0x10a003c0010aa2 0x1fa43dd80438346 0x2dba025c00f000e)) (q (w 0x11c23585110046 0xa1c1cc40238002 0x1ec45578b650ff2 0x282c40f86b2809b) (w 0x1edc47d8c391002 0x153c18e8c22809f 0xca028c1b50732 0x3b4028405794d2))) (q (q (w 0x1edc47d8111009e 0x2012027c0190002 0x196c3758719002e 0x1fa407680330cde) (w 0x1f4c02587bb0046 0x91c1004017801e 0x15c32284bf09f2 0x3b403d842d074a)) (q (w 0xa1c00f831d050e 0x1674076804f009a 0x7e3f4861d0032 0xe8400583e71221) (w 0x277c012802f14ba 0xce0008551008e 0x254c55a8b050479 0x183c0198019000a))))) (q (q (q (q (w 0x5c00085510056 0x203c00d8018800b 0x1eec00c880f0452 0x6c00f87d28037) (w 0x62002c0050f76 0x3c4078005002a 0x5600080cc800b 0x1e7a00dc0530fd9)) (q (w 0x2a2c0e68013001a 0x19a432f859d006e 0x17e400d807b0032 0x26ec01e80d30956) (w 0x540008047176a 0x642ce8017000a 0x1fa4076803c801b 0x1eec3e9800d0027))) (q (q (w 0x73c3538306801b 0x734154858d149e 0xa4309860307aa 0x83400583a3094a) (w 0x114012802f01a6 0x42a8802d0032 0x5e0f287e8802b 0x340028019002a)) (q (w 0xe434c40058fa6 0xa04141880503b2 0x3ec043865b01c6 0x204c19180a1007a) (w 0x1f4c00ac0010032 0x2012002c00d000a 0x143dd40038006 0xd40184005801e)))) (q (q (q (w 0x236438f400d8002 0x1402384430032 0x8645cc80588037 0x2adc0da86630636) (w 0x3b440281d90036 0x110c00680010032 0x1fa43e98005008e 0x2adc02a401b8046)) (q (w 0x440782870022 0x34010800d0032 0x1f4c002801b0026 0x1c02187e8801b) (w 0xe641428026800f 0x2adc40281d90082 0x11c08580ed0886 0x8c3f487d30032))) (q (q (w 0x1e0068005000e 0x6402f899d041d 0x1c01880130002 0x1f4c00680050002) (w 0x1c14002c00f0f76 0x163dd8005007e 0x5ec02480090015 0x5c00080471412)) (q (w 0x68400140078032 0xe3e980070002 0x12bc1d181db1115 0x127c36d803d01a6) (w 0x4c00180050032 0x4ba001c7bb0fa6 0x63e980190002 0x3a407186db0075)))))) (q (q (w 0x1a9424a807b093e 0x156400c86690cbe 0x6400b80050002 0x1f4c00180150fa6) (w 0x1c1400780018f76 0x457482608007 0x6743be8003008e 0x7400787bb0002)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4154,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z332,(R u32 Z1184 32),(R u34 Z2128 34),Z3496⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),Z2357,Z3745⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),Z2665,Z3919⟩⟩,⟨⟨(R u65 Z126 65),Z1037,(R (R u39 Z1984 39) u55 55),Z3091⟩,⟨Z405,(R Z1229 u96 96),(R Z2195 u59 59),Z3572⟩,⟨(R Z617 u108 108),(R u32 Z1400 32),(R u63 (R u39 Z2396 39) 63),Z3793⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2722 u55 55) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z221 65),(R Z1072 u81 81),Z2054,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z455,Z1271,Z2233,Z3618⟩,⟨Z645,(R Z1443 u96 96),(R (R Z2485 u111 111) u128 128),Z3842⟩,⟨Z821,(R u34 Z1801 34),(R (R Z2779 u50 50) u62 62),Z4032⟩⟩,⟨⟨Z300,(R u82 Z1121 82),(R Z2089 u33 33),Z3339⟩,⟨Z522,Z1311,(R Z2302 u61 61),Z3697⟩,⟨Z694,Z1500,(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),(R (R Z2906 u119 119) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),Z2969⟩,⟨(R Z351 u103 103),Z1192,(R u98 Z2151 98),Z3517⟩,⟨Z559,(R u95 Z1368 95),Z2368,Z3762⟩,⟨Z751,(R u32 Z1620 32),Z2678,Z3931⟩⟩,⟨⟨(R u65 Z130 65),(R Z1044 u17 17),(R u39 Z2016 39),(R Z3096 u59 59)⟩,⟨(R u1 Z421 1),Z1235,(R (R Z2218 u108 108) u111 111),Z3578⟩,⟨Z622,(R u32 Z1406 32),(R u63 (R u39 Z2402 39) 63),Z3806⟩,⟨(R u32 Z794 32),(R u39 Z1763 39),Z2733,Z3964⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1083 18),(R Z2058 u103 103),Z3317⟩,⟨Z498,(R Z1282 u81 81),Z2240,Z3635⟩,⟨Z651,Z1453,Z2499,Z3854⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2795,Z4041⟩⟩,⟨⟨Z308,Z1135,Z2096,Z3458⟩,⟨Z529,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z717,(R u32 Z1512 32),Z2630,Z3897⟩,⟨Z953,Z1898,Z2912,(R (R Z4123 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4166 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),Z1955,Z2995⟩,⟨Z382,(R u32 Z1200 32),(R u98 Z2163 98),Z3540⟩,⟨Z594,(R u95 Z1378 95),(R Z2379 u126 126),Z3771⟩,⟨(R Z772 u111 111),(R u32 (R Z1629 u31 31) 32),Z2682,Z3938⟩⟩,⟨⟨(R Z190 u66 66),Z1057,(R u39 Z2021 39),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1247,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z631,(R u32 Z1413 32),Z2456,Z3823⟩,⟨Z805,Z1780,(R (R Z2748 u119 119) u125 125),Z3972⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1103 82),Z2065,Z3323⟩,⟨(R Z510 u66 66),(R Z1287 u81 81),Z2249,Z3661⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2525,Z3866⟩,⟨Z922,(R u98 Z1838 98),Z2872,Z4048⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1154 u31 31) u55 55),Z2109,Z3464⟩,⟨Z536,(R u82 Z1332 82),Z2330,Z3725⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R Z964 u81 81),Z1905,(R (R Z2935 u59 59) u61 61),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1023,(R u39 Z1971 39),(R (R Z3016 u114 114) u126 126)⟩,⟨Z401,Z1215,Z2179,Z3553⟩,⟨Z612,(R Z1391 u123 123),(R u63 Z2388 63),Z3787⟩,⟨Z781,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3945⟩⟩,⟨⟨(R u1 Z206 1),Z1065,Z2031,(R u63 Z3235 63)⟩,⟨(R u65 Z447 65),(R Z1259 u17 17),Z2229,Z3614⟩,⟨Z637,Z1436,Z2476,Z3832⟩,⟨Z812,(R (R Z1794 u97 97) u103 103),Z2753,Z3979⟩⟩,⟨⟨Z276,(R u82 Z1114 82),Z2080,Z3328⟩,⟨Z517,(R u18 Z1297 18),Z2294,Z3683⟩,⟨Z665,(R u95 Z1484 95),Z2594,Z3881⟩,⟨Z935,(R u39 Z1855 39),(R Z2883 u55 55),Z4056⟩⟩,⟨⟨(R u39 Z319 39),(R u95 Z1160 95),Z2117,Z3489⟩,⟨Z545,Z1343,Z2344,Z3738⟩,⟨Z725,(R u127 (R u95 Z1594 95) 127),Z2654,Z3914⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2948,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z348 u103 103),(R u32 Z1187 32),(R u34 Z2131 34),Z3498⟩,⟨Z556,(R (R Z1364 u31 31) u59 59),Z2359,Z3749⟩,⟨(R Z748 u31 31),(R (R u95 Z1600 95) u96 96),(R Z2670 u50 50),Z3923⟩⟩,⟨⟨(R u65 Z127 65),Z1038,Z2011,(R Z3092 u59 59)⟩,⟨Z406,(R Z1230 u96 96),(R Z2196 u59 59),Z3574⟩,⟨Z618,(R u32 Z1401 32),(R u63 Z2398 63),Z3794⟩,⟨(R u32 Z789 32),Z1746,(R (R Z2724 u55 55) u61 61),Z3957⟩⟩,⟨⟨(R u65 Z225 65),Z1076,Z2055,(R u63 Z3272 63)⟩,⟨Z471,Z1274,Z2235,Z3619⟩,⟨Z646,(R Z1445 u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3847⟩,⟨(R Z824 u96 96),(R u34 Z1802 34),Z2782,(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨Z302,Z1129,Z2091,Z3341⟩,⟨Z524,(R u82 Z1316 82),Z2307,Z3703⟩,⟨Z701,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R Z941 u17 17),Z1886,(R (R Z2907 u119 119) u128 128),(R (R Z4064 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4161 u62 62) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1007 82),(R u98 Z1944 98),(R (R Z2990 u50 50) u62 62)⟩,⟨Z353,(R u32 Z1196 32),(R u98 Z2152 98),Z3521⟩,⟨Z565,Z1369,Z2370,Z3763⟩,⟨(R u95 Z753 95),(R u32 Z1623 32),Z2679,Z3934⟩⟩,⟨⟨Z139,(R Z1046 u17 17),(R u39 Z2017 39),Z3112⟩,⟨(R u1 Z423 1),Z1236,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3579⟩,⟨Z626,(R u32 Z1407 32),Z2435,Z3810⟩,⟨(R u32 Z796 32),(R u39 Z1764 39),Z2736,Z3965⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1087 18),(R Z2059 u103 103),Z3318⟩,⟨Z504,(R Z1283 u81 81),Z2241,Z3639⟩,⟨Z652,Z1455,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3858⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R (R Z2804 u114 114) u126 126),Z4044⟩⟩,⟨⟨(R u39 Z309 39),Z1141,Z2102,Z3460⟩,⟨Z530,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z718,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z961,(R (R Z1899 u97 97) u103 103),Z2932,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4167 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R u39 Z1959 39),Z3001⟩,⟨Z385,(R u32 Z1202 32),(R Z2166 u108 108),Z3542⟩,⟨Z597,(R u95 Z1379 95),(R Z2380 u126 126),Z3773⟩,⟨Z777,(R u32 (R Z1630 u31 31) 32),Z2690,(R (R Z3939 u62 62) u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1058,Z2025,(R (R Z3121 u108 108) u123 123)⟩,⟨(R u65 Z441 65),Z1248,Z2224,Z3596⟩,⟨Z632,Z1424,Z2458,Z3826⟩,⟨Z807,Z1781,(R (R Z2750 u119 119) u125 125),Z3975⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1107 82),Z2067,Z3324⟩,⟨Z512,Z1288,Z2276,Z3668⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3868⟩,⟨Z924,(R u98 Z1841 98),Z2878,(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1155 u31 31) u55 55),(R Z2112 u97 97),Z3465⟩,⟨Z539,(R u82 Z1334 82),Z2331,Z3733⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨(R Z965 u81 81),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),(R (R Z4132 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1025,(R (R u39 Z1979 39) u55 55),(R (R Z3017 u114 114) u126 126)⟩,⟨Z402,Z1218,Z2185,Z3559⟩,⟨(R Z613 u108 108),Z1394,(R u63 (R u39 Z2390 39) 63),Z3789⟩,⟨(R u32 Z783 32),(R u98 Z1735 98),(R Z2699 u114 114),Z3951⟩⟩,⟨⟨(R u1 Z207 1),Z1069,Z2051,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z449 65),(R Z1260 u17 17),Z2230,Z3615⟩,⟨Z638,Z1440,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3833⟩,⟨Z814,(R (R Z1795 u97 97) u103 103),Z2756,(R (R Z3980 u62 62) u126 126)⟩⟩,⟨⟨Z287,(R u82 Z1115 82),Z2083,Z3333⟩,⟨Z518,(R u18 Z1299 18),(R Z2297 u61 61),Z3684⟩,⟨Z669,(R u95 Z1485 95),Z2598,Z3882⟩,⟨Z936,(R u39 Z1866 39),(R Z2884 u55 55),Z4059⟩⟩,⟨⟨(R u39 Z320 39),(R u95 Z1166 95),(R u34 Z2119 34),Z3491⟩,⟨Z547,Z1344,(R Z2354 u62 62),Z3739⟩,⟨Z726,(R u127 (R u95 Z1595 95) 127),Z2655,Z3916⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2958,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4157 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u98 Z1938 98),Z2965⟩,⟨(R Z349 u103 103),(R u32 Z1190 32),(R u34 Z2134 34),Z3500⟩,⟨Z557,(R (R Z1366 u31 31) u59 59),Z2362,Z3756⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),(R Z2671 u50 50),Z3924⟩⟩,⟨⟨(R u65 Z128 65),Z1039,(R u39 Z2013 39),(R Z3093 u59 59)⟩,⟨(R u1 Z417 1),(R Z1232 u96 96),Z2211,Z3575⟩,⟨Z620,Z1403,(R u63 (R u39 Z2399 39) 63),Z3800⟩,⟨(R u32 Z791 32),(R u39 Z1751 39),(R (R Z2726 u55 55) u61 61),Z3959⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1077 18),Z2056,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z486,Z1277,Z2236,Z3620⟩,⟨Z648,Z1447,(R (R Z2487 u108 108) u128 128),Z3848⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1811 34),Z2783,Z4034⟩⟩,⟨⟨Z305,Z1130,Z2093,Z3424⟩,⟨Z525,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z702,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z950,Z1887,(R (R Z2909 u119 119) u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z2991 u50 50) u62 62)⟩,⟨Z363,(R u32 Z1197 32),(R u98 Z2160 98),Z3524⟩,⟨Z569,Z1370,(R Z2376 u126 126),Z3764⟩,⟨(R u95 Z756 95),(R u32 (R Z1627 u31 31) 32),Z2680,Z3935⟩⟩,⟨⟨Z172,(R Z1048 u17 17),(R u39 Z2019 39),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1239,(R (R Z2220 u108 108) u123 123),Z3589⟩,⟨Z628,(R u32 Z1411 32),Z2446,Z3813⟩,⟨(R u32 Z797 32),(R u39 Z1765 39),Z2745,Z3970⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1089 18),(R Z2060 u103 103),Z3319⟩,⟨(R Z507 u66 66),(R Z1285 u81 81),Z2242,Z3641⟩,⟨Z653,Z1464,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3860⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R (R Z2805 u114 114) u126 126),Z4045⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1151 u31 31) u55 55),Z2103,Z3462⟩,⟨Z531,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z719,Z1532,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z962,(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1012 82),(R u39 Z1962 39),Z3007⟩,⟨Z394,Z1205,Z2170,Z3543⟩,⟨Z603,Z1381,(R Z2381 u126 126),Z3774⟩,⟨Z779,(R u32 (R Z1631 u31 31) 32),Z2691,Z3940⟩⟩,⟨⟨Z194,Z1059,Z2028,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1251,Z2226,Z3602⟩,⟨Z633,Z1429,Z2459,Z3829⟩,⟨Z808,Z1782,(R Z2751 u125 125),Z3976⟩⟩,⟨⟨Z244,(R u82 Z1109 82),Z2076,Z3325⟩,⟨Z513,(R u18 Z1290 18),Z2281,Z3680⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3875⟩,⟨Z926,Z1852,(R Z2880 u55 55),Z4054⟩⟩,⟨⟨Z317,Z1156,(R Z2114 u97 97),Z3467⟩,⟨Z542,Z1337,Z2333,Z3735⟩,⟨Z723,(R (R Z1550 u96 96) u126 126),Z2647,Z3912⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),Z2946,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1027,(R (R u39 Z1982 39) u55 55),Z3071⟩,⟨Z403,Z1224,(R Z2191 u59 59),Z3560⟩,⟨(R Z614 u108 108),(R u32 Z1395 32),(R u63 Z2392 63),Z3791⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),Z2700,Z3952⟩⟩,⟨⟨(R u1 Z211 1),(R Z1070 u81 81),Z2052,(R u63 Z3269 63)⟩,⟨(R u65 Z450 65),Z1265,Z2231,Z3616⟩,⟨Z639,(R Z1441 u96 96),(R (R Z2483 u108 108) u111 111),Z3835⟩,⟨Z816,Z1799,Z2757,Z4017⟩⟩,⟨⟨Z288,(R u82 Z1119 82),(R Z2086 u33 33),Z3335⟩,⟨Z519,(R u18 Z1303 18),(R Z2299 u61 61),Z3686⟩,⟨Z670,(R u95 Z1487 95),Z2610,Z3883⟩,⟨Z937,(R u39 Z1867 39),Z2897,Z4060⟩⟩,⟨⟨Z328,(R Z1178 u119 119),(R u34 Z2122 34),Z3493⟩,⟨Z548,Z1349,(R Z2355 u62 62),Z3741⟩,⟨Z729,(R u127 (R u95 Z1597 95) 127),Z2656,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),(R (R Z4140 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),Z2968⟩,⟨(R Z350 u103 103),(R u32 Z1191 32),(R u98 Z2148 98),Z3505⟩,⟨Z558,(R (R Z1367 u31 31) u59 59),Z2364,Z3758⟩,⟨(R Z750 u31 31),(R u32 Z1618 32),(R Z2673 u50 50),Z3930⟩⟩,⟨⟨(R u65 Z129 65),Z1043,(R u39 Z2014 39),(R Z3094 u59 59)⟩,⟨(R u1 Z420 1),(R Z1233 u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3577⟩,⟨Z621,Z1404,(R u63 Z2401 63),Z3803⟩,⟨(R u32 Z793 32),Z1754,Z2732,(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1081 18),Z2057,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z497,Z1280,Z2239,Z3632⟩,⟨Z650,Z1452,Z2488,Z3849⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2789,Z4040⟩⟩,⟨⟨(R u39 Z307 39),Z1132,Z2094,Z3445⟩,⟨Z528,(R u82 Z1323 82),(R Z2324 u111 111),Z3716⟩,⟨Z713,(R u32 Z1503 32),Z2623,Z3896⟩,⟨Z952,Z1888,(R (R Z2910 u119 119) u128 128),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4164 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u98 Z1949 98),Z2994⟩,⟨Z380,(R u32 Z1199 32),(R u98 Z2161 98),Z3536⟩,⟨Z593,(R u95 Z1372 95),(R Z2378 u126 126),Z3765⟩,⟨(R u95 Z762 95),(R u32 (R Z1628 u31 31) 32),Z2681,Z3936⟩⟩,⟨⟨Z185,Z1053,(R u39 Z2020 39),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1242,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3591⟩,⟨Z630,(R u32 Z1412 32),Z2453,Z3817⟩,⟨Z804,(R Z1770 u33 33),(R (R Z2747 u119 119) u125 125),Z3971⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1094 18),Z2064,Z3321⟩,⟨(R Z509 u66 66),(R Z1286 u81 81),Z2243,Z3644⟩,⟨Z657,(R (R Z1469 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861⟩,⟨Z917,(R u98 Z1837 98),Z2859,Z4046⟩⟩,⟨⟨Z314,(R (R Z1153 u31 31) u55 55),Z2106,Z3463⟩,⟨Z532,(R u82 Z1331 82),Z2329,Z3724⟩,⟨Z720,Z1534,(R Z2643 u119 119),Z3902⟩,⟨Z963,(R (R Z1901 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1021,(R u39 Z1965 39),(R (R Z3012 u114 114) u126 126)⟩,⟨Z400,Z1212,Z2172,Z3546⟩,⟨Z605,(R u95 Z1384 95),(R u63 Z2385 63),Z3786⟩,⟨(R u32 Z780 32),(R u34 Z1720 34),(R Z2696 u114 114),Z3944⟩⟩,⟨⟨(R u1 Z205 1),Z1064,Z2029,(R (R Z3123 u108 108) u128 128)⟩,⟨(R u65 Z446 65),Z1254,Z2228,Z3613⟩,⟨Z634,Z1430,Z2460,Z3830⟩,⟨Z810,Z1792,(R (R Z2752 u119 119) u125 125),Z3977⟩⟩,⟨⟨Z275,(R u82 Z1113 82),Z2077,Z3327⟩,⟨Z515,(R u18 Z1293 18),Z2285,Z3682⟩,⟨Z664,(R u95 Z1475 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3880⟩,⟨Z934,(R u39 Z1854 39),(R Z2881 u55 55),Z4055⟩⟩,⟨⟨(R u39 Z318 39),(R u95 Z1157 95),(R Z2115 u97 97),Z3488⟩,⟨Z543,Z1341,Z2342,Z3737⟩,⟨Z724,(R u127 (R u95 Z1592 95) 127),Z2652,Z3913⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),Z2947,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1032,(R (R u39 Z1983 39) u55 55),Z3085⟩,⟨Z404,Z1227,(R Z2193 u59 59),Z3564⟩,⟨(R Z616 u108 108),(R u32 Z1399 32),(R u63 Z2394 63),Z3792⟩,⟨(R u32 Z787 32),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3955⟩⟩,⟨⟨(R u1 Z212 1),(R Z1071 u81 81),Z2053,(R u63 Z3270 63)⟩,⟨(R u65 Z452 65),Z1268,Z2232,Z3617⟩,⟨Z643,(R Z1442 u96 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3837⟩,⟨Z818,(R u34 Z1800 34),(R (R Z2778 u50 50) u62 62),Z4030⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1120 82),(R Z2088 u33 33),Z3337⟩,⟨Z520,(R u18 Z1306 18),(R Z2300 u61 61),Z3688⟩,⟨Z671,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R Z938 u17 17),(R u39 Z1868 39),Z2904,Z4061⟩⟩,⟨⟨Z331,Z1182,(R u34 Z2125 34),Z3495⟩,⟨Z551,Z1355,Z2356,Z3742⟩,⟨Z735,(R u127 (R u95 Z1598 95) 127),Z2664,Z3918⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
