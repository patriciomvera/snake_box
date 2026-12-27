import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2071452 : Store4 := (node (node (node (node (node (lf 548871) (lf 68723839311917) (lf 2039929) (lf 138550679928886)) (node (lf 47830433718279) (lf 50033081294923) (lf 3408183) (lf 786518)) (node (lf 1466531) (lf 103972048137830297449857048) (lf 3277173) (lf 1466531)) (node (lf 63225878437907) (lf 136905372803303) (lf 10469531676) (lf 63225878437907))) (node (node (lf 2617434119) (lf 11806492703664571351072) (lf 14020102025498824769596) (lf 12885450816)) (node (lf 48932092911641) (lf 1504245711217672206) (lf 3547567) (lf 16643981402)) (node (lf 7046897705) (lf 68725987057741) (lf 3473791) (lf 7046897705)) (node (lf 1396146674501828646) (lf 68726792478797) (lf 12215148598) (lf 1396146674501828646))) (node (node (lf 13624500363) (lf 1728707) (lf 8657969249) (lf 737347)) (node (lf 10537361547) (lf 50033618214931) (lf 3440987) (lf 16241279077)) (node (lf 26941189349415) (lf 106994141352965631956762658) (lf 15369109520) (lf 26941189349415)) (node (lf 66524279136281) (lf 16175169768) (lf 15435874339) (lf 66524279136281))) (node (node (lf 792721505079378060) (lf 56630687948871) (lf 3277079) (lf 16643981379)) (node (lf 53330676293661) (lf 1540279456911474758) (lf 3424615) (lf 136355548954736)) (node (lf 35737416622097) (lf 1612345848116297798) (lf 10201251864) (lf 35737416622097)) (node (lf 1414163272302936090) (lf 68727597867123) (lf 136351119769646) (lf 1414163272302936090)))) (node (node (node (lf 1204359) (lf 139101174472891) (lf 13872528070710125199448) (lf 12482887738)) (node (lf 10256632912558071889926) (lf 112163810721930) (lf 3309881) (lf 15704342614)) (node (lf 1368103) (lf 50033349713947) (lf 3375481) (lf 1368103)) (node (lf 133603213598867) (lf 1925227) (lf 10469720092) (lf 133603213598867))) (node (node (lf 11208351879) (lf 106115557171361) (lf 139104597410012) (lf 12885639232)) (node (lf 6789122479188201341064) (lf 7583948873) (lf 3342661) (lf 15435874400)) (node (lf 32438747488267) (lf 139103053652125) (lf 85771570872336) (lf 32438747488267)) (node (lf 100617327796375) (lf 110016824881924623227781164) (lf 548899) (lf 100617327796375))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 3187075) (lf 827459)) (node (lf 12550627467) (lf 7852433491) (lf 3318163) (lf 16912449637)) (node (lf 1360113478899417126) (lf 8929260084949279064226) (lf 136349106503696) (lf 1360113478899417126)) (node (lf 94300641405253634983526424) (lf 1990771) (lf 16107044899) (lf 94300641405253634983526424))) (node (node (lf 1812127763) (lf 126457260597442) (lf 3178789) (lf 704590)) (node (lf 53330676293649) (lf 1540278906820018198) (lf 3309929) (lf 138555109113976)) (node (lf 35737416572945) (lf 127558852821190) (lf 15369175064) (lf 35737416572945)) (node (lf 103366643826858) (lf 68727597867093) (lf 13087719478) (lf 103366643826858)))) (node (node (node (lf 1335435) (lf 138551150198940) (lf 136905574121688) (lf 12483076154)) (node (lf 12282175639) (lf 893005) (lf 3473723) (lf 16912449622)) (node (lf 56628540203047) (lf 1558295504352788506) (lf 3219847) (lf 56628540203047)) (node (lf 3825639475) (lf 1630361895557480490) (lf 126454307012636) (lf 3825639475))) (node (node (lf 13356032135) (lf 106115221553312) (lf 3129472) (lf 128655746220096)) (node (lf 32437539397651) (lf 7584096333) (lf 3457359) (lf 16643981408)) (node (lf 129205167055019) (lf 53332555800609) (lf 102264245534736) (lf 129205167055019)) (node (lf 100617260679318) (lf 139104396091597) (lf 1335374) (lf 100617260679318))) (node (node (lf 9731956875) (lf 1679561) (lf 3350935) (lf 15435874371)) (node (lf 1319067) (lf 14564368595) (lf 3514795) (lf 133056342933606)) (node (lf 96768768688294) (lf 860261) (lf 10939990040) (lf 96768768688294)) (node (lf 136902151184537) (lf 1666395641519685682) (lf 16643981347) (lf 136902151184537))) (node (node (lf 12013707411) (lf 729161) (lf 3309861) (lf 1876046)) (node (lf 12953329817) (lf 48934106603545) (lf 3244397) (lf 12953329817)) (node (lf 132504104607889) (lf 1908841) (lf 133051108442136) (lf 132504104607889)) (node (lf 1548349) (lf 112434676557187076642734132) (lf 12214599734) (lf 1548349)))) (node (node (node (lf 873787397950750854) (lf 35738222010401) (lf 2072701) (lf 131953878499386)) (node (lf 819738705199775878) (lf 5302214727) (lf 3350935) (lf 15435874394)) (node (lf 1035923583015338118) (lf 68725987057755) (lf 3359103) (lf 1035923583015338118)) (node (lf 1499191) (lf 129758144315562) (lf 136349911810076) (lf 1499191))) (node (node (lf 2885902347) (lf 680003) (lf 8658067521) (lf 639043)) (node (lf 50031738707987) (lf 1728595) (lf 3424599) (lf 15704342629)) (node (lf 1053937981793255562) (lf 12987084341976316444704) (lf 9664315408) (lf 1053937981793255562)) (node (lf 35737953558569) (lf 1974385) (lf 1335386) (lf 35737953558569))) (node (node (lf 11745222791) (lf 1026937276964864194) (lf 3547567) (lf 16107044931)) (node (lf 1318945) (lf 14564368533) (lf 3260771) (lf 133056611369066)) (node (lf 1450033) (lf 1908965) (lf 105563317338136) (lf 1450033)) (node (lf 33539064487963) (lf 134156727894194) (lf 105564793733166) (lf 33539064487963))) (node (node (lf 117108525703317) (lf 15638012103) (lf 3440943) (lf 16241279054)) (node (lf 417827) (lf 66526426882121) (lf 3482023) (lf 417827)) (node (lf 63225878454323) (lf 66528037642281) (lf 10940022812) (lf 63225878454323)) (node (lf 68723839311931) (lf 1135043461982863588) (lf 128655075131446) (lf 68723839311931))))) (node (node (node (node (lf 548875) (lf 68723839311901) (lf 66528306077785) (lf 105565599039546)) (node (lf 47832447000599) (lf 58829979639883) (lf 3424567) (lf 827478)) (node (lf 1859747) (lf 136903762026649) (lf 3309941) (lf 1859747)) (node (lf 92487031319405306755432466) (lf 132506789404873) (lf 13087506460) (lf 92487031319405306755432466))) (node (node (lf 4764917767) (lf 11806492703664571285536) (lf 14020102025498287898684) (lf 13087801408)) (node (lf 84122774184073) (lf 6510207053) (lf 3178821) (lf 16912449626)) (node (lf 1400875) (lf 68725987057693) (lf 3506559) (lf 1400875)) (node (lf 1396146674501828630) (lf 68726792478765) (lf 12482723875) (lf 1396146674501828630))) (node (node (lf 7453250302387237781643) (lf 1859779) (lf 8657969217) (lf 1597530)) (node (lf 12550643867) (lf 63228026183699) (lf 3473755) (lf 16242221170)) (node (lf 26941189349391) (lf 106994141370980030466244642) (lf 128652524994576) (lf 26941189349391)) (node (lf 66524816023605) (lf 132506990739632) (lf 15436374118) (lf 66524816023605))) (node (node (lf 792721505079378056) (lf 47834057990151) (lf 3244315) (lf 16644595832)) (node (lf 35736342700049) (lf 12617969311018801217558) (lf 3457383) (lf 138554572243056)) (node (lf 62126769446959) (lf 1612345848116297766) (lf 10201284632) (lf 62126769446959)) (node (lf 1414162721943142426) (lf 66528306159701) (lf 102266795671606) (lf 1414162721943142426)))) (node (node (node (lf 1335431) (lf 139100906021021) (lf 13872528070710125199416) (lf 12482953274)) (node (lf 10268893331) (lf 1679437) (lf 3359035) (lf 16107044950)) (node (lf 30239724216359) (lf 1558296054712647754) (lf 3424633) (lf 30239724216359)) (node (lf 837769598262853778) (lf 1630362445917470794) (lf 10469769244) (lf 837769598262853778))) (node (node (lf 13355835527) (lf 106115490054320) (lf 139104597409980) (lf 12885688384)) (node (lf 7969822190145161576596) (lf 7584096335) (lf 3162439) (lf 15704342624)) (node (lf 58827831894059) (lf 138553297895628) (lf 10939924496) (lf 58827831894059)) (node (lf 101167352135846) (lf 139104396091627) (lf 1335363) (lf 101167352135846))) (node (node (lf 43433863553039) (lf 1646787) (lf 3195139) (lf 1876035)) (node (lf 85837127663781805736280084) (lf 6241853525) (lf 3375457) (lf 16913309820)) (node (lf 1360113478899417102) (lf 8929278099347788546210) (lf 138548129792016) (lf 1360113478899417102)) (node (lf 106115288719513) (lf 64329148424243) (lf 16107462768) (lf 106115288719513))) (node (node (lf 3422740499) (lf 109964519030918) (lf 3195173) (lf 737358)) (node (lf 10805813401) (lf 1777753) (lf 3342697) (lf 10805813401)) (node (lf 62126769446929) (lf 127558852821158) (lf 126454038577176) (lf 62126769446929)) (node (lf 103366643826842) (lf 68727597867061) (lf 12214452278) (lf 103366643826842)))) (node (node (node (lf 1597579) (lf 138551351550108) (lf 136905574121656) (lf 15369453626)) (node (lf 100615582834823) (lf 14832738507) (lf 3506491) (lf 786522)) (node (lf 56628003266567) (lf 1810525) (lf 3375485) (lf 56628003266567)) (node (lf 7852171315) (lf 130307900334251) (lf 128653330300956) (lf 7852171315))) (node (node (lf 109961364447366) (lf 1597507) (lf 8658067577) (lf 131954281152576)) (node (lf 32437539397643) (lf 6510190609) (lf 3490127) (lf 16912449632)) (node (lf 129204361715851) (lf 6510321697) (lf 105562780467216) (lf 129204361715851)) (node (lf 1515577) (lf 1080994218402152652) (lf 704547) (lf 1515577))) (node (node (lf 9731956871) (lf 1876169) (lf 3449251) (lf 15436636262)) (node (lf 1319063) (lf 14832804051) (lf 3539297) (lf 136354877866086)) (node (lf 96768768688270) (lf 893029) (lf 95667712540696) (lf 96768768688270)) (node (lf 105565532897432) (lf 1666395090623021106) (lf 16644333688) (lf 105565532897432))) (node (node (lf 12013723795) (lf 860233) (lf 3326245) (lf 15435874382)) (node (lf 106113677893785) (lf 53332287348809) (lf 3260781) (lf 106113677893785)) (node (lf 1466419) (lf 66528037642343) (lf 136349643374616) (lf 1466419)) (node (lf 35738222026805) (lf 139104933028083) (lf 12214640694) (lf 35738222026805)))) (node (node (node (lf 1105927) (lf 35738221944865) (lf 70926889558125) (lf 133053390143546)) (node (lf 1253401) (lf 5302214671) (lf 3375425) (lf 15704342618)) (node (lf 1035927981061849222) (lf 53332555816989) (lf 3383707) (lf 1035927981061849222)) (node (lf 31339772796967) (lf 129207784521898) (lf 138548935098396) (lf 31339772796967))) (node (node (lf 11476770955) (lf 811075) (lf 8658034801) (lf 1597518)) (node (lf 50031738707979) (lf 50033618231379) (lf 3490135) (lf 15705350250)) (node (lf 4094042157) (lf 1859683) (lf 9664380944) (lf 4094042157)) (node (lf 35737953558553) (lf 7584161841) (lf 786467) (lf 35737953558553))) (node (node (lf 2214731791) (lf 1630279) (lf 3383707) (lf 16107724912)) (node (lf 35736342732825) (lf 16443482325) (lf 3309923) (lf 136355146301546)) (node (lf 35737416622125) (lf 1941733) (lf 10201096216) (lf 35737416622125)) (node (lf 33539064422427) (lf 134156727763122) (lf 11677491246) (lf 33539064422427))) (node (node (lf 116558702747794) (lf 15638143177) (lf 3457327) (lf 16643981390)) (node (lf 811043) (lf 48934106505241) (lf 3359091) (lf 811043)) (node (lf 32439284424723) (lf 108807456308923179341512744) (lf 100066027552796) (lf 32439284424723)) (node (lf 68723570860085) (lf 1117027414004498644) (lf 131953610063926) (lf 68723570860085))))) (node (node (node (node (lf 9518817198302440800262) (lf 95509714830349899516968988) (lf 66528306077753) (lf 12482797626)) (node (lf 47832446984211) (lf 50033081278475) (lf 3473719) (lf 1876054)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 3342709) (lf 10773348927599370633250)) (node (lf 102816619585683) (lf 136904835915977) (lf 10469621788) (lf 102816619585683))) (node (node (lf 11208302727) (lf 11806492703664302850080) (lf 139104664527069) (lf 12885540928)) (node (lf 119307817394327) (lf 7583948877) (lf 3227973) (lf 827488)) (node (lf 32438747504683) (lf 105181121517887267174711324) (lf 3539327) (lf 32438747504683)) (node (lf 1396146674501730326) (lf 68727060930637) (lf 12483584058) (lf 1396146674501730326))) (node (node (lf 86321394720907) (lf 598083) (lf 8657838145) (lf 786499)) (node (lf 102814874558603) (lf 102158438002440724053245970) (lf 3490139) (lf 16643981413)) (node (lf 26941189316623) (lf 133606435250403) (lf 131951059927056) (lf 26941189316623)) (node (lf 66524816023593) (lf 16175169712) (lf 15704342563) (lf 66524816023593))) (node (node (lf 792721505079361672) (lf 56630151012359) (lf 3326235) (lf 16912449603)) (node (lf 53328528744465) (lf 1540279456911474710) (lf 3506535) (lf 136355683172466)) (node (lf 62125695688721) (lf 1612345848116068390) (lf 10201333784) (lf 62125695688721)) (node (lf 103916399648939) (lf 66528306159669) (lf 105565330604086) (lf 103916399648939)))) (node (node (node (lf 1597575) (lf 139101174472861) (lf 13872528070710125068344) (lf 12482986042)) (node (lf 100615582834835) (lf 7315497035) (lf 3391803) (lf 16241279062)) (node (lf 56628540153895) (lf 1558296054712647706) (lf 3449251) (lf 56628540153895)) (node (lf 1089971177395601554) (lf 1630362445917470762) (lf 10469810204) (lf 1089971177395601554))) (node (node (lf 11208417415) (lf 106115490054304) (lf 139104597278908) (lf 15369502784)) (node (lf 7969822190145161576584) (lf 6510206993) (lf 3162443) (lf 16107044960)) (node (lf 58827026554891) (lf 121510263619740) (lf 95667175669776) (lf 58827026554891)) (node (lf 101167352135830) (lf 132507057873101) (lf 1597603) (lf 101167352135830))) (node (node (lf 43433863536651) (lf 1679555) (lf 3227907) (lf 1597541)) (node (lf 6936696433977169445004) (lf 7852466261) (lf 3408225) (lf 128658296356966)) (node (lf 1360113478899384334) (lf 1876069) (lf 85772107743256) (lf 1360113478899384334)) (node (lf 136902151184567) (lf 1666395641519816786) (lf 16241279011) (lf 136902151184567))) (node (node (lf 3422773267) (lf 1646665) (lf 3227941) (lf 786510)) (node (lf 12953329821) (lf 53332287348821) (lf 3391851) (lf 12953329821)) (node (lf 132504104607919) (lf 127558852591782) (lf 128653061865496) (lf 132504104607919)) (node (lf 103366643761306) (lf 112434528969722038816768052) (lf 12214517814) (lf 103366643761306)))) (node (node (node (lf 1335443) (lf 1581121) (lf 136905573990584) (lf 126456320278586)) (node (lf 12282159251) (lf 15906480331) (lf 3522875) (lf 827482)) (node (lf 127005875298439) (lf 53332555817045) (lf 3391869) (lf 127005875298439)) (node (lf 7852204085) (lf 129758144512202) (lf 131951865233436) (lf 7852204085))) (node (node (lf 1138699) (lf 581699) (lf 8658067569) (lf 136352327729216)) (node (lf 50029725442059) (lf 7584096329) (lf 3293523) (lf 15435874405)) (node (lf 129205167022219) (lf 8657838169) (lf 9664225296) (lf 129205167022219)) (node (lf 35737953558581) (lf 1135037413930598604) (lf 1335382) (lf 35737953558581))) (node (node (lf 11745239183) (lf 1876173) (lf 3482023) (lf 15704342595)) (node (lf 1269903) (lf 16443416787) (lf 3162467) (lf 138553901154406)) (node (lf 96768768655502) (lf 958565) (lf 100065759117336) (lf 96768768655502)) (node (lf 1531963) (lf 134706483716275) (lf 16912449571) (lf 1531963))) (node (node (lf 12013756563) (lf 7047159881) (lf 3359023) (lf 15704342606)) (node (lf 319523) (lf 66526963769431) (lf 3285391) (lf 319523)) (node (lf 32439284441139) (lf 66527500754985) (lf 138548666662936) (lf 32439284441139)) (node (lf 35738222026797) (lf 136905641320661) (lf 15369420854) (lf 35738222026797)))) (node (node (node (lf 1543626759) (lf 35737953509409) (lf 68727329366077) (lf 136351925076026)) (node (lf 31338296188951) (lf 5302181903) (lf 3506497) (lf 16107044954)) (node (lf 3825541159) (lf 68725718605853) (lf 3408255) (lf 3825541159)) (node (lf 31339772796951) (lf 1941613) (lf 11678277678) (lf 31339772796951))) (node (node (lf 11476787339) (lf 1630403) (lf 8658034785) (lf 704579)) (node (lf 10404224881745549475850) (lf 63228026200147) (lf 3178841) (lf 16107044965)) (node (lf 7315365933) (lf 63229100089443) (lf 9664413712) (lf 7315365933)) (node (lf 66524816023607) (lf 13577380161132188991536) (lf 1335392) (lf 66524816023607))) (node (node (lf 6493974569610265067656) (lf 47834058006599) (lf 3162391) (lf 16241279043)) (node (lf 53328528777241) (lf 16443416725) (lf 3342691) (lf 138554169589866)) (node (lf 35737416622121) (lf 2007269) (lf 13087473688) (lf 35737416622121)) (node (lf 1414163272303001642) (lf 133605831098546) (lf 15369355310) (lf 1414163272303001642))) (node (node (lf 1237015) (lf 15638012041) (lf 3522863) (lf 16912449614)) (node (lf 1368227) (lf 66526426882073) (lf 3391859) (lf 1368227)) (node (lf 63225878470707) (lf 108807751456828358694338600) (lf 102265050841116) (lf 63225878470707)) (node (lf 68723570860061) (lf 1135041812513980628) (lf 133053121708086) (lf 68723570860061))))) (node (node (node (node (lf 1138823) (lf 106115557187741) (lf 66528305946681) (lf 13087752250)) (node (lf 47832446984199) (lf 99740291179273090748661770) (lf 3522871) (lf 15435874390)) (node (lf 1867938) (lf 119311240331416) (lf 3252619) (lf 1867938)) (node (lf 133603213631667) (lf 136905372803273) (lf 10469687324) (lf 133603213631667))) (node (node (lf 10134610055) (lf 106115557171377) (lf 139104664527037) (lf 12885606464)) (node (lf 119307280490633) (lf 6510207049) (lf 3293509) (lf 1876064)) (node (lf 58827026571307) (lf 139103053717661) (lf 83572547584016) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 110016382146554406048989228) (lf 12886237248) (lf 1396146124410372118))) (node (node (lf 112710479126669) (lf 630851) (lf 3162371) (lf 1597536)) (node (lf 12550627475) (lf 116562394103954) (lf 3244381) (lf 16644874360)) (node (lf 25841409253391) (lf 8634112179769926238370) (lf 133050571571216) (lf 25841409253391)) (node (lf 66524816023577) (lf 16175136944) (lf 15704809578) (lf 66524816023577))) (node (node (lf 1204243) (lf 98531217785703672605851654) (lf 3391773) (lf 16913031292)) (node (lf 53330676293657) (lf 1540279456911376406) (lf 3211625) (lf 138554706460786)) (node (lf 35737416605713) (lf 1612345298024710182) (lf 10201374744) (lf 35737416605713)) (node (lf 103916399648923) (lf 68727329415221) (lf 12214362166) (lf 103916399648923)))) (node (node (node (lf 1204363) (lf 138551351550138) (lf 13872528070709319761976) (lf 12483035194)) (node (lf 10268893319) (lf 761933) (lf 3440955) (lf 16643981398)) (node (lf 30239724199943) (lf 1558296054712582170) (lf 3187075) (lf 30239724199943)) (node (lf 1089973376418857106) (lf 1630362445917274154) (lf 15369207836) (lf 1089973376418857106))) (node (node (lf 13355901063) (lf 106115489988768) (lf 139104060407996) (lf 126456722931776)) (node (lf 1269787) (lf 7583948817) (lf 3440975) (lf 16241279072)) (node (lf 102816082649227) (lf 6510321753) (lf 100065222246416) (lf 102816082649227)) (node (lf 101167352037526) (lf 139104127639757) (lf 639011) (lf 101167352037526))) (node (node (lf 43433863536647) (lf 1745091) (lf 3293443) (lf 1876163)) (node (lf 8117414157133615939732) (lf 7852433429) (lf 3490145) (lf 131956831289446)) (node (lf 1360112928808026126) (lf 827491) (lf 10200834072) (lf 1360112928808026126)) (node (lf 136901614297241) (lf 1666395641519816754) (lf 16241680498) (lf 136901614297241))) (node (node (lf 5570256915) (lf 7047028807) (lf 3260709) (lf 827470)) (node (lf 10805780625) (lf 66526426882133) (lf 3457387) (lf 10805780625)) (node (lf 132503030849681) (lf 127008761233574) (lf 131951596797976) (lf 132503030849681)) (node (lf 102816283967642) (lf 112434676543674628493180980) (lf 12214550582) (lf 102816283967642)))) (node (node (node (lf 1597587) (lf 35738222010417) (lf 136904768684216) (lf 128655343566906)) (node (lf 12282159239) (lf 15906611405) (lf 3277117) (lf 1876058)) (node (lf 819750800901554310) (lf 53332555817037) (lf 3416479) (lf 819750800901554310)) (node (lf 7852236853) (lf 129758144512170) (lf 133051376877596) (lf 7852236853))) (node (node (lf 1812062219) (lf 614467) (lf 8658067553) (lf 138551351017536)) (node (lf 50031738724379) (lf 7584096273) (lf 3408215) (lf 15436914790)) (node (lf 837765199679471754) (lf 6510288929) (lf 13087408144) (lf 837765199679471754)) (node (lf 66524279136309) (lf 1135039063399366860) (lf 737315) (lf 66524279136309))) (node (node (lf 11745222795) (lf 1876181) (lf 3514795) (lf 15705071722)) (node (lf 87971266216078) (lf 16443449557) (lf 3228003) (lf 131957099724906)) (node (lf 96218677297294) (lf 1876195) (lf 102264782405656) (lf 96218677297294)) (node (lf 33539064487979) (lf 134156727894226) (lf 16912769148) (lf 33539064487979))) (node (node (lf 14161436819) (lf 14564270279) (lf 3408175) (lf 16107044942)) (node (lf 352291) (lf 53332287348761) (lf 3375473) (lf 352291)) (node (lf 63225610018867) (lf 66528037642313) (lf 10469269532) (lf 63225610018867)) (node (lf 35738222026781) (lf 139104933028053) (lf 126456051843126) (lf 35738222026781)))) (node (node (node (lf 4764852231) (lf 11806492703664571351088) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 48930482233367) (lf 43435743043599) (lf 3522881) (lf 16241279066)) (node (lf 7046832169) (lf 68725987057749) (lf 3441023) (lf 7046832169)) (node (lf 31339772698647) (lf 68727060930667) (lf 12214255651) (lf 31339772698647))) (node (node (lf 11476885643) (lf 1663171) (lf 8658034753) (lf 1597526)) (node (lf 10537361555) (lf 63228026216531) (lf 3391835) (lf 16108003440)) (node (lf 1433647) (lf 106993846205060452603936802) (lf 9664462864) (lf 1433647)) (node (lf 66524279136297) (lf 132507057856689) (lf 1335397) (lf 66524279136297))) (node (node (lf 720655664502898824) (lf 56630687899719) (lf 3211543) (lf 16241942642)) (node (lf 35736342732817) (lf 48934106587159) (lf 3408231) (lf 133057014022256)) (node (lf 62125695688745) (lf 1892455) (lf 10201186328) (lf 62125695688745)) (node (lf 1414163272303001626) (lf 2007157) (lf 131953073193006) (lf 1414163272303001626))) (node (node (lf 47830433718291) (lf 1663051) (lf 3309875) (lf 737366)) (node (lf 1400995) (lf 66526963769369) (lf 3424627) (lf 1400995)) (node (lf 63225610002451) (lf 108807751488355205353373736) (lf 105563585773596) (lf 63225610002451)) (node (lf 68723839311925) (lf 1135043461982748884) (lf 136351656640566) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5960b2816b0bb1 0x59429681630a65 0x1384286847882cb 0x11e628d849a82d7) (w 0x142a24fc459093d 0x146c23a450b8a1a 0x116c28c84308a5b 0x1bae28d85188bb3)) (q (w 0x122a265c4310996 0x1324238448b8a36 0x146e1248105094e 0xd9c376c45509c5) (w 0x1bae37585088ddf 0x165223ac47908e9 0x10c2378c69d0636 0x4ac0a546f38a46))) (q (q (w 0x4040c480188deb 0x1bde0de81a08313 0xef237cc1f9043d 0xca0afc15f06f2) (w 0xeac1e046fb804a 0x18fc2da80188dfb 0x116e22d85128c7f 0x1274267c4d1099d)) (q (w 0x12c627c84b0893b 0x120a259c4d10965 0x115c249445388a6 0x120e28b848c88af) (w 0x183a22bc4570989 0x1aca249c603088a 0x111431446ff8872 0x16e400c47018d26)))) (q (q (q (w 0x199c00c45b98c86 0x169c00c47038bae 0x191c00c45a78c46 0x169400c45bd8b7a) (w 0x147c21845a58c0e 0x181e22a847a8a3f 0x1c161ad835d0851 0x6225cc50d0971)) (q (w 0x14822f4c5e90b42 0x11ee218847b09f2 0x116423e4707829a 0x12be25c84ae88fb) (w 0x189c2f681bd0d1d 0x17b417a85fe8e13 0x145c28a470b8be2 0x18ac0de86b08e1b))) (q (q (w 0x1684083470f8be2 0x16d408345a18bea 0x175c08345b58d0a 0x128c12445d78d96) (w 0x3fc08081e88beb 0xd6c1ae842a8d0b 0x1a1634281070e23 0x1146082845108e5)) (q (w 0x7a2239c3f30829 0x1b12389c1eb007e 0x88a38ac3510816 0x31c2dc449d893a) (w 0x5b411547178192 0x1c6e1f983d88e33 0x12dc38ec517097d 0x1b541c086e2896f))))) (q (q (q (q (w 0x1c8615f830c8e3f 0x1c8e34583810d0d 0x1c9621b84330d61 0x1c9e21d84410d61) (w 0x18d2394c3b10789 0x1ac2395c62b087a 0x1cae3958445087e 0x1cb62f8843d0bfd)) (q (w 0x1cbe36882bf0d31 0x1cc60fc81f70b35 0x10c411184790a31 0x186a28cc20308f3) (w 0x62399c59703ee 0x1aaa2d8c63b0b62 0x10f43694735867a 0xd741eb47378d52))) (q (q (w 0x3f408c473986ae 0x148e26885228233 0x1cee1ac835d0825 0x23604681850359) (w 0x1a4a39ec27b078d 0x1cfe2c586b3063a 0x103c3a0c371078d 0x13fa3a2c5090e87)) (q (w 0xf402e44ff8a1a 0xe741e2403b8076 0x1761ce83c2807b 0x13ea3a3c5170901) (w 0xd6c1da445b88b6 0x13ee24d8220876b 0x11a43a4c50f088d 0x4b43a5c105000a)))) (q (q (q (w 0xf8c2064127824e 0x1d3628b84fc87c7 0x137a3a7c1590789 0xf4c1b384fd0a2e) (w 0x52c23a82228ea3 0x1124223800488eb 0x11260b683c6888f 0x11da3a9c3e107a1)) (q (w 0x123624684778a2e 0x178630e812b0bc1 0x12523aac0ed0459 0xf84210445988b2) (w 0x1d5e0888366892b 0xd2608183570691 0x183a22ac4550909 0x1d660b9817d03de))) (q (q (w 0xe5a15bc2b70ced 0x7c4216475b8756 0x1240a5475d87be 0x11de23b84fc8ebf) (w 0x13f618983df0859 0x138a277c4f909dd 0x5f40ef445588aa 0x13e6095838e89c7)) (q (w 0x1204276c51709d9 0x1d8e1ce842e8ec3 0x11640ee476583e2 0x1da61c183c08ecf) (w 0x10ba3b5c159078d 0xf7c20642db85b6 0x12b628784ac8edb 0x15123b7c371081d)))))) (q (q (q (q (q (w 0x5960b285df02c2 0x13822efc39f0845 0x1d1c25f44e18a1a 0x14360b981b0897f) (w 0x7ba3a3c2fd0819 0x11540d2477182e6 0x13bc1c7445586ca 0x15742a880188ee7)) (q (w 0x1dd60ac82308aa3 0x92400287490945 0x1d2619d83d88947 0xd1a3bbc18703dd) (w 0x111431b434786ae 0x127419c4779886e 0x10c4375840c893b 0xce23bdc3e10dd7))) (q (q (w 0x1c7428e477d8996 0x1e06218830b0eff 0x68a3c1c4370632 0xafc0be830d097e) (w 0xa0414284a2897f 0x10e410182208f0b 0xdc41ef84088f0f 0x17bc15f85ec8f13)) (q (w 0x1e36079822c8f17 0x1e3e16082bb0945 0x103c3c8c1590e81 0x1e5618c830e8f27) (w 0x1443cbc0ef01ad 0x10c429184ba8f33 0x1e6e13082e70a47 0x145c3cec51d0861)))) (q (q (q (w 0x1e8620f879f8a2a 0x1e323d1c3190ef9 0x145c28e47a5840e 0x12a412445158a2a) (w 0xc3a28ec2a30953 0x167408347a78666 0x134425d459d8bba 0x10c428a84228977)) (q (w 0x177609a81888a2b 0x78c3d4c4590a49 0x127c3c347ab8862 0x128424344d389a6) (w 0x10c40d18525090f 0x1eb6073877c8943 0x77a3d7c1cf0829 0x129412447b183fa))) (q (q (w 0xdac018826a894b 0xfcc21447b386d2 0x1ed61ef84208853 0xf5a124c4a70491) (w 0x148421844a787fe 0x131626884c48a43 0xce2268c7a90861 0x10414444d389a6)) (q (w 0x77a3d4c397072a 0x1dfc18644d189a2 0xe041e0477f8862 0x6b401681aa8f6f) (w 0xd2612183488f73 0xd1a038c07100f5 0x4040c7407b8206 0x45e07e8116831f))))) (q (q (q (q (w 0xfea163c241058d 0xd741fe434786ba 0xd2e081834a87f7 0x9aa134c23d04d1) (w 0x4040c6426b847a 0x4de07f8136831b 0xa2209cc0ff0271 0x3f408d4289847e)) (q (w 0xfe61ae83f88237 0xffa0c5c1010315 0xd6c1d943fd86ba 0xede1ad83b68767) (w 0xdea0b2c21502c9 0xd541f7437b86a2 0xa1e11b828687df 0xdfa1bec35106f9))) (q (q (w 0xd541f8437f86a2 0xfb61aa83ec87e3 0xea20c1c0f90305 0xd4c1d343a986a6) (w 0xb1611c82c486a7 0xd02133c23504cd 0x3ec19f434181f6 0xd0e07d8342867f)) (q (w 0x41a0afc43b02bd 0x3dc09343a781fe 0xffe11b8784824f 0x1e3a21dc4450939) (w 0x10e428c449d8472 0x113e22780048a33 0x12225c44b0009 0x11a40824005889a)))) (q (q (q (w 0x11a62358104889b 0x412235c46d0209 0x11c4082446d88de 0x10c62928430820b) (w 0x1352233c51708cd 0x143c255446f8a1e 0x1176287845c88e3 0x11a2225c5110895)) (q (w 0x141c26b44698a22 0x1628380048957 0x1292235c50708d5 0x13d426c44a58a0e) (w 0x135e27a84f289ab 0x12d2236c4f508d9 0x132422744b58992 0x9262648248889f))) (q (q (w 0x62232c49908c9 0x40c00c40fd81fa 0x3fe07f80188207 0x62080c1010031) (w 0x16fc00c44998b56 0x13662e180188993 0x62279c5cf0031 0x15e400c44f58b96)) (q (w 0x143e2e980188a0f 0x62288c5c70031 0x2c08340198a56 0x4600881068017) (w 0x41a00ac015020d 0x8ec1a041078b5a 0xcfe11d833e8683 0xd021a1c23b0685))))))) (q (q (q (q (q (q (w 0xd3c19f4341869e 0xd0e1a78342867f 0xd2a03dc24300f5 0x90c081434b86ae) (w 0x126611984988207 0x41a264c64d0991 0x194c26c41078c9e 0x13ce32f84f289b3)) (q (w 0x141a27ac65b09e9 0x198c28745078b06 0x144632b85108a1f 0x1be200cc5370031) (w 0x82434245178872 0x14ae21b87a28a4b 0x1ec229bc077058d 0x2c0804579816e))) (q (q (w 0x7dc11045838022 0x16b614187808b57 0x7ba01fc03f0271 0x176424d45bf8272) (w 0x11fe227847e8b87 0xf72257c4af0541 0xf0216ac3d905aa 0x30c0f543b5876a)) (q (w 0x172e10084508b8f 0xe2a1bbc3770a35 0x170c11245cf8676 0x193615c83da8ba7) (w 0x1082327c7890781 0xb0c1ff46538e1a 0x196e2e187868587 0x1e7232fc03d0845)))) (q (q (q (w 0xf2c18646638ca6 0xb9237cc4210af2 0x9741ff47858106 0x13a612484e88f0f) (w 0x1e2623484e706f5 0x1be618e80b70df1 0x10ea2e7c39d0b9d 0xca412c478f81c2)) (q (w 0x1ec621787a3864e 0xb121a9c4f106a5 0xb163c1879500de 0x98c173801d0541) (w 0x103c0ca83ee803b 0xa9c12443ef8812 0x1294263832489e3 0x12961068754864b))) (q (q (w 0x1282263c45109d5 0x9e41b544eb82e6 0x7dc3c7427986de 0x1e3e0c681ee8eab) (w 0x31609a80c503d9 0xb823ddc1f908f1 0x101c21047bd84c2 0xfe01f81ea880f)) (q (w 0xffa1dbc3b70729 0xe0c1a447bf84c6 0x1ea61d586fd0f52 0x8823e0c1870355) (w 0x14123aec6eb0eba 0xc408b450588a2 0x6c2018c36b06d2 0x25c08a87c3831e))))) (q (q (q (q (w 0x1f1e17584148f8b 0x1f26110877d0366 0x9de1b482770f65 0x1f2e182830304b1) (w 0x105a3e6c1d10459 0x7e411147cf83a2 0x7b403a818c8fa3 0x13fc1e647d383d2)) (q (w 0x6140d847d58a3e 0x1f6619d83968faf 0x35a15ec2bd0585 0x1f6e03e82c3815e) (w 0x148c3eec2bf0f79 0xf5c29b83d88a47 0x1be60fe86f88a6f 0x1d2a3efc3df0825))) (q (q (w 0xe0408c47e18402 0xf4c0c983f08fc7 0xbdc3c24193879a 0x105c0e7803087e3) (w 0xb8401182668f0b 0x4341b1426785ca 0x140c1f6410d86ea 0x14141f643758492)) (q (w 0x1f9604881ac8a0b 0x1db23f3c3810f09 0xd041c8476d8366 0x103c1dd82248fd3) (w 0x147c2ec850b0936 0x142e15f82e48777 0x7823f5c2bf05c1 0x11640f0445788ae)))) (q (q (q (w 0x12fe04184be8fdb 0x1fbe20982d707f5 0x6ac0d78095031d 0x1fc605b830c812b) (w 0x52a3f9c2ab0bd5 0xaac2fd47f58246 0x80c191843a8fef 0x1fe609881ee8877)) (q (w 0x145a3fdc3450735 0x7fc11045178b86 0x65421047fd8386 0x11323ffc1ff0442) (w 0x1d52400c15b02ba 0x57408247558636 0xf841e6480382b6 0x201e0b68150900b))) (q (q (w 0xb4616b82d107ad 0x12be13084af0fb9 0xe6c1cb82950511 0x7b403a81e89013) (w 0x203603681269017 0x52a407c10902ad 0x1cc080481188fa 0x20560c583dc9027)) (q (w 0x1e3a157c2af0a7d 0x3f40ab412f825e 0x45c1b7478f81fe 0x205e0738562822f) (w 0x88a40cc48d03c1 0xe6a06fc1f701be 0x44426c481b826e 0x207e14b832c903b)))))) (q (q (q (q (q (w 0x1dc2410c17d07a1 0x1cec36347718246 0xf7c17584109047 0x209e3a683d0904b) (w 0x682414c47d0291 0xd3c3a5482b82fa 0x5040ee474b8476 0x137a417c1a1105b)) (q (w 0x3c04c483189da 0x1d8c1c74833800e 0x1d7e091875e906b 0x7ee0ba81fb03b9) (w 0x20de045808f0b71 0x20e616883f30a6d 0x20e420883590b05 0xf641eb824100ee))) (q (q (w 0xa541cd483987e6 0xb4429b4295872e 0x11ee23d814e85a3 0x19c2383c1110e0d) (w 0x1dc2c1483b8556 0x10441ac824107b2 0x10c2168c3d705a2 0x20f60fc87678ece)) (q (w 0x1b0c008800b09e5 0x4400585a4907f 0xf142fd48418c26 0x3fc07e81509087) (w 0x211608380110016 0x211e33882ab0d7d 0x1824424c2ad0a61 0x210600a88409097)))) (q (q (q (w 0x21361ae82570a6d 0x2112427c0c903d9 0x542d34845802a 0x169e316800b0022) (w 0xff61ec82d507f9 0x14cc31582ad0c49 0x14ca429c0ef10a3 0x9e41354855855a)) (q (w 0xae1b7802b04d7 0x215e31782610c4d 0xdba42ac8550c49 0xb4c163485984b6) (w 0xd1a169c42d07b6 0xab430442db85b6 0xfe21edc5310c1e 0xab415b42db85b6))) (q (q (w 0xc6418d859a856f 0x216e07e81b087f3 0x21762ca82ab0b09 0x217e33582ab0d39) (w 0xf0a430c31b0af5 0x16408d48638756 0x151202cc15302a2 0xab429e41518556)) (q (w 0x157a433c66b10cb 0xc8c35148698556 0x10aa435c3f90b12 0xa0424e486d87e6) (w 0xa5c1d9486f850a 0x31c04580d6852f 0xece0988808818f 0x1ab2326c3df0c99))))) (q (q (q (q (w 0x14ea157c66d055e 0x14e2438c669055a 0x54615782b702a2 0x10b2157c86b0e7d) (w 0xf0a14bc42b052e 0xa0c18742b78702 0x21ce095838c8e7f 0x1ba243ac313085d)) (q (w 0x1c9639286b3087a 0x1bfe3bc86ff0c55 0x39c22281bb0ba5 0xcf437785208ef3) (w 0xbd417e85648ddf 0x15cc17b86b090ef 0xbfc2b0487790ee 0x21e643b868f0d02))) (q (q (w 0x2c00880150a21 0xcbc185487b8d76 0xd64183841090fb 0x81c116430784ae) (w 0x864329487f83a2 0xc64295879d0dd6 0x22061d7842e8ca7 0x220e045808f0bd1)) (q (w 0x16821a5c2430695 0x3cc43f48858396 0x21fe048888281e7 0x160a3e8c4390fa1) (w 0x10cc24a4583802a 0x177e21a85de892b 0x1d2a3fec4330ff9 0x1ce4253474b81f6)))) (q (q (q (w 0x1ce600487c4894f 0x10ea1bac35506e9 0x10cc3bd443b81c2 0x92e12587a88ef7) (w 0x1eb23d4c4390ffd 0x10414447ad888a 0x160a3e2c395072e 0x3c0974583820e)) (q (w 0x92e128824a825f 0x20f2128c4390f75 0x7dc23c47bb8872 0x20f630988408fff) (w 0xd8a420c3ab0bf5 0x21142ce4883867a 0x152a443c3c706b2 0x1612444c67d055a))) (q (q (w 0x2236294888b855a 0x12ba447c26106c9 0xd6c3e244af8506 0x19a23e2c35704aa) (w 0xd6c1e14891857e 0x98436a489386b2 0x3742bf48958cfa 0x225e156867a8aff)) (q (w 0xe5c1ca8041026d 0x89e113842a8083 0x1b921bec4c706f9 0x1e3a263c6d106e6) (w 0x1e3e0058011002a 0x542874899820e 0x1b1c44dc00b0022 0x9ae135836e913b)))))))) (q (q (q (q (q (q (q (w 0xdbe349850b0d01 0x227e34683e10d21 0xca450c2830721 0x4fc443403384fa) (w 0x228e0c383fc84fb 0x1b2a1e6c2bf0799 0x229636386c307c2 0x143c38183e1107d)) (q (w 0x22940058011002a 0x4400a81028a1f 0xf42452c3570016 0x9341db445b88b6) (w 0x54a126c243047e 0xb40d643b782de 0x10aa3e0c1870f82 0xa9425442db85b6))) (q (q (w 0xa401381ae854b 0xfee0c383fa804f 0x1252453c70d0929 0x1082219c4330f3e) (w 0xe7428a464d8c9a 0x5f40d1479f878a 0x1bcc25982a09153 0x4400a85509157)) (q (w 0x22b62b4800b0ad2 0x16c2457c8a507f9 0x19c400a80110016 0xd8c41888729163) (w 0x5ac0a648318222 0x10ac1df841282d7 0x6ac2d048b38456 0x22de1c08030916b)))) (q (q (q (w 0x4441e784770291 0x5f445b84d9067a 0x22940ac88b50332 0x1674095810701fa) (w 0x1d6c43d81e90b4a 0x44005883f01fe 0x22942c18107002a 0x22cc1ef835d07e6)) (q (w 0x1f7a115c22b0e32 0x13fc1b183cf06e2 0x123c19e81110dda 0x22dc0ee84d90922) (w 0x5f40cc813f0256 0x123e403859c88ef 0x7c43ad887b08ee 0x20fc07f8209107a))) (q (q (w 0x3f445285830e36 0x208c00a80110016 0x22d411581070802 0x160c00a800b01fa) (w 0x41c20088230022 0xd641ad83c08457 0x11de1f984128783 0x185430684af0c15)) (q (w 0x20f2257c6170c36 0x21140f4859d1062 0x41c07f839d0452 0xefc1b881cd0b42) (w 0x13cc1c084d9067a 0x1c6c00880150016 0x21ec452835b0b06 0x682114c22b0756))))) (q (q (q (q (w 0x182e08888730ec2 0x82441e888702fa 0x7342d0839d0366 0xe0426c833d077e) (w 0x4400a800b09e6 0x22941ad85830e36 0x1c6611583ab10f6 0x1c641df8229045d)) (q (w 0x3fc07e848e8453 0x5408380110016 0xcf430543bf86b6 0x8240f4448f82fa) (w 0x1364247883d0c17 0x8a41df813f0062 0x21ec38d84f301fe 0x442c180150016))) (q (q (w 0xeac2d088a5020e 0x7340d9835b073a 0xb2427442298456 0x9bc08f837f051a) (w 0xd9c1c883d3079e 0x4ac247814906c6 0x13bc3768607067a 0x684240874d090a)) (q (w 0x21ea146c11102fa 0x20f4164c28d0eb6 0x136438d883f0c16 0x40407f84c90932) (w 0x16840d984010772 0x8ac08388a5039a 0x1c6c164883e8203 0xee40ea818b026e)))) (q (q (q (w 0x7342d081b30802 0x4de09f822b114a 0x184c164c2090855 0xd3432586b7026e) (w 0x8a4080800b06ba 0x21ec11388628203 0x62c38d883f051a 0x192c35b82c9107a)) (q (w 0x441ae834d06b2 0x6cc20083b90202 0x22940e685a10452 0x94c18341018456) (w 0x40400a835d03a2 0x73409f88b70456 0x9f2080c22b114a 0x89e2ce813782da))) (q (q (w 0x44422a41018202 0x10f417f877c8453 0x5400585bc8457 0x4400c427d8022) (w 0x9f6353827c8033 0x20fa164c1111055 0x20a42184307802a 0x17fc08886d28773)) (q (w 0xa3e14784a2877f 0xcaa0bdc17b034d 0xcae06780cd008e 0x3ac31580df0b15) (w 0xafc41040df81e2 0x12061ef87c688ab 0x12161ae83590821 0x174a247c4390a2d)))))) (q (q (q (q (q (w 0x93c2534499837a 0xeda127c2430482 0x115c18743b780aa 0x128e04780d688af) (w 0x177a253c1ff0b95 0x126c0fc87d10666 0xc7c25444c98a26 0xa4420f431f8642)) (q (w 0x107e13984088643 0xe32100c20106f9 0x101c3be437d89de 0xc7c203c5d90a26) (w 0x1ff411082a708a2 0x176420384fa89d3 0x176424d84e8880f 0x13ee1c0841289d3))) (q (q (w 0xd4a1d6c3ad0789 0x1fb4218435388d6 0x1761b8805c88d7 0x35a28bc39d0f6d) (w 0xb1a045c08b017e 0x1932163c3dd05aa 0xc642ec87830a26 0x9c4167837487bb)) (q (w 0x108c06584210522 0x1a02065c3230672 0xe0c1e3429190e2 0x32e3d480ca859f) (w 0x1fc21bac39d10e9 0x1240a945cb8636 0x174e03e80d682a7 0x1042305c3f30859)))) (q (q (q (w 0xe1c39e83c5084a 0x9460b182508823 0x1096218849f0f91 0x11f4247819b0291) (w 0x184e3dd84390862 0x6fe0df810b0341 0x177c39188a50061 0x4ac3b3464b8d0e)) (q (w 0x174e02485d28c9b 0xada35bc14d034e 0xeac1e242b7873a 0x1cf61d882588e33) (w 0x12923b0c3451071 0x4940a447678366 0x1de03b818a8f77 0x81405980b1089d))) (q (q (w 0x2c6082846d092e 0x35c3cc80530c7d 0x62e1a2826a8167 0x141621087a90a09) (w 0x144c22287b50849 0x12416147a98bb2 0x1ed619e83d28587 0x11dc305827b0f45)) (q (w 0x56438c427b88e6 0x2bc28681e288ef 0x524024810901ae 0x1ec20f1c12b0dea) (w 0x11640f1450d8ed2 0x13b41c841e388fa 0x1ec619e87698f3a 0x1bd23e3c28309f1))))) (q (q (q (q (w 0x166a3e4c12b1032 0x15ea3e8c59707c2 0xe8424e47df837a 0x1fb617a88968743) (w 0x36415786ff0efa 0x60e23f81828ffb 0x6d40dc81670209 0xdb223fc2210446)) (q (w 0x3ac3fe480784b6 0x14a415784d28ffb 0x134e2a580d901d6 0x14cc37f852f037a) (w 0xd14163481985ea 0x133445385469043 0x6b41018339030e 0x3ac0698529055e))) (q (q (w 0x152429982f51032 0x1bfc06c87fd0a96 0x152e15688b0899b 0x54005801110b5) (w 0xce23fec583020e 0xbd426947ed8fda 0x6cc2a585490a66 0x7aa266c6ff099a)) (q (w 0xf437044d38426 0x152e22788028a67 0x206613086ef0db5 0x196a266c0ef0999) (w 0x125232dc62b0e1e 0x1abc1f082bf08b6 0x196c2698173030e 0x80c06882af0d26)))) (q (q (q (w 0x1bfc06c80eb0b16 0x133435986b10c56 0x3e4036818288b7 0x125640884308307) (w 0xbb418f83210951 0x5a4112431f85e6 0x129c23f43218372 0xacc19084a90492)) (q (w 0x14ac24d82f305da 0xafc3bf42b38bb2 0x11fe13087568643 0xaac175871f082d) (w 0xaac38f44cd8672 0x133c24f80ca89a7 0x1bcc21884670e1a 0x7b2065c2030f3a))) (q (q (w 0x1052098c1310426 0xc8c2c442138f96 0x3bc444446787f2 0x80c077888c8cb7) (w 0x36423387a88e1b 0x53a233c70d0dfe 0x119c32d470d8072 0x2152233c45b01d6)) (q (w 0xf42233c46701de 0x12ec27f82e50902 0x1284379851f0366 0x196e0b084788903) (w 0x144c0b481670a09 0x11e415d82bf0936 0x1aaa0b3c5ad0bb2 0x196c2ce81670262))))))) (q (q (q (q (q (q (w 0x162c15786930406 0x36407580d10cda 0x18ac22d84010dfe 0x14fc35985bb0d4a) (w 0xdaa098c0ef08ce 0x15220b3c4fb07aa 0x5a63f6833905ea 0x4c20b3c38102cd)) (q (w 0xc64331413181e2 0xf56155867c8407 0xb5c1fd445b8dc6 0xb5e1c084fb082e) (w 0x21b21fdc1230929 0x1c6a233c60b103e 0xec42174495914a 0xfdc1c387a304b2))) (q (q (w 0x7b21d8c415082e 0xeac36d43fb87f6 0x4e440545058dc2 0x1bba331c18d001e) (w 0x1d5e088870f84c2 0x1f2a3bfc03f03d1 0xc1a3f6c415020e 0xe9c1cb48118d86)) (q (w 0xd6c2c1481f914a 0xc4c21288549053 0xfcc436842903e2 0x20c632d853c8853) (w 0x7c432d85410b05 0x3c2ce81391016 0x1c442c14139831a 0x79445283969017)))) (q (q (q (w 0x20a421481391016 0x12c23a413990aa 0x19ac29e81e582c2 0x10a632d8538872f) (w 0x150c18d82bf0b59 0x11d632d85290a8e 0x11e40ac871902c9 0xe5c21484750a87)) (q (w 0x48c24a88550b3a 0x4e40f581ef03e2 0x344075813101b2 0x7c432d413981de) (w 0xe5e1f988290856 0x11f4112819f0299 0xafc2408431093e 0x1a4c0b983970d5e))) (q (q (w 0x67e02581610be2 0x7bc0f8812303c9 0x19b429f819f03d6 0x34407781390c56) (w 0x3462ce813101b2 0x3bc13e844510a9 0xc6c44640d181a2 0x58424c413982d2)) (q (w 0x17ac33d853902d3 0x4e62658138833f 0x16740cfc19f10ca 0x14fa0f2c8550e56) (w 0x18ac35885f102d2 0x36407580ef03ca 0x346068872b0b3a 0x1df20f2c2ab0dc1))))) (q (q (q (q (w 0x6aa1cbc6eb09fa 0x10a6005801101fa 0x7aa23ac4751061 0x151e38884958b06) (w 0x95412b832d0e09 0x34c405c7fd04af 0x346068813101d6 0x13cc26c870f0a21)) (q (w 0x1b9440c86d28263 0x3bc06882908a23 0xa4614d879481a3 0x160c387c3a703dd) (w 0x20c612488029033 0x8e432085ad0ca9 0x21161518248907f 0xc3c185806f088d))) (q (q (w 0xa6e027804d0536 0x14c430f82b30c19 0x183c2d186050c22 0x1ea444442b38bc6) (w 0x36407582af0e62 0x14fc0fc865a8e63 0x1bfc15987310d66 0x222a159c5b501b2)) (q (w 0x1bfe0b0847903ee 0x10942a183f308e9 0x14f429c81f70636 0x3ac2ce86ff0a52) (w 0x16d415983db01b2 0x37a23ac0d10b3a 0x11d429f81610b86 0x37e068859d07b6)))) (q (q (q (w 0x984088816b06c9 0x1bf43db83710d52 0x2dc3e486ab0756 0x12c0b081f70d26) (w 0x17c429f86ad0b16 0x111422180eb0cda 0x167415980df0926 0x147206fc0d10b6a)) (q (w 0x3bc06f416b85da 0x14fc0b486b081bf 0x5a606c80eb033e 0x5842bd87550bdd) (w 0x178c297870b01d6 0x16d42ce81690be2 0x3bc06f872b01a2 0x212a06fc0ef10a2))) (q (q (w 0x14da0b4c0ef01a2 0xfcc13d83030486 0x1eaa0cfc73b08e6 0x1f8c43142b38256) (w 0x21b41d5859287b7 0x11d60f881f70e66 0x161228ec1f71119 0x14f2297c66b016e)) (q (w 0x14bc0258529016e 0x14b4245814d03be 0x88e28e82230936 0x14f40fb80b709a1) (w 0x5cc11181610a52 0x34c0d781ad0212 0x5a40e780d901d6 0x5a6077859d01be)))))) (q (q (q (q (q (w 0x12c0a6848d03bd 0x4240b981df82c2 0x6b429f81f7016e 0x19b42c58693035e) (w 0x183c07580d301de 0x3442ce81cf02d2 0xbd43aa416981be 0x122e10b83968447)) (q (w 0x12361aa83510811 0x19ac29c81610ea9 0xbd407580ef0b0a 0x212228ec67b0c12) (w 0x14f2296c51d01de 0xab42a485290446 0x5a4296851d01d6 0x3bc068859d0b6a))) (q (q (w 0x3ac09c853c8447 0x88c0b080ef01b2 0x4e60b485b50b3a 0x162c29f81f70cb5) (w 0x4e430780eb01de 0x4e6068859d01b2 0x1ee405287e3082d 0x2960e781ad0356)) (q (w 0x14fc05b810903bd 0x7dc3368701035e 0x3ac2c580d301de 0x73c35680a502e6) (w 0x1cac24984450886 0x37c068859d0272 0xc5412440a590a6 0x1c4c08140d1862e)))) (q (q (q (w 0x34e0c387c1058e 0x37e36680c509b1 0xe5a075c123029d 0x1fd40f640ef8366) (w 0x90c11e83688273 0x6ae1d5881e82d3 0x77e239830308cd 0x1c2111c187115d)) (q (w 0x1c605680a905b2 0x62054c2f50ef5 0x1c200cc00b002a 0x24c3dc81af004a) (w 0x4445b84d880e3 0x24e0058015114a 0x90c11f839b0cad 0x9641c38416815b))) (q (q (w 0x207409842ad8f96 0x206c40a81170bd2 0x8f40098017047e 0x1674121800d0482) (w 0x4400580fc801b 0x4e39d8473012a 0x77200bc5830851 0x6b40b98105024a)) (q (w 0x2560d981c3038a 0x58c35e86590a95 0x1b7c4528838820b 0xb3c39e850c822f) (w 0x111418c8406847b 0x9063b086ce847f 0x4e60f8821b0271 0xafc1e884fd0619))))) (q (q (q (q (w 0xb66092814a8487 0x49a1b4c33b10b1 0xe1e0dc81b5010a 0xee40b981a1034e) (w 0x1a6403d8111058e 0x121c32086950cfe 0x32a03dc69b0862 0x30c435858901c2)) (q (w 0x1a8c3208445015e 0xaac0b3869c8197 0x17740d9810900f6 0x23c0b981a3034e) (w 0x35c0f581ed00fa 0x111421884870196 0x31c3218401009e 0x35a03dc3c90092))) (q (q (w 0x32e06180c5106e 0x59e1c082770fcd 0xaac34e87570d32 0x190c33f869b0696) (w 0x38428c41a38d3e 0x32c214c589080f 0x17bc351807b0346 0x19ac02484450c1a)) (q (w 0x7ac03e84ea80f7 0x1624065c0c301ae 0x1a840de82f50876 0x19fc30685ef0d46) (w 0x1f8410f41a3888a 0x128424f83eb010a 0x10ee0de84310dd6 0x1ee024807b0345)))) (q (q (q (w 0x48c0f680c30851 0x1a8c218847d0296 0x167403d84450c1a 0x21c1c3407b814a) (w 0x7a40b981a70342 0x10c424383b90246 0xef40ff82008347 0x13dc1cf85df056a)) (q (w 0x80622285d90a26 0x31406b808f0b61 0xe321c3c0c70186 0xe041b5833b0a2e) (w 0x42c33982010cee 0x68c08481470222 0x111429084ef0802 0x80633785af0c72))) (q (q (w 0x8042c283870ce9 0x164a100c4070092 0xd3c0f681a30186 0x9841dc83670246) (w 0xe1e29086ed0222 0x1600284630179 0x35c04780111025 0x164c35d80c303d6)) (q (w 0x12ac3f4438d8cae 0x2f40f684630246 0x1e5415f82c1015e 0xe1c1c682830b5a) (w 0x1bcc2628319107e 0x101c222852109de 0xa540648288870f 0x48c19d81ed0736))))))))) (q (q (q (q (q (q (q (q (w 0x44413083b906ce 0x37a14ac5210dda 0x31c2c880c30946 0x40c084826a81bf) (w 0x35c0b9808f0d6e 0x31c06180c503d6 0x4d404785068207 0xa4405781ed01ae)) (q (w 0xe2414a80df0206 0x101c100804d070e 0x10c4262847d090e 0x12406384450de6) (w 0x1bc00242018632 0x101c2d684c50f2a 0xa0c18c84450de6 0x16cc31e868900df))) (q (q (w 0x23c31f43878cd2 0x2ce06180c50166 0xe1c05984070b0d 0x134027804b0a76) (w 0x12406382010cd2 0xcec269836a8403 0x51c08883910daa 0x1b2414181a30212)) (q (w 0x111429084ef0cca 0x8940d984cc828f 0x40c435859b01c2 0x51c36e82950daa) (w 0x133c24f847d090e 0x1a4433e86f30862 0x51e02484450402 0x17ac2f3859f00dd)))) (q (q (q (w 0x21fc06b42018c02 0x15ea062c0c3018a 0x8042fc80c5080e 0x17ac300804d009e) (w 0x17a0a3c049028e 0x169402280cd0146 0x22c05780d7011e 0x14c4262857d0522)) (q (w 0x187c02586f3080e 0x167422281470c12 0x17e024807b014a 0x19ec2c281bd0195) (w 0x6f403786da8147 0x1f435b84a101ea 0x11f40f580d702e6 0xc6441f8431090e))) (q (q (w 0x33622284070146 0x1e540a3c2830b25 0x131406680af0186 0x111420380a30de6) (w 0x23c12785dc819b 0x7ac0f680d70fa2 0xa4417a80af0ca6 0xa5406f81030b32)) (q (w 0x13402780cd0712 0x11f437984c50146 0x101c2228431090e 0x1bc2fc42018092) (w 0x15ec026804f018a 0x1242cf85e70bd6 0x2cc29d4295880e 0x13c0258587019a))))) (q (q (q (q (w 0xa540518201009a 0x1240638445080e 0x384065859a8097 0x1ba430081bd0932) (w 0x12e02484450096 0xa440c181bf0875 0x1dec262848707d6 0x6f437984310ca6)) (q (w 0x1874026804f05ea 0x184430485e30c3e 0x12c2da85a30c0a 0x2942ce844500be) (w 0x23c381404b80f6 0x31c0f680d7026a 0x1e540a3858480bf 0x48c0f680af0186))) (q (q (w 0x101c262847d0296 0x23e22286f30862 0xafc13f87fb0b2d 0x7b4057830d0f2a) (w 0x52c08181230b0e 0x131423e848701be 0xc643798431080e 0x23c1c484450e0e)) (q (w 0x2ce06a83fa8147 0x15ea051c4450146 0x2cc203808f018a 0x2942ce84450146) (w 0x201a047c04b00f6 0x12cc15582a10e3e 0x1c1c37981090daa 0x1b2422282830346)))) (q (q (q (w 0x1b2c00540a38cca 0x31c02f80c90e06 0x180433e80a30dba 0x17e22280b30d22) (w 0x87c2cd80c30271 0x126424f847d01c2 0x1ba40de84450862 0x1674047860100be)) (q (w 0x17e025807b014a 0x186a047c12d00dd 0xc3413f82bf0ff6 0x186a051c3190f2a) (w 0xbd43fd861d0902 0x1b43c182e504fe 0xe400282c1010a 0x43c04786170146))) (q (q (w 0x11f40a5814d0246 0x1bcc21884bb098a 0x18243838615080e 0x168c30285e30c3e) (w 0x1ec025805f0b6a 0xb4a025c59d088a 0x20a40f4405f9052 0x1ee43688390726)) (q (w 0xfcc05280c700bd 0x20a40f5405f90da 0x17e436805f01aa 0xc44057866303d5) (w 0x28e366872f0506 0x2202059c711074d 0x31618287cb0f46 0x1a1a059c0b30fa5)))))) (q (q (q (q (q (w 0x218418740c785ea 0x20f2065c0af0186 0x18fa025c04b0d0a 0x1c438b84f30e42) (w 0x2bc06180c910d6 0xee4262812303da 0x34c0d781090de6 0x73c04684450122)) (q (w 0x7b43af80d6819b 0x161c203869081a7 0xff41ab87fc81bf 0x1c842cb4103830e) (w 0xbd4374412d8b12 0x4b407084070efa 0x30c43586f3098a 0x34a096c445015e))) (q (q (w 0x34e048843108fa 0x34c061812d01bd 0x3340488103088a 0x33438887fc819b) (w 0x336052859d0122 0x11f4047804f0299 0x34e22284310772 0x20f206fc0370295)) (q (w 0x1e52025c04b019a 0x11f4047806f01be 0x1bcc218810f098a 0x1be141844501a6) (w 0xee41b181230fb1 0x23e29086ed0222 0x33618782bd0619 0x444130874106c9)))) (q (q (q (w 0x37e2ec874481a7 0x43e0de810385ea 0x86c253831f0ef9 0xcec1eb83df0406) (w 0x2bc0f681230722 0x144c27786df0f2a 0x148415c82bf098a 0xa0c2d686f30bb2)) (q (w 0x172435e86590632 0x1b5c34586770d3a 0x5740b184450dc6 0x4e6088888e825b) (w 0x1dac1b881478126 0x56429086ed1126 0x12520c1c8b1088a 0x17bc2fc82830196))) (q (q (w 0x56444988b10306 0x32e22286f3098a 0xd94091829d029d 0x1c8c057811103da) (w 0xa0c3b5830f06e2 0x17b434486910632 0x1bb4065867f0cd2 0x10c429084c508fa)) (q (w 0x4b40b184450de6 0x13bc18988348197 0xa0c15f85210b5a 0x1a2c33b869d0dbe) (w 0x22dc34c41878dae 0xd2c34d869f0eae 0xe3c15b80a28347 0x13140d1828301a6))))) (q (q (q (q (w 0x148427786ed0de6 0x22dc3d886868147 0x68e33f868d0506 0x1e2c1c783750b59) (w 0x28c2f785fd0506 0x21ec0d1852109de 0xd2c09181871162 0x1114065805f0fa6)) (q (w 0x17e2ce816302b2 0x34c051c3810c29 0x182429086ed0ed6 0x17c2da85e30c32) (w 0x12c0b18159088a 0xbd43c9405f8b3a 0x19ec0c3c1bd0197 0x176428486690bd6))) (q (q (w 0x61c36d41a3888a 0x7a622285d90a12 0x176428481870d41 0x129c1014187888a) (w 0xf5c100c4dd07be 0xcec07d834f0682 0x2bc0f681230722 0x13143c187950572)) (q (w 0x111429084ef0de6 0x173c3d942918792 0xb3c20783710786 0x1ba436a81bd05ea) (w 0x61c14180d30522 0x14240ae8159049e 0x148427786ed0bb2 0xbd42074295888a)))) (q (q (q (w 0x1e0a14ec445037a 0x1ba43728283057e 0xf1c1b8829d0d42 0x14240ac81e9052a) (w 0x4b40d184450bb2 0x1dac10e876e83d3 0x1c2c2ff852b052b 0x176428485ef0c02)) (q (w 0x44414842b7888a 0x102c0b9889f0dee 0x1dac057837103d6 0x1a3c38482830f2a) (w 0x7a433f86890d22 0x121c28481a3056e 0x1bcc21885d9098a 0x4b6096815d088a))) (q (q (w 0xbd420683df052d 0x17ec370868b037a 0x7a622285d90a12 0x2274087c445021d) (w 0xa9c06888028523 0x37c10e81c30efa 0x17bc2f5870b0bfe 0x5642f9859f0bce)) (q (w 0xda434340d1888a 0x51408883910542 0x5cc37b81090282 0x1a2434782830efe) (w 0x344148867f0cd2 0x12cc24384ef03d2 0x111437984310a42 0x1674096816302b2))))))) (q (q (q (q (q (q (w 0x14243c8829c825b 0x178c30c861d0bb2 0x111402f812d0b6a 0x17e2ce804b02c6) (w 0x9640ff828b06a5 0xf7c1fa82030f42 0x1b3c1a2838505a2 0x5740ad83710272)) (q (w 0x1af42e486bf0712 0x17ec29086ed0632 0xb42096c44502c6 0x111419d83430402) (w 0xd9a0a2c3c90712 0xd1401841c384c2 0x4b40a2847f0d9e 0x1af42e4867702ba))) (q (q (w 0x1a2c2fd85210dda 0x412096c44502c6 0x12041f38087010a 0x2bc0f5817307a2) (w 0xafc3c1830d050a 0x131427f812d0dbe 0x172418c86f30a3e 0x1b8c34586770d3a)) (q (w 0x58c22285fb049a 0x4b60ac80d2820b 0x16d42d081830209 0xa9c4228802820b) (w 0xbd437583eb07d2 0x172435e8659037a 0x1b8c370868b0cee 0x5160b184450bf6)))) (q (q (q (w 0x60e2f781870cfd 0x61e1a2858305a9 0x7a609c829d0da5 0x176428481590e82) (w 0x7fe22285210dda 0xe0c1d6818704b1 0xb3c3d941879126 0x93c0c3c345030e)) (q (w 0x2bc24a420182b2 0x1b9418c82bf061a 0x224c1b8829d0dd2 0x7fc10083c702b2) (w 0x142437984c502b2 0xb120ffc4450bb2 0x200c25a82490502 0x102c1f583e107d2))) (q (q (w 0x1c243b582a706e2 0x1a0c2d986910d1e 0x131428481ff0c7a 0x68c15b86f30bb2) (w 0x4140a284450306 0x41602f859d0096 0x1b3a03dc07b0165 0x1bdc084811106d6)) (q (w 0x7ac0f681730726 0x10ac2ca83710186 0x14241ef80e1053a 0x17643758397090e) (w 0xbd40de84450862 0x1ec2fd86e10d16 0x1674082871902c6 0x17e02f804b02b2))))) (q (q (q (q (w 0xa7409c80a30c39 0x14841b885090dda 0x1864222876b0bb2 0x178c304807b82c6) (w 0x1674025805f0b6a 0x87410b84e880bf 0x1afc3fe40a3888a 0x35a059c09102c6)) (q (w 0x46403880270186 0x73c0d681af05ae 0x224c3fe40718122 0x17c059809102b2) (w 0x53a025c59d0096 0xb74055405f8092 0x73c3e582ad082a 0x2ce2e1821e8157))) (q (q (w 0x41633a839f0ced 0x172436b806f0bf5 0x108c082883f0556 0x1764289885f0632) (w 0xe7440f4105888a 0x144c42f83190846 0x87c0d9873b0bb2 0x11140f88431093e)) (q (w 0x1ada082c1f1020a 0x121c23e83b90ee2 0x41422d41198862 0x7fe4528808820b) (w 0xf72082c1050b39 0x16b415f86df0b06 0xc6433b86bf0506 0x207c36b42018d3a)))) (q (q (q (w 0x144c211839d0402 0x1a2c34e83190bb2 0x4140b186bf0dc6 0x4160f8859d088a) (w 0x30c08c81110125 0x80639d85ef0b12 0x22c42da81470b41 0xf7c209814786e2)) (q (w 0x6cc39d82010406 0x101c24f86ed043e 0x7c422284310a42 0x440ff42018bae) (w 0x93634b81ff874e 0x1daa100c2010b39 0x14843768893028e 0x16741008159088a))) (q (q (w 0x1f7c2cc4105820a 0x17bc0de86a0828f 0x17ac0de867a8403 0x16840de889c849f) (w 0x1fdc0de81e48523 0x10c424f821f049e 0x7960a281f1088a 0x10c424f8291043d)) (q (w 0x1e7a156c1f1088a 0x7c422281830632 0x56408742bd82b2 0xaf437486010d22) (w 0x167408281e5055a 0x1852082c04b014a 0xaac047861909f6 0xe7430e841306e2)))))) (q (q (q (q (q (w 0x87c21181b3037a 0xf7c30b849f0a26 0xc6403784310bb2 0x183430f807b0406) (w 0x168c30285e30c12 0x167422281050b6a 0x11e2037c04b03e2 0x38442e407b81c2)) (q (w 0x82c0f8844508f2 0x20640058716811f 0x44438d8130820b 0x44005801506be) (w 0x24c0ff88a50b06 0x11142d088b10263 0x79610582570b6a 0x1ec22281470165))) (q (q (w 0x79410581f1088a 0x114203dc59d011e 0xa8c11084a9036a 0xbcc1768431093e) (w 0x1af42e485fb088a 0x23e2ca80e10cb2 0x1df2059c47f0d9d 0x16540708445011e)) (q (w 0x58c34586770de2 0x1682047c15d02b6 0x22c42da81318262 0x141a0f2c1591126) (w 0xab6008800b002a 0x5642cc810f0af5 0x1df417a889a857b 0x41415e80e10636)))) (q (q (q (w 0x82c0ac8893088a 0x1ec04781e50b6a 0x7c42ce84450416 0x1be037804b107a) (w 0x1c40b2879909e9 0x9c23e814d02c6 0x42406b84310092 0x2440d681af03ce)) (q (w 0x167422281cf011a 0x9e037804b014a 0x175c28782030d2d 0x2440f882230ffa) (w 0x1bc0258027088a 0x82c048880a804f 0x9e037804b004e 0x20f2025c7290155))) (q (q (w 0x3843ff4027804e 0x12a415d826680df 0xde4226845108e2 0x7d40f9807186e6) (w 0x87c14e82b50562 0x176425d849f0a12 0x111433586f30862 0xf5203dc1bd05ea)) (q (w 0xaec1f6408d84a2 0xa1c047c783057e 0x12b42808129074a 0x132430982030846) (w 0x19f418c844d08da 0x144c33585af0cde 0x2282055c4450bb2 0x123c1ea41058256))))) (q (q (q (q (w 0x2ac092861283cf 0x6e40da82ab0cfa 0x23420085b50432 0x1fcc2ce802703ce) (w 0x2ae126869a811b 0xf7c1a9828b0fd9 0xc64101842306aa 0x3dc09581250156)) (q (w 0x176428981f90c26 0x1cec22280270b3a 0x6cc0dc81b50bae 0x123c2eb408d811a) (w 0x2362d08027011a 0x18405380d50655 0xc0c3e5804700ca 0x1a7410183df082a))) (q (q (w 0x13d2023c73b0a8a 0x440058065802a 0x34c04940a78d7e 0x148437680a71126) (w 0x234458816302b2 0x24e2ce84450b6a 0x2ae18c81f90cbd 0x24c2f786010bf6)) (q (w 0x144c046815902c6 0x9c2ce84450bb2 0x24e0708584811b 0x93c24781a30289) (w 0x9fc04740d38cfa 0x11b436d85010732 0x3dc091812b024a 0xd540dc8613037a)))) (q (q (q (w 0x11140fc8203032a 0xa6c16c8450811f 0xfa415185f50952 0x179c2ff82a7038a) (w 0x6541ce808f0b3e 0xc64101842306aa 0x13140fc848f0402 0x144c218847d0de6)) (q (w 0xf4a047c4450bb2 0x175a06ac17d057e 0x16d404680d3011e 0x2aa047c59d004e) (w 0x56422285d90a26 0x2ac08786e88157 0x5640a282b70306 0x9c2da808d011e))) (q (q (w 0x115433c408d8b3a 0xf7c22a408f87be 0x182c047842c8157 0x1be222806e811f) (w 0x11443be82a702d5 0x34e22281b90432 0xaac0a2c1310d39 0x34a0b5c697088a)) (q (w 0xaac2e486bd0cb2 0xee40eb81a08307 0xc320cac431090e 0x12a40a582bb03b6) (w 0xa8c153814b8536 0x1af432c844d08a2 0x65407a810b0556 0x11f437984c50306)))))))) (q (q (q (q (q (q (q (w 0x7cc0fa84450862 0x6cc39d81308307 0x8e417041a3888a 0xa8c153814b046a) (w 0x12ec2268451066e 0x10c423e86f3098a 0x52c1a681308297 0x8940ca80f50216)) (q (w 0x10c424f81830346 0x5ac0f981f5088a 0x68e1d586d88307 0x11543e382ab0dbe) (w 0x10b421783df073a 0x5ac0c183130c16 0x147c27f852109de 0x1cec0a2416b888a))) (q (q (w 0x494043874a8307 0x12041e980bb0172 0x5f415f824303ba 0x10c422c86f3098a) (w 0x1b7a0e2c51f09fe 0x9ec0c181c50262 0xaac39d81d5001a 0x87c0d981b9036a)) (q (w 0x1114218849f02d6 0x654085814a82d7 0x10c424f80d3044a 0x60e0f981f5088a) (w 0x182c21680ab0b2d 0x77c0e285968157 0x87c0d981b9036a 0x160405583130306)))) (q (q (q (w 0x5ac2c4858d0aee 0x147c27f8431093e 0x17e2055c06f088a 0xe743e382ab1082) (w 0x22c405585a082d7 0x1092055c59d004e 0x16141fb80e103ee 0x1ca418987a3065a)) (q (w 0x17ac33b808f0822 0x13fc335863b0ce2 0x146a047c4450a3e 0x60e2e486bd0cb2) (w 0xbb415184850262 0x86c3be82a705d6 0x56c0b1844503e6 0x1a5c0a241d782ba))) (q (q (w 0x5040da882a828b 0x121c0be81c503ba 0x7160ae843108b2 0x71408b88930261) (w 0x58c047814503ae 0x45a0e2c44502b2 0xe7422a87c70346 0x182c216842f07be)) (q (w 0x148427781c50626 0x23c0a2851f09fe 0x45e222815902c6 0x51408b816b1085) (w 0x2ac0ac8163011e 0x1674222852109de 0x23e04685b5004e 0x7cc088810b0f11))))) (q (q (q (q (w 0x87c0ca807b03ea 0xa741398431093e 0x1ee22285d90a12 0x5640b1810f0ced) (w 0x17ac33d824f00f6 0x1ee31c85af0cde 0x44408582a70f11 0x87c0ca81f503e6)) (q (w 0x16dc3508201053a 0x1424218849f0d2a 0x34a055c4450bb2 0x6f433086c50ba2) (w 0x52c1aa871481a7 0x8940ca80f50216 0x1424218849f01a6 0x7cc0fa84450bb2))) (q (q (w 0x6f417a840c81a7 0xf7c1ce87c70a0a 0x45e222842d085e 0xa6c28686f50a09) (w 0x11a4273837f03d2 0x11f437984c5089a 0x19840da81b90dda 0x9b437085d10d8a)) (q (w 0x6f40d988230f46 0x45c18980d3043e 0x1764284852109de 0x5162228431093e) (w 0x4941dc819b03b9 0x34c10f8147028a 0xaac05581170626 0x14242188459093e)))) (q (q (q (w 0x111429084ef0bb2 0x17ea055c06f00f6 0x5ac155842b0c9e 0x2ac2f7870b0bfe) (w 0x148427785d90a12 0x1a72055c07b088a 0x20c2069c6a1021e 0xa8c33086c50ba2)) (q (w 0xa9c17a812585da 0x11140f9821b0efa 0x1df41538124828b 0x111410e81bd036a) (w 0x9b41bf81e8824b 0xc9c3d184e7047a 0x1744370859908d2 0x1ef20a3c6c70d8a))) (q (q (w 0x139c124837b0576 0x196440184690546 0x43c153848d0b92 0x12ec0a382f5053a) (w 0x1bb42ec85090de6 0x58c0ac84450a42 0x20ba0a3c15d02b6 0x884070814702ea)) (q (w 0x45c1898145024a 0x1164243849f01a6 0x13bc2ec85090862 0x58c0ac84450a42) (w 0x34c06885fa81a7 0x1ec00680ab02c6 0x23404781d5088a 0x1ee01385b50b3a)))))) (q (q (q (q (q (w 0x1344046c1f90bad 0x53402480d7015e 0x6b40b981af0212 0x10c423e81cf0122) (w 0x15e40238594811f 0x10c422c86e30d3a 0x11c3f183c6808f 0x134405780d70052)) (q (w 0x2440d781ad02e6 0x77409180ad039e 0x58c0b0808d0c9a 0x5cc22c808f02b2) (w 0x73c04881ad0862 0x9c052859d088a 0xb0c268404780f6 0x6b40848173029a))) (q (q (w 0x23e10f81b3035e 0x11f424f8091011a 0x12a2046c4450862 0x5141538317062a) (w 0x1994351867d08a2 0x7cc0fc85d50d92 0xa52055c15d02b6 0x19f433b823f05ea)) (q (w 0x1764284866b0cf6 0x28c06540ad888a 0x16dc32086a10d3a 0x11142ec85090d2a) (w 0xa8c1e281828147 0x14cc15383eb07d2 0xc641018423073a 0x11142ec85130146)))) (q (q (q (w 0x8743a140a382b2 0x11142ec85090efa 0x13c404a40cb82b2 0x346222843108b2) (w 0x32c18b83150e86 0x1a8c37486e305ea 0x28c2ea86c90cca 0x56c0ae80ab015a)) (q (w 0x1424046815902c6 0x111402380910bb2 0x9c2da80a50b3a 0x1c4207404780f6) (w 0x1df410c82b50562 0x142437984bb05ea 0xdda038c4450bb2 0xf7c1ce840902be))) (q (q (w 0xc5c18a842d085e 0x13dc17a80710626 0x1c622285d90a12 0x124062808b0025) (w 0x78c0a685850cea 0x100441181d500de 0x2440e781af0212 0x18ec222843108fa)) (q (w 0x58c02586768027 0x24431d801302b2 0x4e0e784011046 0x1654121819f0dbd) (w 0x3141d8408b8d3a 0x208c32185890d36 0x63a046c1cf0802 0x2341218475033e))))) (q (q (q (q (w 0x2bc03a84d10116 0x534155804901ae 0x4240ea806f03c6 0x73c0d68173035e) (w 0x10c423e86f3098a 0x244222851f09fe 0x76c02f80d680df 0x1d60fb808b015e)) (q (w 0x35c3cc802900c9 0x59403a84d1015e 0x6bc08484011046 0x13140e781ad02e6) (w 0x13fc218847d0de6 0x1960b180910a3e 0x100441186430095 0x195c0254075839e))) (q (q (w 0x12e0e784011046 0x2ec05c804f0e95 0xa0c3d5814f0722 0x7cc38c804b0256) (w 0x6b40b981af0212 0x13bc218847d039e 0x56c0ac84450a42 0xa43f1408b82ba)) (q (w 0x12c057886301ae 0x1d4045864d09a2 0x4c037815900ca 0x6b40b981af088a) (w 0x1c2009c091039e 0x23a032c1f503e6 0x1be218847d093e 0xc4c20682190ef9)))) (q (q (q (w 0xeac215842f07be 0x19d417a80650cee 0x18e42d7866f0cf6 0x11142ec85090cd6) (w 0x1afc0ff86d680cb 0x24421881e300e3 0x10ac1ae81fe80eb 0xaac03a887b0756)) (q (w 0x2440f1806f00ca 0x107a032c4450862 0x254216824907be 0xc4c18b8315042e) (w 0x19dc17a80cb01be 0x18e42d7866f0cf6 0x142421884590cd6 0x58c0ac84450bb2))) (q (q (w 0x111410d848a80eb 0x10ac3b681ac8117 0x1f1c326839d02e6 0x23e35f81fe811b) (w 0xbd4045808d00e1 0x142404886e10d3a 0x111429084ef0bb2 0x1f1c36d408b82c6)) (q (w 0x10bc1ce81030d42 0x85c0a287190626 0x564222852109de 0xc5c18a80d0811b) (w 0x171417a80cb0206 0x1b6c34d86550d72 0x2560468159088a 0x6c406b810900bd))))))) (q (q (q (q (q (w 0x19342358173015e 0x17e218847d0256 0x23402f87190129 0x1940ac80750116) (w 0x11c0098091088a 0x16d4052859d00f6 0xc6434d4013804e 0x113c24440478dba)) (q (w 0x66c08e81c90bce 0x13c07c819100da 0x193423583b9009a 0x10c423e812b0dea) (w 0x1d60ea820e80cb 0x9a03dc1390d99 0x84a03ac01300ea 0x22e39d8427075e))) (q (q (w 0x19443d873b03fd 0x127c10f81b31162 0x1674222809b0862 0x1ba032c40103e2) (w 0x1114032806f8122 0x1a72032c1f10b3a 0xe7409886d70f8e 0xcec38d408d86b6)) (q (w 0x5cc0be83910dbe 0x17ec095864d0506 0x17e204ac6d70d3a 0xf1404a407b80f6) (w 0x5640f888b1011a 0x1b7a046c52109de 0x17ec06a847f0482 0x6cc0a0882a812b)))) (q (q (q (w 0x1040be808b03ba 0x25419d88390dbe 0x3423b869d0bf6 0x121c0b181f103aa) (w 0x1484376843108b2 0x19da006c51f09fe 0x58c046800d03ca 0x12c36b400d888a)) (q (w 0x12c1ed808e8097 0x134405780d70052 0x6bc0b1815900be 0x73c04881ad02e6) (w 0x16d42228065001a 0x20aa006c59d03e2 0xf62014c17d105a 0x1b6a025c3d700ee))) (q (q (w 0xe740b587c7021e 0x111429084ef0e9e 0x43c350406582b2 0x19ea03bc1590bde) (w 0x1dc03285eb021e 0x1d2436f406582b2 0xa40b9839107be 0x4ac32682830dd6)) (q (w 0x1a742fd82f5037a 0x19437086770dae 0x1164243816303e2 0x111429084ef0862) (w 0xcec1a280b280cb 0xa41ef86df0096 0x17ec17a81bd0dd6 0x19423b86e10cee))))) (q (q (q (w 0x121c0b181f103aa 0x1484376843108b2 0x1c6443d4029888a 0x24402f807102b2) (w 0x58c0f884450052 0x1d4006859d0b6a 0xa605280270026 0x127c10f806f0521)) (q (w 0xa40f884450862 0x16740098075001a 0x113a006c027014a 0x3413e40138176) (w 0x9e1d3875a801b 0x5f4130833d0ea1 0xcd43ee4029857e 0xcf423f84e50976))) (q (q (w 0xf9409e80b08097 0x1e0c188864d037e 0x131415f817d08aa 0x13fc21884870de6) (w 0x2e4009405f8a3e 0x196151849c8027 0x1152006c00d0b4d 0x1272037c523104a)) (q (w 0x13402782a3054e 0x21f2038c2a10616 0xbb4043808507fe 0xafc29182e905e6) (w 0x1d637984c50976 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1867911),(6,12886327449),(8,1867915),(9,122407096840672632358789126),(10,1867923),(11,1026927380017897618),(12,15302000656),(14,103375480398456633684475911),(19,1139543212648333538),(20,2332742054721546724487480947957798),(21,127008760971407),(24,1044962122311057582),(25,128103306305670),(29,6494024117452704669832),(30,16174678125),(31,8633923006042299809963),(32,1062978719843827886),(35,1135035756072149085),(37,21436134174086490218677324010381303855),(44,1035927981665935530),(46,132502963200105),(47,52662222773787969712530813715915520086091729262165141691358789638),(50,16617317566374386972359879544117739526),(55,503659279970193706890000898775077741879351),(56,3858483553205321746124342453967903797560074274),(58,174243681605295707962708745885879175143458),(61,7261682063565633289864517517959215),(73,702614873418768417),(83,1966192),(84,4612231017210728603704),(99,1035894441594593369),(102,57491443542417847953778846112267059206),(106,111829881506892948957519927),(117,1360181098864492558),(119,626454486217796141221969330208),(121,1121502422637977753),(126,873790146729820294),(127,873792345753075846),(128,139104932995265),(130,109411734719758510718410799),(131,195),(134,13208413748962376736809),(140,463037937407690473673897402406),(141,126456052375686),(147,2170465435547780508135207559380998),(150,886437909709385194021698543663),(151,8929066404873044705419),(155,16174817455),(156,108202698242195238399959087),(168,1966224),(169,96768768688143),(179,75264524642109965886406809),(180,15571148995),(189,11437247068317056942099),(195,8966203116541158375600),(196,8965991420966902775942),(197,1094503917570801798),(198,133053122240658),(201,921139219441970303187357958226),(213,139104396075236),(225,13208332681419566997542),(253,11585118260682304167978),(255,1925348),(257,4722929496601251242044),(275,16174817326),(276,31435871654542306642878486),(277,544988887400054809),(292,14942313105852063088706),(293,1139543762806857929),(299,16980418716),(308,15436677319),(309,127008760971398),(315,1044962122311344322),(316,127008761258150),(318,96),(324,13691871370),(326,163354646046384696539016463816118745096239),(327,2028471242602572963435951522136070),(331,1139544862251368636),(333,7890714018136336792444254701240335),(334,113643491624268673533354039),(338,123314603015258981706301506),(342,15302098972),(343,16912711773),(345,4722848400468722704410),(355,133605830836370),(356,93695994235173915207327791),(359,132506654941360),(365,1139547061408858300),(387,16242212978),(400,4722884447410435317786),(402,2515266406971510306941989988876316),(415,194620672491619),(416,194621209362531),(417,194621209395299),(419,136355885498580),(420,16242229475),(421,16242262243),(439,1540294300922478614),(446,1914089222441812010),(464,170159296362377244315313933044409096552454),(467,1867947),(468,13429788193594314162220),(473,1058470169796796554),(474,1135039612953886924),(475,132502896590993),(476,576487143736950822),(477,38690090848689112069111840),(479,9150620988537844391975),(480,1974501),(486,13651113095330339184727),(497,113643749955256794804297784),(503,7627107077052457967525339046019156),(504,12618009843415447429145),(508,1134992874514653275),(511,2028466290842674116885172300431366),(536,3539072),(537,563016481593065532),(547,14351864145614343323654),(548,132506721984687),(549,14499438098204019736582),(550,14315123789751604543522),(551,14942159955973048975366),(552,15089887040847405711394),(553,3449143),(554,111829918476942290041921591),(555,27808651491857247890653210),(556,3547451),(558,3186967),(562,3350811),(565,576493741612023834),(567,3187043),(573,576486593645559822),(574,3547439),(575,108202661326189092844003375),(576,616532829433490040237800701974),(577,3416379),(579,3547447),(582,1693423836756484184),(588,4722911454162376327200),(590,2028466291749516060052333485178886),(592,576491542320398358),(594,139101174431901),(595,123617277192009961460531234),(596,15052993570294320398402),(599,599233709660911500678794788878),(600,3481935),(601,3514703),(603,2842967),(604,3449175),(605,3514711),(607,2332704912893443004169322554933273),(610,3514715),(611,9150675058121249792105),(613,2891904),(618,3285347),(619,3285357),(624,3449191),(625,11585073225236054728730),(630,3416427),(631,3481963),(636,13355929156954310008879),(639,3449203),(645,12618090910408166268950),(648,5030636815415274915448411449319462),(650,576529479028670524),(655,3440768),(656,3473536),(657,38689869442725882091987023),(658,16980123835),(661,563003285842886688),(663,85767141941275),(675,139100838912154),(680,684627416971264024),(703,7084252339176946802713),(705,1867955),(718,1425454),(720,1490998),(723,1572928),(725,96718788228419618752167965),(726,4722848418613416312911),(730,86),(732,80273610948698),(734,80273610948704),(735,8633918497494601515146),(739,103366643826845),(741,12765583798204147130397),(745,87971265175567),(747,2064508),(748,3383424),(751,14020088508102268911676),(752,9150422825756194070571),(762,14315123807345938333762),(771,3481903),(805,63143380570437580414066014330051805244),(806,4722848401019082522671),(885,576527280542253112),(886,3481959),(887,4722884455657577693222),(888,1080949679992873053),(889,3506304),(892,7708172398800220013494626989596701),(893,109962371203209),(898,16980418780),(899,4722830383871055749134),(902,11142045110595588571147),(903,125356876382362),(904,16980418748),(910,3416411),(911,9298280537558256320614),(914,16913465473),(915,16644055153),(918,136351656714294),(922,1053905541636317280),(923,136354877939814),(924,1089998115900416135),(925,16711983288),(927,12765628834750780792858),(931,113643749955257344492765209),(934,3416435),(937,13651153631026661179442),(939,316947410622438421332469669935),(940,6272586602632224104499),(942,6490997537324055928353631408422944),(945,139102986403949),(946,139102985756733),(947,139101174210617),(948,576519582752784426),(953,1914089222441615402),(954,106115221422129),(955,1094477526070542490),(956,436884901674221593),(957,563016481593032760),(958,576514084792107040),(959,1053945679448522926),(960,576511335945879626),(961,563003285842837578),(962,75264192600716640590872729),(963,16617195862012337906097615151594356742),(964,2271889873848535090615370251567138),(965,100063276326966),(966,869298094524833945),(967,125357346119822),(970,12765709902292852490266),(971,693638465322098830),(973,4722830402015615115286),(974,3408000),(977,9335079443521531822237),(978,869297544769020057),(979,12765583798203610046490),(981,576493191252230170),(982,436899747295928345),(983,1121530462130856089),(985,1044962122311205058),(986,13651108587333000773682),(987,136905372827879),(989,11142099159290017587238),(990,12618036865563303231567),(991,16617195862012337906097615703833329682),(993,8929061901822569136274),(994,1925349),(995,109411771653779054783848495),(998,1121502422705111193),(999,1121523865061171353),(1001,1089974476467519658),(1002,576524531696156754),(1003,842273746773524627),(1005,87970459901975),(1006,103367400792108542938767439),(1010,101167352135833),(1013,12618090910408166268998),(1015,9298280542513307263160),(1016,12765561280206010277917),(1020,1058448728716075162),(1021,1094503917571096746),(1022,15302320278),(1024,117269494144196338226946082),(1025,122105197422654854925770786),(1026,13651153631026661310546),(1028,129207784259722),(1030,17780452848007418070235588965379039238),(1031,96218677100583),(1032,1982578),(1033,873796744135131270),(1034,8966135548799832473746),(1035,684600475714592801),(1037,8670987639222433071242),(1040,1094503917570900114),(1043,1878064824006098994),(1045,11437499272096421175334),(1049,100065759912075),(1051,84122774093914),(1053,15368855649),(1054,1523770),(1059,16108003425),(1062,16309330146),(1063,103366643761291),(1067,1035933472713662528),(1071,16106922074),(1074,79171347497039),(1075,9664471130),(1076,83570467807256),(1077,138548934877277),(1078,1139547611231781052),(1079,2028466291749516073564784185065478),(1083,136349643120727),(1084,16644243545),(1085,1917034),(1086,12765583798204617080906),(1089,13208386729564038815782),(1090,106115288473654),(1094,85771571437596),(1096,63228026183758),(1098,1135033558256771143),(1100,15302254734),(1102,2031736),(1104,13355924648408021327914),(1105,9298276039463032807607),(1106,227),(1108,11437499272096421175318),(1109,576504187979350030),(1110,1245208),(1111,138555110088882),(1112,78),(1115,9187564043226314096814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2071452,get4 s2071452 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2071452 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17d203bc2770f09 0x974034808908ba 0x142c3f58311003a 0x1c742588315062e) (w 0x1e7429085ad0972 0x22e15f82830a3e 0xab409580b703c1 0x7c4104883d10f6)) (q (w 0x824078822c811b 0x1aa43ab8680811f 0x19b435585f10d5e 0xefc288867a812b) (w 0x8b412b808c8147 0x1e7424180f1094a 0x1932046c59d001a 0x1a7c34d81f102fa))) (q (q (w 0x3c42f7822d0c1a 0x1674006808f014b 0x12c2da408d811a 0x11042fd86770157) (w 0x1b3c36b84410d3a 0x2b622081010dbe 0x1cb421e80ab0cf5 0x1b6c372843d0d42)) (q (w 0x3421e80ad0e6e 0x183a046c08d0b3a 0xa42da408f811e 0x1a4c2f881110cda) (w 0x1aac35786a9011e 0x2362ce800d011a 0x23e33a87dd0d99 0x18542e0805f09f1)))) (q (q (q (w 0x13b43ee808b0506 0x1764284848d0f3a 0x1fac2858023046a 0x17e28f84b905ea) (w 0x18242f582c90ce5 0x12e4229808f00be 0xee202fc2f50a3e 0x4ac08886df025a)) (q (w 0x1b4433c86d9098e 0x103c02f861b0bfa 0x14242da80a305ea 0x17e28f84e10bb2) (w 0x1a7c34d87570d31 0x17c33585ef0b6a 0x183c22982c880bf 0x147c2f886af0d52))) (q (q (w 0xa3430e405f80be 0x198436286db0dca 0x22c21e827c8117 0x17c39687270e6e) (w 0x2340d981d10a4a 0x167400682150136 0x1ec1b8806e8117 0x1822037c6170cea)) (q (w 0xee403787570256 0x3c42da823102b2 0x44428f84ff09c2 0xa0c2f7406f814a) (w 0x17e4095833d0722 0x1bc03dc5e30bd6 0xee2037c79d09da 0x4ac08880f10eea))))) (q (q (q (q (w 0x23630d85fd0db2 0x1e342c8406f80de 0x5f432681f103fa 0x17dc36686d10daa) (w 0x7c43c6408f8c2a 0x144c37c82030b26 0x1e7438e84830bb2 0x1b6c36e83e1014a)) (q (w 0xc241e940a38c2e 0x4ac0be87ab0722 0x1e74276851f09fe 0xe4440683ce8157) (w 0x6dc2028319019a 0x187430f82650506 0x13fc05586090b46 0x8d43ce84ed0e3a))) (q (q (w 0x4841a886ef04de 0x147c270833d06c6 0x1ec05180a50222 0x17c046879d09da) (w 0x85404d808f00de 0x1a24130807480df 0x19d434d85c50d72 0x1ee3f787ce80eb)) (q (w 0x1384088888300e9 0x9842f6408d8a3e 0x17ac2fc833d06c2 0x23628f84e1011a) (w 0x1a642d682bf0d0d 0x23e36a85910646 0x23604686730d9a 0x147c27081390d19)))) (q (q (q (w 0x2342fe86d10cf2 0x1674079807b06e2 0x17e403a86cc8147 0xc34066889080eb) (w 0x46400f80f7015e 0x8c40ac87070772 0x4443ce871d01e2 0x44437787a507f2)) (q (w 0x19ac3ab867e803f 0x1bbc137801f0157 0x1dfa00fc3510222 0xf3c210817303e2) (w 0x18042bd83e10646 0x28c19e801f0bfe 0x13fc2ec8513011a 0x1bc3d280750a3e))) (q (q (w 0x7e2ce800d0116 0x1d400f808f0ce5 0x1674045806f0f4a 0x1dd408c401f801a) (w 0xa0c18780af01e2 0xc8c34f879d0e3a 0x1b6437385970222 0x7c2fe86d10cf2)) (q (w 0x1674006806f0f4a 0xfc3e9401f8116 0x434093403f840e 0x1d5c141868f0722) (w 0x4443778235067a 0x19ec054867c80df 0x1e74276806f0cd2 0x5fc0d286ef0046)))))) (q (q (q (q (q (w 0xd4422981a102ee 0x147c270811106c6 0x74403a80ab067a 0x1674045801f0366) (w 0x3400f8885001a 0x1b54063877a8047 0x74404580230da6 0x8e006801f0366)) (q (w 0x1c3c057873f0d3d 0x5cc01f85970646 0x1e74229871d0342 0x1b6437381110a3e) (w 0x17f436886790d86 0x6cc0e8805f0046 0x3410a809b003e 0x167404a808b0b3a))) (q (q (w 0x10dc0258690803f 0x1b9c33e86dd0d46 0x8e21b86010daa 0x1a4c08880290d01) (w 0x2bc3ac83ce8053 0xe2c39f81230836 0x1a4c141831d0722 0x137c26284ed0e9a)) (q (w 0x162c1b8836309ca 0xa430780f300f6 0x1aa43598111067a 0x19b435585f10d5e) (w 0x7c39281d10046 0x7e2ce800d0116 0x10b40678079068d 0x3c4252820d03a2)))) (q (q (q (w 0x1f1c3b281dc8047 0x8c2be812b02fa 0xc44189831b015e 0x342da82bf0b5a) (w 0x1c7424182830b3a 0x20aa014c79d09da 0x1e8c0d982790212 0x2bc2978023094a)) (q (w 0x18ec095817d0f56 0xd2c01486090ce2 0x114c006887b003e 0x15ea014c59d0a3e) (w 0x172c18980af0046 0xa0c3c585ad0622 0x1c7401485e30bd6 0x8e006887b0f3a))) (q (q (w 0x1f4057802b01ad 0x20ac45487ab0212 0x18340d9812b02fa 0x114c1a580f1014a) (w 0x21ec00f80298a3e 0x17bc2ce8023001a 0x21c22740238046 0x2e436d84db0902)) (q (w 0xc341f0833f050a 0xafc22a80d50f06 0x1e7438e851f09fe 0x16d40be85c50caa) (w 0x17e433a86dd008e 0x135c24b402b8c2e 0x4f40cb82050752 0x5f43e3845503ba))))) (q (q (q (q (w 0xc5c30f82ab0256 0xa0c2d687830636 0x120c28f84ff0b3a 0xfe15f879d09da) (w 0xf840f887cd0cf5 0x4ac0be845503ba 0x16d401f86090cfa 0x1674006821501e2)) (q (w 0x1e74241851f09fe 0xa0c3c58782807f 0xac01f85eb0c02 0x8e011801f06be) (w 0x8c34d80290019 0x8c2f7859d003e 0x8c292800c8047 0x192c219868e8057))) (q (q (w 0x21ac2d682bf0d22 0x176428981f1040e 0x1f4c1ac83a6807f 0xfc45840478062) (w 0x11a01fc35f008e 0xfc43d404b840e 0xd2c00f80230056 0x59c350403f801a)) (q (w 0x7c42ef84330d3a 0x11c351864310d6 0x342ec85130096 0x8c015887b007e) (w 0xc42011c01f0696 0x741f780130576 0x1b9401882f506e2 0x16d415586df0202)))) (q (q (q (w 0x186c2e6865d001a 0x14241a584190506 0x1c7428f84b90bb2 0x140426d85210962) (w 0xa0c1c8834109aa 0x1b642ce861b0256 0xae1af879d09da 0x4c085804f029d)) (q (w 0x7ec3ca83a308a2 0x136c26e802b0dce 0xa0c3e383910682 0x197436085fd06be) (w 0x1b6430d812b0b9a 0x13b438e84830b3a 0x1a7c218847d0f3a 0xae0118679003e))) (q (q (w 0x97413183a10845 0x11c03886e703e2 0xc3c05a868d0a4a 0x16b4289871d0962) (w 0xc6c2ec879d0a42 0x1734360859d0506 0xd2c02585970db2 0x8c33c802b0d3e)) (q (w 0x1aca011c01f001a 0x74422a82db083a 0xe742c5878d0d02 0x7c435787c7016e) (w 0x5f432687ab0052 0x7c006860f0256 0x13b428f84ff0cda 0x17c42ce86ab0f3a))))))) (q (q (q (q (q (q (w 0x16b2014c0230d5e 0x1a0429282bf055e 0x12c34986af0d56 0x34011866d0052) (w 0x1b6a011c01f0696 0xa636e86d70202 0x1294015c1d11139 0x2dc09584568063)) (q (w 0xfe2ca86f10c32 0x178405b831b08ad 0xfc080861d0b32 0xac116403f8b3a) (w 0x1104018803f03e2 0xae00680f1087a 0x199c392871f00ed 0xc621b844106be))) (q (q (w 0xa0c33b81010cf5 0x110400680310056 0xa400f834b087a 0x8c220843d086e) (w 0x40434e4029801a 0x10f422080310d42 0xd2c00f80230052 0x59c3564029801a)) (q (w 0xae3598725086a 0xc2014c02904f9 0x7c01480230a4a 0xaa018c00d0696) (w 0xa401886470a4a 0x341a5801f0046 0x160c00a82c6803f 0xf7c17a86ea8047)))) (q (q (q (w 0xae2c1877e8053 0x160a011c8a50045 0xd641da403186ba 0x2294426403f84aa) (w 0x160c45740478046 0x7e023801e8097 0x11e0ee81730fc9 0x5240848091035d)) (q (w 0x4ac02384910c0e 0x8b40f8887b107a 0x11e0e5823102b2 0x5e0838015002d) (w 0x167400f80f1008d 0xfc00b4047801a 0x72c423801680bf 0x824388802a80df))) (q (q (w 0x3400f81cb00be 0x3400f806f008e 0xd6c020400d84fa 0x7fa00fc1ff114a) (w 0x36006802b8f8a 0xa614b80291139 0x1062b780e70c65 0x54008800b0b71)) (q (w 0x157c17f867a808f 0x11e34b804680df 0x5c10680ef1139 0x29c38282ad0202) (w 0xce415583130636 0x22b402385b505ee 0x22c409f800d0996 0x3942a0801880e3))))) (q (q (q (q (w 0x6609f800d115a 0x5c42da801f0051 0x7340d9813f0032 0x1c406c820d045e) (w 0x6406185468033 0x3741564019841a 0x6412b8029915a 0x66038813f001a)) (q (w 0x642528257002d 0x1cec00b40198b4e 0x7c02f4017839a 0x17e076822d040e) (w 0x1c605382ab1161 0x21e4023852b0bad 0x1d600b813f001a 0x1c203bc2f70ad5))) (q (q (w 0x364116821100be 0xc1a02fc13f00ea 0x227401f877b0096 0x3443c801f0bae) (w 0x204200fc071027e 0x6cc00f403f8ef6 0xfa00fc01700be 0x175c452889d1146)) (q (w 0x30c0f6403f8366 0x36401f822c8097 0x22b406e858e807f 0xfc10380298052) (w 0x3400f801710f2 0x642d38075027e 0x7e15586728033 0xfe2b782f70d15)))) (q (q (q (w 0x126200cc2150031 0x98434c405f887e 0x9aa03ac2e70a16 0x2c008801501fa) (w 0xbd413e400b820e 0x155a008c5b5113a 0x3fa00ac60301ce 0x82c0f681eb030a)) (q (w 0x1ee130867880f3 0x22e07c80fb07a5 0x1b42046c2bf0f69 0x1ee28582e700f6) (w 0x1d72047c1c70e8d 0x189204ac5d90936 0x39c29340a390ae 0x3a429c40a581d2))) (q (q (w 0x18a2054c66d0c4a 0x18a2055c53d01d2 0x39c2b640ad902e 0x38c29f40b18c62) (w 0x11ea052c0a50aca 0x2c435540b38222 0x2d60b781548163 0x31613e843d1139)) (q (w 0x16fa049c0930c49 0x48c45040c78312 0x24e049866c8197 0x18a204ac43f0129) (w 0x111413e40cd8a16 0xafc18840cf8b4e 0x34e149828881a3 0x3762ac80830bc9)))))) (q (q (q (q (q (w 0x1eca06fc037088d 0xafc17440e382d2 0x3a625d82e881cb 0x1482076c8270f39) (w 0x74c20b40ef8ee6 0x3ce08f878881e3 0x3ba07bc1c10dd5 0xbcc25440ef8506)) (q (w 0xaa415240f985da 0x3fe08d815681fb 0xb82081c1f90a29 0x44c1b34107893a) (w 0xd14404410d8686 0x44e0be87aa821f 0x195208bc1630291 0x46611b823b0716))) (q (q (w 0x1a4a025c20b0095 0x82c2e3411b815a 0x47e09a884e823b 0x19d4339808d0cd1) (w 0x1aa2090c66b0cf2 0x98407241258e6a 0x336066862681cb 0x19aa093c0cf0de5)) (q (w 0x39c434412d80ea 0x1a4c19086808263 0x10f400c41358d5e 0x6613e889d0b3a) (w 0x9f409f822700e1 0xe9a00bc0170032 0xd44079401986b6 0x3ce22283ba80e3)))) (q (q (q (w 0x40a09ec09b0235 0x5cc16341038872 0x50600a860e827f 0x19ac33e806f0a55) (w 0x19ac18c867c80df 0x17dc041856a828b 0x18a20a3c7bd05ca 0x15aa0a4c5630376)) (q (w 0x52e2b185710a46 0x18a4350808f0ac5 0x1fc2047c0cf0cfe 0x53615f850b096e) (w 0x1df4446831b10cd 0x20043dd844c829f 0x2ca0aac1b50372 0x5ea026c129009a))) (q (q (w 0x3842ac40b3810a 0x162a0abc54d0aca 0x164006415b81b6 0x57619b87bc80b3) (w 0x1a5436083cd0d05 0xb820afc355069e 0x12ec172416185ea 0x1de03b86a882cb)) (q (w 0x2520b3c1cf0359 0xbf404a41698626 0x82c3b14095838e 0x18c012803282d7) (w 0x3640b780b5078e 0x21da012c0a500aa 0x15ba019c2eb01e2 0x159401280638262))))) (q (q (q (q (w 0x4c619b879a804b 0xa742b9838100c5 0x15ac031c36d06e2 0x15542ec81310a12) (w 0x1f404b802d005e 0x15942af8561088a 0x68409f814a805b 0xcec1b881550066)) (q (w 0x11fc1b280b3088e 0x15ac1308111009a 0x121c28486ed00c6 0x10c42ec852108fa) (w 0x159c2ad854f0332 0x154c2af8561088a 0x50400d8009004a 0x55c06c80d70186))) (q (q (w 0xb42b28053042a 0x8c3e1402f814a 0x242b4802f0aaa 0x36401680d70186) (w 0x8540ab80a500a6 0x15b4091810e805f 0x15b2019c2b30f56 0xcec1a2804d820a)) (q (w 0x157c0198173058e 0x2ce19883208067 0x13bc01988110fd6 0x15ac37985210976) (w 0x158410a80ad088a 0x41606c80d7015e 0x2ce40880b30295 0x4fe19882df0619)))) (q (q (q (w 0x4fc3de886f0f4d 0x1bcc13684bb098a 0x4141af813104d2 0x159c2a7802f04b6) (w 0x157c2b080ad088a 0x2400380250aa6 0x30c0a080af0036 0x14c06c802d01ae)) (q (w 0x159410a8157014a 0x118426a8342805f 0x6640b980890566 0xae41608815058e) (w 0x4fc1b387bd0676 0xf2425d84c50dda 0x4c405986f30a42 0x2ce2b0835f04c2))) (q (q (w 0x2044415821909c5 0x121c22c84ef0066 0x4542aa84310a42 0xbc08480b30ad6) (w 0x35c05780c30282 0x2400d8053005a 0x2940ab8445000e 0x15942af80ad01b2)) (q (w 0x2610a80250aa6 0x9fc06888211021 0x48c09580430ada 0x6a403081590772) (w 0x14402280d70132 0x13142b085510182 0x15b200dc1090de6 0xb6091812b021e)))))))) (q (q (q (q (q (q (q (w 0xbe235821b0771 0xcc406a80890a15 0x202422f83210676 0xb42b6844b1022) (w 0xbc091812b0252 0x153c00d800f00ce 0x85405680d90ab6 0x13fc37984bb0ac2)) (q (w 0x6e08484450a3e 0x15d414f80eb0095 0xc8419883190fd6 0x14406b402d81a2) (w 0x7bc3bb81891066 0x1bec01d80c6805f 0x15bc0ac82cf030e 0xbc09181170772))) (q (q (w 0x54061802d1022 0x3642ae81090036 0x154c2af8561015a 0x131425d843108fa) (w 0x5622282150de6 0x62c01780cb0ad9 0x15d200dc55f0aba 0xf4c18c8173023a)) (q (w 0x6c40882bf0642 0x148427785610186 0x1faa00dc51f09fe 0xcc418a81810f0e) (w 0xafc068832107a6 0x13fc37984c50976 0x62c026402d8a3e 0x6c0a0802d1022)))) (q (q (q (w 0x153c00a826b0676 0x157c2b080ad0ace 0x148427780090aa6 0x29410a8157004a) (w 0x562b2844501b2 0x204401080eb0ff5 0xcdc2b6832105ce 0xa8413f82830666)) (q (w 0x12ec00a804f04c6 0x10c4379847d0966 0x157c2b080ad088a 0x85401285530aca) (w 0x6e2b48022802b 0x35c00280490e19 0x142c131807d00d2 0xf4a002c0af0fd6))) (q (q (w 0x11bc05e833f00da 0xa1407c85f508ca 0xcc42d6830b0502 0x38422282f305da) (w 0x1f5c2a8402d857e 0x35c03180510aaa 0x1412d807d0212 0x13fc01687eb0a16)) (q (w 0x11f428484bb098a 0x10c42ec86f30a3e 0x153c0ea801b1022 0x38422285670ab6) (w 0x158405680d9014a 0x2401285530abe 0x5405782150aca 0xcdc28540058ad6))))) (q (q (q (q (w 0x5cc2aa81b100fa 0x9ac19d83d301aa 0x12ec40882bf0212 0x158428f84ff0de6) (w 0x554415401b888a 0x111c225845f0112 0xcdc3f5850b04c6 0x11f424384bb0036)) (q (w 0x153c40884310de6 0x158422285670ab6 0x6e05d80b90abe 0xb618a83170be9) (w 0x1942af82990f01 0x9741318447005a 0x15842b3855b0a9e 0xbe05d80b90abe))) (q (q (w 0xa8c24e804f1155 0x159c2a78309054e 0x158410a80ad088a 0x174c17140338abe) (w 0x130425884b90542 0x20ca01dc30b0986 0x14416380d70352 0x62c1a2881b001e)) (q (w 0x157c13f82830ada 0xcc199803a801f 0x157c2b08445005e 0x154c00d800f0176) (w 0x854056856b015e 0x140a0833701b2 0x94052856b002a 0x1610a85650012)))) (q (q (q (w 0xa84141810d10dd 0xccc2fa846f0536 0xafc15d82a70546 0x12ec26286ed02ba) (w 0x98437985210966 0x157c0128553000a 0x156c2a780ad0ac2 0x159410a84450ace)) (q (w 0x9f421b85d6800b 0x2408080c48013 0x229445b4009819e 0x29c220827c801f) (w 0x641e240098012 0x20c00280dc802b 0x6e00285588033 0x2042012c0551131))) (q (q (w 0xf241a5402f868a 0xee00482248067 0x632021c009043d 0xfcc40840458792) (w 0x136004840c8097 0xef2027c009081d 0x2411040618012 0x1961e4834880c7)) (q (w 0x1df2033c00907c5 0x24250406d8012 0x26600485d88113 0x147a053c0090861) (w 0x243ce40b38012 0x31600486f2817b 0x16b2063c0090a41 0xf2439c40cb8012)))))) (q (q (q (q (q (w 0x3561e4824a819f 0x4ba06ec0090a45 0x2437740e18792 0x3e600487d481d7) (w 0x12ba080c86d1021 0x2445541058792 0x8e0118810821b 0xc8203dc3c900f5)) (q (w 0x24089410f8012 0x45600485aa8227 0x3ba08bc0090ed1 0xf2409040ef8012) (w 0xf2400481348243 0x3b600480ec8253 0x3da097c009029d 0xf240af40098012))) (q (q (w 0x4c622980b281ef 0x3fa09ac1bb0111 0x1e00380570266 0x15e063833d06f9) (w 0x1b207fc0990935 0x39c00241338626 0x4fe2d3827d000b 0x2ca0a5c0b7021d)) (q (w 0x556285814f8972 0x31a012c0250019 0x4e609c81578dda 0x1832076c2bf01d9) (w 0x576044815502fa 0x57445482f70c1d 0x20c05384870ece 0x22b400b85250b42)))) (q (q (q (w 0x2840aa40a78b6a 0xdba0a4c8a90292 0x522066c0cd01ce 0x16d40cc80190262) (w 0x2e43df866c8293 0x1314174830d0616 0x31435285bb0976 0xbec1788693057e)) (q (w 0xc4c2da88ad05ee 0x2e40a780cc8173 0x18c205cc0a7115a 0xaac065804101aa) (w 0x10612c80ad0c4a 0x2b4311862d057e 0x200c02140ad81ce 0x13fc1e9817903b2))) (q (q (w 0x26405980130936 0x167440d81290676 0x34c05f80d700aa 0x1a4c2dd83130b7a) (w 0x35a009c6450d4a 0x33c00980510182 0x37406586a90162 0x18ac15f80a50cda)) (q (w 0x20404f80ad0d26 0x168405c807d013a 0x22b406c81410292 0xc4c19383290b6a) (w 0x6409a4013814e 0x14c02880790b42 0x29408e81730186 0x47c06586aa8033))))) (q (q (q (q (w 0x112028c6471026 0x35c0398051012e 0x14323866d0032 0x82c061811d01b2) (w 0x4c053813d057e 0x4e2da8313115a 0x188c31680410c55 0x29c09e82bf0026)) (q (w 0xc9c18985b5115a 0x39c0ad40138652 0x642bf862a8033 0x53200cc0130036) (w 0x2dc04184bf0142 0xa600980288083 0x149430780410d25 0x5c2d083130b6a))) (q (q (w 0x4c014858b0032 0x155c0a585628053 0xa42a685b50a4a 0x4e00c80130626) (w 0x5cc0be811d0c11 0x48c40781a08033 0x114c27181130432 0x5f405e84830166)) (q (w 0x94c1ac80e28053 0x11643c806c8083 0x1a8c35081c10ef5 0x1684028c08302aa) (w 0x1ce27f80b280a7 0x2a03cc0c901c1 0x2e01580330082 0x48c0d387db0225)))) (q (q (q (w 0x5f405a83b70212 0xce059845300aa 0x252020c0550f2d 0x19b433d80e70266) (w 0x27e07480c4812f 0x1a9a021c0ff0085 0x2861e086bf1076 0x2841d340a58356)) (q (w 0x8e0508022814f 0x1ff2056c0a10f1d 0x28401340b18142 0x960508024804f) (w 0x2012050c09909ed 0x13fc01182390476 0x2de29286650166 0x19841c08449001d))) (q (q (w 0x45a007c199016e 0x8ec11b859d0256 0xf408c40b78c0a 0x5b41c480bd09da) (w 0xa82007c00f016e 0x45c259812302a6 0x8ec11b8235018a 0x17c3db8660807b)) (q (w 0xa8408c805b073a 0x31405e84b309da 0x18841c48237046a 0x5640b78535001e) (w 0x1de42ad403d807a 0xa840a1800d0c8a 0x8d409381170966 0x1674310823b046e))))))) (q (q (q (q (q (q (w 0x3e31c800f007a 0x190401387830cc9 0x8e411b802f0c8a 0x3e005800f0caa) (w 0x432017c2330159 0x8d411b802f0092 0x55c1b3402f8c72 0x8d401785db0222)) (q (w 0x3e00786510476 0x1912017c2ab0c89 0xf611c82370f06 0x12611c823502c1) (w 0x3c32c802f0c71 0xbe03983d2801f 0x8e411a814f05c1 0xbdc3d7855a80b7))) (q (q (w 0x12c00785e705d6 0x12ec08380490cc2 0xf43328645024e 0x192412382350c7a) (w 0x91400180010b52 0x190400785e7002e 0x8e411d802e8003 0x2440b381730002)) (q (w 0xbd417b86610ab6 0x18f400785e700b6 0xc40b340018c8a 0x1341f280708007) (w 0x21e43d6400f809e 0xc4c0028044805f 0x21e402885b4800b 0x1431a80170bfe)))) (q (q (q (w 0x6743a940058ae6 0x15d415f81550ef6 0x18da018c0510ac6 0x334017809d0ef6) (w 0xc42d080170036 0x16d425d874d000a 0x1b406280bd0026 0x452002c31310f2)) (q (w 0xc6c42f401381b6 0x374367401b80da 0xbe33b869d0016 0xc615f832f0195) (w 0x1c01ec0a71011 0x2c03286cd008b 0x21f404583fe8093 0x21c38e874d01ee))) (q (q (w 0x98404f80bd010a 0xafc17682f30092 0x17e2024c5b50062 0x1940188049008a) (w 0x11601185b50016 0xc2c1888037051d 0xbe417783ff021a 0x12f2024c001057e)) (q (w 0xc04150831101be 0x183a025c00107fe 0x2bc35581730ff2 0x43c06580ed08aa) (w 0x9c402582cb059a 0x20c04280870092 0x1c743a684b1013e 0x1aa405e80c704c2))))) (q (q (q (q (w 0x1a9401182bf0016 0x16d402285f10b76 0x8a41b880f0808b 0x18ac0dd86a904c2) (w 0x16d42f885650106 0x129c08086b28093 0x3f41ce804303e2 0x2840d280610216)) (q (w 0xe0435681630262 0x12400580f106e2 0x15940dd808305e2 0x17c431585bb0d4a) (w 0x21e42da859d05d6 0x10e0008045001a 0xfc1c0813900ed 0x155443c83710556))) (q (q (w 0x10c07885b505ee 0x1142ce800d10f2 0x1e41d9403f85d6 0x11c01f88b08087) (w 0x3ec0e185c0807f 0x5ac077404581ea 0xdc05d8039020a 0xb436a8591088e)) (q (w 0x1ad42e087830636 0x34415f80cb0626 0xa0c259801d098a 0x12ec34c87eb04ba) (w 0x434386cd018a 0x34415f806910fa 0x1aa414180c5098a 0x7636686990d0e)))) (q (q (q (w 0x1aa400e803100e9 0x1a6434380c50976 0x18ba00ec6cd0ce6 0xe7430a8103026e) (w 0x9fc00683950086 0xafc1f887830ad6 0x1b5434c83190d0e 0x12ec2fb8065004e)) (q (w 0xc92013c6a9018a 0x412440318002 0xe60008446806f 0x220a000c0010059) (w 0xf2c0b2402d82ae 0x20c0048089018a 0xa8c01840098382 0x8ac153877b00ce))) (q (q (w 0x26c3508879038e 0xc634a80990a12 0x16d2024c0410019 0x13613e88ad05ee) (w 0xec031813b001d 0x1aa436981c701e6 0x1fac06e825d0146 0x71c0098030801f)) (q (w 0x1a4c350860d0c52 0x126c06284bb001e 0x2c02280990a12 0x4e2da80b309c2) (w 0x4c00b878b028d 0x13400580750106 0x4e2da80c50976 0x1894018c09700dd)))))) (q (q (q (q (q (w 0x16d402680170cda 0x242f5403b8026 0x134009803b0cf6 0x37435440138b6a) (w 0x1fac05180e70cda 0xee026811b0016 0x20c004850b0d41 0x4c01d80170b42)) (q (w 0x31425d804d0b6a 0x71c0b486908013 0x19fc313852b00da 0x4b2009c68f0d02) (w 0x146026804f8a16 0x31425d8045001d 0x138404c85090936 0xc4336400f8166))) (q (q (w 0x12ec3f580a3001e 0x5c009800b018a 0x254351400f809a 0x1a8431483e1000a) (w 0x4c007808f0d26 0x264284804d002e 0x17bc06e85f6800b 0x20c028400f8bd6)) (q (w 0x142da800b001e 0x1606284bb009a 0xec00b852500a5 0x12ec00480050b6a) (w 0x16011804d018a 0x13406e800b0ad5 0x142b1855f0ac2 0x29444a40058046)))) (q (q (q (w 0x74155852b005e 0x12ec3f580dd0d52 0x16d40268047018a 0xcf401e86748013) (w 0xe428180350326 0xc5418b8001006e 0x14ac03f808104be 0xafc0aa87eb00da)) (q (w 0x16bc335866d0ce6 0x1d3407b85b50012 0x13406280bd0976 0x2c03280050802) (w 0x13a000c13f0046 0x3c05980830972 0x5c2da804d0016 0x645680230002))) (q (q (w 0x22c2002c0910161 0xc3d7400981ba 0x16d400482eb0022 0x7402380010122) (w 0x2001c00b0056 0x3744324005800a 0x48400c81448013 0x1d3409780090023)) (q (w 0xeda004c06d017a 0x740078009014e 0x342da802b007e 0x2600580030002) (w 0x4e01f80dd0d25 0x1aa400185b50cda 0x1612004c00b0012 0x6c03682ab0022))))) (q (q (q (q (w 0x1d3401f800f005e 0xac0058009017a 0x16d2004c0030b6a 0x2400586a90026) (w 0xe004866d0006 0xb2c20182750095 0xd8407c802100d6 0x374065808d01d6)) (q (w 0x1a4c13082bf01ca 0x13143a684e10cda 0x2f405984b30976 0x16d4000809b018a) (w 0x1aac35486a50b76 0x2aa004c02b024a 0x1832007c0a901ba 0x3c019860901ba))) (q (q (w 0x16842da80d9004e 0x194021803f0006 0x14000800d0016 0xa405780488023) (w 0x1894304807d0027 0x16842da80dd00f6 0x2c06284bb0006 0x3402a8005007e)) (q (w 0x4c30640198002 0x15400c8629106e 0x44017801f001e 0x3401f80070086) (w 0x16d400580650002 0x1e00180050b42 0x42402b805d0059 0xedc0b780b50246)))) (q (q (w 0x1f4020401180aa 0x19ac00c81550186 0x4401782ab0126 0x3401f801d001e) (w 0x142da800b0002 0x24001800710f6 0x5402c40038016 0x4006816d002e)) (w 0x542001c00b0006 0x8c0018001004a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h79 h84 h86 h90 h95 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2071452 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1515,Z3071,Z4049⟩,⟨Z521,Z1854,Z3574,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2249,Z3847,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1254,Z2678,Z3947,Z1254⟩⟩,⟨⟨(R u1 Z102 1),(R Z1629 u31 31),(R Z3200 u61 61),Z4065⟩,⟨Z584,(R (R Z1984 u47 47) u55 55),Z3620,(R Z4131 u109 109)⟩,⟨(R u18 Z985 18),Z2343,Z3884,(R u18 Z985 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2761,Z3984,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),(R u63 Z3272 63),(R Z4083 u109 109)⟩,⟨(R u79 Z646 79),Z2077,Z3737,Z4147⟩,⟨Z1130,Z2512,Z3911,Z1130⟩,⟨Z1404,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4005,Z1404⟩⟩,⟨⟨(R Z403 u104 104),Z1763,Z3427,Z4099⟩,⟨Z793,(R (R Z2191 u47 47) u59 59),Z3787,Z4163⟩,⟨Z1190,(R (R Z2615 u55 55) u59 59),(R Z3929 u107 107),Z1190⟩,⟨(R (R Z1471 u31 31) u61 61),Z2966,Z4032,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1530,(R Z3092 u59 59),(R Z4053 u103 103)⟩,⟨(R Z533 u15 15),(R (R Z1900 u103 103) u109 109),Z3586,(R Z4119 u107 107)⟩,⟨Z917,Z2294,Z3858,Z917⟩,⟨Z1280,Z2700,(R Z3951 u109 109),Z1280⟩⟩,⟨⟨(R u65 Z126 65),Z1644,(R (R Z3224 u125 125) u128 128),(R Z4069 u109 109)⟩,⟨Z612,(R u40 Z2017 40),Z3641,(R Z4135 u112 112)⟩,⟨Z1037,Z2375,Z3896,Z1037⟩,⟨Z1381,Z2779,Z3989,Z1381⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),Z3318,Z4087⟩,⟨(R u79 Z658 79),(R u34 Z2125 34),Z3756,Z4151⟩,⟨(R (R Z1151 u31 31) u55 55),Z2538,Z3916,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1418,Z2912,Z4009,Z1418⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1793 u103 103) u107 107),Z3488,(R (R Z4103 u103 103) u107 107)⟩,⟨Z797,(R (R Z2196 u47 47) u59 59),Z3799,Z4167⟩,⟨Z1199,(R (R Z2641 u119 119) u123 123),Z3933,Z1199⟩,⟨(R (R Z1495 u95 95) u125 125),Z2977,Z4037,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1551 u86 86) u90 90),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨(R u79 Z544 79),(R u40 (R u34 Z1917 34) 40),Z3594,(R Z4123 u107 107)⟩,⟨Z935,(R (R Z2302 u47 47) u61 61),Z3868,Z935⟩,⟨(R u18 Z1290 18),(R (R Z2726 u55 55) u61 61),Z3955,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1657 u95 95) u128 128),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4074⟩,⟨Z624,(R u40 Z2025 40),Z3684,(R Z4139 u112 112)⟩,⟨Z1064,Z2448,Z3902,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z2793,(R Z3994 u103 103),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1735 98),Z3328,Z4091⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z2145 98),Z3763,Z4155⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3921,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,(R (R Z2935 u59 59) u61 61),Z4013,Z1439⟩⟩,⟨⟨(R u65 Z440 65),(R u40 (R u34 Z1810 34) 40),Z3495,(R Z4107 u103 103)⟩,⟨(R u79 Z809 79),Z2227,Z3813,(R u79 Z809 79)⟩,⟨Z1228,Z2647,Z3937,Z1228⟩,⟨Z1500,Z2991,(R Z4041 u112 112),Z1500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1618,Z3177,Z4061⟩,⟨(R Z562 u107 107),(R u40 Z1959 40),Z3613,(R Z4127 u109 109)⟩,⟨(R Z966 u84 84),Z2332,Z3880,(R Z966 u84 84)⟩,⟨Z1341,(R (R Z2750 u119 119) u125 125),Z3959,Z1341⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1668 1) 34),(R u63 Z3268 63),(R Z4079 u103 103)⟩,⟨Z637,Z2064,Z3719,Z4143⟩,⟨(R Z1072 u86 86),(R Z2458 u47 47),(R Z3906 u103 103),(R Z1072 u86 86)⟩,⟨Z1399,Z2859,(R Z3998 u109 109),Z1399⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R Z1745 u66 66) 98),Z3339,Z4095⟩,⟨Z777,(R u98 Z2158 98),Z3771,Z4159⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),Z3925,Z1182⟩,⟨Z1453,(R (R Z2960 u123 123) u125 125),Z4019,Z1453⟩⟩,⟨⟨Z498,(R u98 Z1828 98),Z3539,(R Z4111 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2231,Z3830,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1242,Z2665,Z3942,Z1242⟩,⟨Z1504,(R Z3013 u90 90),Z4045,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1516,Z3085,Z4050⟩,⟨Z522,Z1866,Z3575,(R Z4116 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2265,Z3848,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1260,Z2679,Z3948,Z1260⟩⟩,⟨⟨(R u1 Z103 1),(R Z1630 u31 31),(R Z3201 u61 61),Z4066⟩,⟨Z593,(R u40 Z2013 40),Z3632,(R Z4132 u109 109)⟩,⟨Z1023,Z2345,Z3885,Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),Z2762,Z3985,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z244,(R u98 (R u65 Z1695 65) 98),(R u63 Z3273 63),(R Z4084 u109 109)⟩,⟨(R u79 Z647 79),Z2083,Z3738,Z4148⟩,⟨Z1132,Z2513,Z3913,Z1132⟩,⟨Z1407,(R (R Z2907 u119 119) u128 128),Z4006,Z1407⟩⟩,⟨⟨(R Z404 u104 104),Z1764,Z3445,Z4100⟩,⟨Z794,(R Z2192 u47 47),Z3789,Z4164⟩,⟨Z1191,(R (R Z2616 u55 55) u59 59),(R Z3930 u109 109),Z1191⟩,⟨(R (R Z1473 u31 31) u61 61),Z2968,Z4034,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1536,(R Z3093 u59 59),(R Z4054 u107 107)⟩,⟨(R u79 Z539 79),Z1905,Z3589,(R Z4120 u107 107)⟩,⟨Z922,(R (R Z2297 u47 47) u61 61),Z3860,Z922⟩,⟨(R Z1282 u90 90),(R (R Z2721 u55 55) u61 61),(R Z3952 u112 112),(R Z1282 u90 90)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1654 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z614,(R u40 Z2019 40),Z3642,(R Z4136 u112 112)⟩,⟨Z1038,(R (R Z2376 u109 109) u112 112),Z3899,Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),Z2781,Z3991,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R u98 Z1730 98),Z3319,Z4088⟩,⟨Z694,(R u34 Z2128 34),Z3758,Z4152⟩,⟨(R (R Z1153 u31 31) u55 55),Z2539,Z3917,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1426,Z2922,Z4010,Z1426⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1794 u103 103) u107 107),Z3489,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u79 Z804 79),Z2223,Z3800,(R u79 Z804 79)⟩,⟨Z1202,(R (R Z2642 u119 119) u123 123),Z3934,Z1202⟩,⟨(R (R Z1496 u95 95) u125 125),Z2978,(R Z4038 u103 103),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1552 u86 86) u90 90),(R (R Z3119 u123 123) u128 128),Z4058⟩,⟨Z546,(R u98 Z1936 98),Z3595,(R (R Z4124 u109 109) u112 112)⟩,⟨Z936,Z2329,Z3873,Z936⟩,⟨(R u18 Z1297 18),Z2733,Z3956,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1659,(R u63 Z3265 63),Z4075⟩,⟨Z626,(R u40 Z2026 40),Z3686,(R Z4140 u112 112)⟩,⟨Z1065,(R u40 Z2450 40),Z3903,Z1065⟩,⟨Z1394,(R Z2802 u86 86),(R Z3995 u107 107),Z1394⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1737 98),Z3333,Z4092⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z2148 98),Z3764,Z4156⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3922,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z2938 u59 59) u61 61),Z4014,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u40 (R u34 Z1811 34) 40),Z3496,(R Z4108 u103 103)⟩,⟨Z815,Z2228,Z3814,Z815⟩,⟨Z1235,Z2652,Z3938,Z1235⟩,⟨Z1501,Z2992,Z4042,Z1501⟩⟩⟩,⟨⟨⟨Z88,Z1620,Z3188,Z4062⟩,⟨Z565,(R u40 Z1962 40),Z3614,(R Z4128 u109 109)⟩,⟨(R Z967 u84 84),Z2333,Z3881,(R Z967 u84 84)⟩,⟨Z1343,(R (R Z2752 u119 119) u125 125),Z3960,Z1343⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3269 63),(R Z4080 u103 103)⟩,⟨Z638,Z2065,Z3722,Z4144⟩,⟨(R u18 Z1087 18),Z2488,(R Z3907 u107 107),(R u18 Z1087 18)⟩,⟨Z1400,(R u40 Z2878 40),(R Z3999 u112 112),Z1400⟩⟩,⟨⟨(R u40 Z362 40),Z1746,Z3341,Z4096⟩,⟨Z789,(R u98 Z2160 98),Z3773,Z4160⟩,⟨Z1184,(R u98 (R u82 Z2586 82) 98),Z3926,Z1184⟩,⟨Z1455,(R (R Z2961 u123 123) u125 125),Z4020,Z1455⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1839 98),Z3540,(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2232,Z3833,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1247,Z2670,Z3944,Z1247⟩,⟨Z1507,(R Z3015 u90 90),Z4046,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1526,Z3086,Z4051⟩,⟨Z528,Z1867,Z3577,(R Z4117 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z3849,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1273,Z2681,(R Z3949 u103 103),Z1273⟩⟩,⟨⟨(R u65 Z117 65),(R Z1631 u31 31),Z3220,(R Z4067 u103 103)⟩,⟨Z598,(R u40 Z2014 40),Z3635,(R Z4133 u112 112)⟩,⟨Z1025,Z2354,Z3886,Z1025⟩,⟨(R (R Z1366 u31 31) u59 59),Z2767,Z3986,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z275,(R u34 Z1714 34),(R u63 Z3274 63),(R Z4085 u112 112)⟩,⟨Z652,Z2088,Z3739,Z4149⟩,⟨Z1135,Z2525,Z3914,Z1135⟩,⟨Z1412,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4007,Z1412⟩⟩,⟨⟨(R Z405 u104 104),Z1765,Z3449,Z4101⟩,⟨Z795,(R (R Z2193 u47 47) u59 59),Z3791,Z4165⟩,⟨Z1192,(R (R Z2619 u55 55) u59 59),(R Z3931 u112 112),Z1192⟩,⟨Z1478,Z2969,Z4035,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1542,(R Z3094 u59 59),(R Z4055 u109 109)⟩,⟨Z541,(R u34 Z1911 34),Z3591,(R Z4121 u107 107)⟩,⟨Z926,(R (R Z2299 u47 47) u61 61),Z3861,Z926⟩,⟨(R Z1285 u90 90),(R (R Z2722 u55 55) u61 61),Z3953,(R Z1285 u90 90)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1655 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z4072⟩,⟨Z616,(R u40 Z2020 40),Z3661,(R Z4137 u112 112)⟩,⟨Z1039,(R (R Z2377 u109 109) u112 112),Z3900,Z1039⟩,⟨(R (R Z1390 u95 95) u123 123),Z2782,Z3992,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z316,(R u98 Z1731 98),Z3321,Z4089⟩,⟨Z718,(R u34 Z2131 34),Z3759,Z4153⟩,⟨(R (R Z1154 u31 31) u55 55),Z2541,Z3918,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1427,(R (R Z2933 u59 59) u61 61),Z4011,Z1427⟩⟩,⟨⟨(R u1 Z423 1),Z1799,Z3491,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u79 Z806 79),Z2224,Z3803,(R u79 Z806 79)⟩,⟨Z1217,(R (R Z2645 u119 119) u123 123),Z3935,Z1217⟩,⟨(R (R Z1497 u95 95) u125 125),Z2989,(R Z4039 u107 107),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R (R Z3120 u123 123) u128 128),Z4059⟩,⟨(R u79 Z550 79),(R u98 Z1937 98),Z3596,(R Z4125 u109 109)⟩,⟨Z963,Z2330,Z3874,Z963⟩,⟨(R u18 Z1303 18),(R (R Z2747 u119 119) u125 125),Z3957,(R u18 Z1303 18)⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1663 1) 34),(R u63 Z3266 63),Z4077⟩,⟨Z627,(R u40 Z2028 40),Z3704,Z4141⟩,⟨Z1069,(R u40 Z2452 40),Z3904,Z1069⟩,⟨Z1395,(R Z2804 u86 86),(R Z3996 u107 107),Z1395⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1740 98),Z3335,Z4093⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z2151 98),Z3765,Z4157⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z3923,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,Z2947,Z4015,Z1447⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1813 34),Z3536,(R Z4109 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2229,Z3823,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1236,Z2656,Z3939,Z1236⟩,⟨Z1502,Z2994,Z4043,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1623,Z3195,Z4063⟩,⟨Z571,(R u40 Z1965 40),Z3618,(R Z4129 u109 109)⟩,⟨(R u18 Z972 18),Z2339,Z3882,(R u18 Z972 18)⟩,⟨Z1344,Z2753,Z3982,Z1344⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1689 65) 98),(R u63 Z3270 63),(R Z4081 u107 107)⟩,⟨(R Z639 u15 15),Z2070,Z3725,Z4145⟩,⟨(R u18 Z1094 18),Z2499,(R Z3908 u109 109),(R u18 Z1094 18)⟩,⟨Z1401,(R Z2881 u55 55),(R Z4000 u112 112),Z1401⟩⟩,⟨⟨Z400,Z1751,Z3422,Z4097⟩,⟨Z790,(R u98 Z2163 98),Z3774,Z4161⟩,⟨Z1187,(R u98 (R u82 Z2587 82) 98),Z3927,Z1187⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),Z4027,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z512,(R u98 Z1841 98),Z3543,(R Z4113 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,Z3835,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1248,Z2671,Z3945,Z1248⟩,⟨Z1510,(R Z3016 u90 90),Z4047,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1529,Z3087,Z4052⟩,⟨Z532,Z1875,Z3579,(R Z4118 u107 107)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R Z2271 u107 107) u112 112),Z3854,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1274,Z2690,(R Z3950 u107 107),Z1274⟩⟩,⟨⟨(R u65 Z125 65),Z1643,Z3221,(R Z4068 u107 107)⟩,⟨Z606,(R u40 Z2016 40),Z3639,(R Z4134 u112 112)⟩,⟨Z1027,Z2374,Z3895,Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),Z2776,Z3988,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z288,(R u34 Z1715 34),Z3317,(R Z4086 u112 112)⟩,⟨(R u79 Z656 79),(R (R Z2112 u107 107) u109 109),Z3745,Z4150⟩,⟨Z1141,Z2537,Z3915,Z1141⟩,⟨Z1413,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4008,Z1413⟩⟩,⟨⟨Z406,Z1769,Z3452,Z4102⟩,⟨Z796,(R (R Z2195 u47 47) u59 59),Z3794,Z4166⟩,⟨Z1196,(R (R Z2620 u55 55) u59 59),Z3932,Z1196⟩,⟨Z1479,Z2972,Z4036,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1548 u86 86) u90 90),(R Z3096 u59 59),(R Z4056 u112 112)⟩,⟨(R u79 Z543 79),(R u40 (R u34 Z1916 34) 40),Z3593,(R Z4122 u107 107)⟩,⟨Z934,(R (R Z2300 u47 47) u61 61),Z3866,Z934⟩,⟨(R Z1286 u90 90),(R (R Z2724 u55 55) u61 61),Z3954,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1656 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z4073⟩,⟨Z618,(R u40 Z2021 40),Z3683,(R Z4138 u112 112)⟩,⟨Z1063,(R u40 Z2446 40),Z3901,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),Z2787,(R Z3993 u103 103),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z319,(R u98 Z1732 98),Z3325,Z4090⟩,⟨Z720,(R u34 Z2137 34),Z3762,Z4154⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),Z3920,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1430,(R (R Z2934 u59 59) u61 61),Z4012,Z1430⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1802 34),Z3493,(R Z4106 u103 103)⟩,⟨(R u79 Z808 79),Z2226,Z3806,(R u79 Z808 79)⟩,⟨Z1218,(R (R Z2646 u119 119) u123 123),Z3936,Z1218⟩,⟨(R (R Z1499 u95 95) u125 125),Z2990,(R Z4040 u109 109),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1617,(R (R Z3122 u123 123) u128 128),Z4060⟩,⟨(R u79 Z555 79),(R u98 Z1948 98),Z3602,(R Z4126 u109 109)⟩,⟨(R Z964 u84 84),Z2331,Z3875,(R Z964 u84 84)⟩,⟨(R u18 Z1306 18),(R (R Z2748 u119 119) u125 125),Z3958,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1666 1) 34),(R u63 Z3267 63),Z4078⟩,⟨Z628,(R u40 Z2031 40),Z3718,Z4142⟩,⟨(R Z1070 u86 86),(R u40 Z2453 40),Z3905,(R Z1070 u86 86)⟩,⟨Z1398,(R Z2805 u86 86),(R Z3997 u109 109),Z1398⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1742 98),Z3337,Z4094⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z2157 98),Z3769,Z4158⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z3924,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1452,(R (R Z2959 u123 123) u125 125),Z4016,Z1452⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1827 98),Z3538,(R Z4110 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3826,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1239,Z2664,Z3941,Z1239⟩,⟨Z1503,Z3003,Z4044,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1628 u31 31),(R Z3198 u61 61),Z4064⟩,⟨Z572,Z1971,Z3619,(R Z4130 u109 109)⟩,⟨(R u18 Z983 18),Z2341,Z3883,(R u18 Z983 18)⟩,⟨Z1349,Z2755,Z3983,Z1349⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1692 65) 98),(R u63 Z3271 63),(R Z4082 u107 107)⟩,⟨(R u79 Z645 79),Z2076,Z3735,Z4146⟩,⟨Z1129,Z2511,(R Z3909 u112 112),Z1129⟩,⟨Z1403,Z2898,Z4003,Z1403⟩⟩,⟨⟨(R Z401 u104 104),Z1754,Z3424,Z4098⟩,⟨Z791,Z2174,Z3786,Z4162⟩,⟨Z1189,Z2594,(R Z3928 u103 103),Z1189⟩,⟨(R (R Z1470 u31 31) u61 61),Z2965,Z4030,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z516,Z1852,Z3560,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2242,Z3837,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1251,Z2673,Z3946,Z1251⟩,⟨Z1513,(R Z3017 u90 90),Z4048,Z1513⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
