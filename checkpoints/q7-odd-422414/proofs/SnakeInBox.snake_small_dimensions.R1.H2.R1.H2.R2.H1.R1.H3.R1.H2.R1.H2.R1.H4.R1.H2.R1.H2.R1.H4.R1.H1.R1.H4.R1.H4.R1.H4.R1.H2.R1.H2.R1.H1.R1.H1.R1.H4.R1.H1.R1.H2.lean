import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (lf 126455112851590) (lf 12322848423038629232654) (lf 3227907)) (node (lf 5301723143) (lf 401449) (lf 51133398278219) (lf 3440961)) (node (lf 47832447049751) (lf 3825655849) (lf 13282160193960348811304) (lf 3342701)) (node (lf 1286173) (lf 4094107681) (lf 133605898215603) (lf 128653330300956))) (node (node (lf 11208302727) (lf 15637815465) (lf 63227623530515) (lf 3244315)) (node (lf 97316511015049) (lf 63225878470707) (lf 68725718605853) (lf 3359055)) (node (lf 7896026205551422750854) (lf 136901614280857) (lf 1630361895557480490) (lf 3252619)) (node (lf 17044242358287) (lf 56630151012359) (lf 136905641320629) (lf 102266795671606))) (node (node (lf 1812062219) (lf 129204227498123) (lf 5973385299) (lf 3162407)) (node (lf 10134659219) (lf 3825639475) (lf 194620672491619) (lf 3440987)) (node (lf 1269787) (lf 103916399648939) (lf 1639378441600868396) (lf 3506559)) (node (lf 2214830105) (lf 1663051) (lf 136905574121656) (lf 131953878499386))) (node (node (lf 7453250302387237781643) (lf 15906250925) (lf 119311441649815) (lf 3408183)) (node (lf 99516339658901) (lf 1499191) (lf 128108608643239) (lf 3506535)) (node (lf 120407194837147) (lf 8389107741) (lf 16175169768) (lf 113259898847256)) (node (lf 1482925) (lf 129206509461643) (lf 139104597410012) (lf 136354072559706)))) (node (node (node (lf 1204363) (lf 7046766631) (lf 113813011087502) (lf 3326211)) (node (lf 113809185431691) (lf 7583703085) (lf 12765570287955624935450) (lf 3547567)) (node (lf 100615582834835) (lf 66524279136281) (lf 132506789404841) (lf 3482023)) (node (lf 103914386186389) (lf 1441222253529727024) (lf 133605831098546) (lf 100066161770526))) (node (node (lf 13355835527) (lf 8560118009301034123400) (lf 63228026183699) (lf 3440927)) (node (lf 792713258540826760) (lf 11289920813158069854226) (lf 14832853149) (lf 3211601)) (node (lf 84122774184073) (lf 1531963) (lf 129758144512170) (lf 3449251)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 138554908754100) (lf 1490998))) (node (node (lf 5033385995) (lf 1417261) (lf 7852466261) (lf 3162411)) (node (lf 10403111059) (lf 7852204085) (lf 15705358563) (lf 3244381)) (node (lf 50029859676187) (lf 846779546229620890) (lf 16980484331) (lf 100065222246416)) (node (lf 88521357631641) (lf 58829979607051) (lf 1121530463204868280) (lf 1687630))) (node (node (lf 95118293082253) (lf 8707709976289488486540) (lf 118761685827734) (lf 3522871)) (node (lf 17044108140563) (lf 30239992635415) (lf 127558852821158) (lf 3228009)) (node (lf 120407060603019) (lf 103916399599773) (lf 16175136944) (lf 128653061865496)) (node (lf 6912548903) (lf 1941707) (lf 1139544861982818492) (lf 1966192)))) (node (node (node (lf 1543626759) (lf 7046897705) (lf 7583948873) (lf 3514795)) (node (lf 113810124955787) (lf 97318323159184) (lf 120410684874907) (lf 3293509)) (node (lf 100615582834823) (lf 8120639529) (lf 136355080093864) (lf 3424627)) (node (lf 8117414157133615939732) (lf 696393) (lf 68727329415253) (lf 119857371365406))) (node (node (lf 7305658333200028598407) (lf 58827831877675) (lf 133605361377491) (lf 3178785)) (node (lf 1204243) (lf 133603213615283) (lf 6376087639) (lf 3342675)) (node (lf 119307280507017) (lf 32439015923739) (lf 129207784521898) (lf 3375485)) (node (lf 10671579287) (lf 117661570228358) (lf 13872528070710125199416) (lf 136351656640566))) (node (node (lf 11476770955) (lf 4094042157) (lf 48934106587159) (lf 3408175)) (node (lf 14161240211) (lf 12148170901) (lf 57731273482279) (lf 3162467)) (node (lf 32437673615371) (lf 4094124061) (lf 139104396091565) (lf 126453501706256)) (node (lf 88521290514584) (lf 14698537163) (lf 68727329235005) (lf 136353267253326))) (node (node (lf 1140973575) (lf 2886000655) (lf 66526426882121) (lf 3440955)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 1908841) (lf 3391851)) (node (lf 120409073901723) (lf 139100905906333) (lf 63228563054643) (lf 138548666662936)) (node (lf 6912532487) (lf 1941645) (lf 8658067569) (lf 128658296356966)))) (node (node (node (lf 4764917767) (lf 11342766217) (lf 1728595) (lf 3211543)) (node (lf 927828394254614662) (lf 63225610018867) (lf 120960977551514) (lf 3293511)) (node (lf 118209782145171) (lf 136901614297269) (lf 58830516477995) (lf 3228021)) (node (lf 1302559) (lf 56630151028807) (lf 13724918087124272185396) (lf 131951999451166))) (node (node (lf 92919001391241) (lf 58827831861259) (lf 133055538446547) (lf 3227941)) (node (lf 5570224147) (lf 837769598330101906) (lf 6376054815) (lf 3539287)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 68726792478765) (lf 3383707)) (node (lf 1318945) (lf 7047028807) (lf 136905641238713) (lf 119859250413626))) (node (node (lf 13624270987) (lf 12684992683) (lf 12617996333166656897046) (lf 3162419)) (node (lf 46731190542357) (lf 16443187381) (lf 1612345848116297766) (lf 3359079)) (node (lf 50031738707979) (lf 68723570860061) (lf 1974385) (lf 138548129792016)) (node (lf 368681) (lf 14698504331) (lf 14020102025498287898684) (lf 1785946))) (node (node (lf 43432789794827) (lf 166029074677774) (lf 16644776150) (lf 3277117)) (node (lf 47830836371475) (lf 828762948696850582) (lf 66527500755017) (lf 3539307)) (node (lf 8043618172539944263826) (lf 1532063) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 127005875314855) (lf 5302214671) (lf 1056881) (lf 131957099724906))))) (node (node (node (node (node (lf 141838208024582) (lf 138555109113976) (lf 141838208024582) (lf 141838208024582)) (lf 1384489) (lf 113813078204559) (lf 3260675)) (node (lf 5301854223) (lf 401425) (lf 51133398278171) (lf 3473729)) (node (lf 47832446984199) (lf 3825655833) (lf 13282196222757367775272) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 4094042145) (lf 134156727894226) (lf 131951865233436))) (node (node (lf 13355786375) (lf 12416524425) (lf 63228026216531) (lf 3375389)) (node (lf 97316510998665) (lf 63225610002451) (lf 1567303803656110108) (lf 3440975)) (node (lf 1253401) (lf 136901614182553) (lf 130307900137643) (lf 3375481)) (node (lf 10551960966121102983190) (lf 56630687883271) (lf 139104664576181) (lf 113261912113206))) (node (node (lf 2885804043) (lf 129205167022219) (lf 6241820755) (lf 3211559)) (node (lf 10403094675) (lf 4094074931) (lf 194621209362531) (lf 3473755)) (node (lf 17044376608787) (lf 12550824107) (lf 139104396091627) (lf 3539327)) (node (lf 2214830097) (lf 58829979639883) (lf 136905573990584) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 12684992653) (lf 118211661586583) (lf 3424567)) (node (lf 98966248267922) (lf 31339772796967) (lf 128108608413863) (lf 3539303)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 132506990739632) (lf 117657945423896)) (node (lf 12081004712) (lf 129207314768011) (lf 139104597409980) (lf 138553095848026)))) (node (node (node (lf 9799024774) (lf 3825606697) (lf 13893189774) (lf 3350935)) (node (lf 87420906365063) (lf 7583703081) (lf 12765570287405265141786) (lf 3178821)) (node (lf 118207768879251) (lf 3825639449) (lf 136904835915945) (lf 3539313)) (node (lf 121508719730843) (lf 1441222253529727008) (lf 2007157) (lf 102265185058846))) (node (node (lf 11208417415) (lf 1400875) (lf 12470404365078758055954) (lf 3473695)) (node (lf 792721505079378060) (lf 11289920815357093109778) (lf 139103053766813) (lf 3244369)) (node (lf 101715094462613) (lf 33539064487979) (lf 1062978719843958954) (lf 3506553)) (node (lf 10805829787) (lf 118211393151111) (lf 138555110105268) (lf 126456051843126))) (node (node (lf 5033517067) (lf 3288703019) (lf 7852499029) (lf 3244331)) (node (lf 12013723795) (lf 4094074901) (lf 16242229475) (lf 3293533)) (node (lf 50031738724379) (lf 1548349) (lf 139104127639725) (lf 102264245534736)) (node (lf 88521357631633) (lf 1486237360290619402) (lf 2072701) (lf 126457662455886))) (node (node (lf 10537279629) (lf 3288686631) (lf 118211594469526) (lf 3211577)) (node (lf 30238247673875) (lf 1396146674501828646) (lf 1044962122311188646) (lf 3309929)) (node (lf 120409073885339) (lf 139100906021037) (lf 132506990739632) (lf 131951596797976)) (node (lf 56628540153895) (lf 1663117) (lf 1056863) (lf 1982578)))) (node (node (node (lf 2617368583) (lf 89464347826477860678582280) (lf 7583948817) (lf 3547567)) (node (lf 113810124955783) (lf 131953275011240) (lf 120960977617098) (lf 3342661)) (node (lf 118207768879239) (lf 8120639513) (lf 136355549880488) (lf 3473779)) (node (lf 8117414157133615939724) (lf 21743960136) (lf 68727329415221) (lf 1294366))) (node (node (lf 22541666230281) (lf 3959775243) (lf 120410953375891) (lf 3244321)) (node (lf 1812111379) (lf 133602810945683) (lf 6376087631) (lf 3359063)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 1941613) (lf 3391869)) (node (lf 10671579279) (lf 126457663250566) (lf 13872528070710125068344) (lf 138550679928886))) (node (node (lf 13624254603) (lf 7315267629) (lf 48934106488855) (lf 3440943)) (node (lf 14161436819) (lf 16443154611) (lf 57731273252903) (lf 3260771)) (node (lf 50029859659787) (lf 8389107771) (lf 16175177901) (lf 128652524994576)) (node (lf 88521290514576) (lf 15772278987) (lf 14020102025498824900700) (lf 138552290541646))) (node (node (lf 2080514063) (lf 166029477363750) (lf 66526426882073) (lf 3473723)) (node (lf 30238247673863) (lf 12416639155) (lf 66528037642343) (lf 3441003)) (node (lf 120409073868947) (lf 851282596235411612) (lf 1666395641519816786) (lf 86871887822876)) (node (lf 56628540137479) (lf 129757137682572) (lf 1056893) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 15637749927) (lf 50033618231379) (lf 3277079)) (node (lf 1187857) (lf 63225878454323) (lf 120410617757850) (lf 3342663)) (node (lf 118208171532423) (lf 101717107875993) (lf 1630362445917470794) (lf 3277173)) (node (lf 18144022454295) (lf 56630687899719) (lf 13724936101522781667380) (lf 133051511095326))) (node (node (lf 92368641532038) (lf 10994736881380184383498) (lf 119861130453138) (lf 3260709)) (node (lf 3422773267) (lf 1089971177462849682) (lf 6375989279) (lf 3178841)) (node (lf 7969822186296669536392) (lf 12685107379) (lf 68727060930605) (lf 3408255)) (node (lf 2214846493) (lf 729161) (lf 136905641107641) (lf 1523770))) (node (node (lf 11476885643) (lf 15906218155) (lf 12617996333166656798742) (lf 3277107)) (node (lf 86321931657363) (lf 12685058197) (lf 1612345848116068390) (lf 3408231)) (node (lf 85232590957988797898440714) (lf 4094074909) (lf 62129722695729) (lf 86871619387416)) (node (lf 160532187676712) (lf 15772246155) (lf 139104664527037) (lf 126458467762266))) (node (node (lf 5301723147) (lf 1450033) (lf 14564376728) (lf 3350935)) (node (lf 47832446984211) (lf 1515577) (lf 66527500754985) (lf 3178861)) (node (lf 8043618172539944263818) (lf 1499295) (lf 134706483716307) (lf 119857237147676)) (node (lf 127004935774343) (lf 5302181903) (lf 3162371) (lf 136355146301546))))) (node (node (node (node (lf 1138823) (lf 3288670247) (lf 13893189830) (lf 3285391)) (node (lf 81605370651179753903570950) (lf 925745) (lf 12765570287955625001034) (lf 3506497)) (node (lf 84023517438318590189256710) (lf 8120639543) (lf 13282196226605859799080) (lf 3375473)) (node (lf 121506840682651) (lf 3825606689) (lf 134156727894194) (lf 136349911810076))) (node (node (lf 10134610055) (lf 15637881001) (lf 50033618214931) (lf 3359007)) (node (lf 6493974569610265067656) (lf 63225878437907) (lf 1567320846287667228) (lf 3457359)) (node (lf 84628054252200188107210772) (lf 833265998702641304) (lf 129207851638955) (lf 3408249)) (node (lf 10551960966121102983182) (lf 12027664488512367419398) (lf 139104933028021) (lf 117659958689846))) (node (node (lf 5033287691) (lf 102266125508746) (lf 7852433491) (lf 3309863)) (node (lf 12013707411) (lf 7852171315) (lf 194621209395299) (lf 3490139)) (node (lf 17044376608779) (lf 12550824091) (lf 16175177963) (lf 85771570872336)) (node (lf 2214797329) (lf 50033081278475) (lf 1121530463204868280) (lf 138550948364346))) (node (node (lf 9731940491) (lf 15906349229) (lf 118761685926086) (lf 3473719)) (node (lf 98966516703378) (lf 31339772796951) (lf 127008828350631) (lf 3178857)) (node (lf 120407060603027) (lf 103916399665309) (lf 132506990739632) (lf 1245208)) (node (lf 1368103) (lf 1053962173398212746) (lf 139104597278908) (lf 1884262)))) (node (node (node (lf 1105927) (lf 3288670217) (lf 13893157006) (lf 3449251)) (node (lf 113809185431687) (lf 132503030833297) (lf 121510733439179) (lf 3195205)) (node (lf 87421443301511) (lf 8120639541) (lf 136905372803241) (lf 3359091)) (node (lf 6936696433977169445004) (lf 1441222253529661472) (lf 68727597867123) (lf 113260301500446))) (node (node (lf 13355901063) (lf 3959791659) (lf 12470512451469814947858) (lf 3490079)) (node (lf 792721505079378056) (lf 100617462112403) (lf 16980353181) (lf 3342673)) (node (lf 101715631349911) (lf 33539064487963) (lf 129758144315562) (lf 3187075)) (node (lf 10805829783) (lf 127007486173319) (lf 2039929) (lf 128655075131446))) (node (node (lf 9597722763) (lf 4094009387) (lf 1761367) (lf 3309867)) (node (lf 14161207443) (lf 12416622771) (lf 16242262243) (lf 3318163)) (node (lf 32437673615379) (lf 4094124085) (lf 15906726061) (lf 113259361976336)) (node (lf 88521357598865) (lf 1486246156383641610) (lf 68727329366109) (lf 128656685744206))) (node (node (lf 11611119757) (lf 3288686607) (lf 1777753) (lf 3359035)) (node (lf 17044108140551) (lf 1396146674501828630) (lf 127558852591782) (lf 3342697)) (node (lf 120407194820755) (lf 139100906021021) (lf 1990771) (lf 133051108442136)) (node (lf 3691307015) (lf 1941725) (lf 25636634718) (lf 2031736)))) (node (node (node (lf 4764852231) (lf 11879653543) (lf 184723188547600) (lf 3383707)) (node (lf 711647915559436422) (lf 1466419) (lf 990912328639266970) (lf 3162439)) (node (lf 118209782161559) (lf 94300641405253634983526424) (lf 1925227) (lf 3506547)) (node (lf 8117414155484147122316) (lf 1630279) (lf 68727597867093) (lf 126454441230366))) (node (node (lf 84122371432583) (lf 7181131819) (lf 133605092909203) (lf 3178789)) (node (lf 1812127763) (lf 133602945163411) (lf 6376087583) (lf 3424599)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 68727060930667) (lf 3416479)) (node (lf 10671546511) (lf 126458200121478) (lf 13872528070709319761976) (lf 113262180548666))) (node (node (lf 10403045515) (lf 7315365933) (lf 47834326425623) (lf 3457327)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 56631493189671) (lf 3309923)) (node (lf 50031738740763) (lf 68723570860085) (lf 16980484269) (lf 131951059927056)) (node (lf 88521290481808) (lf 13893197963) (lf 14020102025498824900668) (lf 1753174))) (node (node (lf 5301739535) (lf 166029477363726) (lf 12691900403601361141784) (lf 3506491)) (node (lf 47832447000599) (lf 12416639143) (lf 62129454243913) (lf 3457387)) (node (lf 120409073868939) (lf 1135011022429913260) (lf 1666395641519816754) (lf 100066027552796)) (node (lf 10847144912192706764806) (lf 1695823) (lf 8658034801) (lf 136354877866086)))) (node (node (node (lf 9597689991) (lf 12416589993) (lf 63227757764691) (lf 3375385)) (node (lf 79724190736521) (lf 63225475784723) (lf 1810525) (lf 3244363)) (node (lf 118209782145159) (lf 136901614297257) (lf 1630362445917470762) (lf 3309941)) (node (lf 18144022454287) (lf 56630687948871) (lf 13724936103172250435636) (lf 136350046027806))) (node (node (lf 92369178402950) (lf 102815948431499) (lf 133055269986450) (lf 3309861)) (node (lf 5570256915) (lf 1089973376486105234) (lf 1859683) (lf 3359067)) (node (lf 7969822190145161576584) (lf 12685107371) (lf 1639371844329750572) (lf 3441023)) (node (lf 2214846489) (lf 860233) (lf 136904835801273) (lf 126456320278586))) (node (node (lf 13624369291) (lf 12685025453) (lf 12617996332616565440534) (lf 3309875)) (node (lf 99516071190675) (lf 16443220149) (lf 1612345298024710182) (lf 3424615)) (node (lf 87421711769747) (lf 8389107765) (lf 13577380161132188991536) (lf 100065759117336)) (node (lf 1417385) (lf 129207314800843) (lf 139104664395965) (lf 128657491050586))) (node (node (lf 2080497671) (lf 401453) (lf 16644776088) (lf 3375425)) (node (lf 30238650327047) (lf 3825655861) (lf 66528037642313) (lf 3244397)) (node (lf 8043618171440365453450) (lf 12483739806) (lf 134706483716275) (lf 1277980)) (node (lf 127005875298439) (lf 6375989263) (lf 3187075) (lf 138554169589866))))) (node (node (node (node (lf 1204359) (lf 3825541159) (lf 113813011087502) (lf 3293443)) (node (lf 87420906365067) (lf 7583703057) (lf 12765570287955625000986) (lf 3522881)) (node (lf 87421443301523) (lf 66524279136297) (lf 136905372803303) (lf 3457393)) (node (lf 86322065875085) (lf 8657510449) (lf 134156727763122) (lf 138548935098396))) (node (node (lf 11208351879) (lf 15637749897) (lf 63227757748243) (lf 3408159)) (node (lf 720655664502898824) (lf 11289668611578937106450) (lf 16980353243) (lf 3490127)) (node (lf 84628054252200188107210760) (lf 1116994424628740264) (lf 129758144512202) (lf 3424633)) (node (lf 10551960966121102950414) (lf 12027736546106405347334) (lf 136355885498548) (lf 119858981978166))) (node (node (lf 2885902347) (lf 128654404575370) (lf 6241853525) (lf 3457321)) (node (lf 14161191059) (lf 4094107701) (lf 133606435250403) (lf 3178845)) (node (lf 32437673631771) (lf 12550758555) (lf 132507057873069) (lf 86871082516496)) (node (lf 10625473221738958618640) (lf 58829174300683) (lf 136904768684216) (lf 119860592590926))) (node (node (lf 10537246859) (lf 15906218125) (lf 118761685926038) (lf 3506487)) (node (lf 1237015) (lf 31339772698647) (lf 127558852821190) (lf 3211625)) (node (lf 102814874558603) (lf 139100906021045) (lf 16175169712) (lf 126454038577176)) (node (lf 3691323431) (lf 1810635) (lf 139104060407996) (lf 1917034)))) (node (node (node (lf 1006706695) (lf 7046832169) (lf 113813011087502) (lf 3482023)) (node (lf 113810124972175) (lf 132503030800529) (lf 121510733439131) (lf 3227973)) (node (lf 118208171548823) (lf 3825541145) (lf 131957033582760) (lf 3391859)) (node (lf 8117288054694580748428) (lf 1441222253261226016) (lf 66528306159669) (lf 117658348077086))) (node (node (lf 13356032135) (lf 7181017131) (lf 12470512453668838203410) (lf 3522847)) (node (lf 792721505079361672) (lf 133602945179827) (lf 138553297944732) (lf 3293523)) (node (lf 101715094462601) (lf 33539064422427) (lf 1062978719843958954) (lf 3219847)) (node (lf 10805829775) (lf 127008023044231) (lf 13872528070710125199448) (lf 131953610063926))) (node (node (lf 10403029131) (lf 7315234859) (lf 48934106587207) (lf 3359023)) (node (lf 12013756563) (lf 12685058227) (lf 1892455) (lf 3514795)) (node (lf 50029859659795) (lf 4094124077) (lf 16980517101) (lf 1179664)) (node (lf 88521223381137) (lf 1486246157188947978) (lf 68727329366077) (lf 131955220676686))) (node (node (lf 1171471) (lf 3288653839) (lf 66526426882133) (lf 3391803)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 127008761233574) (lf 3359083)) (node (lf 120407194820747) (lf 139100905971869) (lf 64329148424243) (lf 136349643374616)) (node (lf 6912663591) (lf 1810573) (lf 8658067577) (lf 2064508)))) (node (node (node (lf 2617434119) (lf 12416524455) (lf 184725470248976) (lf 3211535)) (node (lf 927820697673220230) (lf 32439284441139) (lf 120960977617050) (lf 3211591)) (node (lf 118208171532435) (lf 101717107974297) (lf 59930564976683) (lf 3539315)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 68727597867061) (lf 128653464518686))) (node (node (lf 92918464454791) (lf 7181000715) (lf 133605361344659) (lf 3195173)) (node (lf 3422740499) (lf 133603213598867) (lf 6376054863) (lf 3490135)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 62129722712109) (lf 3359103)) (node (lf 720663361889681550) (lf 5973286983) (lf 136905641238745) (lf 117660227125306))) (node (node (lf 11476787339) (lf 11879686315) (lf 12617996333166656897094) (lf 3522863)) (node (lf 29139004497941) (lf 12416622741) (lf 1612345848116297798) (lf 3342691)) (node (lf 50031738707987) (lf 68723570860077) (lf 1135039063399415980) (lf 136349106503696)) (node (lf 88521156264080) (lf 15772377291) (lf 14020102025498824769596) (lf 133055269191766))) (node (node (lf 2080497675) (lf 166029477330958) (lf 136903762043033) (lf 3522875)) (node (lf 30238650327059) (lf 12282290327) (lf 62129454243881) (lf 3506539)) (node (lf 6862900449933387776138) (lf 1532087) (lf 1666395641519685682) (lf 102265050841116)) (node (lf 100616656707719) (lf 5302214727) (lf 1056889) (lf 138553901154406)))) (node (node (node (lf 10134560903) (lf 11879653513) (lf 63228026200147) (lf 3522841)) (node (lf 97316511015053) (lf 32439284424723) (lf 68725718605909) (lf 3342667)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 1630362445917274154) (lf 3342709)) (node (lf 18144022421519) (lf 47834057990151) (lf 139104933028083) (lf 138549069316126))) (node (node (lf 1138699) (lf 129205167038635) (lf 133055538421906) (lf 3326245)) (node (lf 5570453523) (lf 1482805) (lf 63229100089443) (lf 3391835)) (node (lf 7969822190145161560200) (lf 12685107355) (lf 1639378441399517228) (lf 3473791)) (node (lf 2214846481) (lf 7047159881) (lf 136905574121688) (lf 128655343566906))) (node (node (lf 13624500363) (lf 11879686285) (lf 119311441748167) (lf 3359031)) (node (lf 99516339626131) (lf 16443154581) (lf 128108608643271) (lf 3457383)) (node (lf 87421711769739) (lf 8389107757) (lf 132507057856689) (lf 102264782405656)) (node (lf 1482921) (lf 120410416439435) (lf 139104127525053) (lf 131956025983066))) (node (node (lf 43432789794823) (lf 7583703085) (lf 1794139) (lf 3408193)) (node (lf 47830836371463) (lf 66524279136309) (lf 66528037642281) (lf 3309933)) (node (lf 8043618172539877081226) (lf 4094107697) (lf 134706483585203) (lf 126454307012636)) (node (lf 100066833784966) (lf 43435743043599) (lf 3195139) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b62402c2870e9d 0x1ce431246d98e72 0x194a403c67d0c4b 0x202e36e88098e52) (w 0x1ec40f784dd04e6 0x15c205480d8fea 0x1f9427987ec901f 0x204e39c867c9023)) (q (w 0x1a1a40ac1550345 0x184434246878c26 0x1c9a342c62d071e 0x205e34087278e52) (w 0x103240cc38f0b62 0x5543dd481b804a 0x207e26384e6903b 0x16ba410c7390c9d))) (q (q (w 0x1cdc2f6482389e6 0x1ce439148258c2a 0x20a6037840a904f 0x19b2415c7390e6d) (w 0x1b3431e466d8e72 0x20b61c981db0d22 0x1374417c60f0dbd 0x1ffc142880c9063)) (q (w 0x20ae4158722901b 0x20d641188338bda 0xe3c327c8130c9d 0x209e413865e906f) (w 0x101241cc3dd0925 0x86c289483b8752 0x20fe39c8704907b 0x102a395c6110e55)))) (q (q (q (w 0xf4c205484180aa 0x2116309862e9087 0x1bf2423c08d0819 0x212629f86390e42) (w 0x1032425c1ef04e5 0xa141c7484d804e 0x21463a085ec909f 0x18bc2f686130e85)) (q (w 0x1954384862a8c5f 0x20de41b827290a7 0x103242ac3950819 0x12c43ec4857811e) (w 0x5540d248598faa 0x217602a849890b7 0x217e3ec84b50f25 0x1e2c430c23504e9))) (q (q (w 0x21960df874e90c7 0x1962433c2b70015 0xaa431a86598e5a 0xc14175486983b6) (w 0x21b61a9838890d7 0x692437c2d90b55 0xb3415c487190a6 0x21d6336867c90e7)) (q (w 0x1a3a43bc5430ac1 0xe4c36488798e42 0x171a43ec4a310f7 0x167c2c3487f88ee) (w 0x185630a87309103 0x1a9a352c7090d49 0x183433146a78d9e 0x1ccc39a867e9107))))) (q (q (q (q (w 0x5940b4800a910b 0x1af639c86bc910f 0x19ba444c6110ce9 0x222e313866f8e6a) (w 0x1fba444c8890d89 0x1fba446c7bb06da 0x59c005488f8be6 0x1cc2449c1631123)) (q (w 0x1cf42f648958d7a 0x129c1e884988e7b 0x22663078654912f 0x1f2244dc68304ee) (w 0x1f5244ec00b0122 0x2084398489f896e 0x5ec00481789143 0x5ee39c865e82f3))) (q (q (w 0x16ca32fc82705dd 0x5ec33e472b8e56 0xa5419a48a385de 0xbbc3088666914b) (w 0x1ca435a48a78c5a 0x1aca454c6290d6b 0x220c31446b38e72 0x1954384873e9157)) (q (w 0x22b613b86558bda 0x1ada32bc6130cad 0x1cd4399472b8e56 0x1846308862c915f) (w 0x1fb2316c4770b85 0x22ce3d488b1860a 0x76c335872f0c6d 0xaac302865a8cd7)))) (q (q (q (w 0x1a2c1c946058c76 0x76c305863e916b 0x18fe06684968c17 0x1e4a45bc59f0b85) (w 0x10cc23348b98972 0x212642481da9177 0x161245ec66f0cc1 0x131c29448bf8b3e)) (q (w 0x230e44d838c9183 0x1032462c7350d7d 0x1b7426d48c78752 0x232e2cf85be9193) (w 0x2322466c6a50c55 0x17bc3f6460d8c1a 0x233e2fa87ec9193 0x1fb2468c54f0acd))) (q (q (w 0x42c09d48d38bee 0x198e404866291ab 0x1f6a351c7290d45 0xd443c348098846) (w 0x204c39b48d786a6 0xd8439bc5ed071a 0x1ef41a8877e91b3 0x237627984da91b7)) (q (w 0xc52342c685034d 0x22e43ea43158cd6 0x22e625f87968cd7 0x1fac46fc4bf0fcd) (w 0x238e16880e491c3 0x1f62472c4a9031d 0x652473c77d0292 0x1582474c4ad06e2)))))) (q (q (q (q (q (w 0x1b3c3a048eb8aa6 0x23b631781a68e83 0x1c1a467c8cf0fd1 0x14b426647078c1e) (w 0x12843ec48ef80ba 0x14b2478c77d0fde 0x1bba479c25904ca 0xeb420648f58e72)) (q (w 0x23e6278856891ef 0x23ee1ac8235066d 0x17ac141889b071d 0x23fe20c849a91fb) (w 0x240627885690fd1 0x1c32481c7290e21 0x14cc2b347398e72 0x241e2998562920b))) (q (q (w 0x1bba484c3ab0819 0x78419346ef9026 0x7bc3ed481383ba 0x23d4398490b8f4e) (w 0x175c30a870c921b 0x1c3639185b48c2b 0x1c92487c02d0819 0x12cc3ec4725915e)) (q (w 0x1cb42fd49118f92 0x76c00186351227 0x245e1178237122b 0x1c3a48cc58d0f39) (w 0x159c3f4491b8e6a 0x247e13d8566923b 0x1b6a490c23504f1 0x1fea387c70f0e6a)))) (q (q (q (w 0x24643cf4923860a 0x9d4327838c9233 0x17ac1418353124b 0x17f42fd8002924f) (w 0x17f61ef840a8bf7 0x16d2494c16d0015 0x2a495c2ef104e 0x41c086892d8bfa)) (q (w 0x24c639a8650925f 0x24ce18183050edd 0x1f0a43ac875066d 0x5c424b4935846a) (w 0x184e3098676926f 0x1cc233bc1ef09b9 0x183c33249398cda 0x16c02e85308c1f))) (q (q (w 0x24ee1ee840a8ccb 0x24f602b80590a61 0x1c3249fc305071d 0x150c294470d89e6) (w 0x1a8641f86a09283 0x20fe3e484bb0f25 0x250e2c5834b0bc9 0x178245ec8bd05d5)) (q (w 0xa842bc49458a86 0x25262538492928f 0x179244fc89f0f91 0x5cc24b494b8b16) (w 0x253e38486f4929b 0xb742f049518ce6 0x183c36f49538bce 0x1b7e26e82eb0c1f))))) (q (q (q (q (w 0x147a4aac2a10669 0x254419b4957846a 0x1cd437849598a3e 0xcdc4a8851c92b7) (w 0x1c4439486f292a3 0xcca388c5730a36 0x24c4378495d8c26 0xfd4049889c8de3)) (q (w 0x7bc17549319222 0x258613d856892bf 0x1d524b1c3dd0935 0x17623aac2850506) (w 0x10c424d49658a6a 0x1ca639486dc92cf 0x202e139880b09b5 0x15842b382210a21))) (q (q (w 0x25a61d5846a8a23 0x247a4b5c66304e5 0xf9c24b496d8a66 0x171c16c85a892df) (w 0x6bc20549718b7e 0xd6430a857692e7 0xbba30ac5eb0542 0x16fa307c4db0c1e)) (q (w 0x89428749758b16 0x126a4bbc5bf0b86 0x253c28f497987c6 0x9d445085d892f7) (w 0x22862f582350a6a 0x1a2a4bec89904e9 0x1a2e1c980031226 0x244e14b829f1229)))) (q (q (q (w 0x25424bfc2dd0b55 0x12f42c24951846a 0x7bc4b582f09303 0x25ae3f487a9050a) (w 0x260e25383d70931 0x170a4c2c3dd0809 0x76a4c3c5bf044a 0xfbc05446058c0a)) (q (w 0x25be4b7849a9313 0x262e25c80f10345 0x16ca4c6c7350c4d 0x1634415c5ed1056) (w 0x2646462873a931f 0x1a2a4c9c5ed090a 0x22ac0d34995878a 0xd841c548ab85da))) (q (q (w 0xcc42bc49978be6 0x14d428d49998a42 0x2676011803c9337 0x1afa4cfc5070ad1) (w 0x21e435546bf931a 0x1a2a20ac4150726 0x23e2355c4250836 0xe3c2da887984f6)) (q (w 0x524244498d8626 0xfb42b049a18786 0x1b1436788509347 0x1bd438486c2934b) (w 0x1bd61e18521090a 0x2bc055801d0079 0x269e1d4846a803b 0x1c52420c05d1081))))))) (q (q (q (q (q (q (w 0x1c5636285730d9e 0xf34304867b0d3d 0x152429349a98006 0x161a4d6c3d31357) (w 0x10224d7c58b052a 0x1424274440980de 0x85410049b183f2 0x17b43a086b69367)) (q (w 0x205631788148e83 0x1cea4dac73b0bd9 0x1cce2f687330e6a 0x1a4c1c947358ba6) (w 0x1cee01a81348d27 0x17624dbc7310ba9 0x2242054885910a 0x1ade36786b69373))) (q (q (w 0x1d0a39fc73f0bd9 0x17b419c89bb8c26 0x19a63448668937b 0x26fe2f682ed0e86) (w 0x119a4e0c0f50612 0x1012016c465005a 0xbc24e1c40b0052 0xecc23249c58cd2)) (q (w 0x270c1da49c7805a 0x4040d149c9880a 0x273627984d69397 0x142c27482170b8d) (w 0x142c0fc84e8939f 0x1684157858493a3 0x1a3e347839293a7 0x2756274802f0761)))) (q (q (q (w 0xeb427749d789ce 0x139c41e84ee93b3 0x276e28385be907b 0x14b24eec59f0bc1) (w 0x55419c49df901e 0x27861e989c88673 0x12224f1c21b0a1d 0x45423e49e582aa)) (q (w 0xe4a4f3c46508d6 0x12f42c146918d22 0x162416985aa93d3 0x20cc2da49eb8b06) (w 0x137410485049067 0x95c2b3420989ae 0x135c278856093db 0x1b1636786c493df))) (q (q (w 0x17b20bac1750935 0x27b429646cf9376 0x27b627884d69377 0xcd24f8c10105d9) (w 0xf844ef46cf8d9e 0x1a8e35186dc93bf 0x1b762f68991090d 0x9ec4c8c4f10ac5)) (q (w 0x27d61d4846493e7 0xe3a4fbc5070ac1 0x31447149f98606 0x24c6498885e91c7) (w 0x208a4fdc5f90fd1 0x1b447448238bea 0x23662f988d891d3 0xa303c6070005))))) (q (q (q (q (w 0x17fc00146098c12 0x180630080028bff 0x76a001c6030005 0x18dc0ed46038c6a) (w 0x18de31c81da8c6b 0x76a31cc63b03b5 0x191c10941db8c7a 0xe4e34683928427)) (q (w 0x84a2f6c7430bd9 0x1a2430f42138e12 0x18ee39686d08c3f 0x190231ec72d0d29) (w 0x1cb432446418e5a 0x17fe39785fe8c8f 0xe4a31ac72f0c69 0x1c8437443938e5e))) (q (q (w 0x1a2639087188c93 0x18da300c7210c01 0x1c8434746378e42 0x1a3e38186d28d1b) (w 0x18e2001c7030005 0x1b3434c46398e06 0x1a6636686ae8d2b 0x181a357c6cd0d95)) (q (w 0x1b3434846078d9a 0x182633d86088d23 0x272a33dc5f310d9 0x16c47746cb8972) (w 0x11c423786908d9b 0x11740d084008da3 0x231435a86a50916 0x1b4e4da873d0e7e)))) (q (q (q (w 0x15742ea837f0b61 0x209438388af0e46 0x802374c73f136a 0xf9c20540218042) (w 0x1c261a8838a8e07 0x1c6621d80d30b09 0x1442390c3ed0acd 0x209433e472d8a9e)) (q (w 0x1d0e303865c8e5f 0xcd2436c3530669 0xf444e448ef828e 0x27f60a486ca9397) (w 0x27fe20088cd0349 0x102a500c35f0c15 0xe5c3454a038782 0x10644f44a05873e))) (q (q (w 0x281e397838e93d3 0x1622442c8850719 0x182436b4a09897a 0x18be31781a29417) (w 0x13c41c788170b69 0x205e2b3856104f6 0x161a506c6090d61 0x284614a8a0f8832)) (q (w 0x2822509c0e7036d 0x2602504c2950832 0x24e419b4981852a 0x285628389a29273) (w 0x15a4299827b1109 0x146a442c5070ac2 0x9741484a1792b6 0x15842b385e70a12)))))) (q (q (q (q (q (w 0xebc2354a198a9e 0x121436286e09437 0x1b861e1839d09ae 0x176250ec72f0715) (w 0x179250fc27b120a 0x162c2b94a2186da 0x1a4437f4a23897a 0x1b9c28046ff8a7a)) (q (w 0x14ec4164a258c6a 0x10641e08492944f 0x28ae20c84669453 0x28b60a484a1090d) (w 0x169a517c2dd0bcd 0x240c3604a3185ba 0x1c5638a84848d83 0x65c0c980c301c5))) (q (q (w 0x28d6014846a9467 0x28c62f08a310bcd 0x264a51bc3e70a4d 0x84428049938786) (w 0x28ee08784669473 0x179a51ec4ad0bcd 0x1c0251fc56704ba 0x33421f4a418c16)) (q (w 0x14f2521c46908ca 0x6b4233453d8dfa 0x10b434c86d4948b 0x131c4f54a478986) (w 0x292e26385269493 0x16bc2da82c90b35 0x293e2d18584949b 0x29460b483e30931)))) (q (q (q (w 0x28e62d78a390b65 0x149a529c2e5054d 0x29a52ac54507ae 0x47450d4a5787d6) (w 0x29661ca84689437 0x8a252dc60b0dd9 0xcfc2f34a5d8072 0x297e13d80ac867f)) (q (w 0x11a2530c3e71495 0xac42c24a63875e 0x19f41c74a658b46 0x29a606d80d494cf) (w 0x29ae24c80d10879 0x29b614583110cf5 0x2652537c3530e6d 0xe7422b4a7181fe))) (q (q (w 0xc44145838894e7 0x175c2cb8595144e 0x13c44834a758bb2 0x28ae0738a2a920f) (w 0x28c253bc4190aed 0x3040724a798a9e 0xe2a53dc13d027e 0x149a4a1c82b1286)) (q (w 0x150c4fb4a7d87da 0x2a0601781fe94ff 0x139a541c54f0bc1 0x170a540c4e91502) (w 0x2a02542c2fb08da 0x13a44e785c705ea 0x2a1e2a2856085eb 0x2a2621380f908b9))))) (q (q (q (q (w 0x912545c5450a4d 0x149c298854d00b6 0x2a3e08e8a62951b 0x179a535ca6b0925) (w 0xe2a548c54b11e6 0x59424b4a9386a6 0x2a5e1a9838c952b 0xbe254cc50705e9)) (q (w 0xc642e04a9b852a 0xf5c4d54a9d8b4a 0x16941b385e49357 0x260c2a4833e953f) (w 0x1cf448185729543 0x2a9610e85689547 0x179a553c4f109b5 0x2aae2a58aa986e2))) (q (q (w 0x171a556c31d0b8d 0x150c2868563043a 0x2ac601c813c955f 0x16a2559c2570521) (w 0x14a255ac50f03be 0x108c5394ab7897a 0x10dc2c447418e82 0x2ae625389dc94e7)) (q (w 0x178a55dc2650bc9 0xfa42494abd8a66 0x2b062188abf87da 0x2b0e2d082b10b0d) (w 0x29255ccac11571 0x15442f14ac180d2 0x2b1e2a789dc958b 0x1c642c14ac9894e)))) (q (q (q (w 0x2b2e1e984048e33 0x139a566c2210a1d 0xf4441d4acf8752 0x2b4e1e88a6a95a3) (w 0x11a256ac25b0489 0x167240dc3ab1036 0x2b5e2b98579058a 0x101256cc28d0acd)) (q (w 0xa2c3054adb87be 0x2b7e254849895bb 0x2b862c982990ae9 0xf84571c80f0a61) (w 0x2a2e1e98a8a95cb 0x2b72573c58d0bad 0x7ac26c4add8512 0x15bc17641eb89f6))) (q (q (w 0x15be08081a689f7 0x135a574c2c110d1 0x9c0ff4aeb872a 0x1a4438e859895db) (w 0x2bbe037840c8b33 0x126a578c3e10815 0x1582579c43702e6 0x141c41d8af587d2)) (q (w 0x2be621a846695ef 0x2bee2b3825d0bc5 0xf042074afd8aa2 0x2bfe2a18566881f) (w 0x15e2580c65b054d 0xf442054b03852a 0x2c1e11c8520960b 0x13b24ecc1fd13b1)))))))) (q (q (q (q (q (q (q (w 0x10dc54a4b0983fa 0x7f41d684ec952b 0x11a406689f49617 0x3244d349f58752) (w 0xc8c2e34b0d81a2 0xd4419b4b0f8a16 0x2c4e17c837c9623 0x170258ac21503fd)) (q (w 0x116258bc50b063a 0x5740db4b198846 0x2c7621184569637 0xcda386c8250e19) (w 0x16942e14b1f9112 0x2c8e1f685e29643 0xcda592c0ef1155 0x16dc2f04b278c26))) (q (q (w 0x144a594c54f0ac2 0x16545134b2b8442 0x52c2434a278b2e 0xac066800a965b) (w 0x2cc61d58468965f 0x2cce30186470475 0x14c259ac3130f61 0x193c13a4b37898e)) (q (w 0xc341ae838a8c9f 0xe2c16485d69673 0xa043014b3b86ba 0x54c3034b3d84fa) (w 0xc2c1c54b3f829e 0xa040ed4b41869a 0x9c58a4b4384fa 0x2d161e08408962b)))) (q (q (q (w 0x124a5a3c0451351 0x17925a4c49901a2 0x15142b34b4b86de 0x2d3e420800a969b) (w 0x29c055821f1339 0x64c061819696a3 0x2bc113801c8187 0x97413085e6803b)) (q (w 0xac42d0858496a7 0x27a64f4899a8563 0x6925aac25d0acd 0x1d925abc149096a) (w 0x2d6618188b308ee 0x14b42eb822b1271 0x102a5adc4c90b16 0xd644a84b5d812a))) (q (q (w 0xeac046840692a3 0x9d44f984d696bf 0x162444c882f11c2 0x8d447d84c90ce6) (w 0x211a4f9c7e50a2a 0x129c24b48478756 0x46408e800a96c3 0x25c455a897696c7)) (q (w 0x2d96299851c956b 0x1712387c70f0ae5 0x2b9400545c58b16 0x261441f866b0756) (w 0x19ac21984310996 0x20fa5b3c85f107e 0x18dc34e4b69880a 0x1194597846896d7))))) (q (q (q (q (w 0x20fc568866a965f 0xf445b44b6d90be 0x2d6a5b4c85f107e 0x1eec2c4858706b2) (w 0x1df40058173019e 0x1fbc24e84a91082 0x2afc4a484930282 0x2db42f583d112de)) (q (w 0x19ac41f8b690756 0x29f441c4b5b90be 0xe544f9483987a2 0x252441c87e70fde) (w 0x2afc5b68b5b0996 0x1bc254877d0282 0x5cc3dd80cf0816 0xeac24988410016))) (q (q (w 0x20fc5b483d10936 0x25424f9c66b10be 0x1eec4f987e90a6a 0x21043be800b02e6) (w 0x126c24981410952 0x23843f387ef0756 0x2da41e889491072 0x20fc42f84cb0cd6)) (q (w 0x5ce5b687e516b6 0x2da241cc0890015 0x25260b9866b08be 0x206c205885d0015) (w 0x217c0b98433107e 0x2a42ec9490cd6 0x252442e83df1036 0x217c0b98433107e)))) (q (q (q (w 0x201448e485d8cd6 0x195c13b880584f6 0xfb40f784dd0dc6 0x2c1ca806f0112) (w 0x10cc4e184050816 0x123441f883b0fca 0x19ac42f817310ba 0x25260468838923b)) (q (w 0x217c0b98433107e 0x129c42e49518cd6 0x6fc49349f390be 0x1d3c1bb87bb046a) (w 0x1ea43f3806f12a2 0x10c45b388e1123a 0x123441f883b0fca 0x19ac42f817310ba))) (q (q (w 0x102c3c989f30fde 0x5cc42e848d107e 0x21d41c6417390be 0x12a425388d68cd7) (w 0x228c1c7483f9222 0x217e08d800a90bb 0x16242c182d30571 0x228e29c85d490eb)) (q (w 0x1d3a470c3b308d5 0x10c42c4491d8826 0xa5415089278fd6 0x160c169858892a3) (w 0x93448a49f38862 0x27cc15c858896b7 0x5bc49449f38862 0x2d9e48881731253)))))) (q (q (q (q (q (w 0x7fa42ec30310b9 0x86e27384ef0436 0x14445b4c3e90815 0x282e50584c496db) (w 0x8cc00880b70542 0xbbc17584dd046a 0x5ec36c827304ee 0x17ac1c7867d1042)) (q (w 0x8d41394b6f83de 0xd440e1838c96e3 0x2dd606d813896e7 0x22cc181876508ee) (w 0x29a25bbc7a905f6 0x7143f58765086a 0xbac47e82950542 0x19f45b9877d16ee))) (q (q (w 0x9dc32988211106 0x1eec1bd87a90bd6 0x1bc42c811706f2 0x23c3a782830366) (w 0x133247ec1731222 0x86c4d384351596 0x7bc5bbc7e50752 0xdec3d4891111fa)) (q (w 0x21640b98117000e 0x2d665ac87a891fb 0x136c5b688110fd1 0x19f43b286d908ee) (w 0x17ac5b783890382 0x1b661ca835103de 0xa143f48b690acd 0x119c5ac86d904f6)))) (q (q (q (w 0x3443f2877d08d6 0x23f40db8b0d02ba 0x1ea442c8911022e 0x5cc1bc87bb06f6) (w 0x21041d5800a8db3 0x24c40b981b7081a 0x23f642c89110db2 0xc0c14181c516dd)) (q (w 0x102c0298b5096d3 0xea43f28b690e9e 0xde43dd8911072a 0x1b6408d800b1262) (w 0x216447e810f0eca 0x10340b9837b0f52 0x1b6648886d91262 0x126247ec37b02e5))) (q (q (w 0x1f9c1ee852d07da 0x1fba498c22b046a 0xd2c1a98191094e 0x31c3f582a10666) (w 0x14825b4c6d9086e 0x100c3f384ef097a 0x2da424d83c107ba 0x256c33e8b730efa)) (q (w 0x9d432888210cde 0xa0c1bc87bb1262 0x23c049874f113a 0x1b640b985eb00de) (w 0x7bc3f281e507ea 0x1b6458288fd0f52 0x227604988f68807 0x7bc3f284031252))))) (q (q (q (q (w 0x23f43d486d902e6 0x9ec14289008807 0x2264417827309b6 0x1f9c11a83370ce6) (w 0x270c20683dd072a 0x1df41a881410806 0x1f940b887bb02c2 0x1b64494809311ee)) (q (w 0x1bc509417182e6 0x20840bd827705de 0x19ec44b87ee9203 0x6da498c1710db2) (w 0x24be36c8173125e 0x2dcc3be83d115bd 0x1d94497808f0e9e 0x5cc2f589310606))) (q (q (w 0x5c447e87a90db2 0x1bc49787649263 0x208448082770606 0x1ea40b989310cfa) (w 0x100e0b8840311fa 0x89c206892f1339 0x1d3c2b4808f015a 0x9ec14282830fd2)) (q (w 0x1eec0b881730806 0x25ba0b8c17306f2 0x21c00584038866 0x23f60b9889f0116) (w 0x1fac20c84bd128d 0x227c4b3849b0a62 0x8d43f383d7125f 0x208439c82750456)))) (q (q (q (w 0xc0c0e2838f0cfa 0x1eec1bd87a90bd6 0xa0c0b9806f06f2 0x1f92498c8fd0e9e) (w 0x15e40f784bd09de 0x24060b987391202 0x20fc4a3c94b0fdd 0xe2433d85b30696)) (q (w 0xa84480867d0e46 0x2d6423b87eb0fda 0x11a420c843108da 0x17ac013802908d6) (w 0x1eec1bd87a9113e 0xa0c0b981b506f2 0x24c43b288fd0e9e 0x1df2480c6d902e2))) (q (q (w 0x1eec2f58b730952 0x24c6141817306f2 0x24bc4cec2350fcd 0x208439c82751427) (w 0x15c24c89310cfa 0xa0c480809700b2 0x1b6403788fd0e9e 0x1eec0b8837b0f52)) (q (w 0x1fba47ec17306f2 0xccc4b583530a86 0xf8c293892f0456 0x86c3f284bf0fce) (w 0x19bc48d8579097a 0x1fac15082ed0cc2 0x1eec20c843108c6 0x45c00580e706f2))))))) (q (q (q (q (q (q (w 0x43c3b283030236 0x5cc1bd87a9113e 0x19bc41f83329203 0x1fac15082ed0cc2) (w 0x1f9c11a837b0f52 0x19860b983790f76 0x2d0c0ed834f0711 0x7b414f82970c0e)) (q (w 0x19a417782ed03ce 0x12f429086f90d0e 0x1f9c11a866113e6 0x126c24b83c107c6) (w 0x2c181803f1202 0x46c08781170eca 0x17ac47e81b701ce 0xdec3d4889f0db2))) (q (q (w 0x5cc1bc87bb02e2 0x2d0c11986068cc3 0x1a1c3098389066e 0x1b7c371829f052e) (w 0x1b7e0f785eb09ba 0x12f44a888bd0669 0x2d643f281ef0dbe 0x11ac2338395075e)) (q (w 0x1b7e00687a9113e 0x7bc3f283af09dd 0x2d642e148bd83ca 0x22f417582fb1166) (w 0x15e42bb84bd0b16 0xcd433888831206 0x106421887eb0542 0x6c43be83510dbe)))) (q (q (q (w 0x19840a0816116ce 0xdec1bc87a90f76 0x5c444f86d902e6 0x14c456a852682e3) (w 0x19c6378851e8cc3 0x137236cc3a909dd 0xea410d46df872a 0x7c40f489148de3)) (q (w 0x5c40d5817291fb 0x24be59185e49203 0x14b2498c4bf0ae5 0x24b24a8c3c10a66) (w 0x24b64b784331212 0x21724b5c6470c05 0xdec3d4485d850a 0x15da5b3c17315ab))) (q (q (w 0x195c1394b699236 0x2de615082ea96df 0x21427b80330425 0x8b414b86170c06) (w 0x10c3dd85ff0bf6 0x5ec139827705d6 0x3cc33e86831042 0xc0c42e838f01d6)) (q (w 0x5c40dc81990bd6 0xa140f7837907ea 0x414177403382e6 0x181c0ed86190602) (w 0x1c414f82970bfe 0x9dc19a822d0466 0x20840bd866d04e6 0xd445b9814b0cfa))))) (q (q (q (q (w 0x6642f587bb0efa 0x7343a787d902e6 0x24b401987650392 0x11340b881ef050a) (w 0x5cc480837916ce 0x3ce14289f88067 0xce01988c70fc9 0x20da109c45f0819)) (q (w 0x159c181823504f6 0xf4c1f487650fce 0x17ac5b6840b08ee 0xcc3f481710372) (w 0x1f940f783790f76 0x5cc1bd87a9118e 0x9ec278880a8c33 0x1f9c2b38561046a))) (q (q (w 0xe5420583d307d2 0x1f940f7861908d2 0x1ea41bc87bb118e 0xcc3f4817306f6) (w 0xce0b98171035a 0x29544108b710fcd 0x1f94265867d03de 0x1fb413d8885152e)) (q (w 0xfb430a85670b1a 0x20fc25487ef0efa 0x5c40dc85eb094e 0x1fac1bd87a91222) (w 0x5cc1bc87bb093a 0x9cc1158a12835b 0x6ac48888210e72 0x5cc1bd87a902e2)))) (q (q (q (w 0x1a0e5ac85c68c33 0x126c20c81ad0fd1 0x6ac48889670932 0x6b60b9803302e2) (w 0x15dc54b834b128d 0x19bc48d867d0666 0x8d413986511042 0x2c26687e7117a)) (q (w 0x6e42f583d907ae 0x1eec150848d0832 0x25bc21887eb06f2 0x1ea448881710356) (w 0xcca328c17306f6 0x19b4175880b84d6 0xd441c5867d02f6 0x72c3b2877d0606))) (q (q (w 0x1944141874f039a 0x6e42f587bb0542 0x1fac1bd87a906f2 0x5c40d5896f0862) (w 0x6b4328c91102e6 0x7bc26041ad8066 0x1864450863b0af2 0xff420888b50e72)) (q (w 0x1df430a85910cfa 0x20fc25487ef071a 0xa8424c849d094e 0xa143dd87c90ca2) (w 0x106421887eb035a 0xde40d587a912de 0x6e40b985eb06f6 0x6ae019891102e2)))))) (q (q (q (q (q (w 0x6ac0d6c16d0805 0xce019891102e6 0x13ba0d5c46d14b1 0x2a5a1fec0270052) (w 0x6bc01944038506 0x1262019c17102e6 0x17522c8c1610956 0x7bc3f245eb8e4a)) (q (w 0x6bc582889e8c2b 0xcc42c817302e2 0xa5c1aa83328067 0x5ce25f87dc82e3) (w 0xae20d7c4bf0ae9 0xf9c167852f0682 0x34c2a485e10bc6 0xd062cf85850b06))) (q (q (w 0x14be29483e90a61 0x2b9410d845f0761 0x7841224619800a 0x186406983430572) (w 0xae40ef85450a1e 0x1866069852f0686 0x194629383db0489 0x21cc0f085c10c32)) (q (w 0x34c29783430572 0x1d1a30cc5850b06 0x1d32392c0750106 0x1c96392878d00e6) (w 0x1ea239cc08311d9 0x40422c474d8c2a 0x20fe1b0877c906f 0x1a1242cc06b015d)))) (q (q (q (w 0x151c294485d81de 0x6e40578864910b 0x22862fc8800913f 0x8fc29748bd8be6) (w 0x170c16681e310e6 0x160c0698619130e 0xa142ae46198b0a 0x24464ae85ec9203)) (q (w 0x123c21f492d86a6 0x17ae2f585b0891f 0xc2437c86f0b09 0x131c2774031875a) (w 0x257626384e8928f 0x17824fcc39509dd 0x152c2944a139576 0x2aee2a1856294b3))) (q (q (w 0x2d9e30586d70985 0x178a5b8c43511c1 0x12fc3d54b738b3e 0x2df627884e896f7) (w 0x1fa2507c58b141d 0x2dfe3e4891d923a 0x47a5c0c5350f2d 0x78a5c1c467005a)) (q (w 0x278c2e04b8584b6 0x5a424c4b878b52 0x2e2e10e85629713 0x2e3616c82cd0b09) (w 0xa145c7c4f30ab9 0xa3414781e29723 0xb0405b8a529727 0x150c517894494a7))))) (q (q (q (q (w 0x158e2838562945f 0x2e562d283670bc5 0x171a5cbc50d1549 0x150c2f14aa5954a) (w 0x2e6e1e184889733 0x135a351c6a309ad 0x1c1d9470f8e1e 0x17825cec43f1486)) (q (w 0x8942894b9f894e 0x8d428e42258b7a 0x7742898a809743 0x2e9612e81e29747) (w 0x2e9e1d880070875 0x2ea62c282af0c31 0x1fba5d5c05d02fd 0xdc42f448c99192))) (q (q (w 0x20c439f4bad895a 0x11cc3ae4831897e 0x11cc3b24baf8f62 0x34c15e4bb18fda) (w 0x1f522bfc2d30afe 0x2dac1e64bb19762 0x10643628b2c9767 0x2ede2868568976b)) (q (w 0x179a432c8650f25 0x38409f4bb98a92 0x2ef604187a29777 0x2a5a247c0d1091d) (w 0x12d44f24a978be6 0x2b9e2f78ae693cb 0x20da4b2c5f112c9 0x12c458c48378972)))) (q (q (q (w 0x268625989a09633 0x216a516c4b51459 0x12e4544485b896a 0x2ce62f78b389513) (w 0x2e4225cc4b90add 0x12cc3a0456f8bea 0x20d62fa88348e83 0x1bd24c7c5ef131d)) (q (w 0x17cc59d46f58966 0x1b8625b86e09677 0x1ba2369c4bb0da5 0x17dc40b46e98bde) (w 0x26362fb898c902f 0x100a258c4b11639 0x17e407944038be6 0x264e259899281e7))) (q (q (w 0x24b2537c5f314dd 0x129c550492d8be6 0x2c762d585849543 0x1caa51ac0251469) (w 0x2752258c4b10b1a 0x1362395c81f098e 0x144c27449d5897e 0x1fdc27988029723)) (q (w 0x19463288528977f 0x17025e0ca5b0a05 0x13cc3fd4bc385ba 0xec42774bc58fe2) (w 0x2f261e18520978f 0x159a5e5c3dd1385 0x32408f4bcd8aa2 0x2b162d38ac4979f))))))))) (q (q (q (q (q (q (q (q (w 0x1ec233cc6390cf1 0x2ebc3d24bd18b1a 0x2f4e27985b0975f 0x12625eac4310059) (w 0x2b743494bd782d6 0x169c2f14add8822 0x2f6e2d3892e97b3 0x2b9a5eec3c10935)) (q (w 0x175a399c5ef0e66 0x1cc4507c487141e 0x2f7e42888250d8a 0x1e325f0c5090ad1) (w 0x16a42e04be3873a 0x11cc07a892a97cb 0xa84176492b8612 0x2144353840085db))) (q (q (w 0x16c02f896697cf 0x1f2c0f787a297d3 0x2fb60a3877a97d7 0x21825f7c1a510b6) (w 0x2a02338c2350ce2 0x167c2e04bf18a0e 0x256611a895897e7 0x2fd63e483c30fb1)) (q (w 0x178a5f6c15517d9 0x3bc3b14bf78b72 0x7bc30747638202 0x1e2c07887b68c1f) (w 0x3c43d2475f8ebe 0x1d9a3b1c7630eba 0x216a3d2c1ef01de 0x2de23dbc27510a6)))) (q (q (q (w 0x8d40f782730cc6 0x1ea43dd87e70fca 0xf0428f46638fd6 0x1ede03987b697f3) (w 0x7bc5b7cb6f0bd9 0x1ec40f787f497f7 0x2ffe218896e97fb 0x10024ffc4bb13fd)) (q (w 0xbba600c39d0106 0x10c5ad4c038202 0x2602602c27704e6 0x16c443584d90b16) (w 0x260639388830e52 0xe3252cc23f14b1 0xa7c1784c07850a 0x81c16481da9813))) (q (q (w 0x42c089800a9817 0x223c2d288d2981b 0x304604187c8981f 0x632516c6bf1459) (w 0x7bc3f84c1380d6 0x305613b88610f5a 0xe2260bc67b0ff9 0xa4a450c67b1142)) (q (w 0x14d45d04c19843a 0x307600482b89837 0x2ac053821f0525 0x281e1828a06983f) (w 0x2aa58fcb1f0911 0x692133c26704c2 0x1762610c15500e6 0x8d43db4c238be6))))) (q (q (q (q (w 0x28061ae8a008f6f 0x9cc13b80430475 0x16342cb8b66984b 0x9d400981f496cf) (w 0xbfc3054c2784e6 0x1bc49d42ff860e 0x180c3208c269853 0xdac1b381e28c83)) (q (w 0x26e61ef89b8984f 0x280a615c08d11ed 0x253c28e4c2d80de 0x30c61ee8b48985f) (w 0x17ea619c3fd178d 0x9ec5374c3582a2 0x30e628385c0986f 0x102a29ec6370a79))) (q (q (w 0x17b2291c5670a46 0xf4c2964b27964e 0x14b261ec5451877 0x27da61fc54507ae) (w 0x10ec2c44c418a66 0x22bc4628a0e9887 0x311601985ec941f 0x17ea623c38d0d0e)) (q (w 0x142455d4c4981fa 0x312e06d81209577 0x13022cec4450b39 0xb4c2f24c4d8dae) (w 0x162c53b4c4f859e 0x31462c5894494ef 0x2f4a629c59f0bc9 0x2b8c3304bd38bea)))) (q (q (q (w 0xee42824ae387ba 0x27da62ac4d909ba 0x79c1754c578a8a 0x6841784307860e) (w 0x53461a4c5984f2 0x312262dc603186b 0xb142eb4c4981ee 0x244611a891098bb)) (q (w 0x16762ba859d0af1 0x182c31d871f0982 0x131c1a04c5f8c06 0x318e29b8ba098c3) (w 0x76c260858f0ae9 0x129c2f2458f8daa 0x1f403b860698cb 0x31a6116827298cf))) (q (q (w 0x140a635c0d30571 0x94412a855d077a 0x31b63b1878e8a07 0x2f1a637c85304e9) (w 0xcc61b4c71898e 0x95c130852c986f 0x154e2a9856698e7 0x2ba263ac2350665)) (q (w 0x2ba619b83330176 0x29ba63bc0690155 0xb542f14c798066 0x12fc2bc42d985b2) (w 0x12741a585e898f7 0x2b365668bf298fb 0x21da63fc4ad18a5 0x79417c4c818442)))))) (q (q (q (q (q (w 0x293a641c0e704ee 0x166a527c4c7055e 0x166e2d885b50892 0x1cda520ca410a81) (w 0x9ec57f4737850a 0x321e2a889f6990b 0x3226152871f0b39 0x1482645c5a5125d)) (q (w 0x323625f89b512b6 0x182c647c6ed18a9 0x324e1428a6e9923 0x2d0a64ac08310b5) (w 0xad45394c9798ce 0x255e1e1895694e7 0x1dd264ccc2d0a3d 0x1d0c1554775860a))) (q (q (w 0x1804310815a8557 0x18863038b4282b7 0x2492155c0bb0555 0xe5420347438506) (w 0xd8e33c83629937 0x14b20cac0510329 0xe7433b454d8a9a 0x32761478bb68cf3)) (q (w 0x158a64fc2fd0c05 0x2cfa2b1c26504ba 0x2ef43c44ca180fa 0x24cc59a875c977b) (w 0x1d8c07a875a966b 0x8fc4424ca3889a 0x329604181a6910b 0x1694653c3210b85)))) (q (q (q (w 0x32ae2cf87189953 0x2f3261dc5491875 0x7bc4564cad851a 0x32be34b83a6915b) (w 0x20c2658c2850fd1 0x1582659c1ef073a 0xc143a44cb58a1a 0xa3c55d4cb78eae)) (q (w 0x1e0c1b088009973 0x32ee2fd86fa8f07 0x216a65ec2950d9d 0x29bc593861104da) (w 0x29be0aa835310a2 0x287265fc32f04e9 0x33063ce8789060a 0x1a2a661c5070b8d))) (q (q (w 0xa3463b4cc5829e 0x331e03580a698ef 0x2b2664c3b7074d 0x153c60f4ccb8442) (w 0x333e03480a6999b 0x44404681fd0061 0x61c0534031806a 0x334e034819299a3)) (q (w 0x33560318089014d 0x29a66bc039014d 0x1c0bf4cd980ae 0x1ac0c74cdb800a) (w 0x334e1b88cd299bb 0x2eaa66fc27b015d 0x4d2670c3f30186 0xdbc0c84ce381c2))))) (q (q (q (q (w 0x24d43fd4ce581c2 0x2ac618d8ab0926b 0x1662673c0e10271 0xa145034ce9877a) (w 0xa3c5f04ceb8bee 0x29be2f98a6e97c3 0x27e239bc5f90e6d 0x151c13449f9897a)) (q (w 0x64a134c069047e 0xa843674ce199c2 0xc842d085c299db 0x329e2c58ca699df) (w 0x33c63e685350f9d 0x1f423bac7750f09 0x1702679c7a3060a 0x78a67ac3230a16))) (q (q (w 0x33e61b88cf786de 0x15e267dc4ab0bcd 0x2aa67ec2a10846 0x8267fc27b00de) (w 0x98c0c740218432 0x9745e64d0186ea 0x55c0ac86069a07 0x341e1b581e29a0b)) (q (w 0xce2684c41d0d15 0xf242454339846a 0x95c0f14d0b82a6 0x2752687c2211a1b) (w 0x30843a94d1183de 0x2e42610c7bf0f2e 0x28c1f94d1383fe 0x1f0411a87f88147)))) (q (q (q (w 0x1f1442d879e9a2b 0x308661087dc9a2f 0x2c8268cc39d0fe5 0x96c5254b218632) (w 0x33c43e9425b966e 0x346e27687bc99e3 0x22da68ec0e30319 0x150c3284d1f88f6)) (q (w 0x126c2c08a7c9a43 0xf9c0304d238932 0x345e68b87e29a4b 0x349e3e281550fc5) (w 0x34a641d83e90acd 0x20f2695c0890819 0x8d43fe483d8752 0x90c2984d2d8f8a))) (q (q (w 0x34c623e84669a5f 0x1ee2699c39513cd 0x80269ac7770292 0x14d439a402f805e) (w 0x7e411084e88e6b 0x21c643882749a6f 0x328a69cc16f17fd 0x12d46854ca385c2)) (q (w 0x300625b8c00896b 0x2e3a427c5f9109d 0xa341344b8f8bea 0x2b160f08ac484d3) (w 0x140a2f5c5ef0bd5 0x12ec39c41d983b2 0x12de25b8cb28977 0x29d2281c4b317cd))))))) (q (q (q (q (q (q (w 0xda413447398bf2 0x12ce2598b9a84d3 0x281a258c5ef0961 0xa342a94a078bee) (w 0x29d621f8a348aa7 0x25825cdcbe30f29 0x52c3ed4be38a0e 0xc5804be78efe)) (q (w 0xcd45088b2c9603 0x124a508c66d0d7a 0xd644774cb38862 0x1d2c0398b5691df) (w 0x7d2685c7b90eee 0x18d443486430002 0x94416182050003 0x218419c833704f2))) (q (q (w 0x18ac3378899046a 0x1e5a321c1550c4e 0x2af45c7486390c6 0x34ee0a584b2957b) (w 0x2ba685cd0b0f15 0x46445d4d3d80d2 0x34fe14282729177 0x2b7a578c08915e1)) (q (w 0x73c09a4d4182d2 0x33dc0c84d4381b6 0x36c01c84ad19a6 0x35160e7818c99a7) (w 0x203a6a3c4ab092d 0x108c63d480f80be 0x352621f88e098f7 0x34844a082591589)))) (q (q (q (w 0x209433e89429a97 0x250412c8d209287 0x353e12588689a9b 0x354606780d10b11) (w 0x23f2684c4271a11 0xf444e14d538536 0x14b463982449aab 0x10fc4b44d578ace)) (q (w 0x1c53a4d59800e 0x356e1e989c294eb 0x1604276822505f1 0x10d42c442258db2) (w 0xf642494d5d856a 0x35861f48a6a9abf 0x226e42782851135 0x31b24fac9f50015))) (q (q (w 0xf9c41d4c6d9946 0x358e1f38a7c9947 0x21aa6b2c28504ed 0xa644354d6783de) (w 0x35ae04881b69ad3 0x359e3d78d670fe5 0x275a57cc11715f1 0x8845594d6d8a0e)) (q (w 0x8545db42218ac2 0x2ace5f8850709d2 0x4dc09e82d701c9 0x1f4c25987e29adf) (w 0x26942594d718ffa 0x33060198cc09ae7 0x35d6014802508d1 0x32563ee8c950f99))))) (q (q (q (q (w 0x17be2f785f10ffd 0x35de0198155090d 0x21a26bcc0831159 0x22544b24869816e) (w 0x2fd43c9835313ca 0x22563f487d90fce 0x2f7a4d2c9a51659 0x52c596c033197a)) (q (w 0x32f61a98b2c97bf 0x2a452c8a5141d 0x28242424a0f810e 0xf0c11a8c750a42) (w 0xcc47a86bd0cda 0x162c2e188b29413 0x1cc41c485d705f6 0x28243988a1f0cfa))) (q (q (w 0xd4c447849d0fce 0x78c0878ce6943f 0xbec2c585c3166a 0x19f439883890bae) (w 0xdec50f4d7b904a 0x276a50fc7d90f92 0x7143a74d7d8b42 0x8842b341c58eca)) (q (w 0x8861f383ed0a5a 0x30de1f68c370acd 0x9ec639828f1af5 0xfb41f382210ace) (w 0x223c257849d06f6 0x30dc0dc8353143e 0x12ca110c7ef0066 0x55459646bf8d7e)))) (q (q (q (w 0x7bc32a8278943f 0xfb45304c378066 0x19fc33688a49af7 0x287c3c948a58cfa) (w 0x223c110849d143f 0x1f9a110c7d906a6 0x35ce01987c91ae6 0x1c826bfc3ed0a21)) (q (w 0x2ab2639c3e718e6 0x8843f74aad8a1a 0x16ae15f85aa8443 0x36063f385350fd1) (w 0x26d445783530bb2 0x127401985ef1b07 0xd645ef4d858442 0x229601988a497bf))) (q (q (w 0x34143d481f311b9 0x1f9451381db0732 0x271c20c84851766 0x14ec2cb815906f6) (w 0x29b40aa87930066 0x2cb42ec85d70fd2 0x22bc46285ed0d0e 0xcc39e8729136a)) (q (w 0x35ec3f685ef06a6 0x361428a8221093a 0x14ee208873883e7 0x17b44da8687115e) (w 0xcc1a987c7093a 0x17be3f087df0bde 0x360a0f9c1f30442 0x35ec110849d0066)))))) (q (q (q (q (q (w 0x175c2c58976944f 0xd4c01989b5115e 0x8840f98a27093a 0x2594504873083e7) (w 0x7ce2f981f28443 0x289e2df84df0b05 0x1192536cb810f31 0x7cc3f74a27944e)) (q (w 0x1eb41828c1683e7 0x6dc03788610ff6 0x2cb61bd81c9021e 0x195c0a081550f26) (w 0x223c2f68cbd0d0e 0x35ec257849d0066 0x7cc390827b08fa 0x1ffc5b385209703))) (q (q (w 0x14e41e182350502 0x17643f38b2d0a6a 0x1a1c32b81410bae 0x32f41a9895b115e) (w 0x133c44789b50bda 0x1f245c088950066 0x11f46bd84af093a 0x1f9a2f6c7d903e6)) (q (w 0x1f641a987e90442 0x35ec2f68a150f92 0xdec5ac4221893a 0x1f943f4870d0bdb) (w 0x1fb4447803308da 0xd4c50f48958a22 0xfb424e8895111e 0x225428885ee912b)))) (q (q (q (w 0x17be11081f307da 0xa54242888918e9 0x162c2c185850832 0xf0c50487310bae) (w 0x132401987e706a6 0x127411087c9111e 0x2fec3d448898fb2 0x1c841bd822b04f6)) (q (w 0x228244ac0330a5a 0x1fa414285ed0e5e 0x223c3f28353112a 0xf9c11088890066) (w 0x32c2110c1f307da 0x229454b827b0e42 0x1d941a98155037a 0x223c24e87d90f26))) (q (q (w 0x7cc2f7822108ee 0x88629a895683e7 0x1fba2f6c3c31335 0xcc41241f383e6) (w 0x1cbe4c987e68bdf 0x1f9c444cd3b0ef9 0x234c01989b5118a 0x52c1a88b1e912b)) (q (w 0x1f9c3be8bf5046a 0x22543e448a18066 0x52c3be48958fb2 0x12b424e8894914b) (w 0x26843c9489583e6 0x26d446287e70efa 0x28263e488d30066 0x287e3be81bb0f25))))) (q (q (q (q (w 0x1622504ca090fb1 0x2c7e23388750196 0x2cb606d810b026d 0x269601989a50ef9) (w 0x35ec24e89c70832 0x1f640f984ad112a 0xa141c4489591a6 0x127445087d896cf)) (q (w 0x2e060f984ad1143 0xf9c16a88f306e5 0x22dc2cf8329125e 0x7cc44a8b81095a) (w 0x1e644e68794912b 0x35ec6bf4bb38f3a 0x7cc25688a117f7 0x1f9c44487c89143))) (q (q (w 0xcc24e89b5118a 0x1b3a444c8a1119e 0xd4420c8835135e 0x1fa44d287e50296) (w 0xcc46787ed0efa 0x11b424e88891af6 0x12b43ec88951142 0x2cd41c7488983e6)) (q (w 0x161c5da86749143 0x78c11582cf066e 0x21dc286852d11e6 0xcc0a5834b0b3e) (w 0x27ec56e838c8ceb 0x35c06c86750fd2 0x284433e86230306 0x1d943be814b0382)))) (q (q (q (w 0xd2c23b859f0f92 0xf9c3ec80d78066 0x2e042cf892f07da 0x2254444849d03e6) (w 0x287206cc1f3095a 0x162c4f441838066 0x26d439a899312b6 0x342a0f9c0330786)) (q (w 0x1f143bb878b145a 0xc0c3d746238f72 0x20c61b46758ed6 0x1d440f787489113) (w 0x19560198654912b 0x1afe01986bf0349 0x18824d2c0d90f75 0x2f407e81531676))) (q (q (w 0x12ec35f88af0cfa 0x281c4da88251326 0x1fb43c987a90106 0x188601987c90fce) (w 0x26be0318069048d 0x269444783790c41 0x26941bb87ef093a 0xaaa310c7d9142a)) (q (w 0xa540f685870b56 0x66c0a989bf05de 0x106425983790f26 0x1cf44c988c51106) (w 0x1f9c3d488b3136a 0x223c2b6849d0f92 0x188406c80330f76 0x1f6406c87bb06ee)))))))) (q (q (q (q (q (q (q (w 0xde44d245ab942a 0x2d6414a895e8c43 0x1cf44e385891106 0x1f943d4872f0832) (w 0x1f24397c0330992 0x35e43c949e9911e 0x284601987e50f52 0xddc2d5849d13d1)) (q (w 0x1fa22d5c7d9134a 0x1f243f787e703e6 0x7ce2d588c9093a 0x1fa42f6890d12c9) (w 0x1f9a486c7ef0fce 0x91c1a449e98dea 0x2c3c5c1800902c6 0x22440c64a1d83c6))) (q (q (w 0xc94096812b0216 0x15f41f78a1d03ba 0x137c1bc8a270b8e 0x119c016846506ee) (w 0x36425787bb1586 0x1bbc427412b83e6 0x1f9c3f48b590bda 0x34740dc812d8fde)) (q (w 0x4b2377c7c90bdb 0xf44c4812d90ca 0xd24123825703ba 0x1bbc00482b70132) (w 0xddc3e483791126 0xfbc23b8ac3097a 0x614053812c848f 0x46c00f87c90bda)))) (q (q (q (w 0xebc1bb8a3508d6 0x11dc1f78247000e 0x12f43dd8ac30256 0x3642d584af03e6) (w 0x4ae6c087ee803f 0x253c3f383c30a36 0xcc0a084870d86 0xd2411589e8825b)) (q (w 0x10642c087c9025a 0x16ac25e87bb003e 0x243200fc49d01b2 0xd2c3e4849d097a) (w 0x100200fc5ab003e 0x13c41ca855d0d42 0xa1404182f50436 0x1fa43c9812b0786))) (q (q (w 0xde4019888f0fce 0x13ba096c7bb0f92 0x4b400283af165e 0x2172096c7bb06ee) (w 0x1e4c3b282850106 0xcc3d487e916b2 0x6163c98765037a 0x1f2423b888f06f2)) (q (w 0x7c3dd812d06ee 0x1f642d580d903e6 0x1f2445e872e803f 0xddc2d5801f093a) (w 0x1e42096c0d90f76 0x1e9c1bc88ad0106 0x1f1c142803306ee 0x17c43ed80d90f72))))) (q (q (q (q (w 0x7c09687df0fc6 0x12f4330401f8b56 0x7ce1828980825b 0x1e52123cbfb003d) (w 0xbac17ac1ef0f4a 0xcc39e8883137e 0x1f92257cb350f52 0xd7462e45ab92be)) (q (w 0x12bc2f6c7ef0556 0xcc46489b5115e 0x17b602485ec895f 0x19f44df819b109d) (w 0x359c1828033104a 0xe545d9880d0bda 0x342578c0d08d2 0x1214243800b0092))) (q (q (w 0x15b44e38419086a 0x220c4da88af118a 0x23243d4873d0e52 0xaaa257c0330456) (w 0x121c0058049001a 0x161c20c8435090a 0xcc2b6858b058a 0x1fb4182882b0b56)) (q (w 0x90c1a184af08da 0x1ea46b1852d097a 0x26d44628379093a 0xcc464873d1106) (w 0x269406c83ed07ce 0xddc123801f1af6 0x28443e44247934a 0x1c8413d8379111e)))) (q (q (q (w 0x2fac1428b6e8687 0x1eba243c0330f9e 0x25da257c7f303de 0x6122d5c9c70af6) (w 0x8ac24385ab08ee 0x223c1bc85270a5a 0xf9c1f682470686 0x7e00f8d7b134a)) (q (w 0x1fcc3d788890f31 0x7c1bb89a4830b 0xcc39e401f8fb2 0xcc4538ca4848f) (w 0x121e0198a068687 0x16ae24e86211411 0x7ca2f6c379143d 0x1f94408868103de))) (q (q (w 0x1fa43f68305109e 0x35ec5fd87a911a6 0x16ae4d285ed0b56 0xcc3f68ceb0fd1) (w 0x7c25685aa8bdb 0x1a8601986dc8b57 0x2fca361c21d1599 0x1b760f1850d1716)) (q (w 0x88c3e480af1239 0x7442858bf31832 0x132419d88be8ddf 0x188436e8c270dde) (w 0x177c1b3836b07de 0x16ac2cf89a5125e 0x341c49746dd803e 0x7c2d5859f134a)))))) (q (q (q (q (q (w 0x11dc45b89870642 0x7c2d5859f0dba 0x27ec0e288c28dbb 0x1d543d487e503de) (w 0x7600e8b7e8ddf 0x88c05787250ddd 0x32d4361801d17e6 0x261c23b862103a2)) (q (w 0xd9c1b583ef03c6 0x2694497834b0bbe 0x16ac36e8d7b0b3e 0xddc00f84ad003e) (w 0x2e744e3401d934a 0x68a111c01d003f 0xcc0d341a38066 0xfbe0198456834f))) (q (q (w 0x6a20d2c0330349 0xcc24441a98066 0x1216019848488af 0x117222dc03308b5) (w 0xcc22c445d8066 0x1226019848a88b3 0x23b2200c0330801 0xcc342448b8066)) (q (w 0x177e01988d88b57 0x263a310c0331155 0xcc4df46858066 0x1b7601989c08d87) (w 0x1ba2377c0331055 0xcc4da46e98066 0x1cf601988508e5f 0x1c5239fc0330e7d)))) (q (q (q (w 0xcc4de47158066 0x18be019862e901b 0x20c2412c0331259 0xcc551482b8066) (w 0x20d601988349063 0x1cca428c03317dd 0xcc36747338066 0x217601989108d9f)) (q (w 0x3232444c0331925 0xcc5b748918066 0x22ae01988ac914f 0x29ba456c033164d) (w 0xcc67548c38066 0x23660198b249193 0x33b239bc0330e6d 0xcc61048ed8066))) (q (q (w 0x21c60198870921b 0x1cd2386c0330e19 0xcc41947358066 0x205601988149067) (w 0x250a488c0331949 0x1adc22d40338066 0x1d8c6368788923b 0xbce17988728ec7)) (q (w 0x1002338c3c30ce1 0x26ea351c39d0d46 0x22a422e492d8a8e 0x2606031818e9287) (w 0x15fa4c4c11d1661 0x15fe2e182f906ee 0x69a4c7c1470349 0x2f434549a598de))))) (q (q (q (q (w 0x81c13949b58886 0x5c1038b5a9377 0x9dc13a80b5008e 0x211432b81a7034a) (w 0x10cc4d349bd858e 0x142418d8a5c937f 0x9844cf49c183f2 0x8445e049e993ee)) (q (w 0x19064dd8640940f 0x15fa504c30f0c6d 0x278e23385c713c6 0x1a1c1c789bd0719) (w 0x49405981a2937b 0xc7c4f140b381d2 0xd341c449e388ee 0x8cc30381db05fa))) (q (q (w 0x9d40f381ed045a 0x2846343865704ee 0x6a450ec6110e79 0x1a1c3988738944f) (w 0x17cc1a98c450bde 0x28b6457872e8e73 0x1ac0c78133015d 0x18c0af818e94bb)) (q (w 0x2a8e0ef851294df 0xdca561c2351019 0xca566c5e716aa 0x98c05740338bee) (w 0x2b76462848884c7 0x1b062bc86c10911 0x1a82592c3c10911 0x108c2444b278846)))) (q (q (q (w 0x2cc616c85c2965f 0x1fea131c25d04c5 0x12fc3704b55897e 0x2d6e65d85408dc3) (w 0x12b41f3897303a5 0x31c0724973911e 0x75c51d810f0276 0x23a4063846681cb)) (q (w 0x75e0ae81e3022e 0x29122c8c3d10b21 0x3940eb8591087e 0x36c46a40e5911e) (w 0x1b41f983d50016 0x25cc07281d303aa 0x1b660781e31036 0x12b40c980c3169d))) (q (q (w 0x1f9c3db879281cb 0xddc3dd81d38e9e 0x225c3ec843f1706 0x206c447800b1082) (w 0xf9c5a941d790ca 0x75c00480950816 0x256447881b04f6 0xde43d483030cc5)) (q (w 0x29ec04a876506f6 0x340c12f894101ca 0xec0f1825700da 0x157c2658c0f1036) (w 0x171c66185c30a1a 0xee13d888f116e 0x15442df8c0f03c5 0x153c16c81e280db))))))) (q (q (q (q (q (q (w 0x234c01d888f043a 0x153c2b085b915f6 0x2344469803b111e 0x78a01dc9fb111e) (w 0x39616a80959a06 0x16dc2868afd0521 0x223c2a785670ac2 0x178a01dc03b13f6)) (q (w 0x75e4478b951a0e 0x78a01dc03b11a5 0x261c2e1859185aa 0x1ede4fb89e08cc7) (w 0x2fda072c0e5111d 0x16fa46ac8d10abe 0x1b42b04973981e 0x2e5c44780e511aa))) (q (q (w 0x157c2e3406d91a6 0x179c4a98094948b 0x14341f38095911e 0x29144fb85611392) (w 0xec44788d100da 0x1f02036c9fb11a6 0x284c2c84a458542 0x284e2f289870b86)) (q (w 0x29ee60783210b91 0x272457dc54f13ed 0xee447803b11a6 0x27ea57ec8a908b1) (w 0x1cb4467403b8076 0xf9c5944b4f911e 0x1b44478b4f13f6 0x2bec4fd403b8076)))) (q (q (q (w 0xee01d888f11a6 0x223c036c54f0129 0x234c01d89fb193a 0x2dbe253888e969f) (w 0xa340f18c0f1661 0x27ec64e888f0ace 0x223c2a788d30076 0x153c4474b3193f6)) (q (w 0x23c5894b8193f6 0x10142058461005e 0x178c1f382cf1392 0x2e044fb82d9172a) (w 0x2cc42a981e3181e 0x223c46989fb193a 0x1f2401dcb4f0076 0x256c11a8bc885b3))) (q (q (w 0x12fc16c84d70db6 0x10a415286c088c3 0x8e41188b5a8d83 0xcdc63e84b28db7) (w 0x1bdc30986c51663 0x1b0436d8bc90df2 0x15ca5a7c3c30b96 0x1bcc37a89030896)) (q (w 0x1b6c45a8bc9083e 0x2d3c0ac81570bf6 0x172c23083990742 0xb644fd8559111e) (w 0x112c3884461897e 0x1bcc481848315ae 0x8e459844838a36 0x55c360415982b2))))) (q (q (q (q (w 0x122424184848473 0x182438f8693083e 0x6c1cc81590472 0x1ca436284d909ae) (w 0x1be437986f70c26 0x13c42db84610a36 0x172c25f854f0ac2 0x234c2d689fb111e)) (q (w 0x2a0a0acc2d90786 0x1fac2cf871901b2 0xec44787d902b2 0x2ca206cc9fb11a6) (w 0x1f9c26480d9094e 0x1f944fd88d3111e 0x2406b843a81b3 0xb3c12284cb0b0e))) (q (q (w 0xdcc29685270fb2 0xf9c2538c730bc6 0x2ca42db849d095a 0xca406c854310ee) (w 0x27ec469803b111e 0x32d42db81d681af 0x153c4fd88d30ac2 0x27ec44780d70f76)) (q (w 0x27ec469888f15f6 0x78c18e887281af 0x22fc2c182cd01a6 0xcda06cc8d3111e) (w 0x223c1a58d4d133a 0xcda0acc7bb13f6 0xbc20ebc255049e 0x25c0db43738542)))) (q (q (q (w 0x11864ed89c6812f 0x35c01d89f7138d 0x234c3ea854f0907 0x10644fd888f0846) (w 0x78c6398944890b 0x141c2c384c9059a 0x232c2cf85830a1a 0x35c44787eb116e)) (q (w 0x106424288d3059b 0x254c566448593f6 0x24dc0b0854f111e 0x1f64253888f092e) (w 0x27ec4478419090a 0x2ec0248d52890b 0x56419984d90a42 0x1c4c309882f129e))) (q (q (w 0x1eec2b982350e2e 0xd2c1b584bf0492 0x1fac2c587e703c6 0x2a0c52a89530bce) (w 0x129c56484cb0fca 0x234c278850d0a0e 0x9742b54159911e 0x1b0644784a70bce)) (q (w 0x12145c081590ac1 0x15844fd415993f6 0x10e65ce84388deb 0x10e445b80e516e5) (w 0x223c37a850d0a0e 0x234c4fd80d70076 0x36445b40e582b2 0x36646980d7111e)))))) (q (q (q (q (q (w 0xf0c25f89750e21 0x234c06b88cb0fd6 0x153c07246f5911e 0x2a62072c9fb111e) (w 0x223c4fb8543099a 0x394166856d01ae 0x25237bc9fb11a6 0x234c29383e7196a)) (q (w 0x9744c8870e812b 0x1f542c581e3073a 0x120c2f385e112a6 0x1f9c25f8485111e) (w 0x1f942b684cb012a 0x234c07282cd0dee 0x27ec4698cb513f6 0x1b8427885be8e1f))) (q (q (w 0x120c38a87d50b16 0xf0c25f870f093a 0x121406b80950fce 0x1bdc26587e50fb2) (w 0x234c07282cd0ada 0x1f52241c9fb02b2 0x1ca426b839d08c2 0x146c278858b0de6)) (q (w 0xf0c25f86f50e22 0x120c29985430fce 0x39416686f70fca 0x223c46981590fb2) (w 0x12144fd80d70076 0x56602085fa81cb 0x1e4a166c1490f09 0x1b02230c0e50106)))) (q (q (q (w 0x223c54e81e30aa2 0x27ec06b88d3155a 0x117451484008907 0x18a431586b50d4a) (w 0x27fa242c4b90202 0x124c5b083c10282 0x21140a081a48c53 0x135c1e086e30932)) (q (w 0x29543f384bf0d46 0x13c456487eb0996 0xe7424287a90906 0x234c4fd8afb0fca) (w 0x1e4c4478b6f08c2 0x2dbc036448381ca 0x234c4fd80d7155a 0xf04200406d911e))) (q (q (w 0x5042348499072a 0x1a940d381a501ce 0x121638b8713108a 0x1b0606b8a13111d) (w 0x78c3f28aaf11bd 0x35c447836b1532 0x1b8625e88d313f6 0x15de3108a2b0aed)) (q (w 0xc8c20c894d1705 0xdac37081e30ae6 0xbec2bb82a10f76 0x1e4c242806d0f52) (w 0x162c06b846101ca 0x1b042cf87eb0b4a 0x223c5b784830faa 0x24c43f3406d91a6))))) (q (q (q (q (w 0x1f942658a550832 0x27ec01d8cc3138e 0x11840728793090a 0x167c3f5858b01ae) (w 0x2dbc24187d50d82 0x179a241c8d3111e 0x120c03684858a9e 0x1b64478b6f13f6)) (q (w 0x1d92241c5511551 0x312a2bbc793037a 0x8a409f813d0056 0xa3c191803910fe) (w 0x2d2a114c50d155a 0x15dc11481e3181e 0x6e44328a1f0906 0x3944fd80d700da))) (q (q (w 0x1b65b7888f11a6 0x2ab423084b90f51 0x27ec072879301ae 0xf0c3f3462191a6) (w 0x1a9420088770fb2 0x223c1ce86210c56 0x27ec286806d08c2 0x2abc266462191a6)) (q (w 0x1b0628688cb139e 0x1b043ea86210fc9 0x223c06b89fb11a6 0x69c46684008c43) (w 0x1ea43f380ef0786 0x290c3b283950fb2 0x188455785c70646 0x1e4c556806d08c2)))) (q (q (q (w 0x27ec28688cb01ca 0x188644788d301ae 0x219450f82290aed 0x234c07289fb01ae) (w 0x223a310c6210372 0x1b860728a1f095a 0x78a371c48303c5 0x15dc37084831952)) (q (w 0x27ec06b888f143e 0x1b8631088d301ca 0x14cc31384bf142d 0x17a41e1885b0fd6) (w 0xdbc3f387bb18a6 0x78c6078a2f153e 0x1b8c06b89728de7 0x188446989fb111e))) (q (q (w 0x27ec241888e8dc7 0x1b8c28387e50de6 0x118446989fb111e 0x3943c986e10c42) (w 0x1482371c06d0fb2 0xe8411c851b0db6 0x189c4ff84bf12b6 0x36442881550fd6)) (q (w 0x1f9c26487bb0786 0x7846078a2f153e 0x11842ac888f0b96 0x1f6407287930dc2) (w 0x141c3f286e300da 0x1f5206cc8d313f6 0xf0c25f86a3003e 0x1fac26580950fce)))))))))) (q (q (q (q (w 0x3640f1855113ba 0x223c27885070fca 0x234c4fd80d70076 0x1b43ec862108c2) (w 0x108c52187d4803f 0x1f644ff83950912 0x35c00f88cb0fd6 0x189c462888f11a6)) (q (w 0x1b437188e7034a 0x3943c986e108c2 0xf0c54887e68077 0x1f64447803b0782) (w 0xa8446c403b80da 0x1d943d487bb05f6 0x29ec54e8a9f0b92 0x1fac01d81e3181e))) (q (q (w 0x35c447801f1196 0x1b84310846111a6 0x198a00fc0e50f26 0x115c2f183c111e6) (w 0x189c3f388c50a86 0x12b447381a50d7e 0x234c4fd80d7111e 0x3943c986e108c2)) (q (w 0x7c24e806d0fb2 0x31cc35f87e68077 0x11844fd84ad11ce 0x1f6407287930dc2) (w 0x78c00f849d00da 0x223c469803b0b4a 0x78a00fc2d90c42 0x276c2d286c113d2)))) (q (q (q (w 0x1b62f78a668077 0x15445cb85a503c5 0x2562b085c70b7e 0x254286855103c5) (w 0x25428681e281af 0x2441ea840a81b3 0x342c430890c81cb 0x1cfc1a486111132)) (q (w 0x225c030806f0e7a 0x2194420823987aa 0xaec1ea83f3095a 0x97c146827b003e) (w 0x95c5b984cb1282 0x36468180e50ace 0xaf411c42d981ae 0x12b4432884106ee))) (q (w 0x2dcc00f83d507e6 0x97c146827b05b2 0x95c5b984cb1282 0x340c00580e50ace) (w 0x72c0d701b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(14,1094496220117393614),(15,129),(16,15436406921),(22,118761685926023),(23,126457193234599),(24,8523328107792261324935),(25,9335043359741414146080),(29,1139547611097522392),(54,70372502667296),(74,1139547611097530584),(75,510079659085119510680716787846),(81,8707854105771483734153),(89,708186330525489717430808944659),(97,8117414157133615882380),(107,9335174030111306088628),(108,9335174030109896507564),(114,5132066196709703843582199555309702),(121,1441214006856777753),(149,138554573144173),(150,1058456975589851235),(172,1751915099662180358),(173,27202970889757340920266758),(184,11585118260682304167978),(185,8634058074443668545626),(186,986403780672577675),(188,981886983952629915),(189,3383607),(193,70372771168288),(194,594280738806936855076787576874),(202,66497856824778177679360139),(209,1288047087694594070),(210,1288047087694594062),(211,1288047087694561294),(212,1288046537603203086),(213,118207567044679),(214,120410952949907),(215,13651113095330943262770),(226,10201727009),(233,70727990267151477018853408),(235,1414190210337841178),(236,911232676960712175905661231149),(237,222104838832168),(245,13208413748962376736809),(249,1042418960044743255793500348454),(260,891425031574052344718489616454),(265,977399330801049742),(269,1040455772025569414),(272,109412398870107955571318843),(273,8486497689285307326670),(274,330794342172799683370721218246018749218966),(276,5050916743696431468205068545892497),(291,3440768),(301,1094503917571096749),(305,851275448067432584),(307,1067448230181216398),(308,8892389092256384262289),(341,34456525915544701768908806),(344,1121529913046163637),(358,9150287688078612226075),(374,11437499272096421175318),(377,102266997989522),(378,8486213926214093299735),(383,1842038771873669164),(387,1396182408629731369),(394,36269877760486248263516184),(412,11585037213481465954335),(415,1139540462862295195),(416,9335174031210683580598),(417,23878351220444054044270614),(433,37478951172067865624117276),(441,11437499272096353927190),(457,26374471752),(503,1540279456911474758),(510,127008760782983),(512,1504245711217672206),(513,1441220604194979857),(516,113813011087375),(519,113812742193227),(522,46184723447824),(540,8929260079450982867150),(555,1558296054712582170),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(577,1139543211641249949),(578,139104395952316),(579,66524144861216),(580,1558295504352788506),(581,576478346570022926),(583,133055739748507),(599,1080990366620844071),(600,309521584070549424160954171448),(601,12765628834750780792858),(602,12765628834200420605963),(603,38689869460746877604061239),(604,10551929453568162258958),(605,576504185160458262),(637,93696068076206599713513494),(641,4722776353871411855374),(648,136355617013990),(657,8892389103251701981326),(663,15772434602),(669,940931148534689195368192270396),(670,4132561623147929239592),(678,129206173671594),(681,16174653585),(689,1121528813870096557),(695,1657391190910009447),(699,10604445729),(703,75263602214811197378969750),(711,8195009592078595304595239553302568),(712,103916265373864),(716,4427745561524495253556),(717,7627107077052457967525339045756980),(718,921139219441970303187357696050),(725,38687692479194765440761870),(738,1121523865061097589),(751,68722698223645),(757,37783396497499936803749944),(758,136355548422176),(759,3383424),(765,213856219643910),(766,120410415939723),(767,216055242899462),(768,218254266155014),(769,213308745809960),(770,34456525915544702910005266),(771,222652312666118),(772,224851335921670),(773,224853617901608),(774,1896072624640409638),(775,3837386676579871416342),(776,3514655),(777,3547451),(778,15435489319),(780,9187577560622870315190),(783,3547417),(785,5111707018198229858482824394784800),(786,3383583),(788,5131994389537594796814371133841422),(790,1121530462063755417),(791,576478346570055702),(794,216057524879400),(795,218256548134952),(796,220455571390504),(797,3187043),(798,3187015),(799,990912324880752787),(800,747746613439941906456316837930),(801,5821333838919515698717910599196686),(803,3186987),(804,3252585),(807,176474837827598),(808,1062978719843827884),(810,2482304),(811,3547439),(812,3186995),(815,1697887849535553558),(816,1058470170803519626),(818,129207784136843),(820,3547447),(821,38687840102695747849551898),(822,3383611),(823,3416379),(824,32644945142697762320941070),(826,1080963976328511545),(827,1612345298024710199),(828,13208332681419566997559),(829,1441220604195176496),(833,9187523502030756167737),(834,563016481593032760),(835,3547457),(836,3252597),(837,378341952325763078),(838,26642907208),(839,3285347),(840,27179778120),(841,27381104712),(842,3318087),(844,3318099),(848,576511335945879578),(850,3481935),(851,3514703),(853,3357699280217284100102),(855,3318109),(857,3383639),(858,3449175),(859,3514711),(862,3383643),(865,576491542320398358),(866,3514715),(869,10551929453568162258970),(870,1090000867430719627),(871,576493741612089370),(872,222659225526359),(873,316940156329556390618482655263),(876,1040455773166624934),(877,307042983687595643459164323846),(878,4722911466257004249113),(879,1612398074918617126),(884,4612231017761558331496),(887,576527280542253112),(888,8523413693780991590534),(895,4132561623150076952620),(897,14832754830),(899,3481969),(900,11806492700365767835677),(902,4722911480553876947000),(908,1099011914909565142),(912,16175046832),(914,113260302041103),(915,3449209),(916,3449191),(917,8966176093294126874830),(918,139104865886438),(919,3408000),(921,563016481593065532),(922,4722929496602325114972),(923,7583793184),(924,4612231016110881308731),(925,55616491349509745386070151),(926,3506304),(927,3473536),(928,38689869442725882091987023),(929,4722636721939179249678),(934,15436529703),(938,16107307057),(943,7896044219949998620695),(945,963870386419859479),(954,1116992773615460380),(961,1135039057962598461),(978,8486186851288941322263),(987,9187564045975697408207),(1026,15838871601),(1027,2629919),(1028,8486484121853924925523),(1029,11584825526706189508647),(1030,576493191252230170),(1031,13892935819),(1032,136354877808745),(1033,136351858475181),(1034,4722776342873476685846),(1035,8892393559566422835232),(1036,38690090862208706440200224),(1037,118761685901447),(1038,102260688543771),(1039,1094503917638443206),(1040,3383599),(1041,13872496542763753201752),(1042,68723436568618),(1043,3088695),(1044,13893189647),(1045,4722884455657577693222),(1046,378341954607743016),(1047,3481959),(1048,576524531696156754),(1049,576527279736946744),(1050,544999334170386520),(1051,12617969311018801094687),(1052,932325396946477190),(1053,127008023109834),(1054,9150666051479267893455),(1055,10470006845),(1056,13892804747),(1057,15772278926),(1058,3547423),(1059,118211392708743),(1060,4575283480916958478376),(1061,1360143716006101034),(1062,113812742398087),(1063,175929444204576),(1064,86446239585456102966550542),(1065,2482463),(1066,13892698183),(1067,113812742332561),(1068,792721505884709000),(1069,10551947470165694996494),(1070,576519580202524722),(1071,968361341193699466),(1072,1360145915297792014),(1073,91282533294887394091450382),(1074,10604380193),(1075,1094477525801844870),(1076,34456378341592113233592343),(1077,1396182408629731366),(1078,1414199006430904346),(1079,9298276039463032791218),(1080,1771076599854733148174),(1082,8966135548799832473746),(1083,139104396075240),(1084,16174096433),(1085,23421681736),(1086,418884249006440476),(1087,1121523864993988761),(1088,1139547611231568050),(1089,3449143),(1090,1085496717980688557),(1091,120407060603014),(1092,68727060520992),(1093,2580767),(1094,103914385932346),(1096,4722884455657577725994),(1097,102814874558598),(1098,1035927979517337616),(1099,139102919450778),(1100,3481903),(1101,508937546768842766),(1102,127007485845639),(1103,792710509358227487),(1104,96723215973969597569564704),(1105,114852675792886373519163437),(1106,85768014356507),(1107,70371965747238),(1108,2810143),(1109,576517380843634702),(1110,576493741612023834),(1111,3416445),(1112,16643465271),(1113,16644489273),(1114,26038927432),(1115,1139547611231617208),(1116,8633787858466026315806),(1117,986407080079843475),(1118,16913399937),(1119,1139547611231699122),(1120,1094504467595583658),(1121,562999985160060959),(1122,3416411),(1123,127008023109774),(1124,66528037232672),(1125,1139547611231748312),(1127,16644964481),(1128,16980517040),(1130,9335174030111037423801),(1131,138548934582331),(1133,1035930179346415677),(1134,13208413754460270542886),(1135,128650578813027),(1136,8486470663288824971398),(1137,12013764757),(1138,8080394566547161645196),(1140,1139505824017891476),(1141,16175136941),(1142,4722884429816101527578),(1143,11585118260681968443421),(1144,138553096110173),(1146,3383659),(1147,127007485706375),(1148,16174678121),(1149,11585118287070851473434),(1150,3800263490556664102922),(1151,120410080493651),(1152,1657395039200706664),(1153,3449203),(1154,16174678125),(1155,132502963200105),(1156,118211392684167),(1157,1035947773277192231),(1158,708172432675303145588157923360),(1159,113809588076679),(1160,1288072926284996630),(1161,17833685210871661313736710),(1162,1918659564040838266886),(1163,3947837442596651810822),(1164,9298275992726473170974),(1165,3416435),(1166,1932092624492609558),(1167,16175169585),(1168,1360145915297710094),(1169,1117021357562339383),(1170,4722636725238385344526),(1171,1017933926738837618),(1172,120407194820742),(1173,38690090808156164995727385),(1174,132506923385005),(1175,16980541628),(1177,136349642858551),(1178,1117021362931564587),(1180,1715904447336759322),(1181,129207314800782),(1182,129207784038539),(1183,11806492734450561318944),(1184,1139543212648317098),(1185,1292580927314640918),(1187,1094503917571063974),(1188,113809252556943),(1189,139102986403957),(1191,3481963),(1192,129204025663563),(1193,139104060407989),(1194,11585073225236054728730),(1195,13355929156955451023419),(1196,3984978645767349035034),(1197,3416427),(1198,1094503917638443174),(1199,1396172513092231218),(1200,16175136817),(1201,1058466323049865370),(1202,14020088508102268911676),(1203,1094495120404332698),(1204,968389382498336903),(1205,164380478373928),(1206,16174129201),(1207,14698561690),(1208,1135044011537268952),(1211,1121530463741853912),(1212,1058466323049431179),(1213,1914089222441615402),(1214,233649442471950),(1215,138555110105277),(1216,66496823744058005491163275),(1217,139103993290906),(1218,129207314800838),(1219,136905573990569),(1220,972895730905047175),(1221,10551929440923711389721),(1222,113650834045416353091026969),(1223,10551803340134145040398),(1225,4722848418613416312911),(1226,27506161805062804009533446),(1227,1441220603993653277),(1228,7505387856700126030729720984199195),(1229,13356005721448725102666),(1231,136905372786864),(1232,104576031414278396255133725),(1233,16175136989),(1234,1771076599854733115406),(1235,1040449725517127830),(1236,3911061065630253924358),(1237,139103993348315),(1238,139103993348303),(1239,1053936331586150541),(1240,1085494518957400233),(1241,126455716831366),(1242,3431468236063278972934),(1243,15200693646216236204092),(1244,120410415964299),(1245,1360118426768850985),(1246,15975456854975201927182),(1247,8523382168583599734931),(1248,72846303851798961763590289),(1249,13893189767),(1250,1950088878576943126),(1251,1035946675981140174),(1252,126458200187082),(1253,126458535788751),(1254,13208413754460270772294),(1256,1121523315976364201),(1257,1121529913046130869),(1258,13208386729564038815782),(1259,1044962122311319758),(1260,1040455772629557383),(1261,1121530463808970968),(1262,1139547611231781084),(1263,129758144356491),(1264,129208053055695),(1265,75264487744112170787610774),(1266,12765561280205473407007),(1267,1117010919182352567),(1268,136905372786861),(1269,1135043461848514770),(1270,1612416766616289350),(1271,13208954254035520340038),(1272,11437373169657520209951),(1273,73450582456316567458594962),(1274,8523368657784717525126),(1275,136905372827879),(1276,127004733890631),(1278,86441553801710807428620317),(1280,224858516987944),(1281,13892698187),(1282,3210111814629635276810),(1283,36271648864101102483046444),(1284,1787960391637499929),(1285,4206335084793312657414),(1286,186368428949510),(1287,716152614832693382),(1288,130870942605509095613153294),(1290,136905372786909),(1292,1139543212379832464),(1293,1040449725516931207),(1294,2351232),(1295,10604478497),(1296,1139544860908806301),(1297,1666466567536140370),(1298,33853797224871843798024232),(1299,576477796478664718),(1302,3121280),(1303,1139543212648267957),(1304,1139547061408858332),(1305,66497856865312223794495628),(1306,118211594018951),(1307,129758144512221),(1308,7627077366491404415415201427030088),(1309,972895731106177177),(1310,139104060145821),(1311,1139543212715376813),(1312,4575296993365108031528),(1314,8855274888140710928435),(1315,34458149440711615975153682),(1316,9298276039463637147858),(1317,1094504467595583690),(1318,7627107077052457967525339046019156),(1319,9335147005214604058805),(1320,1058466873409249419),(1321,1378133375638200343),(1322,132506923581659),(1323,914318695018381448),(1324,1139539913509134509),(1325,198465338834984),(1326,544759208005255990796482715793),(1327,720655664502865969),(1328,1094504467595583709),(1329,1040450275608019079),(1330,1139544311555645621),(1332,63475173277808086433841299),(1333,1089992070801309898),(1334,8855491084563197567006),(1335,66496823753066854013345931),(1336,1845914700889494800027447644577810),(1337,1094498968963309715),(1338,1089990971020664967),(1339,1666466566462398514),(1340,1139547061408899292),(1342,129207784677578),(1343,1139547611097555175),(1344,1044962122311057576),(1345,139104597450972),(1346,136905572950073),(1347,16175161576),(1348,12618090908207934595091),(1349,132506923581647),(1350,1058470170803519643),(1351,1040450275608289415),(1352,1139539913106604205),(1353,11806492736649853075488),(1354,1094495670428213395),(1355,1441220604195110944),(1356,1121528813870399704),(1357,828762947891413043),(1358,1139547610493149365),(1359,1139547609687875765),(1360,139103993290939),(1361,136355549880501),(1362,1121528813937426601),(1363,1612416766616059942),(1365,1139539913106366621),(1368,65288746528717261354746001),(1369,1121528813870399670),(1370,9298280542513844240600),(1371,129758144053347),(1372,1139547611231641815),(1373,9335137998015349260457),(1374,911200342474988358849300062256),(1375,15906595026),(1376,53199119357155448965939336),(1377,576519580135342106),(1378,9335169527061702738093),(1379,1139547611231822044),(1381,15772278982),(1383,1044962122311327951),(1384,127008291610831),(1385,1089992070801309903),(1386,1302582),(1388,132506990256273),(1389,120410416398475),(1390,1878051077896093722),(1391,120410080518298),(1392,13651153627726985224245),(1393,1058470171944542394),(1394,129207784562827),(1395,14020088512500852293692),(1396,6368958884011645846577117779017768),(1397,1612398074985767010),(1398,100066833784975),(1399,13893156879),(1400,129206508986507),(1401,1094495119531794579),(1402,16175136971),(1403,1121528813870309583),(1404,1094493471136538771),(1405,139104932995303),(1406,1292581477406097430),(1407,139104396075184),(1408,17531416866987303042629638),(1409,1666430276136091730),(1410,14698537102),(1411,13355924648406880313355),(1412,1044962120432017543),(1413,1044962121035997319),(1414,1040449725315375251),(1415,1121523315305160857),(1416,1414162721406165018),(1417,6863017555619065610390),(1418,100067437764751),(1419,1121530463137489065),(1420,12618090910408166268950),(1421,5903674262249538740366),(1422,9298276039463032750258),(1423,73450582442805770187129014),(1424,1139547609419407541),(1425,139104597287100),(1426,1558357077607989274),(1427,4722884447410435317786),(1429,136355549880497),(1430,65289927079803932852248712),(1431,12765664862997775466522),(1433,32038674276311596202786826),(1434,136351656902713),(1435,1094503917571096746),(1436,1441220608355901472),(1437,14020966716625668972576),(1438,26038665265),(1439,1824007878944710662),(1440,11806492700365566509081),(1441,27112407089),(1442,113812741644303),(1443,3911061065630253965318),(1444,120960977551507),(1445,1139544860908757149),(1446,16175161520),(1448,7342524800849396482188),(1449,139102986313901),(1450,9150638968851158327395),(1451,10551947455322220896270),(1452,119311441510457),(1454,7637861860511566610566),(1455,968387732895309959),(1456,139102919475354),(1457,118209782145162),(1458,1630433364417462314),(1459,1441222257086529592),(1460,1878064824006098994),(1461,181972664418344),(1462,1117025214175764622),(1464,73450730012249808406995078),(1465,1139547611231781052),(1466,65288783381671362860073107),(1467,64987400576070439314440294),(1468,11437499272096421175334),(1469,8486321992267675230262),(1470,127008760971369),(1471,16107815056),(1474,130304208887976),(1475,623997044361407791257462669479),(1476,990912328102027403),(1478,133605830893749),(1479,13577348635934797389872),(1480,9150666051479267508390),(1481,132503232192657),(1482,1139547610761617589),(1483,136905372410025),(1484,1139544862318485692),(1485,8486430102296889712670),(1487,139104597410011),(1488,1630362445917470779),(1489,9150666051479267623085),(1490,103915929870504),(1491,981902380672598215),(1492,9187577560622870315189),(1493,8043694749126906568850),(1494,1139544861982433437),(1495,9150548930945954291766),(1496,136353804386393),(1499,136905372336297),(1500,139103993299132),(1501,65288783476248604570755208),(1502,927841589400092687),(1503,9298276032309361516649),(1504,36271648864101102147436584),(1505,1121523863249158325),(1506,9150639029324163661929),(1507,8523413693231168536710),(1508,13355924648408021327914),(1509,129207314800775),(1510,139104395591853),(1511,6715326496793754263686),(1512,9150404784419448447030),(1513,13872496542763753201720),(1514,1094495120471548039),(1515,990912328102273181),(1516,9335169527061367193780),(1517,1139547061408465076),(1518,120410617364555),(1519,73446966471072129072193565),(1520,132506654679185),(1521,136905372786737),(1522,9298280542513306992820),(1523,8486484144393913065499),(1524,1094495120404078731),(1525,1035941176207327271),(1526,981870484633411611),(1528,9187564043226314096808),(1529,1139547611231748280),(1530,119860592730187),(1532,1630414672786972714),(1534,1117019163639873575),(1535,133605361377434),(1536,12322888959833657655327),(1537,11437373169657520111647),(1538,747734221765796387574675292166),(1539,1441222257086529568),(1540,11437247068317056942099),(1541,1819518574713471015),(1542,118207768879242),(1544,13824679951),(1545,6936696433977169445009),(1546,91282533493058972573630478),(1549,13356005721448725102651),(1550,837769598330101899),(1551,8855211862487154671756),(1553,1711436585126035516),(1554,91284894117785883143143462),(1555,139100906021032),(1556,129207314800655),(1557,127007485730951),(1558,13892149263),(1559,1914089222441812010),(1560,1058466873409659027),(1561,8523413693231168536719),(1562,1751932692720738310),(1563,576517380843585550),(1564,1121530463808970936),(1565,139103993192618),(1566,132506923425962),(1567,132506923524266),(1568,136905372786797),(1569,8966135553199758000274),(1570,3539072),(1571,70372771102752),(1572,1751930493697449994),(1574,224307486441571),(1575,139102986346675),(1576,1139543212648267893),(1577,1139547611231649980),(1578,891425031574052344718489354278),(1579,136905372819687),(1580,767614100285683726121861111835),(1581,17833574498879822037737478),(1583,61479310120983581885907971940762877992),(1584,9335174031210683621558),(1585,13355951674954057474093),(1586,139104597270716),(1587,222653185146895),(1588,1360119526280503334),(1589,950361788171845811),(1592,73450914551752541345202310),(1593,132506923540653),(1594,1414189110893436978),(1595,8892109854235006476430),(1596,68723436552224),(1597,111829881547431942942285874),(1599,1139547611231387805),(1600,1139543212647915689),(1601,91280688606980219370397710),(1602,139104396075057),(1603,1139547611097522349),(1604,8276139231400080858972935762116627),(1605,139104932561077),(1607,1010267275345448851108805279782),(1608,7261399777570449922909246547361830),(1610,708172432675393188987698151455),(1611,234214120738668559),(1612,13356375013869389955087),(1613,113813010628679),(1614,136905372278929),(1615,1747427995192492072),(1616,1824007878944710671),(1617,127008425828559),(1619,1121515066619011189),(1621,9335174031210079535318),(1622,139104395567249),(1623,14462706763836066160646),(1624,1966129),(1625,1094495670428688586),(1626,136905372827817),(1627,1116992772810154000),(1628,9335137998015349203089),(1631,11142108172536653242382),(1632,74960116142588953004081182),(1634,27506161773513414342164486),(1635,720662261774008456),(1636,12027736552154121953286),(1637,8596943934656338837640),(1638,76473302622023340197527692),(1639,6383294111765278867592),(1640,48362825760364177378099336),(1641,626446022704158281875865084041),(1642,7637672708777528352904),(1643,6235720156976579199116),(1644,6309507128873035325576),(1645,981886983952621703),(1646,8117288054694580748433),(1647,720655664368648241),(1648,4787193425972473769899013956673676),(1649,55617266144289887205113992),(1650,76472675473257231524511897),(1651,65288783476248604570755222),(1652,4427745561525904638004),(1655,1121529912375025817),(1656,9298240005716868702286),(1657,1117005969499996217),(1658,1121530463137374361),(1659,1139514621117661341),(1660,139100905865373),(1661,1139540462795194525),(1662,111829881506892948957519927),(1663,720655664367935503),(1664,5111711970866114490478215791067284),(1665,139104395698349),(1666,1824007880823758854),(1668,4243142995755342577670),(1670,98967926169768),(1671,128105185681579),(1672,13208386729564038815799),(1673,74962256293718160368271494),(1674,1080992565912535083),(1675,708177872841491411418101317646),(1676,8855473044873370263623),(1677,8560181065193173598266),(1679,9335174031209273950360),(1680,9335137998015013798060),(1681,8966176086145354850458),(1682,8154226577188200743051),(1683,9298140900131283918875),(1684,1085494518219399344),(1685,113812742217867),(1686,1135035761441079339),(1687,1058470170803527819),(1688,1117010919181975702),(1689,1117010919182229575),(1690,8043618171433854951451),(1691,1040455771018895529),(1692,1094495120403980427),(1694,6494033124652764766344),(1695,166033839439910),(1696,120410080518283),(1697,55616380669045303061651592),(1698,56825306493165181198278796),(1699,1139531116342124698),(1700,599232500292500697545736077446),(1701,76473708765689471985008826),(1703,282266651374322594358569009170),(1704,133605830647955),(1706,14698537095),(1707,8892393622246237094026),(1708,8929206034605582499975),(1709,15772278919),(1710,1094498968694874259),(1711,120960977617035),(1712,1090001416717295830),(1714,166033839407118),(1716,11437526324480443850790),(1717,7637672709877644050571),(1718,9187564043226314358990),(1719,65287897919939227067498632),(1720,856730678146176996341057290266),(1721,8634004038394227417114),(1722,118761685377159),(1723,12765561280206010277919),(1726,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdec11cc3e716b9 0x1e8216cc0090bce 0xe8660a87bd1156 0xe8403787030bcd) (w 0x9ec00f873f1132 0x250414680e505b2 0x95c6818b730996 0xb6606b856701b2)) (q (w 0xb642f383790471 0x159c14680e50012 0x39606b80d91a06 0x179c11cc3e71385) (w 0x35c06c8d0301ca 0x170c16a88d481af 0x25604a80d70b4a 0x25206bc42308b9))) (q (q (w 0x1c243be403b8076 0x179a04ac01f0f76 0x15444a08c7304b2 0x39601d87c881b3) (w 0x2f7a16cc39b09ad 0x6f44c544618942 0x169635b845c8943 0x1a9c0d484550801)) (q (w 0x17265b4872e8b7f 0x127c24484b51989 0x264c1cf8397118a 0x108c1e186d30e5e) (w 0xe7e04181a8872f 0x12240d483ff08b9 0x198e4bd873e8c43 0x1844351c01f0e79)))) (q (q (q (w 0x2ba360c1a30d7f 0x36c0c746d3843a 0x1b8e16a8bc28dc3 0x1bce0ef81e10525) (w 0x26da37ac94f0e7d 0x1bde29a85f10bde 0xa1442780830c9d 0x17e4142806c8c9f)) (q (w 0x1c4605b86048e1f 0x2892389c2c30c09 0xb8c62a4715841e 0x9ec27888188e2f) (w 0x91a40cc5670ac2 0xf0c33148738e52 0x223e1eb8bd68cc7 0x1222439c87309b1))) (q (q (w 0x28b42ec48cd8786 0x23561f3840491a7 0x10c00882311229 0x184431781a5066e) (w 0x2366397866f0e7a 0x239e33e87231319 0xaea479c4110d25 0x311a498c4330862)) (q (w 0x25161a88937803e 0x24761ce891d0e79 0x3c12882cb1229 0xe3c0598125041a) (w 0x234a007c1a7024e 0x1aac1f740b386a6 0x3e007838a824b 0x1482093c01f0e5d))))) (q (q (q (q (w 0xc143e1420d8dea 0x1bd600f806c8597 0x1dcc3bd89e50eed 0x1f7c0aa87c08ef7) (w 0x2536150880c91a7 0x229a4b9c5f10e79 0x11042174975803e 0x1eda4bdc45b08ba)) (q (w 0x95c57f47b78a8a 0x14a212bc9411a42 0x216a294c5e704b2 0xd34301485b943a) (w 0x26360d08c49066a 0x18bc3618c35193d 0x31143098913131a 0x28740d2498d803e))) (q (q (w 0x2676129853c9323 0x18fa4dbc53517f1 0x320457f40c98192 0xc0c07785aa8c7f) (w 0x279613d8aba939f 0x10024fdc1630319 0xc0c17749ff8106 0x4044a184b89427)) (q (w 0x237e46f87e49287 0x1e6206bc39d01ad 0x6bc3c04a17850a 0x1fa40958900835f) (w 0x1e0c1c64901803e 0x287614288008f07 0x14b2512c2850f9d 0x20c3ca4a2987b6)))) (q (q (q (w 0x6e405288649457 0x1eec0e987d8814b 0x55432181a483a7 0x281e1de8a068c87) (w 0x28b618c85a11871 0x82c0ed8c670915 0x9f407883870582 0x290e07a845a870f)) (q (w 0x91a533c0cf0015 0xbc4264a7b8d6a 0xd643f1402f8402 0x231419a84570ef6) (w 0x2fb442886270cde 0x10d408c846a86b3 0x1bc056477b8752 0x2ab62538ad29553))) (q (q (w 0x250a557c4a714f1 0xd40e849438832 0x34520e8c0ab0152 0x2aee13c8277050a) (w 0x116a564cd47143d 0x167c2c148a99152 0x2a4e2f98a92959b 0x27022fcc5f9180d)) (q (w 0x72c53749c1851e 0x2b5e1f68d6094df 0x1cd24e7c1bd139d 0x73c11445f18be2) (w 0x1cd60e78a5c8453 0x269a3c1c01f0f05 0x17dc0f94225844a 0x17de2fb881883e7)))))) (q (q (q (q (q (w 0x19f440cc01f0719 0x1c3252ec1a70c4a 0x17cc05945f58bea 0x8961d482248167) (w 0x2f522f9c11513c5 0x304090470d88ee 0x17941f68b728183 0x176c19f849693c7)) (q (w 0xc143c445db8bba 0x2ca626983a68bbb 0x11ac0b683af0015 0x5b62188d3917fe) (w 0x2cc637883fd118d 0x228a5a7c06f118d 0x237c439435786ae 0x1582439c7e50fd6))) (q (q (w 0x14bc2a285671a1e 0x5e402781969147 0x34040c8417982fe 0x1f1c0aa87b496b7) (w 0x5544664b5d8f1a 0x2da660e8244919b 0x21464288d350349 0x2dbe21a82b70b11)) (q (w 0x198a5c0c05502fd 0x1f643e487e70256 0xb041554663917a 0x277413281e28557) (w 0x64c50f48bd98a6 0x17743ce4b838372 0xb2e16587a09717 0x2e763d783050ffd)))) (q (q (q (w 0x1fa2054c0a916fd 0x193e3c987c90c9e 0x2ece629826513b9 0x350a5dac3051525) (w 0x30443c94bc38216 0x1e6404187ce97ab 0x2fbe08580d497bf 0x235c3bb83610f89)) (q (w 0x168e2d18b4a8eef 0xfba0bcc1790321 0x1ac0c948d7873a 0x2fde21e849a9697) (w 0x2fe62938b850a61 0x21925fdc3df1a81 0x34643e74c0786f6 0x1eac0808794981f))) (q (q (w 0x30561bd87929823 0x70e3be81c30e9d 0x2ea260bc5451969 0x73409b4ba98b42) (w 0x2ea45fc4c19806a 0x2cec1298602983b 0xe341c5820b0bb2 0x12162568484871b)) (q (w 0x17624fdc0db13f5 0x8d43a145d99272 0x1bc4a4874710ca 0x1dec26485888e87) (w 0x1d0a3bdc2b5086a 0x1dec3c58777003e 0x49a3a1c79706ee 0x138c2bf4939915e))))) (q (q (q (q (w 0x45418f846908ce 0xe74080860e89c7 0x1eb449f87fa8aff 0x4f416b8136927f) (w 0x25262cf898685af 0x239a2dfc6110b7d 0x8d445648e788e6 0x308602c83f29677)) (q (w 0x2b72625c94903c5 0xf0c09386a30b7e 0x11cc3ad45bf8106 0x1644fa4add8f3a) (w 0x206e40d883b081a 0x22b24fac9670039 0x2dc262ec14b06a2 0x31a43014b71800e))) (q (q (w 0x31a617e8301167a 0x31b6119807b186d 0x1362604c0fb1811 0x14a2103c211040e) (w 0x25242c845298a96 0x35422a5cc53116e 0x20ec00e4591898e 0x179c25388b787ce)) (q (w 0xb8c33d4c6f8a9e 0x17bc42e88a70cfa 0x1df2639c353046a 0x12fc3de41c18382) (w 0x2dec3d64c7d8f7e 0x320611a884a96f7 0x1412646c01f1889 0x1a9c2004c938dda)))) (q (q (q (w 0x3296326823a993f 0x29ea654c4311469 0x2ecc2a54a7b803e 0x28de2a18a368a97) (w 0xbfc419845305dd 0x20bc26c84c50dae 0xbfe62286690e7e 0x18c07182db0325)) (q (w 0x3c440a44538012 0x2bae2788aea81e3 0x32d621181550911 0xf2e12a8b6b0795) (w 0x2dae14180731379 0x1e6c3eb84a10ed9 0x1fdc1b0877e8edb 0x1e6e13d806c86c3))) (q (q (w 0x1b23ebc025121d 0x2c8c627490f8eaa 0x278a591c2d3059e 0xfa44e149e38b3e) (w 0xaf42cf82390bc2 0x74a591c0071646 0xc461c88650eaa 0xc7c1bd87190992)) (q (w 0xc61e983d106ee 0x74e3dd8c790fdd 0x1d54046873503a1 0x98c1ba41d184f6) (w 0x6e44328b83006a 0x16dc2b081d103a6 0xfa41f58cdb0062 0x2c8c1bd89c307a2))))))) (q (q (q (q (q (q (w 0xc7c17c82af06ee 0xf4c33040318222 0x73c3aa81d283a3 0x4ec09e8b8311c6) (w 0x143c0ee822706ea 0x2e4c43281d28277 0x4ee09d856704f6 0x4ea131cb6b1889)) (q (w 0xf441f483eb19b6 0x170c2be89d91386 0xdec15780310b8e 0xc7c08882f91646) (w 0x9ec0e9403186ee 0xfa41f585671706 0x13344ec850f1386 0x17046ad837719b6))) (q (q (w 0x2b4c0ef82d3059e 0xdec0038031057a 0xc7c08882f91646 0xba018c23906ee) (w 0xc601881f703fa 0x1eec3f488890fdd 0x1e6461a84a08277 0x1f045a0837b167a)) (q (w 0x184434382850ed6 0x7c3518c4500da 0xddc3dd41d3801a 0x128661a898a8473) (w 0x1cdc1a78603182a 0x1d943f48b41061e 0x262a38cc00d003e 0x74a471cb4118b6)))) (q (q (q (w 0xc43ea82390e32 0x311434386a30c22 0x1e620e9c377003e 0x1c663b587c111c6) (w 0x2cf2471c5071615 0xd343cf87710942 0x1c842f444a19526 0x128401d85510b76)) (q (w 0x9f438c81e30f76 0x213c1a5827b0502 0xc6418e818300da 0xc43ea800d05f6) (w 0x311434386a30c22 0x356218cc377003e 0x145b18a63044a 0xc423d422583fa))) (q (q (w 0xc764718d55044a 0xbe2250c37b0aed 0x23dc2e180250afa 0x9618e89d903fa) (w 0x69c48682350ebd 0x1bc046827510c6 0x19f4312882111ee 0x227401282fb109e)) (q (w 0x7f44a38377050a 0x89401884a1075a 0x238c3f488e31aaa 0x16740738a9a804b) (w 0xc762d6876d0346 0xc745f68a3d1a4d 0xc74504875a863b 0x14cc29f86fd0d12))))) (q (q (q (q (w 0x8e454b855d069e 0x184434387051236 0x1b418c834b058e 0x1a8c62285ef0e5e) (w 0x145425e82850e6e 0xc42bb89d9099a 0xddc0fe802506f6 0x2c2c2788d55044a)) (q (w 0x238c3f4801f11c6 0x1dc2036c9cb004b 0x3c63f1879f01e2 0x8963ca88c30fb5) (w 0xdec01884a10631 0xc6623d803a8473 0xa543018c350d9d 0x175417c87930592))) (q (q (w 0x159c2868533005e 0x9ec140827d0ad2 0x17bc62381830e62 0xc643dd80f106a6) (w 0x1b41bd82390fae 0xddc3ea80310942 0xbe012801f001a 0x23c431183590e85)) (q (w 0x38c17c818f052a 0xddc4e985bd19b6 0x10fc264856113ba 0x2b2c1f483eb0942) (w 0x9c0ea83c107a2 0x10641f3806f0126 0x242442389c308ee 0x262408e83ab12d2)))) (q (q (q (w 0x960128007005e 0x242404982630f25 0x74c00f88470e9e 0x11dc4c44025804a) (w 0x9601284a10062 0xd40468a5716bd 0xc5c671402f8372 0x78c23c8ab08063)) (q (w 0xdec50f8031199e 0x301c0468035005e 0xbe08880250372 0x1282036c11d12d1) (w 0x203c030402f805e 0x22442083d500ca 0x3c6113851280cb 0x165437784470ba5))) (q (q (w 0x19f41c48a010d26 0x157427e85ef0e62 0x6da08ec5ef0e0a 0x24220e9c15f010e) (w 0x75636c86f115da 0x28ea11cc8c70fa9 0x24b4122431988ee 0x2a9218ecc3d07a6)) (q (w 0x72c0e943598a1a 0x119426f8b1e83a7 0x137c065846a8757 0x2dba1d6c5830b0e) (w 0x16dc23283ab09be 0xabc62143ab875a 0x1d9449587ec875b 0x106c4c944658f52)))))) (q (q (q (q (q (w 0x253c64c44a1893e 0x2f5a289c73f0916 0x7c2f745958956 0x12222dec67d0b77) (w 0x1b140a7862f0172 0xfa42f345d38e7a 0x17be18482ee8bd3 0x290a311c88b131d)) (q (w 0x3e4310469388e6 0xcb43614425884a 0x188600f862f0306 0xca317c6b112f5) (w 0x6a2189c31308e6 0x158c1ba46b182aa 0x12641e089988ac7 0x1bc66a384ab0832))) (q (q (w 0x1a3414e84210af1 0x290437d86fd0bf6 0x94c107855b0a82 0x229c1dc8045002a) (w 0x311432b89d504f2 0x1cbc48d873f105e 0x60a14ec4bf041a 0x163437b4421966a)) (q (w 0x1bde1d4881a8ab7 0x1bf61a5837f1579 0x49a210c01f0841 0x131c52a4719918a) (w 0x1cf64a387ea8e5f 0x1d0e4568383114d 0x1faa229c45314dd 0x1ac5a8475f93c6)))) (q (q (q (w 0x1faa3ebc40d0edb 0x202c5bc43418682 0x14cc059480b8542 0x1fa427984648167) (w 0x233c3f6874d0fca 0x1dac07a87ae88cb 0x34e06984969037 0x1faa420c395081d)) (q (w 0x244c19945898b12 0x12f42b8858890c7 0x240c62f45718832 0x227653087ea9117) (w 0x1ac2440c8810fd5 0x744ee46b18106 0x233e5b887ea914f 0x238e4f48d7d03c5))) (q (q (w 0x23de00f80831321 0x28ca486c01f16cd 0x1fe212fc25f04ba 0x1634418492b978a) (w 0x21b2496c01f0846 0xf14244486d82aa 0x53c21243c582a6 0x251e03a874a884b)) (q (w 0x2ea2460c8c10fd5 0x10c43f54969898e 0xaf62b682bc8863 0x1faa157c2af0fd5) (w 0x16843f542b38566 0x16162c287ea8b43 0x1faa2c1c5830fd5 0x131c3f545878b0e))))) (q (q (q (q (w 0x16a62b685a8898f 0x1332433c8670fd5 0x15f43f544cd8ada 0x16062c087ea8afb) (w 0xe3a2bdc57b0fd5 0x7c1c4438f803e 0xaee2b682ba8713 0x1faa21fc56d087d)) (q (w 0x7c2d9459f8b3e 0x16d600f85b48b67 0x16c22d7c01f0b5d 0x15b421e45b1803e) (w 0x10de21b87ea887b 0x157221ac4350fd5 0x7c2ea455d803e 0x175e00f85d68bab))) (q (q (w 0x1faa15bc2b70fd5 0x7c1c542b5856a 0x122e00f848a8717 0x1b322d5c01f0b55) (w 0x259c3f546cd8ada 0x132e2b684ca92cf 0x1faa4b8c56d12e1 0x7c361497b93d6)) (q (w 0x26264ee87ea8d87 0x1faa36ec01f0db9 0x15b4518498b9492 0x207e40f87ea9323) (w 0x28e2377c01f0ddd 0x7c1234999803e 0x1cfe00f873e848f 0x29324c9c01f1325)))) (q (q (q (w 0x7c40649c3803e 0x277652587ea901b 0x29aa4f1cab90fd5 0x2bcc3f549eb8ada) (w 0x1d0600f87409413 0x1faa518c56d14f1 0x7c4924a33952a 0x27ce4f987ea924b)) (q (w 0x1faa30cc6190fd5 0x15b42d342b18562 0x123e2b6848e8b4f 0x2e1a415c01f1055) (w 0x7c4184a398ada 0x290e5c687ea9063 0x1faa437c86f0fd5 0x2c743f548bf917e))) (q (q (w 0x1cae39587ea9493 0x1faa525c56d1589 0x15b45ec4a4d96e6 0x29ae2b68bda94c3) (w 0x1faa537cbf30fd5 0x2fa43f5487590ea 0x1b3e00f86ce94f3 0x1faa54acbff0fd5)) (q (w 0x7c2814a6594ca 0x217600f885c8a07 0x1faa54dcc530fd5 0x293c3f54aa598fe) (w 0x274e4e987ea949f 0x1faa558cc430fd5 0x7c2cd4ab998c2 0x76600f81d88b37)))))))) (q (q (q (q (q (q (q (w 0x224255ecb370fd5 0x7c6604891803e 0x22ae00f88aa958b 0x22b225dc01f0975) (w 0x7c25b48ad803e 0x96e12d87ea896f 0x1faa476c01f11d9 0x347c3f54ad39a46)) (q (w 0x20ce00f883295db 0x1faa579cd5d0fd5 0x15b46a54a7394e6 0x205600f88149617) (w 0x2aba56bc56d15ad 0x15b453a4aaf8ada 0x2c762b68d4894eb 0x1faa58fcd510fd5))) (q (q (w 0x7c61b401d803a 0x228600f88a09647 0x1faa59bccb30fd5 0x7c35041f383e6) (w 0x2be657c87ea8d43 0x11863f5801f08c1 0x61255ac56d1569 0x7c4de4185803e)) (q (w 0x2c9e00f8b26937b 0xe82508c01f1421 0x15b421c43a1803e 0x2d0665587ea8873) (w 0x1faa566cacd0fd5 0x2b1c3f548cb9196 0x195600f8654958f 0x23624a6c01f1299)))) (q (q (q (w 0x7c4e748d9803e 0x1c2600f8708939f 0x1faa007c01f001d 0x7c48e495d92ba) (w 0xe5e00f8396923b 0x289a106c01f0419 0x28b43f54a27803e 0x2d7e2b68be4945b)) (q (w 0x21ca556c56d1559 0x1faa439c01f0ada 0x7c2e4470d8e1a 0xd5e00f83568b93) (w 0x1faa2b6c56d17ed 0x312c3f54b679766 0x27d64fa87ea96e3 0x1faa2d1c5a30fd5))) (q (q (w 0x22f43f54b739752 0x2e1e00f8c5c917b 0x2b0a0c1c01f0305 0x7c2ec4ac3803e) (w 0x216e00f885a8bb3 0x1faa4a4c9490fd5 0x2dbc3f5477b8ef6 0xe3600f838c96df)) (q (w 0x1faa49fc01f127d 0x7c6364b8d983a 0x22de45b87ea9753 0x1e6a5d9cc6f0fd5) (w 0x7c131479b803e 0xeb61d687ea84c7 0x1faa59dc01f1675 0x16443f5416d82da))))) (q (q (q (q (w 0x2f1600f8d728b23 0x1faa487c01f121d 0x7c5b5454b8a96 0x47600f811c96d7) (w 0x12825ebc01f18e5 0xeac3f544a1803e 0x144e00f85128757 0x174a5eccca90fd5)) (q (w 0x7c17f45d3803e 0x19ae00f866a85ff 0xa725edcc710fd5 0x1cbc3f5429d803e) (w 0x7e00f87428e5f 0x1faa3a1c8a70fd5 0x33bc3f548a791c6 0x1fae4b487ea91c7))) (q (q (w 0x21fa472c1cf11c9 0x17cc23b896989c6 0x12fc5e44be5863e 0x2fb647c85b097d3) (w 0x60a5f9c58d0b61 0x16c0ca4bf78606 0x1cfc25f8c2e832b 0x301e1a985d497ff)) (q (w 0x305651684c913a5 0x30763df882b0f79 0x1e543cb88b91741 0x30c0bf8192985f) (w 0x310e27989d4986f 0x1e82503ca070ab9 0x31163df87bd1a22 0x16722aac5551759)))) (q (q (q (w 0xa843614bad8e36 0x2b0a625c303188f 0x162c3774c538542 0x317603f81a898b7) (w 0x31861eb84a713d5 0x20c2636c87d15cd 0x29ec58c4c6f897a 0x31c609980a694f7)) (q (w 0xdd2639c0cf0b0d 0xb541934c7f84ba 0x326620c8582864f 0x1bd2654c3530305) (w 0x129c51f4cab85f6 0x1d44554a3f8aa2 0x340c5254cb384f6 0x7841b58a609977))) (q (q (w 0x330603788aa997b 0x120a656ccad0385 0x32b66568cc3895a 0x33163e18c810fe9) (w 0x1cfa667c0731155 0x1c5c2ce4cdb905e 0x18e4305871b0dda 0x159a38bc2fd0602)) (q (w 0x156438b879b8f36 0x32b42a882490b96 0x33ae12389030e52 0x268a676c2811921) (w 0x1d4a072c0e50b6e 0x15442b385531966 0xdac2f385e301ca 0x154467584bf18fa)))))) (q (q (q (q (q (w 0x32ce26580d90b5a 0x32f4165834b0305 0x1e6a525c5511496 0xc643ea479b8aa2) (w 0x268420c88090f2a 0x1d9c07287db1326 0x178c24e879b0606 0x1fc43bf836b0bce)) (q (w 0x292c06c8cb30f7a 0x15441708127118a 0x132c51f8cc3195a 0x1dfc1a888ec81cb) (w 0x5cc38b479b97ce 0xc140a5822b1282 0xd4438489550666 0x32b412485cb0ab2))) (q (q (w 0x184c34382a10996 0x91c4818729191a 0x28fc66180e50f36 0x5ce25f87808297) (w 0x178c2c580d9035d 0x5cc38b41af8aa2 0x9640c18941060a 0x1e6c0a581af0696)) (q (w 0xa8412387291206 0x172c2ac84cb01ca 0x28fc6618cad0492 0x52e45287d881cb) (w 0x3960728c871975 0x24da0b9c27b126d 0x6be5e6827b195a 0x6bc1a58a4d1161)))) (q (q (q (w 0x9ec37a80e50aa2 0x3962a88cad0ace 0x5260dd814911ed 0x287a0d7c28d1a79) (w 0x19a46464551895a 0x1e6e08b885e8e13 0x1d92404c3831015 0x7b417841c18382)) (q (w 0x229657e81a690bf 0x22c64f98b1f1529 0x25562a284bd13dd 0x267c61c827b1955) (w 0x107422588309343 0xb661de82d8883b 0x78a4f7c54507e5 0x240c12349f38642))) (q (q (w 0x292e1a78c5e947f 0xe2a57ec9f90af1 0x1a1c1c44be7860a 0x11c438a4c87991a) (w 0x2c9c2e885c88e2b 0x1746150842311da 0x2ffa655c93912c9 0x93c11d4cad8a6a)) (q (w 0xa1e1438cce9967 0x101241cc83910c9 0x1c3c3e043d587aa 0x14c02e818e9977) (w 0x16962d286a280a7 0x1d4a4c0c1cf1301 0x32f63a487511a22 0x13c441885c50ead))))) (q (q (q (q (w 0x1d4c65e84bf1886 0x7bc1238729050e 0x6e40298a1e850f 0x1e645c5870e80a7) (w 0x118c22e87d4997b 0x1adc20c80e7072a 0x330e21f801c88c7 0x19e0338d250325)) (q (w 0xbba286c50d10fd 0x16343f74ccf8e12 0x12a46614ceb8b62 0x33be1eb89ea9987) (w 0x1c94680caf50815 0x3d42f74d0380de 0x2f4506842e81eb 0xe7448e85a50882))) (q (q (w 0x122c360804100fe 0x110645989f0885f 0x134c27884ed0f29 0x1a4c41981e5072a) (w 0x19a43ad830901ea 0x2b7435186b7191a 0xed2184c5ad0f1e 0xb9c37a44d388be)) (q (w 0xc14642838e8bdf 0x1e3e2638a8a8d27 0x264256ec1010b49 0x2cca683c54315ee) (w 0x131c5714b33849a 0x343e2638b309a17 0x2bfa059c0b313b9 0x26c452789411a1a)))) (q (q (q (w 0x87453749b1898e 0x28b44cf89e903c6 0xf5c56f4a4f8a0e 0x2e9e22f8ba69a1b) (w 0x131c0ef82af1501 0x2fe40fc82b89a33 0x3466263895d1a32 0x1b0c53d858b1509)) (q (w 0x745634a858b92 0x694403838e9a3b 0x12645a48176900f 0x28ae5158bea82ef) (w 0xbc460180410555 0x211433486cb0972 0x347e285895c9693 0x290208cc119137d))) (q (q (w 0x94e12982850502 0x26aa4dfc4c71491 0x20cc3f649ab898e 0x348640f84f11166) (w 0x7f469085b70c31 0xebc236881f0e7a 0x2e8a30cc4c714c6 0x2dbc579865101b2)) (q (w 0xf4c1ed87430016 0x131c4d5854913ba 0x10d44c540d98c32 0xae45518d188e87) (w 0x29240ef8d12903f 0x1d0c26383e9103e 0x2c1f48d2f0c32 0x18643a184c70a8a))))))) (q (q (q (q (q (q (w 0x34dc11380a8903f 0x24f452481e31a32 0x214c42849ab898e 0x6543e4808304f2) (w 0x7944bf82df1706 0x77c1578b910b0a 0x207c1bd87931356 0x2b9402889f50a8a)) (q (w 0x17c120824313ba 0x18643a1800b00b6 0x17e263852f0456 0x347c10a82190151) (w 0x2dcc263893d03c6 0x90446385270a8a 0x14bc49e805107b6 0x14606c805f098e))) (q (q (w 0xacc0ff81dd16d1 0x2bcc1d5858912ba 0x144005843516de 0x131c297861900be) (w 0x299c493405181b2 0x14bc0288a79152a 0x60a028c4c70c32 0x16ec33e85f9173a)) (q (w 0x1f3c679870e80bf 0x323404189bc8153 0x1ea446487ec81b3 0x20403d85fa832b) (w 0x23dc0238c4883bf 0x7fc1bc879883ff 0x77c13c832b0f82 0x121c05b82c3167a)))) (q (q (q (w 0x1ffc5ce82ef05d6 0x2a40ca87af095e 0x1cfc44c82471106 0x72c58d41ff80be) (w 0x1f41378b48842b 0x4042458c8d0dea 0x69c65081a2855f 0x135c1db85ae8567)) (q (w 0x28dc51743ab89f2 0xa542c5858489f3 0x1224020868a8e87 0x11c423789950a06) (w 0x56435d468b8846 0x265423a84010912 0x11d627c88a282b3 0x1cf227cc0650039))) (q (q (w 0xae30c802b075e 0x2ba230cc26d131d 0x184c40c838b0416 0x1bb428046bb8d0e) (w 0x21460358d44903f 0x2182429c1010915 0x325c4ba46558caa 0x25fe39f88991242)) (q (w 0x33ba4cac4bf0ff1 0xe1440449ab8952 0x6e40db806f1422 0x73404781b69013) (w 0x3d60f780f4839b 0x119a4eec2630f31 0x10d45f749f58216 0x1ebc2578cce945f))))) (q (q (q (q (w 0x298e0cc8a1e946f 0x15b212fc1e104bd 0x1542fe456d82d2 0x29e6141874e94cf) (w 0x1d1235fc6bf131d 0x98c3a5474584c6 0x1afe3a286bf1547 0x1e2c3b982831289)) (q (w 0x1afe50f86bf0e8e 0x1e2c3cf828318f1 0x32fc40c47458e8e 0x1a1c32b81a50e8f) (w 0x25163518c8d0c22 0xddc3a28a791546 0x1bc35f84ab1072 0x2400289b90816))) (q (q (w 0xf7c24c837b06ee 0x51c45646bf94ce 0xbec5ac82868e8b 0x1ea448787930fca) (w 0x2ed43fd428793ba 0x243e3fe87ad0f7e 0x24400280091071 0x22546b249b98bfa)) (q (w 0x1a1c3aa82870f06 0x2240378c8d0cae 0x2b944dc85fd0122 0x1afc1ef89670996) (w 0xe8413d8720850f 0xd223c1cc8d0cae 0xa440f0825d1262 0x1e0c288872106b2)))) (q (q (q (w 0x134c5fd83ed050e 0x132c5728adb112e 0x1afc00284991076 0x17f402b808900de) (w 0x126c20c83df12ce 0x214c3d4428787be 0x1f544dc85fd00de 0x2443c986bf050e)) (q (w 0xbc2048ca670bfa 0x30c400542878546 0x10c424b42918122 0x126e01a8a5687bf) (w 0x27522fec3af1611 0x277c18e46bf99b6 0x13ec2d9431d8a8a 0xc4430144fb860a))) (q (q (w 0x2ce449b86f506be 0x32623c1c5bb0cfa 0x225641188d70b16 0xcd2498c3c7160d) (w 0x1b024b3c333008e 0x143a172c6cf05ca 0xa42465c8cb1292 0x131c43749499796)) (q (w 0x21d6263887490df 0x65a4dccc2b0015 0xcca4eac06906e2 0x220c30982ed0702) (w 0x27761508247191a 0x105a14ec29d17fd 0x1a8a1c9c3930d52 0x1eba354c39d193e)))))) (q (q (q (q (q (w 0x21fc3ad49df948a 0x295e1b78484948b 0x22b411682331225 0x299e6468613066a) (w 0x323253ccc6703b5 0x1a5a4e2c74d138a 0x27540f146978bfe 0x44c39d49d581b6)) (q (w 0x2a8e59d87e68e77 0x2fb256dc74d12e9 0xf6456f4ae58e46 0x1f9c32a87ba95d3) (w 0x2bce21a8c728cab 0x1d2a583c4771ae9 0xa0c140838314ce 0x15842a283a08e97))) (q (q (w 0x20cc2788b7f09da 0x1bc00683050e96 0x323432b8029004e 0x346a584c7ed0f52) (w 0x321c419832f09e2 0x1bc4558275060a 0x323432b8029004e 0xc1447c8832865f)) (q (w 0x2c24197827b0eaa 0x1ea43f68d7508da 0x24c583837b06f2 0x10fc23540938116) (w 0x12b45188b7e865f 0x1fb445986850fde 0x10fc016846d08ee 0x584484837b000e)))) (q (q (q (w 0x46c04981b70386 0x338c15c48f98372 0x22cc37742b985e6 0x11b423b858b0fda) (w 0x2dfa016c02d0b0e 0xbce0e18a49090a 0x2dfa03ac0750e9d 0xc8c2dc81e311d6)) (q (w 0x27ba179c57b05e6 0x1d42008b7f0782 0x62417985850992 0xb5c09e8137030e) (w 0x1a9c15c802d174e 0xe541d780230d46 0x1f240e180070372 0x9ec1d0402d803a))) (q (q (w 0x14442b480750a8a 0x13c4646865716fe 0x1fb43e488b31066 0x9dc11a894680eb) (w 0x1f9c0f2874b12ea 0x13c403a805109da 0x1ea400688b31066 0x1fb43e48c8d0cae)) (q (w 0xb4234846d08ee 0xdec0e1816111f2 0x24240db814106f2 0xb60dc811b0126) (w 0x1c60c8cd11add 0x24c0168035036e 0x41203ac1b90236 0x2dc082c0030c36))))) (q (q (q (q (w 0x7bc226895f05de 0xe041808a66826f 0x212c02181370596 0x323433486571156) (w 0x9ec00687e50f52 0x1d423b81b9015a 0xde41bd81230332 0xb401a81b70282)) (q (w 0x1d60dc811b0126 0x140b68cc702f9 0xb401a81b7000e 0x6e4049837900ea) (w 0x252c3bb402d8236 0xa8447685c90696 0xcbc24781610f76 0xebc2358419005a))) (q (q (w 0x1ea41bc814100ea 0x6e4049837b036e 0x702016c11b000e 0x1d60dc81b702c2) (w 0x1d4049c08b0389 0x46c1d7832f005a 0x1c642444075800e 0x24243f387d917ea)) (q (w 0x14420c81410366 0x46c1d7846b0862 0x24c0db407580ea 0xb408d81b900ea) (w 0x24e016809280eb 0xcba09bc02d0389 0x4dc0e081610eda 0x1c0dc8093036e)))) (q (q (q (w 0x1f62049c02d0236 0x2d4423584190912 0x1b140a083c100d6 0xb40e081610d46) (w 0x6e408d808b036e 0x132452185c0826f 0xa4c2d085450abe 0xfcc01b825f03c6)) (q (w 0x1ac23e80a70156 0x7040b0801d00ea 0x6e448481b7005a 0x24c23481370116) (w 0x8c66340758236 0x6e404581c100ea 0xb601681c5005a 0x2cdc2bb849b10c9))) (q (q (w 0x12a45ec802d0372 0x287a03ac02d143e 0x4de01680938952 0xfcc2998b8f0fc9) (w 0x9c51a84ed0922 0xc40f1416d8052 0x1fa4330828f0742 0x14276816d0996)) (q (w 0x1c1401480270226 0x12441f982610b76 0x1fb46468657146a 0x9ec0b5807508ee) (w 0x2bc09b80a700de 0xd40dc8a1f00d6 0x5b601688650aee 0xfcc0b6855f1655))))))))) (q (q (q (q (q (q (q (q (w 0x11dc09b8a350922 0x287c03580a7015e 0x21942bb80350372 0x156c3f7416d805a) (w 0x223c1b687e90fce 0x6261a5802d143e 0x62463f89830ca9 0x38412e81e3051e)) (q (w 0x9ec0b688e50326 0x1ac05380af00de 0x1d40dc84770fda 0x219401a8a1f026e) (w 0x2e9203ac02d0aee 0x4de0578193043a 0x1ac0b6cd75014d 0x287c432803500ea))) (q (q (w 0x1d601681b90aee 0x21940dc803502d9 0x5b60168577005a 0xb40b6806b10c9) (w 0x65a0b6c02d143e 0x384018873b064e 0x44c0d7828f03c6 0x6e401a80af08ee)) (q (w 0x5b44328a1f00d6 0x14bc32a4189805a 0x97417c82450b02 0xddc0bf8c37026e) (w 0x9c0378007000a 0x29c05786f304f6 0x219450f806b0372 0x218451087ba826f)))) (q (q (q (w 0xfcc32b82610aae 0x1f9c1f28c8d0af6 0x33043f2805109d6 0x62459581370f52) (w 0x1451a8a751986 0x11dc0898075000e 0x9ec014802700de 0xd4053808d015e)) (q (w 0x219450f806b0372 0xb42bb802d02da 0x10cc0b284948053 0xb45c4800a805b) (w 0x287c2548a1f0052 0x59456487ee805b 0x2a03aca1f0866 0xb4014807507b2))) (q (q (w 0x64c0708c7e80eb 0x2d6a089c0631302 0x2fbc2548191059e 0xf6400580db0866) (w 0x287c2bb80290372 0xb403a88870b96 0x2a016c029143e 0x1d601681ad0052)) (q (w 0x43c0db805915bd 0x39c62541378372 0x5b63b281c503a6 0x5b40bfc4a907bd) (w 0x4dc3dd837b0f52 0x6da03ac02d00ea 0x7040e1810f141e 0x6e40d6802900ea))))) (q (q (q (q (w 0xa40168929005a 0x195c66f8276805b 0x316c5794075991a 0x11dc5ac87ed11da) (w 0xdec3d48a3b08da 0x1df41a880d10282 0x7043dd802d02fa 0x1f9c02888ce826f)) (q (w 0x52c1a88b3b11da 0x43c014800b0efa 0xdec0e687a90382 0x70c3dd802d026e) (w 0x35c209bc1c1021e 0x23c439886c51846 0x153c2dd86a30eee 0x14cc1338c1f0a8a))) (q (q (w 0x102c47684f907e6 0x5041bd87a9005a 0x21c0db804f00ba 0x70408781c3026e) (w 0x1eec3be83510372 0x74c10a800a809f 0xf202ec08f0052 0xf605380ab043e)) (q (w 0x1b8209bc15f08a5 0x184c404414b82ba 0x2f5a0b6cc8d0cd2 0x1f9c3f785631962) (w 0x14416d80c51102 0x52c061818f08fa 0x7457c8435119e 0x2c40ae806b02da)))) (q (q (q (w 0xa40e9805d0016 0x1eec1bd87a9005a 0x7202ec1b9009e 0x4dc18187d7188e) (w 0x43c3cd81b50eca 0x1ea43dd805d01ce 0x13c01681b906f6 0x30e0af8d6a80bb)) (q (w 0xa417088ab16ed 0x5740db806f15aa 0xa43a782830016 0x6e40e2810f0186) (w 0x6e40ae8096826f 0x43c014800b0052 0x11b43424097838a 0x27dc51d87ed1166))) (q (q (w 0x1fbc1f68cc316fe 0x241bd8b1d095a 0xa409b801d012e 0x195209bc1c5021e) (w 0xdd42a4854f0eaa 0x64c16d806f04ca 0x43c0db804d031e 0x57c0168137038a)) (q (w 0x13c0dc805d012e 0x6dc026805907e6 0xb409b81c5021e 0x6e402e809702be) (w 0x3304205404d809e 0xfc441d87e5100a 0x1ea4005814b07d6 0x4dc02680c306f6)))))) (q (q (q (q (q (w 0x13c02e81c5021e 0x13601680290372 0x2f5a027c3530e65 0xe04623405d850a) (w 0x2740c7409791da 0x20e406d8b2d01a2 0x122424e83c10816 0x1e4c20c81551aee)) (q (w 0x6e41be811508ce 0x1eec50f88650052 0x30e026802d0fb2 0x30a09bc43508cd) (w 0x2902061c6a30d8a 0x7a41a78353139a 0x2cec25f8bff0586 0x1dec11a83391056))) (q (q (w 0x1ca4093866f0fce 0x1fa20a5c155048e 0x198425e89cd063a 0x1e4c1ca814b07a6) (w 0xb43ec87bb13ce 0xa443280650016 0x1f943f682470e52 0x12f4297414b809a)) (q (w 0xe5459184dd0456 0x1ca44218acb00de 0x24820afc1ef048e 0x57c3f38c8119fe) (w 0x195c0a587a903de 0x1f943dd81b9191a 0x13450f886500d6 0x1b146bb89188297)))) (q (q (q (w 0x1a8c418849d095a 0x10d406884bf031e 0x2b2c00587e701b6 0x52c20c84d31a56) (w 0x1eec3ec87e500d6 0xa40dc80c3143e 0x15dc0268865005a 0x1342bb40c3809a)) (q (w 0x57e2c686e88297 0xf6c0058c0d16e9 0xbec0af85330a4e 0xa40dc84f317a6) (w 0x1c8c50f84cb0296 0x1fb42c687e50b76 0x1634603415f809a 0x57c28887e882db))) (q (q (w 0x1cc43f7816d0a66 0x57e3dd87ed0b76 0x5f63f3823517d1 0x19420c4c12712b6) (w 0x13c43f4856b051a 0x57c23685af106a 0x14cc2c688650996 0x1fb4398816d0312)) (q (w 0x1f942dd87230fde 0xb43ec80c30f92 0x1eea0afc04d0f76 0x5f63e487d902fa) (w 0x12b40be85491321 0x1f94093895b02be 0x30c026802d143e 0x5f608588ce82bf))))) (q (q (q (q (w 0x17d40c4c385171d 0xfcc29985450fd2 0x1fb42dd870507b6 0x1f9c4668792835b) (w 0x1a8c362846d035a 0x6b643280630fca 0x6b40d7c3b308d1 0x1eec00e88e10832)) (q (w 0x2c3e4802d0fb2 0xa4061814b02fa 0x6b6026815f143e 0x2bc053827b1981) (w 0x289a0d9c0630252 0x1064244879307f2 0x6d635186c50fb2 0x29c0da8131138d))) (q (q (w 0x6cc0c781411702 0x6b407381150f52 0x1f243f2800b00c6 0x287c01481b910ca) (w 0x5f4016801d009a 0x30e061814b02be 0x25dc3f4858b0be1 0x78c2568c770fde)) (q (w 0x2bc466a87e70072 0x287c2bb81b90112 0x4da044c49d10ca 0x238c044800b0216) (w 0x15dc23b8029003a 0x4e42a989f28113 0x4de23b810b01b6 0x327409b80650015)))) (q (q (q (w 0x287c01484ad156a 0x6e42bb847710ca 0x15dc23b82230112 0x11dc21f89c68113) (w 0x42c21c88e0826f 0x15dc23b8029026e 0x119c0688cdc826f 0x119a0a5c10b01b6)) (q (w 0x33e463f415f887e 0x4a4316817905ba 0x2ac01c815f025e 0x2c41c806319aa) (w 0x287c01481370296 0x2242bb847710ca 0xb402680c30372 0x2eac13080a2825f))) (q (q (w 0x2ac01c811303c6 0x2c41c806319aa 0x219450f85770372 0x31fc5c080aa8147) (w 0x4de03181791302 0x6e408a81b30f51 0x29c5c0811282fb 0x5f40d741ad815e)) (q (w 0x52c00580a3026e 0x224097854b11c6 0x219450f802d0052 0x6e42bb84770fca) (w 0x6b2044c0c3009a 0x14b43f340a380c6 0xb540f182591326 0xe420c80d1031a))))))) (q (q (q (q (q (q (w 0x6e459684670272 0xb43ec80db0216 0x13c3f640c38f92 0x20ec00e80c308ee) (w 0x1fbc03583ed07ce 0x22401684ad0f76 0x110c52340c3893a 0x256c22b84890a36)) (q (w 0x14cc35181270d8a 0x1f9c1f283c307e6 0x2c400484cf0b22 0x4be3e487d90282) (w 0x5b404c8ccd0fdd 0x14cc1328127115e 0x140a09bc0290372 0x23b43d4417d97aa))) (q (q (w 0xfcc1e0817c835b 0x1f241ca812f026e 0x1eec3ec87ed08d6 0x65c23b80d1161a) (w 0x30c035814b031e 0x13401681b9089a 0x36c044810b0012 0x13450f804d10ca)) (q (w 0x25c427181ac8187 0x34439987ec81a3 0xd4c24e87d902aa 0x7425687ef0f76) (w 0x287c044802d0dee 0x3460268793009a 0x57a085c31f12d1 0x119a097c09701ce)))) (q (q (q (w 0x33e421f80a30252 0x4bc0a089810326 0x6e4587810b0f52 0x2c03187bb005a) (w 0x219450f80290186 0x28e026808901a2 0x5540ab80170209 0xc14097886b05da)) (q (w 0x48c22687a90542 0x30c005803f0f76 0x1f6464686690052 0x4540af403f805a) (w 0x1fb2082c0c3005a 0xfe08280a3007e 0xf0c1f9853312b1 0xd2c55e87e70147))) (q (q (w 0x14c0bc814100b6 0x1f643dd81b9031e 0x22437b87c9005a 0xa4061800b00c6) (w 0x3440268865143e 0x2af432a405b807e 0x9ec037805900ae 0x6e409480af014e)) (q (w 0x30c00580630112 0x16c01f88650052 0x4f201fc04d143e 0x41601c80af043a) (w 0x31fc1328c210155 0xfc0828cf903c6 0x30c00580630372 0x38406888650052))))) (q (q (q (q (w 0xfe0268a1f00b6 0xe40f1826119c1 0x2e0c5c080a70156 0x34402d80e1007e) (w 0x287c432800b00c6 0x13401680290372 0x2e04638403f8186 0x287c0dc8b83032e)) (q (w 0x13c00e405b90ca 0xf9c256883b0fde 0x1eec044805b093a 0x18c23b87ed005a) (w 0x287c01480c30016 0x13e026803f10ca 0x12742568ae70fdd 0x255c3f3405b943e))) (q (q (w 0x1cd408985330a92 0x256c457805b07e6 0x18c3dd81b9024e 0x19c202dc865143e) (w 0x1cd43f3853304f6 0x16c00e8abd07e6 0x16402b8b810f92 0x1eec044806f1072)) (q (w 0x11dc3f6802d0fb2 0xa4061800b00c6 0x13401f8865143e 0x28a068c04f0696) (w 0x260402987e70282 0x18c3ec801d00a2 0x28e3e48865143e 0x416299893902d9)))) (q (q (q (w 0x287c031805307e5 0x62c02d405390ca 0x28c082805307ce 0x4c40998cf90fde) (w 0x231c05387c90072 0x18c027834b01a2 0x1eec3ec800b0fda 0xfc23b8a1f10ca)) (q (w 0xb401481b90186 0x1342bb8089009a 0x287c0b58a94805b 0x740c9403f805a) (w 0x6e40b38af100c6 0x36c517404d805a 0xa4005886702c6 0x13e50f8577005a))) (q (q (w 0x1bc3f281ef00e9 0x18c0dc8061157a 0x29a029c865143e 0x78c01c805300b2) (w 0x6e4026836906ca 0x2194031803f0aee 0x59c1bb87a90486 0x1360168a1f009e)) (q (w 0x18441c801d07e5 0x59c01f80090052 0xb450f804f00c6 0xda4026855710ca) (w 0x20e400e8b8306da 0xfc004802900c2 0x2194027806302ce 0x2ba026ca1f005a)))))) (q (q (q (q (q (w 0x78c01c804d051e 0x745c1836906ca 0xa40dc80611072 0x59c004803f0aee) (w 0x287c0278063005a 0xd940c6403f90ca 0x335c0f1404d81c2 0x18c026823d00ae)) (q (w 0x287c027816710ca 0x14e0dc802d0aee 0x335c0f1836900cd 0x134029803f00b2) (w 0x6e4027816700c6 0x219450f8577005a 0x13e15d8348807f 0x59c11e805386ee))) (q (q (w 0x1a41b489fb0016 0xb401481b903c2 0xfc4328a1f0aee 0xb4026805280af) (w 0xddc01640538372 0x16e147885880b3 0x1642368b590d09 0x15dc01f84770fda)) (q (w 0x287c016836d0fde 0x14cc49c85d480b3 0x16342ad87e71452 0x1844c387ec80c3) (w 0xe402d87e9007e 0x219402b81e30aee 0x1fbc2d481b9143e 0xd2c1b68059007e)))) (q (q (q (w 0x134004803f00a6 0xb42bb8a1f02ce 0x78c01c8cd90372 0xb40dc8167009a) (w 0x15c4328a1f0aee 0xe43698bc2807f 0x2c0b1804d03c6 0xb401481b9007e)) (q (w 0x15c4328a1f0aee 0xde450f886500d6 0xd40714029805a 0x9ec1a58ac1032e) (w 0x72c014838f0716 0x78c2de80690116 0x2c8c0ef8602805b 0xd3c19582810fa6))) (q (q (w 0xa5c0c186f506a6 0x297c37a403f853e 0xfc2d1802d006e 0xa45bc82eb003a) (w 0x72c08d81b702c2 0xb638481ef0116 0x332a01bc2fb0d05 0x7fc01b850f044e)) (q (w 0xd2c242403f8052 0x3401f8a67009b 0xb418084cf0282 0x46c0db837b1212) (w 0xfe005808b0396 0xd4c3b8887f1005 0x1312029c4f114ce 0xcbc31d837f1902))))) (q (q (q (q (w 0x136c1ca8c6914ce 0x1ca401f805309b2 0xc0464682470cae 0xb417d8303060a) (w 0x504484800d03de 0x72c08d81b702c2 0xdec3d4800b0116 0x12245fa87e6801b)) (q (w 0x242435186c50282 0x22c0e581b702c2 0x46c1d7846b0832 0x46c0db81610fb2) (w 0xb63f2808b0396 0x1f941d7832f00a1 0x6dc0b0800d005a 0x2c08d808b0396))) (q (q (w 0xb62a48988801b 0x361bc800d0f75 0x63a01fc3e719b9 0x14e2b3806b07da) (w 0x19841d0827b1962 0x31c6468657007e 0xdec46788e10996 0x1bc0ae81cb000e)) (q (w 0xfe08b8215011e 0x1fa439b834b1825 0x31c0ae81cb0052 0x28545e1842080af) (w 0x6340f1834b05aa 0x27c147828d031e 0x31c02b80530142 0x5740e5837b0052)))) (q (q (q (w 0x3401f8117042a 0xb3c0c6405786f2 0x14c0358b9300b3 0x16e5c9899e80a7) (w 0x18606d80df1a62 0x72c030805301a9 0x1c3a029c11702ba 0x119c02987e916b2)) (q (w 0xdec014803f00ae 0x36006811706f2 0x21c00281cb0079 0x340e9810f00c6) (w 0x78c06788e8800b 0x3600580c5055a 0x25d43a3804111f9 0x323432b85bb0cfa))) (q (q (w 0xfe4de8c8c807b 0x84c2354053850a 0x1834123405788d2 0xb8c199406185fe) (w 0x77c3018c69045a 0xc0417e83811422 0xf3a033c657070a 0x205203ac6010d3a)) (q (w 0x18f41d340878202 0x53c3604089916a 0x4c00a882a8117 0x11c024820c813f) (w 0x28e5f081e28143 0x26ea057cb3f1685 0x12f44f640c38416 0x31e1a98bf6818b)))))))) (q (q (q (q (q (q (q (w 0x19e417882950ae1 0x2c643f040cf83de 0x3561a7864081a3 0x11d206fc4ab0ef9) (w 0x13ec22c40e3898e 0x41639388830d6a 0x1912085ca7b0fb1 0x20743ec41138c0e)) (q (w 0x45e1908ce6822b 0x34635a810501a1 0x13c42da882716f1 0x48e08083728237) (w 0x32ba094c6911815 0x454365412f8bfe 0x1f5435186110f52 0x4ce4fe87848263))) (q (q (w 0xad4084816514d1 0x9f435d4137886e 0x55e59c8b3c8297 0x28f20aec3531675) (w 0x27940f1415f8a86 0xd2c1b783711032 0x254c0f1416182be 0x2ed43f741638906)) (q (w 0x23da0b6c7a902cf 0x31443f74179822a 0x1b5c260892d1062 0x3fc24e87e70c12) (w 0x1ac46bb88cd078a 0x1eec3f68423084a 0x133c0bc80290faa 0x1adc3088127118a)))) (q (q (q (w 0x1f9a0bec7d90d46 0x1f54071818b8b7e 0x8ac29740e38052 0x131c1a988ad031b) (w 0x38c3f785bf0fce 0xa43ea87bb02aa 0x38e3ec817d02f2 0x4820bcc259186d)) (q (w 0x4fc09c8035019a 0x3e44d48b2e819b 0x1dc03e88c70faa 0x205442d86c500de) (w 0x1eec090c1550d46 0x5f607187c90a2a 0x76c5a183110de9 0xa9414d834f18ce))) (q (q (w 0x216c30983391676 0x2d743e887cd191a 0x6b607181990f6a 0x231c3ea8a03165d) (w 0x49c42d88c500de 0x5f40d687bb02aa 0x1f4434987a282fb 0x6be6518d06835b)) (q (w 0x1ff20d9cb4f10b5 0x168c0f141b59186 0x168c05141c18906 0x716633865c8147) (w 0x2cea0e6c2c30552 0x5543f3877d06a2 0x2452109c4ad03a7 0x26c40e942158622))))) (q (q (q (q (w 0x28620e9c17d0f76 0x295c24181e317c2 0x26c43dd821303a6 0x6641be41d382fa) (w 0x1f4a0e9c1d30427 0x74c07187b51186 0xeb412d81e2843b 0x87e263800907c2)) (q (w 0x2b0c2e981cd1675 0x1bc20583c102aa 0x6d426782e10c86 0x74c10e878f0f76) (w 0x5f63ec821302fa 0x31e20dac49d0e65 0x79408d414b8296 0x1bdc36c8acf08da))) (q (q (w 0x58e2a181628237 0xe0c2448c2d10c1 0x323459d86c50cae 0x4540b187e70d46) (w 0x298c5f087bb0aa2 0x66443280e30f92 0xa43ea87d90846 0x1bfc2f541cd82fa)) (q (w 0x151c146856509e2 0xbec18b81e30492 0x11b4238846f0272 0x42428a858d0ab2) (w 0x42423c813883a7 0x1af4592413981b6 0x16cc1ca8723080a 0x74c09c82fb0962)))) (q (q (q (w 0x6e4578800b01b6 0xa43ea84231856 0x1fbc2c685771382 0x1fbc1a98aa30fda) (w 0x1f640e687bb02aa 0x1f24531819910ca 0x70209cc17d01c6 0x1f9a0e0cbe10aa2)) (q (w 0x1e3c0e6c7ef02ba 0x1f643dd81550382 0x4e40cc886514c6 0x4e6071817d0f92) (w 0x4043dd8115012d 0xa43ea81390f52 0x2bc40e8413982fa 0x7040e684c703a7))) (q (q (w 0x4e43dd8155143e 0x66443280e30f92 0x174a071c17d0fb2 0x23dc3e44139879a) (w 0x8763ec815502fb 0x312430142238f76 0x12ec0d08052844f 0x8d4320423d91ee)) (q (w 0x484186834f0487 0x195c42785f9050a 0xfd42678c8d0d0e 0x38c3f687e905c2) (w 0x4863ec87bb0446 0x88c09881b30f75 0x1e9a090c7d90242 0x4c63f087df1192)))))) (q (q (q (q (q (w 0xe7a12cc0e30fd1 0x1b3c14a8bd51906 0x66417d8381070a 0x96e64688450cae) (w 0xcac3048c4d0af1 0xe7c486827501fe 0x66412d8bd5050a 0x195c34387d5099e)) (q (w 0x97e0148c8d108a 0x97c3d48101012d 0x246c21288cd078a 0x49c42286b70d8a) (w 0x4542118c8d0d46 0x1f543e487bb0fb2 0x25e12c81210052 0xedc00a846f0111))) (q (q (w 0xe7c2d28a7b0352 0x2262118c8d108a 0x218413a804b1351 0x2240cf80ff01f2) (w 0x195c3628489050a 0x108c2678c8d0d46 0x1eec1fa80290faa 0x1f6408a87e90fda)) (q (w 0x25e04b812101c6 0x1f5407c82150fd9 0x1f403b80e700a2 0x216c40a82c7069e) (w 0x4863dd870f0e6e 0x30c1a7834d0001 0x213c19c828512ea 0x195c30989350bf2)))) (q (q (q (w 0x133c3fd8c8d0d0e 0x3e448a421585c2 0xd3c03788c70faa 0x1dc40a830d0622) (w 0x1cdc142894500fa 0x4843dd82150e1e 0x88c04b80e30fd2 0x1c3c14282428243)) (q (w 0x195c2fc834f069a 0x1f6210acc8d0d0e 0x23243e041218242 0x1f5404387a884b3) (w 0x1eec09082230366 0x21e07181210262 0x323432b818d04e9 0x1f243f482850106))) (q (q (w 0x3844c04121898e 0x1f540c587c88263 0x1eec09081550052 0x1f64043809701c6) (w 0x131c0e988648243 0x48404380970332 0x6ce23784148317 0x427f883308e2)) (q (w 0x7c1c0834f069a 0x1f9c11a8ac31676 0x1eec3f687e9022a 0xa43ea80e3099e) (w 0xfd404381bf012e 0x7e0c5812105c2 0x1dc0f3834f1225 0x19a46018013121a))))) (q (q (q (q (w 0x289c64686c30d0e 0x1eec3f481151166 0xa43ea87a90202 0x7e0718087003e) (w 0x31e2043c26d1159 0x1f43e98c3502ae 0x14f42ea40978106 0x1fbc1a9858d1672)) (q (w 0x25c3a3828104fa 0x1cc464686570d0e 0x21c63c40e38b76 0x6943e9808786a6) (w 0x1fb455780e311ee 0x7c64688450f76 0x1932090c5590a2a 0x38c47b41578c0e))) (q (q (w 0x62e11e87e881c7 0x1f220e9c8c90f51 0x486090825f8316 0x3fc61a830d1679) (w 0x12ec47b89450306 0x7a130c3530106 0x1f240c581210e5e 0xf742a18d568243)) (q (w 0x12a44a442658122 0x6640da817684cf 0x1fbc13387bb06a6 0x2441ee87ed04ca) (w 0x14a0bbc121003e 0x25120dac7c11052 0x6d43f482851852 0x7c090817707ba)))) (q (q (q (w 0x6d6253894882ef 0x342a082c1010209 0x48600f812102ee 0x19820bbc1e51a7d) (w 0x99e263826587ae 0x15443f7835315cd 0x11bc502428d893a 0x125c20c85a508b2)) (q (w 0xe7c0a08151029a 0xa4e35186b70c22 0xe242d8829b0e29 0x96c19a81d70d0a) (w 0x16342ea82930336 0xa340b187ef06a6 0x19f439187310c26 0x15644e085bb191a))) (q (q (w 0x15dc3ea801f099e 0x219450f87ed0f76 0x4840cc87c90052 0x13fc228883282c7) (w 0xcac26081f50af2 0x181c1c486d50c8a 0x66c07c80ff04b6 0x9d413b82330526)) (q (w 0x195c0498bd5050a 0x91c646867d1206 0xb840b187e90b76 0x1f5400f8515099e) (w 0x1f2401487ed0f76 0x311a049c1210332 0x58e3d488b30202 0xa43dd87d50126))))))) (q (q (q (q (w 0x12a44f540938242 0xa400f809307ba 0x24e0cc8121143e 0x262c3f7848d0165) (w 0x2ce50f849d0956 0x7c0598a5104cd 0x4840cc8a1f0f76 0x44c0fa40938126)) (q (w 0x5344308205002e 0x20c25d892102a2 0xb8426780e311ee 0x122a059cc8d0cae) (w 0x30d44bf8017802e 0x22b459e82a5012e 0xd4c63c8b39104a 0x2cc3e687d3046a))) (q (q (w 0x15643f685bb0cfa 0x7c04987bb155e 0xa841a9885c812f 0x243c3e187b11006) (w 0x25c04985bb0cfa 0x2cc0b687ba8167 0x16ec33e801f155e 0x33aa04bc25f012e)) (q (w 0x24841c281e516fa 0x133455780830caa 0x323432b85bb0e46 0x38e0b187d48167) (w 0x20c089c2850ca9 0x1f9c3e480b30fd2 0x7c04b87bb0fda 0x46455640978126)))) (q (q (q (w 0x24426689d90016 0xa6c1c383148167 0x2a4c105885d04fa 0x2cc401835318f2) (w 0x4643ea85bb0cfa 0xb844ec800b0162 0x1f0c00f8091099a 0x752059c0930ff6)) (q (w 0xcca090cacf0a12 0xc044c6834f0462 0x12e44f881510026 0x4843ea81230d96) (w 0xa8430888830c26 0x1ec43518247191a 0x13343e187fb0166 0x46400540b38126))) (q (q (w 0x2ab408cc9d90122 0x128c1c889988243 0x1abc36886e7028e 0xc440ed863511b2) (w 0x2a4c59c873306ae 0x4843f783530b1a 0x1f543f3800b0162 0x133c4ec87bb0232)) (w 0x7c04884cd08fe 0x1c8c64686870ab2 0x25c05985bb0e62 0x1198126)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(2,118208171581585),(6,76471310405192975809331334),(7,53174921293816299727917475598088454154),(11,175657979733983239),(14,995415378846400626),(15,1117019715812147231),(16,15436406921),(18,136903090692231),(20,1761313),(21,1058472920454586482),(22,1139547610694778994),(23,113811735502881),(24,55315034689386229911437448),(25,9335043359741414146080),(27,1121523864993972281),(29,1139547611097399503),(30,2089234281818564469141735863443474),(31,26390426804238),(38,139104395436093),(39,465521978768795551508016021619),(40,1058472920454709362),(41,62124554706958),(43,968387732626915470),(44,54710497992602620552970380),(45,1121528813870022801),(46,563012083009413175),(47,1117024661197520928),(48,2454453844411180794473893188698150),(50,13892722827),(51,1072150977612830373816752676882),(54,968389382498607239),(58,3911115108825782370310),(67,562982391162028047),(68,299616249887921613548036505622),(69,409845160357314579),(72,14698537099),(73,1117021915707818015),(74,1441254145809383456),(75,9150625505336041037855),(79,517972787932028935),(80,58830448975883),(81,626470506182420849047104528498),(82,6493965560761608634401),(84,9150666037732418633760),(87,3357541635535877136390),(89,5030634338627653690958279396818975),(96,7896026205551422775430),(97,166030081343529),(98,1612416774937829446),(99,562982392705581081),(100,120960977133715),(102,35893496844314223907341769931154948241),(103,886458763679773548575596142614),(104,1042420474522404676952757035030),(105,990912326558498963),(106,6125540258509114407266811015200810),(107,103367400792108542871592982),(108,43433930784799),(111,139103053766684),(113,9150548930943471018015),(114,139104395567159),(120,136355549880457),(121,1441214006856777753),(122,11437526317885521584153),(130,127243907144467899847467039),(133,981847946591658006),(137,128655343624206),(138,119859249930267),(139,75263602079690012673384598),(140,614091105789413929955277144095),(141,4685796232328693161147684136353847),(142,37783396483989134700314664),(145,93695994163116321102151711),(146,846778493180615150572304154630),(147,416),(148,4316916455202978365479),(149,138554573144173),(150,1058456975589851235),(151,30830486416546749686562822),(152,66497598507309101627875467),(153,5801383212056397883288890477117471),(155,8080498149338524049522),(156,817072465820229488886891569162),(157,138554572750880),(164,50033080918045),(165,1072093857159130172446988386336),(171,164378196393990),(172,31608697295079588116064290290408068527680766754822),(173,27202970889757340920266758),(174,68726657867802),(175,1139543212648005789),(176,96723400707168349325598752),(179,11807051180804623753248),(184,11585118260682304167978),(185,11878760480),(186,986403780672577675),(187,166037463900202),(188,36558191909944769534374045653771845770),(189,3383607),(190,113251845398554),(191,986406526431477874),(193,4026990624),(194,72544035498893657992978474),(196,111225640025577860217905185),(197,131946697195551),(198,15772434475),(202,136351656583200),(209,1288047087694594070),(210,1288047087694594062),(211,1288047087694561294),(212,1288046537603203086),(213,118207567044679),(214,6490997545790706143291930548224032),(215,76473450479741743759220851),(217,4464512934038538354704),(218,139103993290959),(224,626470506182141617623064789025),(225,10470162465),(226,168777115385871),(230,138554169057306),(232,1058470171139063946),(233,100063679225888),(235,1414190210337841178),(236,111234457600773039487164461),(237,222104838832168),(239,213860313350159),(245,13208413748962376736809),(249,127243907139973097386860582),(255,9150666050928169631776),(259,1612345298024603689),(260,891425031574052344718489616454),(262,58830449360938),(265,12483739679),(266,4169446101897540190240),(269,1040455772025569414),(270,981897972424114207),(271,4766938251050645703121184612245618),(272,109412398870107955571318843),(273,981897980946939935),(274,69521278119894782356971552),(275,16624648679265192862998538),(276,616566985314505793359047762065),(284,127007485706326),(286,62127708831775),(289,6125552650300996912119509047181356),(291,420),(297,68177036214321),(299,1139543212648317114),(300,8855274891435621933088),(303,131955220021279),(304,37783396366879601671274527),(305,2147737617),(306,1058470171944370314),(308,8892389092256384262289),(323,11437499269896189689875),(326,114856107035905620514922529),(328,1058466873409659014),(334,37480943641132247355310118),(341,34456525938062699905761286),(343,34457595853725325345423391),(344,1121520564580032626),(345,14943150779228091572246),(346,100617327632498),(347,102816350888050),(350,837768498751094899),(358,9150287688078612226075),(363,7969808679346279465096),(364,1612345298024849481),(370,18136064266755552825303066),(378,8486213926214093299735),(387,1396182408629731369),(388,7895918115859816964126),(393,9335043359741346840601),(396,1121514518809403545),(398,132506923425978),(415,1139540462862295195),(416,9335174026812032729202),(417,23878351220444054044270614),(427,14020088509751536082989),(428,136905372663977),(432,1135033560404377661),(433,37478951172067865624117276),(452,175925887434800),(453,175925887434784),(454,117279825469335655615528992),(455,175925618933792),(457,61578288889872),(459,37783175096029308653264927),(463,1288072926217846806),(469,113652235457531251960594505),(485,269898132273184108093777444874),(490,13893157003),(503,1540279456911474758),(510,127008760782983),(512,1504245711217672206),(513,1441220604194979857),(516,113813011087375),(519,113812742193227),(522,46184723447824),(526,517967839459205205),(530,856757880895007686586643243027),(535,282281462117727569246406565910),(536,120410953375858),(538,118211661160562),(539,120410684416114),(542,117661905338483),(544,93700901424897285605965855),(555,1558296054712582170),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(560,563012631691485213),(561,235859405758615),(562,9150666050926558773335),(570,139104396075234),(577,1139543211641249949),(578,139104395690141),(579,66524144861216),(580,1558295504352788506),(581,17594266599438),(589,7490098753988828708999),(592,4612167953621134778447),(599,1080990366620844071),(601,12765628834750780792858),(602,12765628834200420605963),(603,4243233078744013463607),(604,10551929453568162258958),(605,43432857034774),(611,129208120270962),(613,15436898419),(614,15705333875),(617,1035947225468428422),(646,9187564034427402395801),(648,136355617013990),(649,62565896143685233074757654),(657,8892389103251701981326),(660,1139539913509404845),(663,15772434602),(669,940931148534689195368192270396),(678,129206173671594),(680,139103053266977),(681,16174653585),(682,139104596893853),(686,1657386792527921200),(694,66196584740177941193908339),(695,1657391190910009447),(699,10604445729),(702,134705409581170),(703,31435871731116144759070751),(705,134155586912370),(706,134155586650226),(707,134154512908402),(708,124258908258418),(711,8195009592078595304595239553302568),(714,1139531115805499549),(716,4427745561524495253556),(717,931043344219167655751412285492),(718,921139219441970303187357696050),(719,139104933027954),(720,136905640812658),(721,1139531664151781490),(722,47834259308566),(723,136355884990579),(724,138554908246131),(725,2066251526631850164238),(728,1693419988130267192),(729,1693419988130136120),(730,1693419987324829752),(733,413),(735,3948013107173992423450),(738,1121523865061097589),(740,63779392602162),(744,37783175023969513712836634),(745,409868250168680467),(746,1711436585663037500),(747,1711436585662906428),(748,37782916774041237999403034),(749,9335156003616356540603),(750,819742001720664094),(751,68722698223645),(756,139102986526908),(758,136355548422176),(759,247724370401951767),(761,9187559539076192723097),(762,544997684231733304),(763,8892393559568301883424),(764,175929444237344),(765,213856219643910),(766,1044962121572868231),(767,216055242899462),(768,218254266155014),(769,213308745809960),(770,34456525915544702910005266),(771,222652312666118),(772,224851335921670),(773,224853617901608),(775,3837386676579871416342),(776,3514655),(777,3547451),(778,15435489319),(780,86440373038946707107471389),(783,3547417),(784,2176968032515577339926),(785,11621714496409299034126),(786,3383583),(788,5131994389537594796814371133841422),(790,1121530462063755417),(791,1010262439420710375717817466898),(795,218256548134952),(796,220455571390504),(797,3187043),(799,139104396075177),(803,3186987),(804,3252585),(807,8855364983769000132640),(808,1062978719843827884),(810,128655343091726),(811,3547439),(812,3186995),(815,1697887849535553558),(816,1058470170803519626),(817,9298240005717674803242),(818,129207784136843),(820,3547447),(821,2213875027614258954266),(822,3383611),(823,3416379),(826,1080963976328511545),(827,1612345298024710199),(828,13208332681419566997559),(829,1441220604195176496),(834,563016481593032760),(835,3547457),(836,3252597),(837,57491565274013368737156950738342133766),(838,26642907208),(839,3285347),(841,96723400707168341942788128),(842,3318087),(843,179771359182854),(844,3318099),(848,50583642456090),(849,428),(850,3481935),(851,3514703),(852,463918595677175822),(853,3357699280217284100102),(856,10551947481162623213590),(857,3383639),(858,3449175),(859,3514711),(861,1072090530620873365907048841248),(863,517972787999858726),(864,17594266632214),(865,30790016974870),(866,3514715),(869,10551929453568162258970),(870,1062974317032202355),(871,32989308665882),(872,222659225526359),(876,1040455773166624934),(877,307042983687595643459164323846),(878,544983387359035417),(879,1612398074918617126),(881,136904768463029),(887,66528238829624),(888,503678055741790088286143465109240276279323),(890,3758489632),(891,127008090284239),(894,911200342474686613275548295225),(895,4132561623150076952620),(897,14832754830),(899,3481969),(900,311),(902,9187464955233519591538),(903,7583760416),(904,34456525915544702910005271),(905,34456636623030742931537938),(907,503677388511116232134092336718140674596908),(912,16175046832),(914,113260302041103),(916,3449191),(917,8671014676764995207282),(918,139104865886438),(919,1085496718316494962),(921,563016481593065532),(923,7583793184),(924,4612231016110881308731),(926,1058472919313989746),(927,424),(928,4243215057748501389391),(929,124252666609715),(930,270248416054075421),(931,96725207668329622987300878),(934,15436529703),(943,139104932561010),(945,963870386419859479),(954,1116992773615460380),(955,138550948626493),(961,1747465383017054240),(978,8486186851288941322263),(987,1121528814138736847),(1013,1121525515335147634),(1027,2066251526631850197006),(1028,589421237993840665280265473181736889491474),(1029,777520040665260331767880409137),(1030,32438948806682),(1031,13892935819),(1032,136354877808745),(1033,136351858475181),(1034,409860003831472150),(1035,8892393559566422835232),(1036,175925887369248),(1037,8855256894083166822423),(1039,15053047625036465766440),(1040,3383599),(1041,13872496542763753201752),(1042,68723436568618),(1044,13893189647),(1045,517972787932479526),(1046,378341954607743016),(1047,3481959),(1048,63779392733266),(1049,66527433523256),(1051,12617969311018801094687),(1052,7637663695530825400353),(1054,9150666051479267893455),(1055,10470006845),(1056,113808983547975),(1057,15772278926),(1058,3547423),(1059,118211392708743),(1060,4575283480916958478376),(1061,1360143716006101034),(1062,113812742398087),(1063,175929444204576),(1064,6936682921528952782993),(1065,391843406298734606),(1066,13892698183),(1067,113812742332561),(1068,792721505884709000),(1069,409860003831472142),(1070,58827899101234),(1071,1396146124410241031),(1072,1360145915297792014),(1073,6368825186185023938097789209231366),(1074,10604380193),(1075,842271545871089778),(1076,34456378341592113233592343),(1077,1396182408629731366),(1078,11585118278274758623263),(1079,76171477279255116385763442),(1080,1771076599854733148174),(1081,1053968764360261670),(1082,71032915243979706371031154),(1083,139104396075240),(1084,16174096433),(1085,23421681736),(1086,418884249006440476),(1088,1139547609016713330),(1089,3449143),(1090,1085496717980688557),(1092,68727060520992),(1093,69953138594112420575669741950050074664),(1094,103914385932346),(1096,517972787932512298),(1097,102814874558598),(1098,62480652945560966867165760774480781391),(1099,139102919450778),(1100,3481903),(1101,508937546768842766),(1102,1062978720179658866),(1103,792710509358227487),(1104,11807033199947459985440),(1105,132506923581620),(1106,26599578134303431016497166),(1107,9187564043225642893426),(1108,1292581477405999126),(1109,56628540211214),(1110,32989308600346),(1111,3416445),(1112,8338914727845095194738),(1113,16644489273),(1114,26038927432),(1115,1040453024588947570),(1116,8633787858466026315806),(1117,986407080079843475),(1118,9335174018562608398450),(1119,1139547610090455154),(1120,1062978720179241074),(1121,562999985160060959),(1122,3416411),(1123,127008023109774),(1124,66528037232672),(1125,9335174029561080512626),(1126,104576031409769848825667615),(1128,16980517040),(1129,8855419042361449373723),(1130,14832754886),(1131,12618036865563303231567),(1132,2170366398229017461856369264246802),(1133,1035930179346415677),(1134,13208413754460270542886),(1135,128658296430691),(1136,8486470663288824971398),(1137,1121515066619011186),(1139,15201202550773159034905),(1142,517946946456313882),(1143,11585118260681968443421),(1145,224307956056143),(1146,3383659),(1147,43432857034778),(1149,11585118287070851473434),(1150,3800263490556664102922),(1151,120410080493651),(1152,1657463217445486696),(1153,3449203),(1154,16174678125),(1155,132502963200105),(1157,1035947773277192231),(1158,175929444237368),(1159,792357796619918102712984354848),(1160,1288072926284996630),(1161,17833685210871661313736710),(1162,1918659564040838266886),(1163,3947837442596651810822),(1164,9298275992726473170974),(1165,3416435),(1166,463919145969901590),(1167,16175169585),(1168,1360145915297710094),(1169,1117021357562339383),(1170,270242368740130830),(1171,1017933926738837618),(1173,9150666053128802877545),(1174,4612231017210795745367),(1175,16980541628),(1176,13355924648407215857675),(1177,136349642858551),(1178,1117021362931564587),(1179,4026925088),(1181,129207314800782),(1182,129207784038539),(1183,96723216208173269390852128),(1184,1139543212648317098),(1185,63774047033422727061168142),(1186,265738768441663502),(1188,129207382008015),(1190,517946396431958042),(1191,3481963),(1192,129204025663563),(1193,139104060407989),(1194,13208954253494086066246),(1195,13355929156955451023419),(1197,3416427),(1198,1058473471284396146),(1200,16175136817),(1201,1058466323049865370),(1202,14020088508102268911676),(1203,1414163272303001611),(1205,164380478373928),(1206,16174129201),(1207,14698561690),(1209,28723617905),(1210,3221569574),(1212,1058466323049431179),(1213,1135043460707532914),(1214,233649442471950),(1215,32340942624702301068320786),(1218,129207314800838),(1221,9298276035065322029170),(1223,10551803340134145040398),(1226,8855491060922825105507),(1227,1441220603993653277),(1229,13356005721448725102666),(1230,4132561623147929280552),(1231,136905372786864),(1232,1121530463808970784),(1233,16175136989),(1234,1771076599854733115406),(1235,1040449725517127830),(1237,1058466323317891187),(1238,139103993348303),(1239,1053936331586150541),(1241,126455716831366),(1242,3431468236063278972934),(1243,13356357008817132494890),(1244,1040445323175141514),(1246,1950085029078229006),(1247,76171477279255116050219122),(1248,8892371075658583056529),(1249,931043344219167655751412547668),(1250,1035927973544738838),(1251,1035946675981140174),(1252,126458200187082),(1253,126458535788751),(1254,13208413754460270772294),(1255,247724369865023502),(1256,1121523315976364201),(1257,1121520564311597170),(1258,5131994377749018893908951772061841),(1259,1044962122311319758),(1261,1121530463808970968),(1262,4243016879570600337430),(1263,8855274924974552252467),(1264,129208053055695),(1265,1139547609620996210),(1268,136905372786861),(1269,990912328907702387),(1272,11437373169657520209951),(1274,972895731106128019),(1275,136905372827879),(1276,127004733890631),(1277,56826413324833400894414988),(1279,1504245711217672223),(1280,224858516987944),(1281,13892698187),(1282,3210111814629635276810),(1283,7464223873909382567510261274902572),(1284,986399381619105906),(1285,4206335084793312657414),(1286,186368428949510),(1288,15975146110450277695502),(1289,1396146123604959254),(1290,136905372786909),(1291,131951998935070),(1292,1139543212379832464),(1293,1040449725516931207),(1294,138554572242993),(1295,10604478497),(1297,1666466567536140370),(1298,131955220398129),(1299,17044175241230),(1300,129758144053387),(1301,69520835506141546326319119),(1302,9187564043223428407410),(1305,990912325082046578),(1307,8855473083357954768918),(1308,623997044287575753677314777203),(1311,371),(1314,75264192528635952915267608),(1316,9298276030114096889970),(1317,503638508511097502809358146676074482122792),(1318,1139547610761625714),(1319,9335174030110903165042),(1320,1058466873409249419),(1321,1378133375638200343),(1322,132506923581659),(1324,1139539913509134509),(1325,198465338834984),(1326,2213825479221526577166),(1328,9335169523759611019379),(1329,10469253151),(1330,1139534963089514610),(1331,2213875031462415384582),(1333,1139547057784520819),(1334,8855491084563197567006),(1335,1139547610493157490),(1336,1845914700889494800027447644577810),(1337,1017933924591100018),(1339,1666466566462398514),(1340,1918659564041710747663),(1341,517963990832963606),(1342,129207784677578),(1343,1139547611097555175),(1344,1044962122311057576),(1345,139104597450972),(1346,616528899539132577154924429334),(1347,16175161576),(1348,12618090908207934595091),(1349,132506923581647),(1350,1058470170803519643),(1351,1040450275608289415),(1352,1139539913106604205),(1353,1441220604195176480),(1354,120410952908914),(1355,1441220604195110944),(1356,1121528813870399704),(1357,1139547609687883890),(1358,1139547610493149365),(1359,1139547609687875765),(1360,139103993290939),(1362,1139547607540146290),(1363,1612416766616059942),(1364,792721505079328783),(1365,1139539913106366621),(1366,1139531116610969715),(1367,1139547061341610099),(1368,8338910223695174844530),(1369,1121528813870399670),(1371,129758144053347),(1372,9335174026812368273522),(1373,11142914413086481104910),(1375,15906595026),(1377,58827831918618),(1378,9150404802557564420126),(1379,1139547611097432178),(1380,9335038905074752634913),(1381,15772278982),(1382,1139547610090717298),(1384,127008291610831),(1385,8670956114024571551858),(1386,1302582),(1387,130306826485875),(1388,132506990256273),(1389,126456051400746),(1390,391858252256043039),(1391,120410080518298),(1392,13651153627726985224245),(1393,1058470171944542394),(1394,15201202581012011188280),(1396,120407060594827),(1397,1612416773058781282),(1398,9335174015264341819506),(1399,13893156879),(1400,129206508986507),(1402,16175136971),(1403,1121528813870309583),(1405,139104932995303),(1406,111834161457776018038775858),(1407,139104396075184),(1408,17531416866987303042629638),(1409,1666430276136091730),(1410,14698537102),(1413,76473708761182573218447475),(1415,1121523315305160857),(1416,1414162721406165018),(1417,6863017555619065610390),(1418,100067437764751),(1419,1121530463137489065),(1420,12618090910408166268950),(1423,124255217016946),(1424,1139547609419407541),(1425,56628540162062),(1427,517964540790104090),(1428,98531328466168114862940166),(1431,12765664862997775466522),(1432,1040455773166624950),(1433,32038784983802034270830602),(1434,136351656902713),(1436,1441220608355901472),(1437,58827899101210),(1438,26038665265),(1439,1824007878944710662),(1440,9335174021863693795442),(1441,27112407089),(1442,113812741644303),(1443,3911061065630253965318),(1444,71946777681972486200700469567958466566),(1445,8117414157133615939729),(1446,16175161520),(1447,127008023109647),(1449,139102986313901),(1450,9150638968851158327395),(1451,10551947455322220896270),(1455,9298280537012527595635),(1456,139102919475354),(1457,118209782145162),(1458,1630433364417462314),(1459,1139547609687761010),(1461,238046415151121),(1462,1117025214175764622),(1463,1017931725836279922),(1464,9335174016363585175666),(1468,11437499272096421175334),(1469,8634112154473641828406),(1474,130304208887976),(1475,50031738830877),(1477,1116992773749678110),(1478,9187537018878160076914),(1479,13577348635934797389872),(1480,9150666051479267508390),(1482,1139547610761617589),(1483,136905372410025),(1484,1139544862318485692),(1485,8486430102296889712670),(1486,1117024661197946937),(1487,139104597410011),(1488,1630362445917470779),(1492,463914196288331787),(1494,990463861641951598581708652594),(1495,9150548930945954291766),(1496,136353804386393),(1497,9335137995815252361330),(1498,11806479223651947700256),(1499,136905372336297),(1500,139103993299132),(1501,65288783476248604570755208),(1502,927841589400092687),(1503,9298276032309361516649),(1504,36271648864101102147436584),(1506,1053955568677117978),(1507,8523413693231168536710),(1508,13355924648408021327914),(1509,129207314800775),(1510,139104395591853),(1511,6715326496793754263686),(1512,9150404784419448447030),(1514,13825720335),(1515,563008781253271600),(1517,71032915262005098922950770),(1518,120410617364555),(1519,1080977170870697999),(1520,132506654679185),(1521,136905372786737),(1522,1121528263040491673),(1523,1441218405239021600),(1524,109412029908202684592807978),(1525,1035941176207327271),(1528,9187564043226314096808),(1529,13872514559911175979064),(1530,119860592730187),(1531,32989040082969),(1532,1058470170803470504),(1534,1117019163639873575),(1535,517973337956999210),(1536,12322888959833657655327),(1537,11437373169657520111647),(1538,747734221765796387574675292166),(1540,11437373171306787553299),(1542,118207768879242),(1543,8855473096552094556231),(1544,8486322015906839584791),(1545,6936696433977169445009),(1546,9187564044872695849074),(1547,136905372819625),(1549,13356005721448725102651),(1550,70730646787462470421659686),(1551,8855211862487154671756),(1553,1711436585126035516),(1554,91284894117785883143143462),(1555,139100906021032),(1557,127007485730951),(1559,896339319089276680710371368990),(1560,1058466873409659027),(1561,8523413693231168536719),(1562,1751932692720738310),(1563,4462669911486872350414054800588938),(1564,1121530463808970936),(1565,139103993192618),(1566,132506923425962),(1567,132506923524266),(1568,136905372786797),(1569,108203325485551235583762470),(1570,886435798775119776134854410298),(1572,1751930493697449994),(1575,139102986346675),(1577,517972784979566618),(1578,891425031574052344718489354278),(1579,136905372819687),(1580,767614100285683726121861111835),(1582,10551893411576601034759),(1583,61479310120983581885907971940762877992),(1584,1139539913039593587),(1585,13355951674954057474093),(1586,139104597270716),(1587,222653185146895),(1588,14316033520725496619046),(1589,950361788171845811),(1590,7707625170971705306018316785516572),(1591,124802355322962),(1594,1414189110893436978),(1596,68723436552224),(1597,111829881547431942942285874),(1598,8634112156672665083962),(1600,11142315362309506523184),(1602,139104396075057),(1603,4026990640),(1604,8276139231400080858972935762116627),(1605,139104932561077),(1606,432),(1607,1010267275345448851108805279782),(1608,7261399777570449922909246547361830),(1609,15053083657681976754216),(1610,708172432675393188987698151455),(1611,234214120738668559),(1613,113813010628679),(1614,136905372278929),(1618,14905446625006609326090),(1619,1121515066619011189),(1620,68723436617760),(1621,563012083009683516),(1622,4612203994514123972650),(1624,1966129),(1625,10994750418568285085706),(1626,104576326557677776622018591),(1627,1116992772810154000),(1628,9335137998015349203089),(1629,1080966169043075104),(1630,9150666024536668110878),(1631,11142108172536653242382),(1634,747790745615525802462866235440),(1636,12027736552154121953286),(1637,8596943934656338837640),(1641,626446022704158281875865084041),(1646,8117288054694580748433),(1650,76472675473257231524511897),(1652,4427745561525904638004),(1653,13873086517063852032056),(1654,7261399777570449922909246882938918),(1656,9298240005716868702286),(1657,1117005969499996217),(1658,1121530463137374361),(1659,1139514621117661341),(1660,139100905865373),(1661,1139540462795194525),(1662,111829881506892948957519927),(1664,132506722099342),(1665,1085495064149491727),(1666,1824007880823758854),(1668,4243142995755342577670),(1670,129207314391194),(1671,8671010164368804855922),(1672,13208386729564038815799),(1674,1080992565912535083),(1675,708177872841491411418101317646),(1678,76473745654661374050680946),(1679,9187537021624724537458),(1683,9298140900131283918875),(1684,1085494518219399344),(1686,1135035761441079339),(1689,1117010919182229575),(1695,166033839439910),(1696,120410080518283),(1697,55616380669045303061651592),(1699,1139531116342124698),(1703,282266651374322594358569009170),(1711,120960977617035),(1716,11437526324480443850790),(1718,9187564043226314358990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c3d483050235 0x133405981190f76 0x1f9a059c0970126 0xb1c3dd834f0486) (w 0x1fa438782850e6e 0x323432b84cf05c2 0x27c2071c0930166 0x1eec3d488b30542)) (q (w 0x1f54123888301c6 0x24c26680b3107a 0x3fc61a40b3812e 0x1cc41468cdc81c7) (w 0x36c3dd81b90b76 0x30ac00581650aee 0x7c50f809110ca 0x2cc0cc87ed012e))) (q (q (w 0xe540378942812f 0x12a4202840b092a 0xd2c59d40b387a2 0x20c69986288233) (w 0x269a08dc431094e 0x486048843116c6 0x28cc0b1cd5f0015 0x2f5431188fa82db)) (q (w 0x7560cc877d028e 0x1fbc0ea84a902d9 0x286c3f387c90236 0x25c00f80930862) (w 0x27043a7411b8f76 0xc4c13181e30eca 0x5b625585a30906 0x1df40b682610fdd)))) (q (q (q (w 0x1f543e488f7028e 0x1fb404b801f0236 0xa14335411b8f76 0x46e08d825e83ab) (w 0x11c43f7887d0bad 0x78c3778bcd08de 0x217400082bf058a 0xe0c1c2828104fa)) (q (w 0x2f5432a892104f6 0x1f5417084cf1382 0x323432b85bb0e62 0x2f5408940018052) (w 0x1f9c0dd80010fd2 0x46c2bb87bb10ca 0x25c049847f0332 0x69a000c7ed003e))) (q (q (w 0x4109411381fa 0x46e25e85848003 0x2c420fac67d1219 0x5b43be8235028e) (w 0x1aea0b6cc8d0c26 0x31e413e825b846a 0x32340b687ef06a6 0x7c09087d505c2)) (q (w 0x43dd80930fce 0x1fa2090c0970fda 0x1f9c3dd816d842a 0xb8404984cf0242) (w 0x4de09b800a8243 0x4842bb8a1f005e 0x404880970332 0xbc2000c213003e))))) (q (q (q (q (w 0x30d459e401f8662 0x1f6204bc1a50e8e 0x184464a4121978a 0x1fc36d42158d46) (w 0x216c5e485d30a36 0x237c3ec8bf50f92 0x11d42ac85cb042a 0x4093895b0996)) (q (w 0xd443a242158f76 0x42658b0a84c3 0x856557821484cf 0x83428d85d30db5) (w 0x280c40a885b0022 0x216c093806f12b6 0x156446f87d90fce 0x99c10a85cb0002))) (q (q (w 0x1bc43be42158f76 0x852133c141028e 0x3e45a34215955e 0xbe2146c011196a) (w 0x1bf417d85a705a6 0x237439b870f03ca 0x16ec3828057072a 0x74c03782470e52)) (q (w 0x2054073828d0faa 0x1fb43f287e910b6 0x1b1410e83f50fb2 0x145410a80010d46) (w 0x68435440578f76 0x126420c83c10b4a 0x51c3be84ab1a8e 0x97a10ec39d0282)))) (q (q (q (w 0x12ac4a4428d842a 0x14c411582610efa 0x132c3dd828d07ba 0x22d202bc0570002) (w 0xe642e985fb083e 0x1f245fa8931119a 0x1f9c3ec86a30d8a 0x310c1ca801b15de)) (q (w 0x1f943f489cd10b6 0x1f643f387bb0fda 0x256c123872911be 0x410a8057024e) (w 0x90e12187f08037 0xa363f988c90f55 0x8341a680770795 0xfec3e4429383d2))) (q (q (w 0x8d414987368573 0xfd42dd87050ade 0x273462181a50572 0x1fb43f287e904ce) (w 0x11fc46f87e70f76 0x1ca4481895b0036 0x1a8c12381270c22 0x6e000821500ae)) (q (w 0x2ce42ea83111339 0x16341a98a9318f2 0x1cc43dd87ed0fde 0x145400d85bb0cfa) (w 0x22243ef40578ab2 0x15c09d42159186 0x14e428e40578036 0x110c41642318462)))))) (q (q (q (q (q (w 0x2ce41d583570416 0x1cc439481830e66 0x31e4418867d0e46 0x16342dd824706a6) (w 0x1eec3f687e50fde 0x6c02b88df0fce 0x150428e401b8002 0x1c0438f859d0656)) (q (w 0x240c1a6834f0c16 0x81435f4057848e 0x60c37a8057041e 0x1143034057897e) (w 0x1b040d2820d0022 0x1674152832d0656 0xd3c30581db0e3e 0x240c3518611069a))) (q (q (w 0x18641304205848e 0xa4e12a884884c3 0xc34188837f171e 0x1a8c30882608573) (w 0xaee43c85b084c3 0x1b3c05b829b11b1 0xae438742cb8d82 0x16ec38285150e6e)) (q (w 0xb5620687d085a7 0xf61a6834f0079 0x188216dcd470ef9 0xb7645987a90202) (w 0x1fbc176c0010e59 0xa1411a803c85e7 0x1f241ee87e70e6e 0x5343f487e5043a)))) (q (q (q (w 0x5040a380df0932 0x6c21887d50002 0x1eec0a0814705b6 0xf63f782f3022a) (w 0xbce305871f0b35 0x1f9217fc5430a21 0x21a2169c7e905a6 0x2b0c1a6834f0622)) (q (w 0xb843f387370e1e 0x436082d30fd2 0x1eec3f682ed0036 0x74c3f4403d807a) (w 0xf63f682ed007a 0x1fba0e9ca0d0859 0x31443b403d807a 0x1b400542d388ea))) (q (q (w 0x1b653980910862 0x1eea176c35f126d 0x184408a81a5010e 0x74a043c03d0d46) (w 0x12cc2e98489093e 0x4436280790786 0x1b043518611034a 0xaa40e281a483a7)) (q (w 0x17ec5a18782838b 0x19f459c807718ce 0x12403a43118b76 0x50454a40758802) (w 0xc5621787e48627 0xaa4412824b03b5 0x3fc00186070cb6 0xc3463c820b062a))))) (q (q (q (q (w 0xb843e483530306 0x69c071838c8553 0x24ec24c806f093a 0xd4c23f82a907ba) (w 0x19f40a681510282 0x1a8c30885bb0e62 0x169400a831081c7 0x3fc04b42a98916)) (q (w 0x25ec20c82a90342 0x1f540a680e30992 0x1a8c30885bb0cfa 0x1fb41868c8d0cae) (w 0xd4c2e583130306 0x1eec043801b0002 0x2dc6a74097807a 0x1b3c456820b061a))) (q (q (w 0x1fb463c81830d82 0x1eec04b835305c2 0xb9204bc03d0036 0xd4c0c187a90626) (w 0x38c16e87d481c7 0xf404380970f76 0x18fc0f1401b8036 0x35c07f868a807b)) (q (w 0x18443a0839d084a 0x21e35186c50d6e 0x25e4328af10cc1 0x17ec04f80ff0351) (w 0x107415284a50d8e 0x237c63d84b5125a 0x21c3e480970fce 0x1b144818b2f0782)))) (q (q (q (w 0x1a8c1238b270c22 0x43f284cb0376 0x108c0cc87ed0f76 0x45400d80290faa) (w 0xf0c35440878fb2 0xb4c05687e700de 0x1f241ce82470e52 0x168c0f1828f0072)) (q (w 0x1f540dc85510906 0x15dc3ec8a1f0052 0x2544611409790ca 0x11c435540e388ae) (w 0x67c03f8079123a 0xa43ea84890d52 0x16942388a708553 0x127c154848111ae))) (q (q (w 0x1b1430886b7084a 0xa43ea839d0d46 0xb4c071812085a7 0x1fbc1a988ad0456) (w 0x1cc40cc87d9012e 0x1f2435186c50b76 0x106c36889c2812f 0x1b542dd87230d42)) (q (w 0x235a090c68f0e36 0x48415486d10902 0x1a8c36286b70daa 0xaa2090c0290faa) (w 0xb4c29d42a98786 0xaa4262812106a6 0x25c3f484f3139a 0xa43ea87c9073a))))))) (q (q (q (q (q (q (w 0x16ec398867d0fb2 0x91c39486a30d8a 0xeac0eb86fe812f 0x16242c584bd0baa) (w 0x1ca439184190b0e 0x14546468613048e 0x22b411580e3093e 0x16ec39886a30d8a)) (q (w 0x75e1e089c88243 0x1b1401481210912 0x21b414a81cd0d46 0x156439687ef06a6) (w 0x25c64686130fb2 0x270a090c7e50fda 0x1b24344868d08e2 0x122422b8443094a))) (q (q (w 0x2732154c4f3039b 0xf042028395025a 0xa43ea8af10552 0x1b142dd87230376) (w 0x4b612387290d46 0x732154c87b0949 0x1a8c36285bb0e46 0x1aac00988dc839b)) (q (w 0x1144238844f0352 0x208c2c5858285a7 0xaa2169c41905a6 0xaa216ec47108de) (w 0x208c1f7844b0736 0xf2416986a105ba 0x4b426487e7039a 0x1c8c43281bb0faa)))) (q (q (q (w 0x1a8c35b86110b76 0x13cc01482470e52 0x6c00087e50fda 0x17340c4412d8332) (w 0x10520c4c8230bea 0x1f9a0e6c18908e2 0x732071ccab01c6 0x22b411580e3093e)) (q (w 0x4843f4812d06a6 0x1cc4362809707ea 0x16ec35187050e46 0x21c0df80290faa) (w 0x1eec00087e50fb2 0x21e00d81150fda 0x1ce443e84470311 0x16ec39187050822))) (q (q (w 0x12641e887c8812f 0xa43ea80df043a 0x11bc1c941218282 0x1f5404b891d08e2) (w 0x272c3e4412d8052 0x4843f7812d0313 0x11fc3f287ed0336 0x48601481bf0376)) (q (w 0x27aa096c611073d 0x66e0cf86a90782 0x1eec09086a3025a 0x1f2404381bb01be) (w 0xa43ea80010fca 0x2aa40d4412d8036 0x4d20e6c1b90c22 0xc6c44f8499030e))))) (q (q (q (q (w 0x40435487a90782 0xa3c0e680e7033e 0x4b42d181e30072 0x15dc35181b90906) (w 0x1eec0908865143e 0x1f2404381bb01be 0x1f540cc80010fca 0x3422096c01b0052)) (q (w 0x6a462e845d00f2 0x1adc30880290faa 0x37c0cd84110d46 0x1f543f2839d0376) (w 0x126c00541878052 0x1064564849302d2 0x6e40d4845d00de 0x15dc35186b70c22))) (q (q (w 0xa43ea839d10ca 0x66e0cc8a1f1466 0x1b5430483c70989 0x225423786d111e6) (w 0x67c07f80f90d52 0x273425e81870336 0x1f241ce812d0fd2 0x1adc2dd87230faa)) (q (w 0xa412387290d46 0x1eec09087ed0fca 0x6c0dd80df0002 0xc6c4ea412d810e) (w 0x334c0848ce5026a 0xbc005816501b6 0x219450f85770372 0x1d34601402f8122)))) (q (q (q (w 0x4b401787a91166 0x6ec3ea87ef01be 0x66401482471106 0xbe000801b010e) (w 0x117403c84711a11 0xe740d4891d18ba 0x145c29587e6825b 0x4b40cf86a90782)) (q (w 0x132c2c685d50a66 0x16ec39880290faa 0x1f9435186b70c22 0x1824317412d8456) (w 0x317422e8079017e 0x1e635b86110352 0xf3c20b851905b1 0x12c304869f0d5a))) (q (q (w 0x67c07f80f90d52 0xe7404b812d00f2 0x6ec0df80290faa 0x1f9412387290d46) (w 0x12e1a988ad0d9e 0x12c3e480291395 0x1eec3f68121005e 0x400d808708fe)) (q (w 0x78c54e8bf08003 0x6e28389e917c2 0x1702017c359114d 0x2c4a025c5a10642) (w 0x12b45a940798afa 0xc04145838e810f 0x1fe03f8112812f 0x44e0a8814d11f9)))))) (q (q (q (q (q (w 0x129c314845f1531 0x21dc26684e7072a 0x21dc2668d6c8243 0xf8c548412d8a0e) (w 0x16dc2a48b9e826b 0x2c09a81e2830f 0x61c54788bb1642 0x126209ac50b094e)) (q (w 0xf5c5fc418794fa 0x66e26389d113a6 0x236a0b4c16915d1 0x44a0cfc34b090a) (w 0x482089c9210536 0x141c3e4819917aa 0x2f8c49241218002 0x315c3f381a9846a))) (q (q (w 0x4843f7835317aa 0x1eec00082230332 0x10cc528800a8243 0x51c16d877d01be) (w 0x1c0429f40df8282 0xc2c187860b140e 0x37c4388807045a 0x172c26785ad0bfa)) (q (w 0x145414289bd0e16 0x3b448a40df826a 0xc3c1a78151029a 0x249443889a50616) (w 0x37c3f382350c9e 0x2f945ea82850eca 0x1f9a06fc7e90332 0x21840a0877d1a1a)))) (q (q (q (w 0x2f5414281a5131e 0x17e433e86251042 0x1fa406f87ef06a6 0x88c00081990242) (w 0x2f8c63c40df8f76 0x62c09687ef01db 0x1f243dd800101be 0x1f9c46f826681bf)) (q (w 0x132c3dd825711ee 0x31d2090c2471206 0xb2c1188bd50226 0x82c52a87e711be) (w 0x1fbc1a98c791526 0x132c3e481990242 0x195c3dd85bb0cfa 0x62c3f28c8d0c26))) (q (q (w 0x49c4ad87c90446 0x2f540d440df81be 0x66452787ef06a6 0x3192089c19b0fce) (w 0xa1411a89250696 0x66c3f3859f17aa 0x21f416288ee8243 0x175422584110b32)) (q (w 0x19fc33688af12ca 0x4ac1a985f90cfa 0x44c3f481210fde 0x16b40cc819b0fce) (w 0x44e3e487bb08fe 0x278c3ea821d11ed 0x1f9a090c7c90f76 0x2a5c11a827b169a))))) (q (q (q (q (w 0x1894337867d066e 0x2a540a081a50c4e 0x1fbc1a9819917aa 0x37c08987e50242) (w 0x4b63dd80010446 0x3fc13e825b00e9 0x31e447b86a701f2 0xe743518c8d085e)) (q (w 0x1fbc1a9812d0faa 0x11fc0cc8bd50242 0x1f943e487bb05c2 0x411180df0226) (w 0x6a03ac7c90316 0x6e2838877099a 0x1fda06fc0750425 0x162c3164113904a))) (q (q (w 0x4b61d48aca8243 0x4d6277884d0435 0x32fa0a3c58b0b91 0x1114215418b833a) (w 0xbc20d4c5790aea 0x210a0dfc4bb17d6 0x7c59141cd80de 0x1f54080819d03de)) (q (w 0xd5442e401f8052 0xb0c0e2420b8536 0x2cec3608611016e 0xe920e2c6a31586) (w 0x40407e80f70d2e 0x876656829c8427 0x88e1518299122d 0x220c24582f100fa)))) (q (q (q (w 0xe8c48b4231848e 0x13dc1518299043a 0x7bc62282f1183a 0x220c3df87a10f7a) (w 0xbba10ec2470e52 0x7bc03e82f10556 0x181c652425b8082 0x2c8c45580470496)) (q (w 0xaa607b80fd0342 0x19a40d1825b034d 0x17fc30b425b908a 0xaae0088085810a) (w 0x27d20acc3bb02b1 0x33c2d242cb8866 0x2ea46048a0b0206 0x14540f7839d0cf2))) (q (q (w 0x91c3948c8d0cd2 0xb66260857885a7 0xb6e45f8c6b1599 0x15e420c8bdd0419) (w 0x19da16ec2471206 0xa43ea42e5981e 0x2b401183b48617 0x2b62118a848047)) (q (w 0xc3e25e8cfd098d 0x1e4a189c3b10435 0x185443543158002 0x1eec1508c8d0cd2) (w 0x9fc13943178fda 0x32340308657045a 0xbca030c1ef09e6 0x1c8c1458289069a)))))))) (q (q (q (q (q (q (q (w 0xc142dd84870306 0xa2646487e884ff 0xc2c3f280610fd1 0x1eec18b85150512) (w 0x19e43e440618fda 0x18617f80608517 0x19da033cc0900cd 0x32a43f742f3898a)) (q (w 0x18418bc3050f76 0x6dc0378b228637 0xc8653381410662 0x21ac17780e70206) (w 0xa04646866903de 0xd4c193c305190e 0xc2c3dd87e50fde 0x18418a831b0372))) (q (q (w 0x40c140832080c3 0xbbc64382eb01ce 0x1fb218dcc8d0cd2 0x1d0c175406180c2) (w 0x170c53b89c68643 0xb44f1801c865b 0xb6256802c865f 0xbc460481031809)) (q (w 0xcae195833183de 0x2cca19ac2e106f9 0x1ef4455884b0086 0xd3c1988c5e8673) (w 0x1c3c16383390542 0x19f41428737012e 0x323433486570b76 0x26b2198c2471206)))) (q (q (q (w 0xd2c49743398996 0x1fa41aac59f0e6e 0xd66030833906af 0xdc27882930ab9) (w 0x16ec38285cb05c2 0x1f5201bc2c7050a 0x25c38780370662 0x19f42e585ad0e6e)) (q (w 0x11dc19640378b76 0xcb608185fa8527 0x1dac14987d51812 0x31a45d482fb0606) (w 0x1f3c4ef8b7905e2 0xdc3f987c1095e 0x3234334865705c2 0x293201bc2471206))) (q (q (w 0xdbe39b834b0a92 0x1f541b782e50fe5 0xdc1a084bd065e 0x1ca428a82e106b2) (w 0x55a01bc061048e 0x44126823b016e 0x2de417582ef0086 0xb960f788ab1096)) (q (w 0x2de41a681e718bd 0xb943de82a1069e 0x317a1acc285121a 0x27821b8c333045a) (w 0x24321b9c0370052 0x180a172c28505ca 0x302411682f1065a 0xc0417e87bb0542))))) (q (q (q (q (w 0x22ac425804305ca 0xcb6142851503de 0xe0418082fd06e1 0xcb43de82a106b2) (w 0x172c03085ad0a2a 0x19c5bc432d8616 0x1f0425787cf00cf 0x16ec33e82e1065a)) (q (w 0x323430986690cae 0xdc18582471206 0x1ca4145432d86e6 0x12f43f2830b048e) (w 0xcb403082e10682 0x17ea01bc03706e6 0x22ac60482f10022 0x8b462f860303de))) (q (q (w 0xc0417e89670666 0xc2c14283590702 0x13c42e240118542 0xe5420c84db0b92) (w 0xbc4073846908ce 0x91c3948c8d0cd2 0x2f2c53e82908517 0x22243cf429187ba)) (q (w 0x11dc145432d8f32 0x7bc1a0c7d50517 0xbec3fb83310ee2 0x16b4387888901e6) (w 0xdc615085bb0cfa 0x1e4a1b9c0370275 0xc2c3ec85d102aa 0x63441243758fde)))) (q (q (q (w 0xdc3dd82a10fde 0x3ec40443878996 0x184c334830b01ce 0x1b5c21382d8871b) (w 0xb6630586030bf6 0x302408189670bf5 0x26121c7cc6905e2 0xe4657184bd0dbe)) (q (w 0x8b4180807d1225 0x243443688ab0466 0x1fa43c982851a7e 0x1f241c887d906a6) (w 0x1eec3f781ef05a6 0xc2c1c380370fca 0x195c2dd867d06e6 0x91c3948c8d0c26))) (q (q (w 0x1fdc16987d28723 0x18ec00a82f28727 0x22ac1198c69010a 0x302418d83851096) (w 0x195c18581b903de 0x91c3948c8d0cd2 0x8cc2fd40858332 0x34fc13b8c6900e2)) (q (w 0x214142890d1812 0xd4c3f287e90e9a 0x14541fa87bb0fde 0xc2c1c382e1006e) (w 0x195c2dd867d06e6 0xde1c88c8d0cd2 0x1eec3f282d30f91 0xc2c1c3803700e3)))))) (q (q (q (q (q (w 0xc04195403786e6 0x24dc37a884b058e 0x21664686690cae 0x1eea119c31d006d) (w 0x132c52a42d386ea 0x40c3ea42f3806e 0x23b45a182931a0a 0xbc43b282fb05fa)) (q (w 0x31c549835318f2 0x1fbc3ec874d0542 0x19f417082f30f76 0x240c64686690b76) (w 0x95c0308233048e 0x19a179c0370996 0xc2c3dd87c90e9a 0x184c33482e105e6))) (q (q (w 0x25ba033c233191a 0x19dc1ca846b0362 0x1ca44588431097a 0x6c6170837d048e) (w 0x1fdc06383190ecd 0xdf421881b10f7a 0x143a741b185c2 0x1fbc23084030efa)) (q (w 0xcbc0d887d90f76 0xdf411985bb0cfa 0x6c6170806100ce 0x31e4179c27b1699) (w 0x8cc01b87bb0726 0x6c60d887d500ce 0x29341a5891f126d 0x18401b81b10a86)))) (q (q (q (w 0x1c4185403780ce 0xde1198067006e 0x2532030c4a91861 0x76c13886070082) (w 0xd345bc83071422 0x19a408180fb069e 0x3234361830b190e 0x1e2c38782850542)) (q (w 0xb843ce85dd0f32 0x1c612c87c280cf 0xc0417e834f1115 0x22240d8c737048e) (w 0x145414487ff0e1e 0x1c41508037099e 0xe0c1388a1080e3 0x20240a086cf129a))) (q (q (w 0x184c07380fb16f2 0xc2c64686c30cd2 0x9663dd82338542 0x1c401b809300ce) (w 0x202c33d4319860a 0xd4c34386690c26 0x181c21385788657 0xbc431d81ed0982)) (q (w 0x8b41c681db0c06 0x1b3c19989670282 0xbf433486131206 0x323412383810602) (w 0xc643e182a10466 0x145403380710616 0x19e01b8093099e 0x16ec33e869302cd))))) (q (q (q (q (w 0x1c603387ed0f76 0x163a0b3c10310bd 0x59c30387ed060e 0xd2c1998967045a) (w 0x15d4213858b1732 0x19a430989030af2 0x133c28a8c8d048e 0x95c25e82a10616)) (q (w 0xdc03380710f76 0xc14119879280cf 0x259c11682d8860f 0x209418082fd05b3) (w 0x1e74401823306a6 0x184c4818167060e 0x145464682470cd2 0x1eec03382a10616))) (q (q (w 0x1c401b8093099e 0x8cc195879e80cf 0x95c1444071991a 0x1fb401b8067098e) (w 0xc82183c7ed062e 0xc5e64686ef0cd2 0x20cc0f284f112b9 0x2a0218bc4c7062e)) (q (w 0x131c078895d0432 0x204c10b81e281e3 0x199a09ec13d05ae 0xbbc43a821b08c6) (w 0x4f40738107021a 0x6e4049879303ca 0x131c12b80f1060e 0x436170803700ce)))) (q (q (q (w 0x2e440ee85490ca1 0x19c2638257021a 0x2ec418b410d806e 0xa423c8305021a) (w 0x1fb40338037060e 0x16ec1a981f4821b 0xc143dd87ef0fd2 0x16c20eec7ed021a)) (q (w 0x192431b85010b2e 0x9f414081c70c66 0x118464387230506 0x11cc23883530b76) (w 0x1eec2ac84cf0616 0xc143f787d9062e 0x77439783070126 0x1fb4086803700ce))) (q (q (w 0x24e28589d680cf 0x1c3a086c2850ab9 0x1eec3f482a10362 0x172c2d684cf0a2a) (w 0x19c53f8067006e 0xf9c4a941b1806e 0x24a0eec5490a4e 0xf9c2944093935a)) (q (w 0x24c0facbf903c6 0xa401b806703ba 0xa463040938362 0x28fc18741dd8362) (w 0x24c0ee82198fb2 0x6c418580370f76 0xf5c54681868127 0x15e40a088fe8363))))))) (q (q (q (q (q (q (w 0x91c48182a1129a 0x1eec25e822b0a4a 0x7761eb81b10a5a 0x77456b80290275) (w 0xdc0338c570126 0x25c17e8a4a83bb 0x4ea12bc70f0e6e 0x24c16942d78126)) (q (w 0xc0416c833285a7 0x59c038838105fa 0x91c33486131206 0x1eec150830b191a) (w 0x145416b82d30332 0x7740498037099e 0x24e04987ee8333 0xb4e3c988c30fb1))) (q (q (w 0xdc04980ed0f75 0x1eda049c19900ce 0x8643dd40ed8052 0xa418580ed1ada) (w 0xdc0ee81990126 0x14cc503409380ce 0x6661e98b8c81db 0xdc0338ab90275)) (q (w 0x7420eec09305c2 0x10ec43a41d18012 0x131c14881d10433 0xf8c0b7818685af) (w 0xc4a0b7c4c704ca 0x61e2638219000e 0xb5c0c3816f06f9 0xb8401b81dd0052)))) (q (q (q (w 0x1fac451416f8126 0x19c04984c702de 0x11dc1654037806e 0x1fbc43687d880cf) (w 0x5be4ca87f28127 0x245c31c82a31759 0x34fc126809f030f 0x13dc2fc82fd1576)) (q (w 0x1f0465d81ef09e6 0x1ef463e8c450f7e 0x195c2dd867d05c2 0x91c4818729191a) (w 0xbec1a041dd806e 0xd643b4833103de 0x16ec33e87f90fe2 0x77448182a10cd2))) (q (q (w 0xdc6468657048e 0x232407987fb0b5a 0xdc2dd867d0ff2 0x32041bf8b7881e7) (w 0x866150885d03de 0x14cc6828cfb1215 0x34fc50381db03da 0x236c142870f012e)) (q (w 0xd3c10c87f3051a 0x314c42e834b069a 0x77415080f3046a 0x16ec382867d05c2) (w 0x172c64686690cae 0x15e4162883081e7 0x3ec69f8455122e 0x7bc33b84f70206))))) (q (q (q (q (w 0x31143df87c1043a 0x195c17087bd18fa 0x91c4818729191a 0xc1417241dd806e) (w 0x19f43fc87f10022 0x184c33486570b76 0xdc1238903191a 0x3cc18581dd0b96)) (q (w 0x5041c68c108023 0x8d4629821913ba 0x3cc18581dd0022 0x3234334865705c2) (w 0x1bc20387b48023 0x2aec1ca83c107fe 0x1f140f786771336 0x1ef463e87bf0f82))) (q (q (w 0x91c3948c8d0cae 0x4401b812712b6 0x1fe41b8890e81e7 0xdc2dd867d05c2) (w 0x44a0eec0f30022 0x44e15082350432 0xd4c0f7838f0615 0x1ff43f881dd0656)) (q (w 0x4407982a10226 0x323432b86690c26 0xd7c5034011806e 0xa1449f40f38a6a) (w 0x95c3fc41dd8ff2 0x240c15085bb0cfa 0x51c2f1421d848e 0x10429985fb017a)))) (q (q (q (w 0x21843018a0703da 0xa1404b884f1a7e 0x195c2dd87050cfa 0xd2c6298235191a) (w 0xa8442e834f069a 0x95e21e8d46828f 0x16b410e81470fd1 0x442e584cf0bda)) (q (w 0x1ff2008c7bb006e 0x4ea0a3c7f91112 0x36c21e40118022 0x6462558d470322) (w 0xd3c07d81e71229 0x1044ee8d3f069a 0x195411a8c5310ba 0xa840b386570fce))) (q (q (w 0xc2c01b8c8d0cd2 0xe343cc4167850a 0x27740a083830316 0x1fe468a8c5310ba) (w 0x195c3dd82a102ce 0x460088037191a 0x22fc16d82cf1915 0x62e00882e102cf)) (q (w 0x281a10ec0f71809 0x16ec17e835f0e0a 0x2324142870f0e6e 0x33d467c8aa484cb) (w 0x9fc3fd428d8b3e 0xa14662427f9256 0x1eec00888c904fe 0xdc64686570b96)))))) (q (q (q (q (q (w 0xa1456d427f8fd2 0x1f9c3dd823505c2 0xe0c64042c5806e 0xb143f987ff064e) (w 0x6e418587e70f26 0x1eec646865704fe 0x318a13fc0370002 0x18cc31d86370986)) (q (w 0x3ec0ef42c58c62 0x1b4409283ca8597 0x148427e8b29008a 0x1c7c261859b1742) (w 0x182c0ed86d70d36 0x256c35186b70e46 0x79c1428861024e 0x195c11a8d3f03da))) (q (q (w 0x24341a7834d191a 0x4962dd867d060a 0xb1448986dd038d 0xd3c092841300f6) (w 0x79c0f68351069a 0xa1469f890d10c2 0xc2c26785cb060a 0x323432b85bb0cfa)) (q (w 0x1f9c11a812712b6 0x9fc00087bb0fda 0x49601b85ed0022 0x244c30182cb0d85) (w 0x49609287e8838f 0x94c1c482e312e9 0x29341a58c75052e 0x184c4ad8ba10a66)))) (q (q (q (w 0x16ec64681270cfa 0x62c25e87e7046a 0x4401b85cb024a 0x1743f740118f76) (w 0x7b4177405d8fd2 0x4402e87e6824b 0x492008c7bb006e 0x8c42b405d8206)) (q (w 0x1340c14023811e 0x2482026c3050022 0x13404a412583be 0x13618285bb0cfa) (w 0x2cf414f82e30249 0x323432b893710ba 0x1343f6409585fa 0x6e419387e4809b))) (q (q (w 0xe0c56d41258616 0x1eec11a82e1024a 0xdc02687e7066a 0x1ec0f381c6824b) (w 0xa5408d407b8026 0xd2c299885d1742 0x158208dc5e50bc2 0x162c2d884f10a9e)) (q (w 0x16ec39184ad0236 0x1f9c182812712b6 0x1c6c1a6859a8237 0x15843478c8709e2) (w 0x2ac29984c304f6 0xf041f5851f041a 0x16ec391808f0816 0x2342047c12712b6))))) (q (q (q (q (w 0xc14643818b84f6 0x218403d8974838f 0x71c1c1834f069a 0x46c0e1808f0f92) (w 0x133c3dd82350466 0xcd42e58305024a 0x195c3f3830b0372 0xdc0268011191a)) (q (w 0x1ee1c0885c809b 0x28a047c2330542 0x1343f640a3895a 0x46e14c8362809b) (w 0x46a092ca5b0a09 0x1bd417582510502 0x46e64686690306 0x70e117827d1095))) (q (q (w 0x34720e3cbe30de9 0xbec0e3423393c6 0x141c55984cd14de 0x60c0f7819e84a3) (w 0x44646866916f2 0xd043b4419f8f76 0x195c0f782190246 0x48e1508c8d0cd2)) (q (w 0x31641a781ed1229 0x2b0c42e814d02a2 0x195c09187f1046a 0x48e1508c8d0cd2) (w 0x2142fd837f12cd 0xa2c3ea81031812 0x864178876918d2 0x184c334865703de)))) (q (q (q (w 0xc0c17d82a1191a 0x41c12b87da810b 0x4c0db8d05021e 0x21844ba81c900de) (w 0xd3c1bf88db03b6 0x8d4561885d0282 0x1e4c04287f10ece 0xbf418183010246)) (q (w 0xdc150819f05f6 0x1343dd8c8d0cae 0xdc17084c902ce 0xdc1708251009a) (w 0x1c5a009c04d0022 0x9643c940858386 0xc2c646866913e2 0x1ec3dd82a10026))) (q (q (w 0xdc3f387bb0542 0x129c5a0407b8026 0x1ec45f82db189e 0x13401b82e10992) (w 0x2a0a009c0130052 0x141c03d859f1346 0x4e008804d0026 0x33b2026c1130f75)) (q (w 0x19f41c586f506ba 0x1ee12387290b76 0x132081c3011921 0x4c64686570cd2) (w 0x1c42026c0370fce 0xbac177835d0502 0x16ec33e838b0dea 0x2bd2083cc8d0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x10342058395154e 0x175409089c8821f 0x44e2b3853307d2 0x1fb2090c0130fdd) (w 0x16ec33e8121176a 0x31a417541218f76 0x2ea404081df1226 0x1f540878c090fa6)) (q (w 0x13426482e11162 0x4412387290cd2 0x320414081c303de 0x323432b87bb0ffa) (w 0x34b43fb8b2300de 0x1502026c0370026 0x30244ab81df0df6 0x1401187d50fa6))) (q (q (w 0x1f8c5c387870396 0x9ec1418759009a 0x32040f781c31646 0x15643fe8d2d0fee) (w 0x256c64686690cae 0x1eec01b8013024e 0x1f22002c011066a 0x1d92011c7e7012a)) (q (w 0x31c39883530226 0x2a4c17d8c7904f6 0x2a4c01185bb0cfa 0x44090800506a6) (w 0x1eec01b85bb0cfa 0x6e40f7831a800b 0x77c15540238616 0x2cf400f804105de)))) (q (q (q (w 0x2c8c59d8385053e 0x2f5c412817103de 0x1fbc3f2809b06a6 0x3234309866910ca) (w 0xe1418d401f846a 0x1fdc64081ef0706 0x1f92020c30b0372 0xd4c5eb83850046)) (q (w 0x1f9c3dd801f0082 0xdc0098c8d0cae 0x280440f4005800a 0x28402e8862803f) (w 0x182c36b80238986 0x5c413e82811676 0x1c43f78bd706a6 0x133c18287bb046a))) (q (q (w 0x184c3348001000a 0x1f9c1858013191a 0x8a020c121006e 0x9f41408b3b0c76) (w 0x5c40478b3d070a 0x1e7449a8bd706a6 0x1f9c02087c31006 0x19a40008005099e)) (q (w 0xdc0098c8d0c26 0x2e82000c1210616 0x49c4ad87bb1882 0xb8455984bd0fce) (w 0x400280370022 0x2bd458a840a8003 0x1ea2002c507133e 0x1c1415c40118002))))) (q (q (q (q (w 0x4e2dd805f0e1e 0x46008837b0629 0x352011c00115a9 0x1cdc3878657069a) (w 0x1f9a01bc285191a 0x345a020c00102da 0x1a8c10a8611039a 0x1e4c2658ae3009b)) (q (w 0x4202ec7bb0672 0x1c602e87e906de 0x2afc296822b03a9 0x258c0a081650eee) (w 0xf743f4800b086e 0x20600880250122 0x174040804d0659 0x13603887bb06fa))) (q (q (w 0x401b822b1875 0x1343dd87e9099e 0xed456540378276 0x2a026c029004a) (w 0x287c012809100c2 0x91202ec01106fa 0x12b461d80651556 0xf04637852a80c3)) (q (w 0x281c65a85330b9a 0x1c1414d822b045a 0x22b45938c87118a 0xa1409385bb0d9e) (w 0x133c2d681150fd2 0x1743ec83530846 0x1843f787bb0616 0x287c4328011009a)))) (q (q (q (w 0x1863c9803706fa 0x27440e8821f0015 0x13402e8061098e 0xa4008837d004a) (w 0x1c742ce4037806e 0x1f403b8c671602 0x14c48d82c700bb 0x2c05881270e6e)) (q (w 0x16b40008c7d1976 0x4401287e9006e 0x2c12030c09106fa 0x1fa4142894500de) (w 0x1dca030c5cb00c2 0x30bc1a8853319f6 0x1844ad834b0f16 0x1fa401b81270e6e))) (q (q (w 0x2dc2bc40618276 0xb1c02e808b0852 0x49c39b80531236 0x1e2c63e8cbb0f72) (w 0x442d680010f82 0x13dc4394071806e 0x1dc63388fd03b6 0x1f542f987688103)) (q (w 0x2b0c36080f901d2 0x23e00882a5029a 0xb1c1a780810485 0xa1439b870f128a) (w 0x20664686570002 0x15c0618205066d 0x34543fc816f11a6 0x195c04780810fe6)))))) (q (q (q (q (q (w 0x49c646866f12b6 0xdc1be80110b5a 0x2062e5806100e2 0xf243058c8911f9) (w 0xb1c1a781e91236 0x24dc4ba8127041a 0x1e5c14282350dea 0x1e643ca88b90f22)) (q (w 0x16b42e580710102 0x4ec03080370022 0x244539800a80c3 0x1324008802500e3) (w 0x3454469880c8103 0x132445f829506aa 0x23e00880810f76 0x23c69381c5028d))) (q (q (w 0x404087bb042a 0x1e4c030803706fa 0x20616380f280c3 0x18426780410f75) (w 0x10dc4404041806e 0x94048800b056a 0x12fc061820480c3 0x23e6468657046a)) (q (w 0x30da04acd270389 0x1f6403281550232 0x6e455684ad00d6 0x1eec4328a630052) (w 0x30e02080370fce 0x350c0c7809d0815 0x2c08480db02ca 0x6e401280910952)))) (q (q (q (w 0x2762bb831f10ca 0x31e3ec815502b9 0x1fbc01b87e70f76 0x26dc3f440d58186) (w 0x30c3f780d5013a 0x298c008812712b6 0xdc3f3823506fa 0x2d0204ec0410f76)) (q (w 0x1c4063406180c2 0x9426480610fde 0x33da030c7e70052 0x167c5528b170aaa) (w 0x15dc048813680e3 0x139446a8c368187 0xbe46098b1f00d6 0x2c15a810901b6))) (q (q (w 0x15dc18f88650372 0x4401280410186 0x104432806506fa 0x17541648ce8818f) (w 0x176424f8901121a 0x19f433987070a6a 0x8d419b866d0e62 0x554063834b0fd2)) (q (w 0x1c43f780c30fb2 0x1eec3f3809d00c2 0xdc00880250b5a 0x1e4c1be804114c6) (w 0x1f8c0e6885a806f 0xb4c26589ad15c6 0x1062658ae30f76 0x15c133808f1159))))) (q (q (q (q (w 0x1f9c11a87e511be 0x16b4093895b1236 0xdc2e580410ab2 0x1f9a030c7bb0022) (w 0x23c59d409d8082 0x1f9408a805780ae 0x16b4093895b013a 0x4401b85cb0ab2)) (q (w 0xbe2030c0610f76 0x12a40b280c901a6 0xbec64e87810402 0x31e4549875304c2) (w 0x943fe800b04c6 0x19f4048803706fa 0x2ffa047c0110b76 0x251204ecc7912da))) (q (q (w 0x14cc037856704f6 0x30e11a8bff160a 0x2cec63380171869 0xd4c5a1897f167a) (w 0x30c3fb820b18f2 0x23c11a800b0162 0xdc1be80250f76 0x24403080410022)) (q (w 0x349c02b87f6802f 0x89202bc0110b5a 0x1f9c11a8057013a 0x1564093895b0f76) (w 0x1840208017006e 0x102c03789bc802f 0x32342b48af504f6 0x5c00880418a0e)))) (q (q (q (w 0xc7401b4017806e 0x134c46a8ac680af 0xec02b84c9159a 0xdc008837d004a) (w 0x132403689ca804b 0x1b6000809480c3 0x8d403683530295 0x1840008c8d0fce)) (q (w 0xdf400b802500ae 0x4401b80410f76 0x75c44840178f26 0x1062a981e2804b) (w 0x1f9c11a8025182a 0x327401487e5009a 0x1b8c0cb402590ca 0x268c0f182df00d6))) (q (q (w 0x9428389e91872 0x21943dd831f193a 0xdc1be8577143e 0x8c00b81b90022) (w 0x406f8788802f 0x1d43c94025802e 0x8c012c017004a 0x844d980a4806f)) (q (w 0x1f6420c8978809b 0x1adc1ce80d70b4a 0x16202bc30b0d46 0x39c17c82bd05a2) (w 0x199449e804d00ae 0x287c00b87c90372 0x1ea42bb831f0fca 0x13600584cb0002))))))) (q (q (q (q (q (q (w 0x22443ec83c10ad9 0x1343f3823517d2 0x1f24014800b00c6 0x253c3dd8a1f002e) (w 0x292026c7e50e7e 0x7dc51c81e3010e 0xaf417c806b004e 0x13408880350062)) (q (w 0x15dc18f8a1f0372 0x4400080370f52 0x341568b5e804f 0x8401c82f90a1e) (w 0x1c00481091a86 0x15dc18f8a1f004e 0x4400080370f52 0x866008792801b))) (q (q (w 0xa1400b8bd504ed 0x2b4c0498792804f 0x19bc14a86cf0282 0x1a9401083c1024e) (w 0x1622010c3530e7e 0x11b420c85c7018a 0xbe4073891d0b4a 0x13639f882f073a)) (q (w 0xc2c01680210fdd 0x2f5432a4021943e 0x9c0f2804d0042 0x1cfc44c800d050a) (w 0x15dc3dd87e5063e 0xdc3d4830b0f92 0x3600b80110002 0x2c0a010c865006d)))) (q (q (q (w 0x9e5e382f9097a 0x307c0f180550261 0x8ac514854d07da 0x9c0f281f91a7e) (w 0xf6c0b487d90846 0x226418f80290372 0xc2c12389030e7e 0x3400087a9002e)) (q (w 0x18c2bb80110fd2 0x1360108037143e 0x1ac43ec83e315bd 0x157429986cd0f26) (w 0x2f1c276828509e2 0x2c02680e705ee 0x1eec2dd8705143e 0xec43e486a30c22))) (q (q (w 0x1fa400680010f52 0xdc01480170042 0x108c4d587d8809b 0x287c0148017004e) (w 0x1ea4084830b063e 0x2ee2013c5770002 0x153412e85a907ce 0x307c05585c103c2)) (q (w 0x34fc115852f09c2 0x264035802703ca 0x287c0dc804d0012 0x240c39f8899063e) (w 0x43d48017048e 0x8400887e9001a 0xaf2004c0370aee 0x44401a82f90062))))) (q (q (q (q (w 0x1ea40dc800703fa 0x5dc27740078002 0x243f384cd046a 0x1cfc44c80070762) (w 0x287c010800d0052 0xc7c3f480170f76 0x401b87a90aee 0x9040bc40078022)) (q (w 0x27445c281e3113a 0x66c26387eb0a5e 0x2600087a90372 0x79427684f11201) (w 0x23d432b87051a7e 0x1eec3f382350df2 0x29cc0b4800a804f 0x306c11084bd0fb2))) (q (q (w 0x1ea401483b1004e 0x287c00b87c90002 0xdc3f387ef0f76 0x6e41fe80a68063) (w 0x15dc01a8a1f00d6 0x170426f8026809b 0x1eec25e80791742 0x43d48577063e)) (q (w 0x1fbc3f487e70a6a 0x7f4088804d006e 0x1c403580090062 0x1ea42bb8a1f000e) (w 0x443f4800d0002 0x1e0118021006e 0x2e8413d890709ad 0x1c3f38655097e)))) (q (q (q (w 0x111c0ac40098f76 0x35c3a08b2701fe 0x6c43ec81550846 0x1f941ce8a890012) (w 0x132c2d687bb037a 0x1a8c36286b70d4e 0x1cfc417812712b6 0x1f2404183150616)) (q (w 0x263c98017004a 0x1b8c070806b032d 0x287c18f8b5f142a 0x943d481b90aee) (w 0x2400d85070002 0x2e32004c315000e 0x262006cc1712aa 0x21640558d41006a))) (q (q (w 0x19541e1827b0fb2 0x30041e0800d0fce 0x1cfc352882f0106 0x1f2418587e5073a) (w 0x287c2bb806b002e 0x219400380090372 0x78a006c315004a 0x4651685531382)) (q (w 0x15dc008800d0f25 0x943d488650012 0x60038001062a 0x267a003c30d04a5) (w 0x10ec566400982e6 0x60118000801b 0x32b440140118652 0x248c5f940178fea)))))) (q (q (q (q (q (w 0x1eb43fd87fd1256 0x1ffa00dc5bb0e46 0xd9c0004017802e 0x8e1b280008043) (w 0x2012c23f0001 0x5ac000402790ce 0xd61a480008063 0x8ea01bc36d0001)) (q (w 0x44153404d8022 0x15e1bb800080ab 0x202cc3790001 0xd1c0004061868a) (w 0x1ae19d800080c7 0x2036c33d0001 0xdac0004071856e 0x1e61b4800080eb))) (q (q (w 0x2043c0111119 0x2824000408f9542 0x25654f80008127 0x204cc33f0001) (w 0xac4000409d82ea 0x29e0088a52814b 0x3092055cb950001 0x299400040c38022)) (q (w 0x31e0088362818b 0x2064c01102b5 0x224c00040d384d2 0x35e2ed800081ab) (w 0x206dcc270001 0x4430240df94b2 0x3ce442800081d3 0x2c0207ccb6f0001)))) (q (q (q (w 0x4465940ff8022 0x4462ca80008213 0xaba089c0111691 0x13c00041158022) (w 0x64fd8000809f 0x1c4a08cc0110551 0x4412d41218022 0x46e008811a8247)) (q (w 0x172083c011020d 0x12ac2f440118022 0x15e202ec0370222 0x3dc05b80b916f6) (w 0x1ecc5e88572816f 0x2d543fa411196f6 0x1eac65687b28263 0x4ee2438788826f))) (q (q (w 0x312410986e50411 0x3404575840c828f 0x4ec3ce414b897e 0x44c03f8cf2829b) (w 0x1fe08086691806 0x44e3d681370f5d 0x1f643d4842315b9 0x11043d441378faa)) (q (w 0x1ff45df8d1082a3 0x1b0a0aac7b30fee 0x91c44182eb05ea 0xc1400987aa82b3) (w 0x226469f870f17fa 0x212c3f240138e7e 0x2264115815b850a 0x2e74601415d8e7e))))) (q (q (q (q (w 0x29aa0b2c799095e 0x212c515416780da 0x5a61428d3f04ea 0x1ea40b481850f9d) (w 0x132c148873f1132 0x1a7c09c8c6682d7 0x242c30581db00ee 0x34fc1af835d04ea)) (q (w 0x226402f8013050a 0x7fc1fa87e90e7e 0x6740444139997a 0x2ff448587951822) (w 0xa1469f82751096 0x1ea4185873f1132 0x4e418587a902ca 0x80c0b582471106))) (q (q (w 0x8ac28a802503c6 0x5c14481128113 0x32b43f240178036 0x20bc00d87e902aa) (w 0x59c11580890e7e 0x46608c81a48113 0x122a009c0130fd1 0x84408641198232)) (q (w 0x17c1a58a6a8273 0x1f9445982e482cf 0x19f444c88830f52 0x5ae2dd873f048e) (w 0x5ac3f288111a21 0x91c417888302ca 0x59c18587a90e7e 0x14d409c891682cf)))) (q (q (q (w 0x14bc00d801702aa 0x26f4027807d0162 0x1c3c142834b058e 0x32f4382882f00be) (w 0x132c2dd873f191a 0x4e63f481670112 0x14ba0b6c2950069 0x204408641718996)) (q (w 0x5542dd87050a6a 0x1ea40b281710036 0x20bc44181390616 0x2240b3873f048e) (w 0x13c0588c048113 0x55611582710273 0xd2c33e809702b6 0x1f439b870f058e))) (q (q (w 0x1cfc44c8c8d137a 0x1e8a0adc5bb050a 0x132c06c815b135a 0x25ac061415b850a) (w 0x212c04b80c3849a 0x56c3ca878903de 0x1cfc44c867d0a2a 0xa1439b870f058e)) (q (w 0x7bc0ec415b8b76 0x181c60286eb03b6 0x25c0ae804f0162 0xd2c33e80890b5a) (w 0x1f439b870f058e 0x226464689bd00ee 0x16ec38282850e7e 0x8ac05d82dc82bb)))))))) (q (q (q (q (q (w 0x22c02786c10f4e 0x1eb400880b1016e 0x16b44de815d16f6 0x246c64685cb0112) (w 0x1c3c163834b024e 0x460ad82850e6e 0x25c115809f0271 0x1e5c0f7884b1156)) (q (w 0x56c00887950f12 0x1c3c142834b058e 0x1cfc33e88990e6e 0x25ac08440118b76) (w 0x26b45ef4139849e 0x132c35186110232 0x443f987af0f32 0xd6c48b415b8a2a))) (q (q (w 0x60c14080b701fa 0x1c5c08d86f5146e 0x2264417829d0386 0x49c39f882b1236) (w 0x12bc0ad816f0ff2 0x443cc87af0fe6 0x4604485ad0b96 0x46e3ed8b3f03b5)) (q (w 0x1fdc14886c106be 0x25d442581690bde 0xbf433e80970e6e 0xa14029807d0e1e) (w 0x56e39f88990b76 0xbf4029807d02aa 0x1cdc38780970696 0x16ec33e84cb050a)))) (q (q (q (w 0x5563d4873f1132 0x10c0aec6470099 0x9dc1af835d0c06 0xa1439b80971a7e) (w 0x1e543c4879f03de 0x1cfc33e889902aa 0x1fda0aac5150b76 0x13a040c7f10102)) (q (w 0x212c602822b0162 0xbf403e808103de 0x1c3c04b89bd0696 0x19f464682850e6e) (w 0x1cfc44c85bb0e0a 0x1bc4208bbc82cf 0x14c4cd82711056 0x1ecc5bd81130f5a))) (q (q (w 0x49c4ad81670f56 0x5a6204878c82cf 0xe541fb82770782 0x22e441582851336) (w 0x1e243cb879f03de 0x256c44c81670f2a 0x16b40aa81270e7e 0xa6417e82ea82ab)) (q (w 0x1bc4218bde82cf 0x5ce3cc85150232 0x1fe40e1810300f5 0x59c0b9807b82de) (w 0x184444c882f1106 0x12bc351873f048e 0x5543d787f31002 0x4604485ad0022))))) (q (w 0x13c01c80cb1a85 0x8ac17d81f5006a 0x132c28a8d3f05ca 0x22642dd867d0fd2) (w 0x219412388830e7e 0x7bc50f80370aee 0x1cc7a90fca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936696433977102327948),(1,220453289410566),(2,9187564043225039028391),(3,558512881562755121),(4,1121528813869039648),(6,76473745587107379572523122),(7,53174921293816299727917475598088454154),(8,594280738807035950764083011616),(9,614090803521047491315857965088),(11,5111781310923889784483281413423136),(13,623996742056138889707431813226),(14,995415378846400626),(15,37783064406563713448386600),(16,16980091061),(17,12685058205),(18,15772000427),(19,98415552807026),(20,1761313),(21,1058472920454586482),(22,1139547610694262898),(23,1121528813870317682),(24,14698127515),(25,9335043359741414146080),(26,103366039781530),(27,16980091037),(28,42041703726904179295666793636766310433),(29,1139547611097399503),(30,1139543212647940268),(31,26390426804238),(32,132503232118929),(37,1121523862712033394),(38,1342130966025822218),(40,1058472920454709362),(41,62124554706958),(42,1378131176279400466),(43,183),(44,159),(45,1121528813870022801),(46,16980336797),(47,1117024661197520928),(48,1466523),(49,1400987),(50,13892722827),(51,1121516718168154259),(53,1548467),(54,1548459),(56,12013690994),(58,16980091053),(60,12684992669),(61,267914992636017768424596962192027226690415799539384352),(63,589416584438462397473152014944244250968095),(64,61149599552751706422435309837928046640),(66,4126125196258468221875584620486876022484443191),(67,12684861564),(69,409845160357314579),(71,16980467931),(72,14698537099),(73,120410080436338),(74,139104932823221),(75,1441214006856851488),(76,139104060407963),(78,120410617757835),(79,517972787932028935),(80,58830448975883),(81,76473450461694905763897458),(82,136904365744242),(83,168229104672791),(84,9150666037732418633760),(85,139104932954293),(86,75259875432023017860251670),(87,3357541635535877136390),(89,542280304911132858785468776479),(91,916146359717950851494646571027),(96,7896026205551422775430),(97,747747822513326464276554383398),(98,139103388999794),(99,4575067278447493840924),(100,3320540048901900681222),(102,35893496844314223907341769931154948241),(103,886458763679773548575596142614),(104,1042420474522404676952757035030),(105,1085496714423672977),(106,10537361542),(107,1139545410597699773),(108,43433930784799),(109,16980091048),(111,139103993348269),(113,7708172355278779772847694530707482),(114,139104395567159),(116,4206091864026900660242),(118,7464513553994379998260925821222956),(120,74962256311735307656568946),(121,132506923581613),(122,11437526317885521584153),(124,124259243548786),(127,1992482575180009390086),(130,127243907144467899847467039),(131,37783137972837786142949408),(132,1342132619454013450),(133,981847946591658006),(134,202317723697256),(135,13208954238095219023910),(136,7505115550092952816780514607906870),(137,623994323983120690773282439210),(138,4206249492763375829023),(139,75263602079690012673384598),(140,86442107276090612753096718),(141,4665493981526539683044809479774214),(142,37783396483989134700314664),(144,4206132396423546994706),(145,130870426294833414276374550),(146,36271907132028932963270696),(147,416),(148,4316916455202978365479),(149,138554573144173),(150,129208120172751),(151,30830486416546749686562822),(152,9150639029324633497699),(153,5801383212056397883288890477117471),(154,1040455772629680310),(155,8043744286520898011167),(156,4021867618219371855882),(157,6715326478095076294686),(158,614083548195174838264646516872),(163,487304290122605574296286467690242938953738),(164,50033080918045),(165,108207753118476035049742439),(166,9150404802556759113758),(168,11438098318468906893343),(171,164378196393990),(172,8486213926214160539698),(173,343043676594195965824443815545657241108511),(174,1751958532116537354),(175,1139543212648005789),(176,96723400707168349325598752),(177,990912328638808198),(178,6288161067935538878933655857324087),(179,1396179110094872614),(180,7453376405371531542543),(181,9150620988537509388394),(182,103365502779443),(183,8855491124144945102947),(184,129208052695155),(185,708174246691095739956959043616),(189,3383607),(190,113251845398554),(191,986406526431477874),(193,4026990624),(195,4125806661722910745488932868929089597750968326),(196,126458535788622),(197,16980516913),(198,15772434475),(200,5131991912145547659635698408038515),(202,136351656583200),(204,9187537018878495621234),(209,1288047087694594070),(210,1288047087694594062),(211,1288047087694561294),(212,916177787546131378791088799762),(213,118207567044679),(214,6490997545790706143291930548224032),(215,76473450479741743759220851),(217,4464512934038538354704),(218,139103993290959),(223,6288116491816483679071803713773590),(224,626470506182141617623064789025),(225,1360145918250639405),(227,1121528813869006880),(230,15772278799),(233,2535583483127539239161829783756826),(236,111234457600773039487164461),(237,222104838832168),(238,96723216235223459558146080),(239,213860313350159),(245,13208413748962376736809),(249,127243907139973097386860582),(255,9150666050928169631776),(259,1612345298024603689),(262,58830449360938),(265,23576710133417695275835402),(269,1040455772025569414),(270,50179594204055519082128993680099565574),(273,34760565164878382554742790),(275,16624648679265192862998538),(276,616566985314505793359047762065),(280,2332742040212665789989130447609878),(281,9335174030109829611634),(284,127007485706326),(286,62127708831775),(291,420),(303,131955220021279),(305,2147737617),(306,4612194984565754224672),(323,11437499269896189689875),(326,9335174024608378724466),(329,7505108117011849831872943969165362),(334,37480943641132247355310118),(345,14943150779228091572246),(349,13873036977468017672241),(358,9150287688078612226075),(362,1117001568769474638),(374,68722698330144),(377,16175161393),(383,1139547061341741286),(388,7895918115859816964126),(389,704545),(392,37783396119155231135227910),(407,9335174026811294728306),(417,23878351220444054044270614),(427,1139547611029454880),(432,1135033560404377661),(452,175925887434800),(453,175925887434784),(459,37783175096029308653264927),(463,1288072926217846806),(469,113652235457531251960594505),(490,13893157003),(512,1504245711217672206),(519,113812742193227),(522,46184723447824),(530,856757880895007686586643243027),(536,120410953375858),(538,118211661160562),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(562,9150666050926558773335),(579,66524144861216),(580,1558295504352788506),(581,17594266599438),(592,4612167953621134778447),(603,4243233078744013463607),(604,10551929453568162258958),(605,43432857034774),(611,129208120270962),(613,15436898419),(614,15705333875),(646,9187564034427402395801),(649,62565896143685233074757654),(657,8892389103251701981326),(663,15772434602),(680,139103053266977),(686,1657386792527921200),(699,10604445729),(703,31435871731116144759070751),(707,134154512908402),(708,124258908258418),(711,8195009592078595304595239553302568),(716,4427745561524495253556),(719,139104933027954),(722,47834259308566),(724,138554908246131),(725,2066251526631850164238),(728,1693419988130267192),(729,1693419988130136120),(730,1693419987324829752),(733,413),(735,3948013107173992423450),(740,63779392602162),(745,409868250168680467),(746,1711436585663037500),(750,819742001720664094),(751,68722698223645),(758,136355548422176),(759,247724370401951767),(763,8892393559568301883424),(764,175929444237344),(765,213856219643910),(768,218254266155014),(769,213308745809960),(771,222652312666118),(772,224851335921670),(775,3837386676579871416342),(776,3514655),(778,15435489319),(783,3547417),(786,3383583),(797,3187043),(803,3186987),(811,3547439),(812,3186995),(815,1697887849535553558),(817,9298240005717674803242),(820,3547447),(826,1080963976328511545),(827,1612345298024710199),(834,563016481593032760),(835,3547457),(841,96723400707168341942788128),(842,3318087),(844,3318099),(849,428),(850,3481935),(851,3514703),(857,3383639),(858,3449175),(859,3514711),(863,517972787999858726),(864,17594266632214),(865,30790016974870),(866,3514715),(869,10551929453568162258970),(876,1040455773166624934),(890,3758489632),(891,127008090284239),(897,14832754830),(899,3481969),(900,311),(902,9187464955233519591538),(903,7583760416),(907,503677388511116232134092336718140674596908),(912,16175046832),(914,113260302041103),(916,3449191),(917,8671014676764995207282),(918,139104865886438),(919,1085496718316494962),(921,563016481593065532),(923,7583793184),(926,1058472919313989746),(927,424),(934,15436529703),(943,139104932561010),(945,963870386419859479),(954,1116992773615460380),(978,8486186851288941322263),(987,1121528814138736847),(1031,13892935819),(1032,136354877808745),(1035,8892393559566422835232),(1036,175925887369248),(1037,8855256894083166822423),(1044,13893189647),(1045,517972787932479526),(1047,3481959),(1051,12617969311018801094687),(1052,7637663695530825400353),(1055,10470006845),(1058,3547423),(1059,118211392708743),(1061,1360143716006101034),(1063,175929444204576),(1064,6936682921528952782993),(1065,391843406298734606),(1066,13892698183),(1074,10604380193),(1077,1396182408629731366),(1079,76171477279255116385763442),(1084,16174096433),(1088,1139547609016713330),(1089,3449143),(1099,139102919450778),(1100,3481903),(1101,508937546768842766),(1104,11807033199947459985440),(1105,132506923581620),(1106,26599578134303431016497166),(1108,1292581477405999126),(1109,56628540211214),(1111,3416445),(1113,16644489273),(1115,1040453024588947570),(1116,8633787858466026315806),(1118,9335174018562608398450),(1119,1139547610090455154),(1120,1062978720179241074),(1122,3416411),(1123,127008023109774),(1124,66528037232672),(1125,9335174029561080512626),(1130,14832754886),(1136,8486470663288824971398),(1137,1121515066619011186),(1139,15201202550773159034905),(1147,43432857034778),(1150,3800263490556664102922),(1152,1657463217445486696),(1153,3449203),(1154,16174678125),(1158,175929444237368),(1160,1288072926284996630),(1162,1918659564040838266886),(1163,3947837442596651810822),(1164,9298275992726473170974),(1165,3416435),(1166,463919145969901590),(1169,1117021357562339383),(1171,1017933926738837618),(1175,16980541628),(1177,136349642858551),(1179,4026925088),(1181,129207314800782),(1183,96723216208173269390852128),(1184,1139543212648317098),(1191,3481963),(1197,3416427),(1198,1058473471284396146),(1200,16175136817),(1201,1058466323049865370),(1207,14698561690),(1209,28723617905),(1210,3221569574),(1214,233649442471950),(1221,9298276035065322029170),(1227,1441220603993653277),(1229,13356005721448725102666),(1231,136905372786864),(1232,1121530463808970784),(1234,1771076599854733115406),(1235,1040449725517127830),(1238,139103993348303),(1239,1053936331586150541),(1242,3431468236063278972934),(1244,1040445323175141514),(1246,1950085029078229006),(1247,76171477279255116050219122),(1250,1035927973544738838),(1253,126458535788751),(1254,13208413754460270772294),(1255,247724369865023502),(1261,1121530463808970968),(1264,129208053055695),(1275,136905372827879),(1276,127004733890631),(1279,1504245711217672223),(1281,13892698187),(1282,3210111814629635276810),(1289,1396146123604959254),(1291,131951998935070),(1292,1139543212379832464),(1294,138554572242993),(1295,10604478497),(1297,1666466567536140370),(1298,131955220398129),(1299,17044175241230),(1307,8855473083357954768918),(1314,75264192528635952915267608),(1316,9298276030114096889970),(1318,1139547610761625714),(1322,132506923581659),(1326,2213825479221526577166),(1328,9335169523759611019379),(1334,8855491084563197567006),(1340,1918659564041710747663),(1341,517963990832963606),(1347,16175161576),(1348,12618090908207934595091),(1349,132506923581647),(1354,120410952908914),(1356,1121528813870399704),(1357,1139547609687883890),(1366,1139531116610969715),(1367,1139547061341610099),(1368,8338910223695174844530),(1369,1121528813870399670),(1371,129758144053347),(1372,9335174026812368273522),(1378,9150404802557564420126),(1379,1139547611097432178),(1381,15772278982),(1382,1139547610090717298),(1384,127008291610831),(1388,132506990256273),(1391,120410080518298),(1392,13651153627726985224245),(1394,15201202581012011188280),(1398,9335174015264341819506),(1399,13893156879),(1403,1121528813870309583),(1405,139104932995303),(1406,111834161457776018038775858),(1407,139104396075184),(1410,14698537102),(1415,1121523315305160857),(1420,12618090910408166268950),(1425,56628540162062),(1431,12765664862997775466522),(1432,1040455773166624950),(1434,136351656902713),(1436,1441220608355901472),(1438,26038665265),(1439,1824007878944710662),(1440,9335174021863693795442),(1441,27112407089),(1442,113812741644303),(1445,8117414157133615939729),(1447,127008023109647),(1451,10551947455322220896270),(1456,139102919475354),(1458,1630433364417462314),(1459,1139547609687761010),(1461,238046415151121),(1462,1117025214175764622),(1464,9335174016363585175666),(1469,8634112154473641828406),(1477,1116992773749678110),(1478,9187537018878160076914),(1483,136905372410025),(1484,1139544862318485692),(1485,8486430102296889712670),(1495,9150548930945954291766),(1496,136353804386393),(1497,9335137995815252361330),(1499,136905372336297),(1500,139103993299132),(1501,65288783476248604570755208),(1502,927841589400092687),(1504,36271648864101102147436584),(1511,6715326496793754263686),(1512,9150404784419448447030),(1514,13825720335),(1517,71032915262005098922950770),(1519,1080977170870697999),(1521,136905372786737),(1523,1441218405239021600),(1525,1035941176207327271),(1530,119860592730187),(1531,32989040082969),(1535,517973337956999210),(1537,11437373169657520111647),(1538,747734221765796387574675292166),(1542,118207768879242),(1557,127007485730951),(1561,8523413693231168536719),(1566,132506923425962),(1567,132506923524266),(1569,108203325485551235583762470),(1572,1751930493697449994),(1578,891425031574052344718489354278),(1579,136905372819687),(1587,222653185146895),(1590,7707625170971705306018316785516572),(1597,111829881547431942942285874),(1602,139104396075057),(1605,139104932561077),(1606,432),(1607,1010267275345448851108805279782),(1608,7261399777570449922909246547361830),(1609,15053083657681976754216),(1611,234214120738668559),(1613,113813010628679),(1614,136905372278929),(1619,1121515066619011189),(1621,563012083009683516),(1624,1966129),(1627,1116992772810154000),(1628,9335137998015349203089),(1636,12027736552154121953286),(1637,8596943934656338837640),(1653,13873086517063852032056),(1656,9298240005716868702286),(1657,1117005969499996217),(1658,1121530463137374361),(1664,132506722099342),(1665,1085495064149491727),(1671,8671010164368804855922),(1672,13208386729564038815799),(1679,9187537021624724537458),(1684,1085494518219399344),(1695,166033839439910),(1716,11437526324480443850790),(1718,9187564043226314358990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa741d184f70445 0x1f9c41586bf18f6 0x6440f787d90072 0x287c2bb87e5006e) (w 0xc2c01481b90b96 0x49c48d87e90f52 0x1d340c68d3e8073 0x1fa439f88990996)) (q (w 0x1f448b87e6809f 0xbc413b83010546 0x1d3460181671a7e 0x1ea41858101050a) (w 0x91c441873f1132 0xe545a28b9a8113 0x20ac142899b04ee 0x1e5c3cf88b903de))) (q (q (w 0xe402780890f2a 0x49c39f895b1132 0x443f487a90616 0xe601b81908023) (w 0x4426580f30079 0x21ac1518c66807b 0x20aa065c7fb1686 0x212c0658103853a)) (q (w 0x59c39f88991646 0x245a065c2471106 0x46405b80fd0502 0x1a8c308848b1156) (w 0x91c44181671206 0x934098871682ab 0x9b437a8937090e 0x20bc2ac80cb02aa)))) (q (q (q (w 0x32e12389030e7e 0x3f448b8c6704f1 0x80c17782a31686 0x78c182886b090e) (w 0x59c06587f50fe2 0x22642e580e50c2a 0x5d612388830e7e 0xd2c49b80070715)) (q (w 0x172c5ff853314c2 0x26f2003c5bb0cfa 0x13620bbc27104d6 0x2dec646817710f2) (w 0x5e63d5873f105e 0x3644de8aef0f45 0x5dc26e839502f2 0x2dec3d887ad000e))) (q (q (w 0x20bc64681750f56 0x8ac0b641758e7e 0x1c175834b02db 0x1e5c2ee8ac503de) (w 0x5d43ca87890f3a 0x4401e82471106 0xf664280d8800f 0x5d63a98c9d03c5)) (q (w 0x9ec0ba890517fd 0x5e6591884b00e6 0x5d437a84bf0109 0x5e40aa807304da) (w 0x22642d6855903de 0x91c481873f105e 0x5d6191850c810b 0x1d420bcc7670faa))))) (q (q (q (q (w 0x78c5b58185993a 0x32342e580e5010a 0x228c3c980858f52 0x1e00884cb000e) (w 0xbbc03b8c491679 0xc14243811902ce 0x220c35186111006 0x4620c7c1ef048e)) (q (w 0xc4208cc6a30c22 0x1f418282ef01ee 0x220c0f785150232 0x31241774197848e) (w 0x33cc0b38487167a 0x1dc04182471106 0x1c0cb818e8337 0x2d0c17641978a2a))) (q (q (w 0xf042e98c67122a 0x80c49d87e10816 0x65c0f187d102ce 0x1bc03e808300ee) (w 0x1c0f7818f0232 0x4426580f30a2a 0x7a0c7c2471106 0x1a142d88197877e)) (q (w 0x16341828be70406 0x63c3fa87f703c6 0x15642dd867d0e46 0x132c00880f3000e) (w 0x16c40cb85b2831f 0xc1433e872317ce 0x16ec13d8ae4832f 0x24643ce85dd0276)))) (q (q (q (w 0x4ee0088007031e 0x1e9c4ff896319e5 0x135459f80490b62 0x1ec40f888fd09a2) (w 0x9e4023804c831f 0x17242ba8419031e 0x2cf4323865900aa 0x26f405a827d1686)) (q (w 0x323428a848b034a 0x1c8c35186a70c22 0x240c39f88990b76 0xf042e94055848e) (w 0xc4449d87a70816 0x154037807d177a 0x2f442dd867d1672 0x1eac3c487b30f62))) (q (q (w 0x8c202ac0070276 0xa7411b822f044e 0x1ff425f882b03d6 0x7bc6b4873f105e) (w 0x76a05ac2471106 0x8bc25f860703d6 0x46405b80fd046e 0x1cfc417848b1646)) (q (w 0x220c0f78d691206 0x20bc087413b848e 0x1824647410f8e7e 0x2dc07e820f046e) (w 0x240c24588ab1646 0x20bc0f784d9048e 0x2dc188418f8e7e 0x4ec03e82471206)))))) (q (q (q (q (q (w 0x220c05a830505de 0xb5205ac1ef048e 0x63c1ca806f0106 0x2d409887fb0cee) (w 0x2d639f882f0ab2 0x16342438281032d 0x156405a87f50fee 0x11448a41318b76)) (q (w 0x2ffc106809f0a72 0x258445540459646 0xa8c0228917002a 0x19dc2ba8d6909e2) (w 0x22e40f78d1103d6 0x24643ce87970f3e 0x1cfc41781310f2a 0x5612389031106))) (q (q (w 0x3fc16189b50e65 0x6441540bf817e 0x69405080bf03e2 0x15d435186110916) (w 0x20bc1d582471206 0x2fe2dd87230e7e 0x2fc0378b6d1779 0x2dec3d88bd10f5a)) (q (w 0x1eac3c481110f66 0x1541238903002a 0x300a02ac0070022 0x31541dc83a50422) (w 0x3fe0f7867709b2 0x122c25c80ef02f1 0x612098c6a30c22 0x228c008413b80e6)))) (q (q (q (w 0x12fc0c741798996 0x7bc08741858232 0x245c022418f80de 0xbc405d82c1040e) (w 0xee40a386c105de 0x1f4c25f8d111056 0x20c03b818f0f9a 0x15640f7818500fa)) (q (w 0x220c39f882f0b5a 0x12a43ed4045848e 0x73c0348b3f0326 0xd2c1ae83611686) (w 0x98c0c186f50ea2 0x11dc2d485c305f6 0x3f407787d50ece 0x122c25c81a503c6))) (q (q (w 0x1fdc35186110262 0x1043a84069808a 0x11403480730276 0x83c117812480d3) (w 0x1e52092c8ab1646 0x1e32087c06f021e 0x2b84092810f07f6 0x7bc68886770772)) (q (w 0x1e543cb879f1172 0x91c417890300d2 0x1c2ac81790e7e 0x1a600880550b5a) (w 0x78c1318c9d0e91 0xe2a079c78901e6 0x164c2ba80a70586 0x16ec33e824911fa))))) (q (q (q (q (w 0xc32d82471206 0x9ec4de400383e2 0x324a053c1e3176e 0x641dc820f0c12) (w 0x4c641586bf04ee 0x2840988003014d 0x156424581a5016e 0x184464687b30b5a)) (q (w 0x240c39f88990d46 0x1eb45bd87ab048e 0x1bc0a58bbc8007 0x3cc3d68003014f) (w 0x1eac3c4873f105e 0x132c003805500d2 0xe1445540038022 0x20c0c787c8800f))) (q (q (w 0x4040f782ef000e 0x91c441830b0f52 0x1e4c00180110fca 0x145413680128007) (w 0x6344ba40078b96 0x4640f784cb000e 0x23243fa40078a2a 0x2aa003c0070fe6)) (q (w 0x1e00180070a92 0x5ca008c4cb02b5 0x443f986a30c22 0x132c003852f0456) (w 0x460ae8602800f 0x213c18080c31a7d 0x7bc009c2850e6e 0xafc00387950f32)))) (q (q (q (w 0x22642dd867d0006 0x1e3d485150e7e 0x8dc02ac3b90425 0xfd41188d111056) (w 0x213c18081dd1a7e 0x8464581ff0fd2 0x20bc44c85bb0cfa 0x8c2034c1ef0e7e)) (q (w 0x8dc27b823d0426 0x1cfc4178d110772 0x1fa4061c1ef1056 0x4200bc01b002e) (w 0x55412680c300ee 0x1cdc42783011a7e 0x1cfc44c85bb0cfa 0x1ec400401183de))) (q (q (w 0x1a400b85ad0022 0x20bc44c82bf03de 0x322c3fa40178e7e 0x213c182834b0102) (w 0x5c3f982850e6e 0x5e2dd87050cfa 0xa8c17880b90af1 0x34fc455809f122e)) (q (w 0x7bc68884f7050a 0x1e543cc87971172 0x20bc44c82bf002e 0x91c48188830e7e) (w 0xe54207820c802f 0x20bc62189cd04e2 0x20aa00dc06f0e7e 0x266c0bb83c11936))))))) (q (q (q (q (q (q (w 0x1ec464587b30226 0xd2c0378bbd0036 0x2dec3d6873700a6 0x5c3d587890f5e) (w 0x1cfc646894f000e 0x7bc4ba40078006 0x6e4be873e802f 0x1f2c0d1893b0235)) (q (w 0x79c2f7806f06be 0x24dc06c861103da 0xafc35189750036 0x1a63fb87950006) (w 0x3dc1748b3f0351 0x9bc24584b9034a 0x1a8c308869903da 0xa1a03dc2471206))) (q (q (w 0x9e403b8c671892 0x91c44c888300f6 0x2cf431d84c10e7e 0xc15f80691686) (w 0x132c0c687950a2a 0x1a42a180aa80d3 0x13203dc0070006 0x1fd2055c04702ae)) (q (w 0x162c2fb40b9890e 0x84061c5431732 0x1ec3fa830500d2 0x5a034c0070006) (w 0x3ce265807b831a 0x44e00384cb1515 0x319c62482a3037d 0x3cc0898b43167a)))) (q (q (q (w 0x91c4418003057e 0x1454034811900ee 0x44e07b828681e7 0xbec3ea82930eb5) (w 0xbc417580fb01d6 0x148c3c681df0546 0x5c41158b2300de 0x132c03d827b167a)) (q (w 0x7bc0038003057e 0x1a412389031106 0xaec0a640eb81e6 0x3ac3ce8b8b1232) (w 0x16ec391800701e6 0x8ac13d801681d7 0x1a4075894115fe 0x1a63d480070996))) (q (q (w 0x8bc11b81e7044d 0x226400d82770916 0x38442840eb8e7e 0xc0c3bf834b0ece) (w 0x1d4437a85df126e 0x1fdc15f80eb00e6 0x1dfc0e7811681c3 0x1f543b3814508ee)) (q (w 0x69407380ef1892 0x1a8c308848b0972 0x9bc0898c6681e7 0x2cf43a880f301f7) (w 0x5407082631686 0x220c0038003057e 0x1a43f88795048e 0x45e381809481c3))))) (q (q (q (q (w 0x1bc04187cb0172 0x2f9a05cc2bf01d6 0x31243fa8145018e 0x3ec24581a501e6) (w 0x2cf4140827d0ea2 0x172c05c82631686 0xafc3ca87f101c2 0x19f435186110006)) (q (w 0x1a412388830b76 0x13412688188173 0x1a6c37680ff097e 0x20c30086090c96) (w 0x7bc2ac811300fa 0x2912021c0430b5a 0x13637a82fb0606 0x13c40878b9b0faa))) (q (q (w 0x10c3cb8d111056 0x16ec33e80171156 0x91c441873f105e 0x1a400a80b903de) (w 0x325c0c240e1800e 0x220c2ac82bf0226 0x3242075c1ef048e 0x3ac45c828104fa)) (q (w 0xafc00a85ad01c2 0x20bc00385590006 0x2e40f780690e7e 0x10e0218792802b) (w 0xbac02180cb1715 0x22ac1158035052a 0x20bc2dd867d002e 0x7bc12388830e7e)))) (q (q (q (w 0x252021c0210b96 0x1e4a04ac27b0e42 0x172c02180950196 0xc05c81ef002a) (w 0x23f200ac069000e 0x122c11b822f016e 0x1cfc44c801b04ee 0x29a021c2471206)) (q (w 0x2563d6873f105e 0x16b4098827d11f9 0x2fa053c559057e 0x29c3d8811117a2) (w 0x69402180b70142 0xafc3d980950916 0x1cfc44c86a30c22 0x1e243d582471206))) (q (q (w 0x20aa04ac7ad16f6 0xf041ca852102ee 0x1bc5de840b081a 0x253c64682bf0086) (w 0x2dec3c487ab0e7e 0x6426e40438f5a 0x2dc050860711fa 0x1a8c308848b034a)) (q (w 0x91c481873f105e 0x9b414e84dc814f 0x9f45a180a704de 0x1eb404a85cb0086) (w 0x543d5878916f6 0x1c034873f105e 0x1f62003c003057e 0x1f241e0893b165e)))))) (q (q (q (q (q (w 0x67404186c50a62 0x22ac351822b00de 0xc2c26587e5002e 0x5403d8794802b) (w 0x5600387a90996 0x20c3e4814b0fcd 0x20bc3f288ab00de 0x21543c640438e7e)) (q (w 0x22ac25b882b00de 0x10c3ca879703de 0x1c3d480150616 0x10e1c28c02802b) (w 0x1f940f782471106 0x1e4c00387a90616 0x13e0278015802a 0x1a60278089000d))) (q (q (w 0x12dc4cd8a030f19 0x1a43cb88b90f3e 0x5439f894f0fd2 0x1f94455806f0616) (w 0x13e00387a9009e 0x220c3d480430615 0x7bc0278a17048e 0x5400387a90fca)) (q (w 0x1e7408986068087 0x310c27b81db0746 0x34440e1882b046e 0x7bc0b2816b1a7e) (w 0x10c01087e51916 0x91c44c882f1106 0xc2c3d480150e7e 0xe00182bf000e)))) (q (q (q (w 0x14ba003c58d032d 0x56265800300c6 0x3012021c0cf08b9 0x13e2fc8285012e) (w 0x25c17e82e71809 0x20ac27a821280c7 0x15426c40699a22 0x1cfc417816f0cee)) (q (w 0x154415407b83de 0x2d202ac7cd1a22 0x11600a87e5008a 0x11403d81670021) (w 0x69403b87e503de 0xc0a088f70d82 0x91c44186a30c22 0xa8c48b4011802a))) (q (q (w 0x4942c681eb0aea 0x91c4818ae11646 0x34440f7882b0772 0xbba022c73f105e) (w 0x49402285dd0032 0x91c4818ae11106 0x34440f7882b0772 0x532022c73f105e)) (q (w 0x1f54290826d009a 0x10343c68b9b07fe 0x253c2ac804500de 0x3444278879f1172) (w 0x20ac1ca873f105e 0x1163ca81ef0f2e 0x22ac1e083ff02d1 0x1143cc82851336))))) (q (q (q (q (w 0x1e7c0f7882b072a 0x443ca87971172 0x4600a873f129e 0x172c06581170109) (w 0x7bc02a404583de 0x1560f78068809b 0x1ec02a81670025 0x1f940f7804d008a)) (q (w 0x23dc0d2806f00ee 0x16ec33e81410d82 0x323433488450cae 0x61a009c2470e52) (w 0x9b424386f50422 0x1ca46888903013e 0x59c081822f048e 0x116646866903de))) (q (q (w 0xbbc15180190c0d 0x2d0c092830510d6 0x59c0228277050a 0x8dc64686690cae) (w 0x1ca468883b90206 0x22e40f7882b048e 0x172c00987950f2e 0x1ea400a80030022)) (q (w 0x213c03187368023 0x1f5446387cf144a 0x1bc36086cb01ee 0x16ec33e808300fa) (w 0x4e6468657108a 0x195c2dd867d009d 0xbc417782c1191a 0x3234334807d0226)))) (q (q (q (w 0xa6417e86c2802b 0x68403e8077122a 0xedc094401983ce 0x1b0c22c85c90892) (w 0x6405d80bd1512 0x5413885130a6e 0x1fa40d086a30d6e 0x4c03788c70faa)) (q (w 0x7640ed40158022 0x1743bc40458dd6 0x319c15981430f8e 0x1cdc04b82fd008a) (w 0x20c3e7884f1192 0x21142dd87050cfa 0x112026c1a1191a 0x2ab417e87dd167e))) (q (q (w 0x213c4648737012e 0x13446380150ff2 0x1bc00884cf0026 0x16ec382867d00fa) (w 0x245c5a18272802b 0x13617781670602 0x24dc00c82550a25 0x319c026826f04e2)) (q (w 0x3234334865700fa 0x6443f040198342 0x32dc01b81cf0db2 0x1dd40f283051266) (w 0x53c0a181130d86 0x5040d080190176 0x2acc646866900e6 0x1b2c11c4019899a)))))))) (q (q (q (q (q (q (q (w 0x64027cc8d108a 0x9bc243401980de 0x15604187d10336 0x248c02ec26f05dd) (w 0x13c00c81a1127e 0x19a400a8ab300aa 0x442dd8c8d0cfa 0x2d0a00ac06f099a)) (q (w 0x9dc11b860702ce 0x3f407b866904f2 0x6664686570916 0x64173884f0fd1) (w 0x6624585bb0cfa 0x6600c80530ff1 0x78a031c5ef04ed 0x147c0248915057e))) (q (q (w 0x13a428485670a66 0x9ec07281e504d6 0x245a024c28104fa 0xa04024827902ce) (w 0x19a4266801900c6 0x3f407b812712b6 0x323442281a50cae 0x4400a87e70916)) (q (w 0x57a00ac7a90f26 0x18945ab8779006e 0xf40d687c70cfa 0x32142d54019955e) (w 0x5400c8792807b 0x8465c81e28033 0x1c943e88cf30186 0x1e4c00880190106)))) (q (q (q (w 0x150c4fb801501ca 0x18a00cc011002a 0x323424586571962 0x1a600c87930093) (w 0x1a203dc8530fa9 0x1f1a042c79300aa 0xbf402282b3011e 0x1c1442281a10602)) (q (w 0x3234009870f0e6e 0x20c2d684cf0b76 0x64042806917be 0x4e3c98011002a) (w 0x109c5448cc9106d 0x1c14022869518ce 0x16ec18082fd0d6e 0x1f438787370d46))) (q (q (w 0x1edc03d87e90033 0x133c2d6812d0faa 0xfd43c98011002a 0x2d3c02440458026) (w 0x1e4c0088015035e 0x1e4c03d80698026 0x664648018810b 0x4426780850fd2)) (q (w 0x1f5400983f50f26 0x584166408580d2 0x1b0434386930fc2 0x40404281b5191a) (w 0x4c02280690faa 0x1ea400880150f26 0x2d0c2608ae08027 0x1ffa00acb3f0daa))))) (q (q (q (q (w 0x28741428281000e 0x11605485bb01b2 0xb8c1158ab70ae9 0x14cc2e7801b04ee) (w 0x994142870f0e6e 0x91c4818c8d0cae 0x133c024879f0f32 0x18a024c0110026)) (q (w 0x3234245865717c6 0x9e412580aa80d3 0xba42bc408584ee 0x12f4115841904f2) (w 0x195c52a8c3f12de 0x2261238903191a 0x2f9c06382990b1d 0x1f8c4018149167e))) (q (q (w 0x1c00a87e0811f 0x23c3e940158502 0x9f41408089002a 0x240c0d280630282) (w 0x3f430886870cae 0x1a8c64685bb048e 0x156428a84cf0916 0xa04003401580d2)) (q (w 0x4c00a801080d3 0xc0c0e340158092 0x4462b80488113 0x16ec034814c811f) (w 0x1e7c04780698f3a 0x133c0248559002a 0x565ea80130022 0x265a024c0531001)))) (q (q (q (w 0x324047cb3d05fa 0x27fc1e383c31892 0x1dac23b8469072a 0x39c03182850ff2) (w 0x1a9c07e80ef01ee 0x1f5402481a50d0e 0x122c35186110972 0x4c00a8c8d0cae)) (q (w 0x12402987ce8093 0x1f4c67882648093 0x133c024808317be 0x12600a80130022) (w 0x4402484cf0089 0x12a45a540458026 0x265c1a58785039e 0x12664686870306))) (q (q (w 0xbf4173891704f1 0x2cfc02487e080a7 0x14c0c1835d1686 0x3dc3fd876f0eae) (w 0x6940a080fd01de 0xa0414186a30c22 0x323432b848b00c6 0x133c0318281000e)) (q (w 0x323432b848b0b76 0x133455985590fde 0x440228ab300aa 0x1e00a84cd0026) (w 0x133c3cc8a6d04c9 0x4c3cf80150022 0x2acc0344045800e 0x4426780450ab2)))))) (q (q (q (q (q (w 0x4c3cf8015099a 0xba40424007800e 0x269c25e84190af2 0x3f40d287d51662) (w 0x240c07380f70202 0x91c24586110cae 0x5628a86a3191a 0x542668b3100f5)) (q (w 0x444638006802b 0xfd400c404580de 0x133c02287d50fd2 0x560088007002a) (w 0x1f641db808b025d 0x663ea810b026e 0x122c080812d0fa9 0x2a6451189da8093))) (q (q (w 0x1562118b1908da 0x1260088049000d 0x3242fd808f0bbd 0x2a2422e84230fc6) (w 0x24ec02283950faa 0x1adc34381a115de 0x1c3518c8d009e 0x1dc03780110026)) (q (w 0x1d5a022c04900fa 0x9bc2ef40499372 0x2c430380c9009a 0x126048847f0092) (w 0x1240a882a30621 0x13c32b86690fce 0x1f403b806f191a 0x1f54080848b00e6)))) (q (q (q (w 0x2acc3f784cd1662 0xfd400c4049899a 0x1f403b87d50202 0x54267848b0092) (w 0x2cc43ea81010026 0x440038045099a 0x2ba003c7a90f26 0x8464540119672)) (q (w 0x1e02b80068027 0xa8c2138afd1511 0x11c0f281ed0192 0x2f541cf801b04ee) (w 0x1adc30881010f92 0x240c64686570d46 0x11fc00ac30b048e 0x1c3f482850376))) (q (q (w 0x6c0a0816c8033 0x21c5ea839f015a 0x172c50f87c90fb2 0xc2c35186110202) (w 0x13c4084855c808b 0xe5430384ed0c9a 0x54c2d281e503da 0x108c212801b04ee)) (q (w 0x1f243ec8bd5073e 0x1b1435b86110202 0x1c1464686570d46 0xa1400c830b0b76) (w 0x145400387a90fd2 0x15dc01880388033 0x1c01481b9143e 0x1fa414280148073))))) (q (q (q (q (w 0x1c23f81bb0f52 0x11e0a98a04802b 0x1f64237839f084a 0xa43f681370f92) (w 0x1a8c36286b70c22 0x1ea4080824701a2 0xe5c3ec40498616 0xa1402287ef0f92)) (q (w 0x1c18587e90fce 0x1ea400c80150092 0x2a1c2664015800e 0x31b200cc5071ada) (w 0x11bc23881e7003e 0x22cc0828ceb1806 0xa43f780190fda 0x1ea40dd8559099e))) (q (q (w 0x19a439187310616 0xe464685bb048e 0x6600a800708fe 0x154502846f0fd9) (w 0x240c0a781530b4a 0x289c2118a7b0d6e 0x643ec86a3048e 0x40400a87c90106)) (q (w 0x56003830b0f52 0x1ea40808bd5144d 0xc0a080070616 0x2b7a00ac057002a) (w 0x5400cc3d10062 0xd200fc007143e 0x15ca01cc02500f2 0x4d425e81e3194e)))) (q (q (q (w 0x2c3c05682950072 0xe543d482471206 0xe618584230b4a 0x1b145138b450911) (w 0x30ac10d40458d46 0x1140a08039099a 0x20dc2d2846d072a 0x219400a87a90202)) (q (w 0x1f642118577143e 0x1c18586a30d6e 0x6ca01cc057003e 0x40409b8a7b076e) (w 0x219404d83f50f52 0xa418587ed0fb2 0x7c003803900ae 0xe540224039802a))) (q (q (w 0xc08081410b4a 0x108c01c80150f52 0x1c185801f0fb2 0x1d82001c79300ae) (w 0x10a003cbeb1426 0x1640014015873a 0x1d423d8b708007 0x7e2cf892f0042)) (q (w 0x2a52010c003065e 0x3e408f40398006 0x17a022c4c700a2 0xc00e8bb90696) (w 0xe400ec5770042 0x12601581fe8073 0x2f3c47084310039 0x12401c8003008a))))))) (q (q (q (q (q (q (w 0x762bb80210006 0x211403f8bbd034d 0x7941ca845b0d72 0x131c3c98bdb0436) (w 0x1f4201cc7d50006 0x211439189110b6a 0xe5422d86b90d66 0x7ec4ae873d09e2)) (q (w 0xe406280df03c6 0x2ec423284c70f26 0xc00e87d50ec6 0x762bb8021166a) (w 0xbfc01cc02b0089 0x20c01e40458006 0xf440b87d0807b 0x1143b18bb10f26))) (q (q (w 0x2cd42bb801d0a86 0x20c003401d8042 0x19f42d5817b177a 0x72003c84f050a) (w 0x2f542d5401d80ae 0x863f48763050a 0xb1c38380ed1181 0x2974315822b049a)) (q (w 0xc0418911134a 0x1e8a01ec285099e 0x19d2022c7610606 0x1e4c0108045007a) (w 0x15dc00180390ec6 0xe426385ad1ada 0x3c3b040218006 0x20c34388450c3e)))) (q (q (q (w 0x116445286b900ee 0x2cd45d8898b0832 0x1e4c00e85770042 0xc01c87630faa) (w 0x1d6c1818788803b 0x1ea43a683428043 0xf608c87668073 0xe404187a901de)) (q (w 0x48c64640398a2a 0x1e8c3e580ef0093 0xc01c804d8ec2 0xc0c01e40398f26) (w 0x8404185150f52 0x742bb8039008a 0x1bd413e8106803b 0x7602b801c8043))) (q (q (w 0xa143b289cf0f51 0x20c00182330fd2 0xf60ca87e88073 0xe401e818b01b1) (w 0x11408a403d8f92 0x1d8c027c4bb0f46 0x15dc001803d0faa 0x14606c87c8807b)) (q (w 0x12ec3d480ef0ec9 0x41c137848a80ab 0x1d843d187d301de 0x1fa44cf8b3500aa) (w 0x14413d828504fa 0xf601e85770006 0x1f543b18003009d 0x1c3d2889a809f))))) (q (q (q (q (w 0x5641618916800f 0x78c10181831646 0x3bc07e87670ed2 0x1fa407284bb01ee) (w 0xf426480c5000e 0x2cd40418003003a 0x1343d485770072 0x1e01e85770006)) (q (w 0x9f41408053020d 0x1da464680d90cae 0x3bc07e87a50ee2 0x20c00184bb01ee) (w 0xd7c08340398f52 0x1f4c022804d97ee 0xe43b087a317d6 0x15dc00e8003000e))) (q (q (w 0x1e4c2bb804f007a 0x1caa003c05900ae 0x29401281e30a16 0x20440f9401d898e) (w 0x1ea43a687e50fda 0xc0c38740258006 0x1fbc181804c8073 0xc3b287a90e9a)) (q (w 0x1c3c40d8a36807b 0x13638787ae808b 0x343c465845f1595 0x1d7a027c00300ae) (w 0xc027888100d6 0x343c0128680809f 0xa1402b804f1142 0x9600380030fd2)))) (q (q (q (w 0xc02b8ab913c1 0x26b2027c025000e 0x1f52028c003098e 0x15c0278b35008a) (w 0x96012800700a2 0x150c526806d1879 0x9402882ff0006 0xc1ab4025800e)) (q (w 0x11459a870e808b 0x11f2022c0570fd2 0x1c02286f715ee 0x2b3422f88d4809f) (w 0x1cb4001803b158e 0x1c022804f0992 0xc00f403b804a 0x1c3c3cc401f8076))) (q (q (w 0x2cd43ea804d022a 0xc02b803b003e 0xc2cf89a0803f 0x26444b4045803e) (w 0x452026c4a70a9e 0x13e02b87a90006 0x13c3c483090f39 0xec0228b350faa)) (q (w 0x2e5c192404580ae 0xc02b80a515da 0x114264801f0076 0x5ec07a4025804a) (w 0x1e243ca879d11ce 0x7c3ea804f0eb6 0xec02b8b35008a 0x1d9200fc577004a)))))) (q (q (q (q (q (w 0x1ea4463806f139e 0x1fa4142879300ae 0xc0c08a4025800e 0x1ea43ea87650006) (w 0xe43cc403b80ae 0x9401d875b0f12 0x22a40d3402580ae 0x13b4236806f072a)) (q (w 0x141c002802f1a02 0xc02b8af70faa 0x1d6c0448788800b 0x9457b8763000a) (w 0x14a002c00700ae 0x7c01e40258602 0x1602b8005003f 0x3a01cc47d0ded))) (q (q (w 0x19f430e884500ee 0x3234245875d175e 0x1f543b181150b76 0x15c0028b350072) (w 0x7c3c98003000e 0x1c24601400580ae 0x1642bb8004800f 0x12ec09187ca800b)) (q (w 0x122007c003191a 0xc397401f8006 0x3e080800e8073 0xf6c5c6403b8faa) (w 0xac07c8b0f0016 0xc263800508ee 0xac00e852e8057 0x1e4a00ec003098e)))) (q (q (q (w 0x73401f402b84be 0x1e4c01587e9050a 0x145408c87e48057 0xf40208724807b) (w 0x1423b817511c6 0xec0158c570006 0xee3d4802b18ae 0x98c2a38ad90ea1)) (q (w 0x73408c403d83c6 0x5d462b8515007a 0xc002847711c6 0xac01d87b70056) (w 0x21aa01dc7930f52 0x121a01ec1ef0242 0xac3d487ed05e6 0xb2015c0570076))) (q (q (w 0x197c2da402d8006 0x150c2a885e68077 0x25746198cca8083 0x4fa022c003098e) (w 0x7ec10b813d0182 0x37c06281e3008a 0x131c028847901e2 0x219401481b9000a)) (q (w 0x287c01b8041005a 0x6ca022c0030056 0x183c01d857f0736 0x1143f2874d1022) (w 0x219404d8101060a 0xb43f6830b0f52 0x287c01b80410fd2 0x10a016c7930056))))) (q (q (q (q (w 0x66201dc6b50e52 0x226413b81e51a3e 0x73400184c70e7e 0x315c3f48285003a) (w 0x26fc4378bba803b 0x1407886c3052a 0x4040168a1f0372 0xa423c87a90616)) (q (w 0xac00e88b30006 0x2ac406e80cc8083 0x144df886f0b12 0x1b0a021c003098e) (w 0x10401c8043052a 0x6e400e84791166 0x40401688650052 0x7601587a90616))) (q (q (w 0x9dc32988830075 0xc2c3e48bd5073a 0x24c04688388073 0x219400183dd1276) (w 0x13d42cc403b8056 0x38c2ea810d093e 0xc0417e83810272 0x1dc0ce822b1806)) (q (w 0x1b1445787051106 0x16ec12388ab002e 0xec3ec8973024e 0x145400182850072) (w 0xc2c080802d0fde 0x743f2874d0f52 0x78a00bc5ad0056 0x14001822911c6)))) (q (q (q (w 0x1edc48e87c8805b 0x1fa4069802d08da 0x219450f8029002e 0x1f943d4830b0202) (w 0x1a00bc02b003a 0x743a680171166 0x1e4c015830b0f52 0x129c45e400780ae)) (q (w 0xc009859f19ea 0xc0bf4017800a 0x2a543ea401d8062 0x9943f4402b8202) (w 0x5c016c12b0fde 0x20fc0044017899e 0x2600b8afb0fde 0x12ec3e480310165))) (q (q (w 0xc400e802b0faa 0x272004c0030012 0x249c013816307ce 0x14386843100ce) (w 0x3a00bc4c90006 0x2400b87d51396 0x12c02d4009800e 0x3e00280030a0e)) (q (w 0x5e01b84ab1535 0x2932004c0090f51 0x78c5b3807507da 0x14009859f19ea) (w 0x133c003802d0006 0x1423b802e8027 0x340c245401d8006 0x743ea8101001e))))))))) (q (q (q (q (q (q (w 0x232a009c0130a0e 0x22fc038800d08ee 0x7a006c0050006 0x1f404081ef043a) (w 0xc0417e87051132 0x1cdc2dd873f007e 0x343f482850e1e 0x2400985ad0992)) (q (w 0x11dc21d400d800e 0x22fc5668b7100e2 0xc052800501ca 0xbf453c8024803b) (w 0x8407b80fd0602 0x1f943a6801f0386 0x1cfc44c87ef0fce 0x1324001800d003a))) (q (q (w 0x1ea40048013000e 0x1ea42f680098f26 0x10c40308b60801b 0x129c2f340138006) (w 0x4c2c380d70a9e 0x1f22009c0030862 0x1f5408084bb009a 0x121a009c00d0026)) (q (w 0x122c3e88cf300ba 0x7612388830976 0x2fd401981ab0801 0x1fb445987c917aa) (w 0x1a9400e80e70fce 0x22dc00380090e7e 0x286200fc0030026 0x2ecc69480db051e)))) (q (q (q (w 0x3400f8003116e 0x28c099401f8026 0x18441828cb70fc2 0x39400186a3022a) (w 0x1f54080848b00e6 0x340048013003e 0x5040be400d8f52 0x24001801d0056)) (q (w 0x2c1400e401395a2 0x1f54080848b00de 0x4e3d480090026 0x1f643e4801103a5) (w 0x1fb424387ef0fce 0x16ec33e801d01fa 0x3400980030012 0x1d3a006c44d000e))) (q (q (w 0x10d4005884704c6 0xea41ea8c0d134e 0x360018005001a 0x343ea88b30229) (w 0x363d480090006 0xf2008c05d0915 0x3dc3f288830006 0x2f9c13e82810022)) (q (w 0x19f43f68305090e 0x3412388830b76 0x15c3c987a90012 0xa342648b408013) (w 0xa40028003002e 0x460328026801b 0x32417e80bb0d85 0x8dc0f681e71782))))) (q (q (q (q (w 0xe7c00d8277045e 0x226408087c917aa 0xc2c35186110e7e 0x240414283bd0032) (w 0x2194267800f0fd2 0x16ec38285ad0302 0x1c3f38a1f001a 0x4e23f80090f52)) (q (w 0x4c3f280150311 0x1ad444181010052 0xc2c3d482470e52 0x8dc50240138012) (w 0x198c250842513fe 0x1fbc3f387c917ea 0x91c35a8127118a 0x1a8c308873f0d4a))) (q (q (w 0x32aa00ac7d90616 0x105401a849f0696 0x9da00bc51d0456 0x1b540f280b118ce) (w 0x12f426184e91562 0x1cfc44c8003002e 0x30ac06a8011099e 0x13c41de801507ea)) (q (w 0x1fa40958901050a 0x219404d8029001e 0x1f9c3f785bb0e0a 0x287c006812712b6) (w 0x4c3ec80070006 0x2c4074400d8012 0xa5416083011562 0x1d344e281c31806)))) (q (q (q (w 0x4c00684c90fca 0x91c39f88831132 0x1c3f380290202 0xc004830b0f52) (w 0xa1408e400d8f26 0x1fbc00387e90256 0x1ea400687ed060a 0x2844fc89fe801f)) (q (w 0xe7c05d80c9078e 0x1f22008c73f0d4a 0x7b43a680110032 0xc140a88c0303ca) (w 0x287c0c087e708fe 0x220c080800d0fda 0x1c3518611048e 0x46004830b0f52))) (q (q (w 0x6c1e0882917e9 0x31c12a822f0a3e 0x19f4142890d0586 0x7043f440138b76) (w 0x300c0f3874d0026 0x1f9c2e5830502a2 0xc50f818110ca 0x49c4ad800d0fda)) (q (w 0x1ea400382471106 0x4e00880090616 0x1284212804713fd 0xc2c3e48bf50b7e) (w 0x1ad409388c50fce 0x184439f86a5048e 0x243ec80070d46 0x203c000800a802b)))))) (q (q (w 0x60028035135e 0x12f42848b650ad5 0x29240f1827b04d6 0xd2c03c80230712) (w 0x5461580d50002 0xa540f3874d001e 0x1fbc18281511806 0x19f444180110026)) (q (w 0x49c2dd824712b6 0x1f9c0018a1f0372 0xc2c3d4800710ca 0x1e4c004800d0fda) (w 0x5900ae 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h102 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z966 u81 81) u87 87),(R Z1984 u55 55),Z3321⟩,⟨(R u23 Z319 23),(R u32 (R u23 Z1187 23) 32),Z2281,Z3616⟩,⟨Z531,(R u32 Z1399 32),(R Z2670 u50 50),Z3817⟩,⟨Z671,(R u32 Z1618 32),Z2958,Z3956⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1009 82),Z2074,Z3445⟩,⟨Z385,Z1248,Z2339,Z3680⟩,⟨Z564,Z1436,(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨Z735,Z1765,Z2995,Z4034⟩⟩,⟨⟨(R u1 Z205 1),Z1059,(R u34 Z2119 34),Z3498⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3737⟩,⟨Z618,Z1478,(R (R Z2779 u38 38) u50 50),Z3885⟩,⟨(R u32 Z789 32),Z1852,(R (R Z3119 u123 123) u128 128),Z4061⟩⟩,⟨⟨Z244,(R u82 Z1115 82),Z2205,Z3574⟩,⟨Z497,Z1341,Z2624,Z3791⟩,⟨Z648,(R u32 Z1516 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3928⟩,⟨(R u82 Z910 82),Z1894,(R (R Z3224 u125 125) u128 128),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z974 18),(R (R Z2007 u104 104) u119 119),Z3327⟩,⟨Z330,(R u32 Z1197 32),(R Z2300 u61 61),Z3620⟩,⟨Z541,Z1404,Z2680,Z3830⟩,⟨Z703,(R u32 (R Z1628 u31 31) 32),(R (R Z2964 u123 123) u125 125),Z3964⟩⟩,⟨⟨(R u65 Z127 65),Z1021,Z2083,Z3463⟩,⟨(R Z402 u104 104),(R Z1259 u17 17),(R u102 Z2364 102),Z3690⟩,⟨Z593,Z1447,(R (R Z2748 u119 119) u125 125),Z3861⟩,⟨(R Z750 u31 31),Z1789,(R (R Z3016 u106 106) u114 114),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1076,(R u34 Z2131 34),Z3517⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨Z622,(R Z1498 u125 125),(R u102 Z2787 102),Z3901⟩,⟨Z804,Z1872,(R Z3123 u128 128),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z287,Z1126,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z513,Z1355,(R (R Z2642 u119 119) u123 123),Z3795⟩,⟨Z653,Z1534,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3935⟩,⟨(R u23 Z924 23),(R u102 (R u98 Z1937 98) 102),(R Z3229 u128 128),(R (R Z4137 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z985 18),(R u40 Z2017 40),Z3337⟩,⟨Z341,(R (R Z1229 u87 87) u96 96),Z2320,Z3639⟩,⟨Z546,(R u32 Z1412 32),(R (R Z2697 u100 100) u114 114),Z3837⟩,⟨Z720,(R u34 Z1720 34),Z2971,Z3971⟩⟩,⟨⟨Z139,Z1032,Z2102,Z3469⟩,⟨Z406,Z1268,(R u63 Z2394 63),Z3706⟩,⟨Z600,Z1464,(R (R Z2752 u119 119) u125 125),Z3873⟩,⟨(R u95 Z762 95),(R (R Z1794 u97 97) u100 100),(R Z3093 u59 59),Z4048⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1087 18),Z2174,Z3538⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2598,Z3765⟩,⟨Z632,(R u32 Z1503 32),Z2794,Z3912⟩,⟨(R (R Z826 u96 96) u112 112),(R u102 Z1880 102),Z3196,Z4112⟩⟩,⟨⟨(R u23 Z306 23),(R u23 Z1141 23),Z2231,Z3593⟩,⟨Z519,(R (R Z1367 u31 31) u59 59),Z2647,Z3803⟩,⟨Z660,Z1546,Z2932,Z3939⟩,⟨(R u23 Z936 23),(R u102 (R u98 Z1950 98) 102),(R u63 Z3266 63),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z999 82),Z2064,Z3424⟩,⟨(R Z352 u87 87),Z1239,(R (R Z2326 u111 111) u125 125),Z3649⟩,⟨Z554,Z1424,Z2719,Z3845⟩,⟨Z724,Z1752,(R Z2989 u50 50),Z3977⟩⟩,⟨⟨Z184,Z1043,(R (R Z2111 u97 97) u106 106),Z3491⟩,⟨(R u1 Z421 1),(R Z1282 u81 81),(R u63 Z2401 63),Z3724⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),Z2762,Z3881⟩,⟨Z777,(R u34 Z1802 34),Z3112,Z4055⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1107 82),(R Z2193 u59 59),Z3553⟩,⟨Z472,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z638,Z1510,Z2859,Z3917⟩,⟨(R u18 Z890 18),(R u102 Z1887 102),(R Z3201 u61 61),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z315,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3602⟩,⟨Z525,(R Z1391 u123 123),Z2655,Z3809⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨Z952,(R u40 Z1962 40),(R u63 (R u32 Z3273 32) 63),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4167,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z970,Z1997,Z3323⟩,⟨(R u23 Z320 23),(R u32 (R u23 Z1190 23) 32),Z2283,Z3617⟩,⟨Z532,(R u32 Z1400 32),(R Z2671 u50 50),Z3823⟩,⟨Z694,(R u32 Z1620 32),(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1010 82),Z2076,Z3451⟩,⟨Z391,Z1251,(R (R Z2351 u38 38) u48 48),Z3683⟩,⟨Z565,Z1440,Z2736,Z3858⟩,⟨(R Z747 u31 31),Z1766,Z2998,Z4038⟩⟩,⟨⟨(R u1 Z206 1),Z1069,(R u34 Z2122 34),Z3500⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3738⟩,⟨Z619,(R u95 Z1484 95),Z2781,Z3886⟩,⟨(R u32 Z791 32),Z1866,(R (R Z3120 u123 123) u128 128),Z4063⟩⟩,⟨⟨Z275,(R u82 Z1119 82),Z2211,Z3575⟩,⟨(R (R Z509 u66 66) u106 106),Z1343,Z2630,Z3792⟩,⟨Z650,Z1525,(R (R Z2907 u119 119) u128 128),Z3929⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1898,(R (R Z3225 u125 125) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3328⟩,⟨Z331,(R u32 Z1200 32),(R Z2302 u61 61),Z3632⟩,⟨Z542,(R u32 Z1406 32),Z2682,Z3832⟩,⟨Z707,(R u32 (R Z1629 u31 31) 32),Z2965,Z3965⟩⟩,⟨⟨(R u65 Z128 65),Z1023,(R Z2086 u33 33),Z3464⟩,⟨(R Z403 u104 104),(R Z1260 u17 17),Z2365,Z3691⟩,⟨Z594,Z1452,(R Z2749 u119 119),Z3863⟩,⟨(R u95 Z753 95),Z1790,(R (R Z3017 u106 106) u114 114),Z4044⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1077 18),(R u34 Z2134 34),Z3521⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3747⟩,⟨Z628,Z1500,Z2788,Z3902⟩,⟨Z805,(R (R Z1874 u33 33) u38 38),Z3177,Z4108⟩⟩,⟨⟨(R u102 Z288 102),(R u23 Z1130 23),(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z515,(R (R Z1363 u31 31) u59 59),(R Z2644 u123 123),Z3799⟩,⟨Z654,Z1535,(R (R Z2911 u104 104) u128 128),Z3936⟩,⟨Z926,(R u102 (R u98 Z1938 98) 102),(R u63 Z3235 63),(R (R Z4138 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z995,(R u40 Z2021 40),Z3339⟩,⟨Z344,(R (R Z1230 u87 87) u96 96),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z547,(R u32 Z1413 32),(R (R Z2699 u100 100) u114 114),Z3839⟩,⟨Z721,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),Z2972,(R (R Z3972 u48 48) u112 112)⟩⟩,⟨⟨Z158,(R u23 Z1037 23),Z2103,Z3471⟩,⟨(R u1 Z411 1),Z1271,(R u63 Z2396 63),Z3716⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),Z2753,Z3874⟩,⟨(R u95 Z764 95),(R (R Z1795 u97 97) u100 100),(R Z3094 u59 59),Z4049⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1089 18),Z2179,Z3539⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2604,Z3771⟩,⟨Z633,(R u32 Z1504 32),(R u102 Z2795 102),Z3913⟩,⟨(R (R Z827 u96 96) u112 112),(R u102 Z1881 102),(R Z3198 u61 61),Z4113⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2233,Z3594⟩,⟨Z520,(R u95 Z1368 95),Z2652,Z3805⟩,⟨Z663,(R Z1547 u96 96),(R (R Z2933 u59 59) u61 61),Z3940⟩,⟨Z937,(R (R u102 Z1955 102) u104 104),(R u63 (R u32 Z3268 32) 63),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1000 82),Z2065,Z3427⟩,⟨Z353,Z1242,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z556,Z1428,(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨Z725,Z1754,(R Z2990 u50 50),Z3978⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R Z1048 u17 17),(R (R Z2112 u97 97) u106 106),Z3493⟩,⟨(R u1 Z423 1),(R Z1285 u81 81),(R u63 Z2402 63),Z3725⟩,⟨Z615,(R u95 Z1474 95),Z2768,Z3882⟩,⟨(R u32 Z780 32),(R u40 (R u34 Z1810 34) 40),Z3113,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R Z2195 u59 59),Z3559⟩,⟨Z486,(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z643,(R u32 Z1512 32),Z2872,Z3919⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u102 Z1888 102),Z3221,Z4127⟩⟩,⟨⟨(R u23 Z316 23),Z1182,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3613⟩,⟨Z528,Z1394,Z2656,Z3810⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),Z2946,Z3951⟩,⟨Z953,(R u40 Z1965 40),Z3317,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z971 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3324⟩,⟨Z322,(R u32 (R u23 Z1191 23) 32),(R Z2297 u61 61),Z3618⟩,⟨Z534,(R u32 Z1401 32),(R Z2673 u50 50),Z3826⟩,⟨Z701,(R u32 Z1623 32),(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1011 82),Z2077,Z3460⟩,⟨Z400,Z1254,(R (R Z2355 u38 38) u48 48),Z3684⟩,⟨Z588,(R Z1441 u96 96),Z2745,Z3859⟩,⟨(R Z748 u31 31),(R Z1768 u33 33),Z3004,Z4039⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1070 u81 81) u87 87),(R u34 Z2125 34),Z3505⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3739⟩,⟨Z620,(R u95 Z1485 95),(R u102 Z2782 102),Z3896⟩,⟨(R u32 Z794 32),Z1867,(R Z3121 u123 123),Z4064⟩⟩,⟨⟨(R u102 Z277 102),(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨(R (R Z510 u66 66) u106 106),Z1344,Z2636,Z3793⟩,⟨Z651,Z1532,(R (R Z2908 u104 104) u119 119),(R (R Z3931 u48 48) u112 112)⟩,⟨Z917,(R Z1904 u97 97),(R (R Z3226 u125 125) u128 128),(R (R Z4135 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z982 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3333⟩,⟨Z333,Z1224,Z2307,Z3633⟩,⟨Z543,(R u32 Z1407 32),Z2691,Z3833⟩,⟨Z718,(R u32 (R Z1630 u31 31) 32),Z2966,Z3969⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1025 23),(R Z2088 u33 33),Z3465⟩,⟨(R Z404 u104 104),Z1264,(R u102 Z2375 102),Z3696⟩,⟨Z597,Z1453,(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨(R u95 Z756 95),Z1791,Z3071,Z4045⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1081 18),Z2170,Z3524⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z630,(R u32 Z1501 32),(R u102 Z2789 102),Z3906⟩,⟨Z808,(R (R Z1875 u33 33) u38 38),Z3194,Z4109⟩⟩,⟨⟨(R u102 Z293 102),(R u23 Z1132 23),Z2223,Z3589⟩,⟨Z517,(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z657,Z1536,Z2912,Z3937⟩,⟨(R u23 Z934 23),(R u102 (R u98 Z1948 98) 102),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z4139 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z997 82),(R (R u40 (R Z2033 u38 38) 40) u48 48),Z3341⟩,⟨(R Z347 u87 87),Z1235,(R Z2324 u111 111),Z3642⟩,⟨Z548,Z1418,Z2700,Z3840⟩,⟨Z722,Z1746,Z2977,Z3975⟩⟩,⟨⟨Z172,(R u23 Z1038 23),Z2106,Z3488⟩,⟨(R u1 Z417 1),Z1277,(R u63 Z2398 63),Z3719⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),Z2755,Z3875⟩,⟨(R u95 Z767 95),(R (R Z1796 u97 97) u100 100),(R Z3096 u59 59),Z4053⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1094 18),Z2185,Z3540⟩,⟨Z455,(R u82 Z1325 82),Z2610,Z3773⟩,⟨Z634,Z1507,(R u102 Z2799 102),Z3914⟩,⟨(R (R Z828 u96 96) u112 112),(R u102 Z1882 102),(R Z3199 u61 61),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2249 u48 48),Z3595⟩,⟨Z522,(R u95 Z1372 95),Z2653,Z3806⟩,⟨Z664,(R Z1548 u96 96),(R (R Z2934 u59 59) u61 61),Z3944⟩,⟨(R Z941 u17 17),Z1958,(R u63 Z3269 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1007 82),Z2067,Z3432⟩,⟨Z380,Z1245,Z2329,Z3665⟩,⟨Z558,Z1429,(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨Z726,Z1763,(R Z2991 u50 50),Z3979⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1057,(R (R Z2114 u97 97) u106 106),Z3495⟩,⟨(R u1 Z424 1),(R Z1286 u81 81),Z2488,Z3733⟩,⟨Z616,(R u95 Z1475 95),(R (R Z2776 u38 38) u50 50),Z3883⟩,⟨(R u32 Z783 32),(R u40 (R u34 Z1811 34) 40),Z3117,Z4059⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),(R Z2196 u59 59),Z3560⟩,⟨Z488,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z645,(R u32 Z1513 32),(R Z2881 u55 55),Z3923⟩,⟨(R u82 Z906 82),Z1892,Z3222,Z4128⟩⟩,⟨⟨(R u23 Z317 23),(R u32 (R u23 Z1184 23) 32),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3614⟩,⟨Z529,(R u32 Z1395 32),Z2664,Z3813⟩,⟨Z669,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2947,(R (R Z3952 u48 48) u112 112)⟩,⟨Z963,(R u40 Z1967 40),Z3318,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z972 18),(R (R Z2006 u104 104) u111 111),Z3325⟩,⟨Z328,(R u23 Z1192 23),(R Z2299 u61 61),Z3619⟩,⟨Z539,Z1403,Z2678,Z3829⟩,⟨Z702,(R u32 Z1624 32),(R (R Z2961 u123 123) u125 125),Z3960⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1012 82),Z2080,Z3462⟩,⟨(R Z401 u104 104),(R Z1256 u17 17),(R u102 Z2363 102),Z3686⟩,⟨Z590,(R Z1442 u96 96),(R (R Z2747 u119 119) u125 125),Z3860⟩,⟨(R Z749 u31 31),(R Z1769 u33 33),(R (R Z3015 u106 106) u114 114),Z4040⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1072 u81 81) u87 87),(R u34 Z2128 34),Z3512⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2525,Z3742⟩,⟨Z621,(R u95 Z1487 95),Z2783,Z3897⟩,⟨(R Z799 u48 48),Z1868,(R (R Z3122 u123 123) u128 128),Z4104⟩⟩,⟨⟨(R u102 Z282 102),(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z512,Z1349,(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨Z652,Z1533,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3934⟩,⟨(R u23 Z922 23),(R u102 (R u98 Z1936 98) 102),(R (R Z3227 u125 125) u128 128),(R (R Z4136 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨Z335,Z1227,Z2309,Z3635⟩,⟨Z545,(R u32 Z1411 32),(R (R Z2696 u100 100) u114 114),Z3835⟩,⟨Z719,(R u32 (R Z1631 u31 31) 32),Z2969,Z3970⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1027 23),(R Z2089 u33 33),Z3467⟩,⟨(R Z405 u104 104),Z1265,(R (R Z2378 u106 106) u112 112),Z3704⟩,⟨Z599,Z1455,(R Z2751 u125 125),Z3868⟩,⟨(R u95 Z758 95),Z1792,(R Z3092 u59 59),Z4046⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1083 18),Z2172,Z3536⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2594,Z3763⟩,⟨Z631,(R u32 Z1502 32),(R u102 Z2793 102),(R (R Z3909 u48 48) u112 112)⟩,⟨Z814,(R (R Z1877 u33 33) u38 38),Z3195,Z4110⟩⟩,⟨⟨Z300,(R u23 Z1135 23),Z2226,Z3591⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z659,Z1545,Z2922,Z3938⟩,⟨(R u23 Z935 23),(R u102 (R u98 Z1949 98) 102),(R u63 Z3265 63),(R (R Z4140 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z998 82),(R (R u40 (R Z2037 u38 38) 40) u48 48),Z3384⟩,⟨(R Z349 u87 87),Z1236,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z551,Z1423,Z2710,Z3841⟩,⟨Z723,Z1751,Z2978,Z3976⟩⟩,⟨⟨Z173,(R u23 Z1039 23),Z2109,Z3489⟩,⟨(R u1 Z420 1),Z1280,(R u63 Z2399 63),Z3722⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2757,Z3880⟩,⟨(R Z772 u111 111),(R u34 Z1801 34),Z3111,Z4054⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1103 82),(R Z2191 u59 59),Z3543⟩,⟨Z471,(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z637,Z1509,(R Z2801 u114 114),Z3916⟩,⟨(R (R Z829 u96 96) u112 112),(R u102 Z1886 102),(R Z3200 u61 61),Z4121⟩⟩,⟨⟨(R u23 Z314 23),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2259,Z3596⟩,⟨Z524,(R u95 Z1384 95),Z2654,Z3808⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),(R (R Z2935 u59 59) u61 61),Z3945⟩,⟨Z951,(R u40 Z1959 40),(R u63 (R u32 Z3271 32) 63),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1008 82),Z2070,Z3439⟩,⟨Z382,Z1247,Z2335,Z3670⟩,⟨Z559,Z1430,(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨Z729,Z1764,Z2992,Z3980⟩⟩,⟨⟨Z194,Z1058,(R (R Z2115 u97 97) u106 106),Z3496⟩,⟨(R u1 Z426 1),Z1288,Z2499,Z3735⟩,⟨Z617,(R u95 Z1476 95),(R (R Z2778 u38 38) u50 50),Z3884⟩,⟨(R u32 Z785 32),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),Z2198,Z3572⟩,⟨Z491,(R u82 Z1334 82),Z2623,Z3789⟩,⟨Z646,(R u32 Z1515 32),Z2898,Z3924⟩,⟨(R u82 Z907 82),Z1893,Z3223,Z4129⟩⟩,⟨⟨Z318,(R u23 Z1186 23),Z2276,Z3615⟩,⟨Z530,Z1398,Z2665,Z3816⟩,⟨Z670,(R u32 Z1617 32),Z2948,Z3955⟩,⟨(R (R Z964 u81 81) u87 87),Z1971,Z3319,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
