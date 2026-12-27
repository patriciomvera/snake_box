import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2569746 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 6241820755) (lf 8658034785)) (node (node (lf 25840603766799) (lf 15369683030) (lf 25840603766799) (lf 25840603766799)) (lf 63225475784723) (lf 16980353237) (lf 3309881)) (node (lf 100615582834835) (lf 1532061) (lf 132506789159081) (lf 3178861)) (node (lf 10805813393) (lf 15772262603) (lf 1099011914909499570) (lf 15369175064))) (node (node (node (lf 4765048839) (lf 136351119769646) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 48934106587207) (lf 3244303)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 6789122479188201341064) (lf 614467) (lf 62129722712141) (lf 3342709)) (node (lf 1482921) (lf 14832771277) (lf 9298276040562678857908) (lf 10469769244))) (node (node (node (lf 110512261243017) (lf 12482887738) (lf 110512261243017) (lf 110512261243017)) (lf 1360112928808026126) (lf 66526426882073) (lf 3178789)) (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 12282290327) (lf 1876195) (lf 3408215)) (node (lf 12550627475) (lf 56630687948871) (lf 139104396091565) (lf 3506559)) (node (lf 96218610196615) (lf 62127843434573) (lf 66528306077785) (lf 14362001438))) (node (node (node (lf 13624369291) (lf 15704342595) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 14832787659) (lf 3457327)) (node (lf 117108525703317) (lf 16711622837) (lf 1908841) (lf 3309923)) (node (lf 17044242358287) (lf 7047028745) (lf 132506722107568) (lf 131951059927056)) (node (lf 12416524455) (lf 131955422724240) (lf 68727329366109) (lf 639011)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 7852499029) (lf 3195139)) (node (node (lf 43432789794827) (lf 133055269191766) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 16980353181) (lf 3473723)) (node (lf 819738705199775878) (lf 16980074669) (lf 59930565173291) (lf 3285391)) (node (lf 352291) (lf 1679437) (lf 66528306159669) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 12214452278) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 12617996333166656897046) (lf 3211543)) (node (node (lf 82209907356971112272592904) (lf 16108003440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1482931) (lf 63229100089443) (lf 3244363)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 59930564993069) (lf 3449251)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 2039991) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 53332287234073) (lf 3326245)) (node (node (lf 12013707411) (lf 133057014022256) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 1892455) (lf 3539287)) (node (lf 51129237069845) (lf 98530627489893313900199942) (lf 1974385) (lf 9663922192)) (node (lf 127005338427527) (lf 62127843434513) (lf 70926621024313) (lf 15435874334))) (node (node (node (lf 9887797121270329483274) (lf 14362001486) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849681) (lf 14765605018) (lf 3244337)) (node (lf 17044108140551) (lf 1531963) (lf 66527500755017) (lf 3424615)) (node (lf 10551960965571011592206) (lf 14564335817) (lf 64329148424243) (lf 85772107743256)) (node (lf 15637815465) (lf 63227757748243) (lf 1711438235534458972) (lf 786467)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 16443416787) (lf 3326211)) (node (node (lf 43433863536647) (lf 1876064) (lf 43433863536647) (lf 43433863536647)) (lf 102816485367955) (lf 6376054863) (lf 3547567)) (node (lf 31338296188951) (lf 2072749) (lf 1630361895557480490) (lf 3482023)) (node (lf 1400995) (lf 6241787981) (lf 68727597867061) (lf 10469269532))) (node (node (node (lf 13745036271623) (lf 15369420854) (lf 13745036271623) (lf 13745036271623)) (lf 1941677) (lf 972895731106496662) (lf 3440925)) (node (node (lf 6493974569610265067656) (lf 16644874360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 1053968771944571042) (lf 3440975)) (node (lf 17044376608779) (lf 1745101) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 56628540153895) (lf 43435743043599) (lf 1892567) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 136903762043081) (lf 3162411)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 66524279119897) (lf 1612345848116297798) (lf 3375457)) (node (lf 10537361549) (lf 1646665) (lf 13577380161132188991568) (lf 102264245534736)) (node (lf 3288670247) (lf 62128917192777) (lf 13872528070710125068344) (lf 16643981342))) (node (node (node (lf 112710479126669) (lf 15435874382) (lf 112710479126669) (lf 112710479126669)) (lf 11879653521) (lf 68725987057749) (lf 3359031)) (node (lf 30238650327059) (lf 172627285327898) (lf 108807456308923179341512744) (lf 3178857)) (node (lf 53328528793629) (lf 14564270217) (lf 1666395641519685682) (lf 95667712540696)) (node (lf 1400875) (lf 16309199059) (lf 16980549853) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 8633859947400709554314) (lf 16443482325) (lf 3514795)) (node (node (lf 96216999387271) (lf 16241279072) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 53332555800609) (lf 3260741)) (node (lf 84122774184073) (lf 1515681) (lf 129758144315562) (lf 3506547)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 139104664576213) (lf 102265050841116))) (node (node (node (lf 110511187370119) (lf 133053121708086) (lf 110511187370119) (lf 110511187370119)) (lf 25841409253391) (lf 53332287348809) (lf 3440927)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 1396146674501828646) (lf 827491) (lf 3162451)) (node (lf 10404224881745549475850) (lf 1630279) (lf 132507057873101) (lf 3383707)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 2039929) (lf 12214255646))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 11216124826914660876304) (lf 136903761928345) (lf 3326251)) (node (lf 1220629) (lf 12416639145) (lf 128108608643239) (lf 3514795)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 132507057856689) (lf 9664462864)) (node (lf 3825606697) (lf 132505178546321) (lf 16712016057) (lf 12214255651))) (node (node (node (lf 17043571204107) (lf 16643981390) (lf 17043571204107) (lf 17043571204107)) (lf 1466419) (lf 68725987057693) (lf 3522871)) (node (lf 47830836371463) (lf 12550758555) (lf 132506789404841) (lf 3391851)) (node (lf 53328528777241) (lf 58829174317131) (lf 16309313747) (lf 10201186328)) (node (lf 32438747488267) (lf 16309182611) (lf 8658067577) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 7852433491) (lf 8657969249)) (node (node (lf 43432789811215) (lf 126458199326806) (lf 43432789811215) (lf 43432789811215)) (lf 32439284424723) (lf 14832803997) (lf 3326265)) (node (lf 118207768879251) (lf 2072763) (lf 9150666052579048063176) (lf 3244397)) (node (lf 10805780625) (lf 13758980235) (lf 2007157) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 48934106488855) (lf 3490065)) (node (node (lf 44533509398541) (lf 15704342629) (lf 44533509398541) (lf 44533509398541)) (lf 7852171315) (lf 106390194929471084095471648) (lf 3424585)) (node (lf 7969714099905612644488) (lf 680003) (lf 62129722712109) (lf 3252619)) (node (lf 1876137) (lf 15906513101) (lf 2040051) (lf 10469810204))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218744414351) (lf 66526963769429) (lf 3195173)) (node (node (lf 5570256915) (lf 133056611369066) (lf 5570256915) (lf 5570256915)) (lf 828762948696850582) (lf 1908965) (lf 3424599)) (node (lf 12550627467) (lf 47834057990151) (lf 8855504637150434525356) (lf 3539327)) (node (lf 127005338443943) (lf 53331750412361) (lf 66528306077753) (lf 786462))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 14832787611) (lf 3506479)) (node (lf 954862087519248530) (lf 12416524441) (lf 66528037642343) (lf 3342691)) (node (lf 10551960966121102983190) (lf 99135754527527676485877768) (lf 1990771) (lf 133050571571216)) (node (lf 15637749927) (lf 1728595) (lf 14020102025498824900700) (lf 1335374)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 6241820693) (lf 3227907)) (node (node (lf 43433863536651) (lf 136353804124246) (lf 43433863536651) (lf 43433863536651)) (lf 92484965266054652776169490) (lf 6510338135) (lf 3506491)) (node (lf 963853893275631750) (lf 1482909) (lf 1630362445917470794) (lf 3375473)) (node (lf 417827) (lf 5436448843) (lf 68727329415253) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 12617996333166656798742) (lf 3424537)) (node (node (lf 82209907429036952849072136) (lf 16241279077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515701) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 7969822190145161560200) (lf 1679561) (lf 68727060930637) (lf 3187075)) (node (lf 1368103) (lf 44535523139655) (lf 1990887) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 66526963769369) (lf 3211559)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 57731273482311) (lf 3244381)) (node (lf 10478164982626875817996) (lf 98531217785703672605851654) (lf 62129722695761) (lf 10939924496)) (node (lf 8486322021408760414342) (lf 62128917192781) (lf 70926620893241) (lf 15704342558))) (node (node (node (lf 86321394720907) (lf 786510) (lf 86321394720907) (lf 86321394720907)) (lf 11879686289) (lf 120960373571738) (lf 3277107)) (node (lf 30238650343447) (lf 32439015923739) (lf 66527500754985) (lf 3457383)) (node (lf 1318945) (lf 15638077641) (lf 63228563054643) (lf 10200793112)) (node (lf 15637881001) (lf 12470386349580669698066) (lf 14020102025498824900700) (lf 1335392)))) (node (node (node (node (lf 1006706695) (lf 11677728814) (lf 1006706695) (lf 1006706695)) (lf 129205167022219) (lf 14295916693) (lf 3350935)) (node (node (lf 43433863667727) (lf 15435874400) (lf 43433863667727) (lf 43433863667727)) (lf 133603213615283) (lf 6376054815) (lf 3178821)) (node (lf 48932092846103) (lf 2072733) (lf 130307900137643) (lf 3391859)) (node (lf 1466531) (lf 7315529805) (lf 112434676543674628493180980) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 1777753) (lf 3522845)) (node (node (lf 7674566190327676371080) (lf 16912449637) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772796951) (lf 1089997568963535010) (lf 3457359)) (node (lf 32437673631771) (lf 1876173) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 30239724199943) (lf 12322848423588720623686) (lf 1892535) (lf 286750))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 119311441666201) (lf 3244331)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 66524279021593) (lf 1612345848116297766) (lf 3408225)) (node (lf 10537312397) (lf 5436416071) (lf 13577380161132188991536) (lf 9664225296)) (node (lf 3825541159) (lf 53331750363153) (lf 13872528070709319761976) (lf 16912449566))) (node (node (node (lf 918828891648401546) (lf 15704342606) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174686377) (lf 53332555767837) (lf 3408183)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 18144022437905) (lf 15638012041) (lf 1666395090623021106) (lf 100065759117336)) (node (lf 32438747504683) (lf 14295916691) (lf 16980484317) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 128654538260526) (lf 4764852231) (lf 4764852231)) (lf 8633913990596238000266) (lf 14832803989) (lf 3547567)) (node (node (lf 79174434898054) (lf 16643981408) (lf 79174434898054) (lf 79174434898054)) (lf 8929043885775664726162) (lf 53332555735073) (lf 3293509)) (node (lf 101715094462613) (lf 1450145) (lf 129207784521898) (lf 3539315)) (node (lf 1384611) (lf 14832738507) (lf 139104933028053) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 66526963769431) (lf 3473695)) (node (node (lf 1812127763) (lf 133056342933606) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828630) (lf 860261) (lf 3277139)) (node (lf 10537361555) (lf 47834058006599) (lf 132507057873069) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 70926621122665) (lf 12482723870))) (node (node (node (lf 11476787339) (lf 786499) (lf 11476787339) (lf 11476787339)) (lf 11879702701) (lf 1117012018962530504) (lf 3359023)) (node (lf 10182981059645284720658) (lf 12416639129) (lf 15638257831) (lf 3539297)) (node (lf 18144022454295) (lf 7047094345) (lf 132506990739664) (lf 15369109520)) (node (lf 7046832169) (lf 131955422757064) (lf 136905641238745) (lf 12215148598))) (node (node (node (lf 25839664226315) (lf 16912449614) (lf 25839664226315) (lf 25839664226315)) (lf 32439284441139) (lf 68725718556701) (lf 3178809)) (node (lf 47832447049751) (lf 102816283967642) (lf 128108608430249) (lf 3441003)) (node (lf 53328528777233) (lf 58829174300683) (lf 16309313715) (lf 117657945423896)) (node (lf 58827831894059) (lf 1089988771796639890) (lf 8658067569) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 6241853525) (lf 3162371)) (node (node (lf 43433863553039) (lf 128657222615126) (lf 43433863553039) (lf 43433863553039)) (lf 63225878470707) (lf 16980353229) (lf 3391803)) (node (lf 100615582834823) (lf 12550840477) (lf 9150634525732254580904) (lf 3309933)) (node (lf 88521156264080) (lf 15772246155) (lf 68727597867123) (lf 128653061865496))) (node (node (node (lf 10134560903) (lf 102266795671606) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 47834326425623) (lf 3178773)) (node (node (lf 44533509398537) (lf 15705350250) (lf 44533509398537) (lf 44533509398537)) (lf 7852204085) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 7969822190145161576596) (lf 811075) (lf 68726792478797) (lf 3375481)) (node (lf 1876141) (lf 14027432077) (lf 2040039) (lf 15369207836))) (node (node (node (lf 1138699) (lf 12483035194) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 53332287332377) (lf 3227941)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 1941733) (lf 3473751)) (node (lf 1286173) (lf 56630151012359) (lf 9298226494919463764140) (lf 83572547584016)) (node (lf 100617059360903) (lf 62128917192783) (lf 66528305946681) (lf 827422))) (node (node (node (lf 7453250302387237781643) (lf 16241279043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702673) (lf 14765670602) (lf 3522863)) (node (lf 1237015) (lf 16711622825) (lf 62129454243913) (lf 3359079)) (node (lf 10551960966121102983182) (lf 14027399367) (lf 64329148555347) (lf 136349106503696)) (node (lf 12416589993) (lf 63227757764691) (lf 1711438235534524524) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 14564368595) (lf 3260675)) (node (node (lf 25840603750407) (lf 138552827412566) (lf 25840603750407) (lf 25840603750407)) (lf 92487031301390908245950482) (lf 6510338127) (lf 3522875)) (node (lf 963870385950048390) (lf 2072757) (lf 1630362445917470762) (lf 3441009)) (node (lf 811043) (lf 6241755211) (lf 68727329415221) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 12214599734) (lf 13355835527) (lf 13355835527)) (lf 1450157) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 114909770817679) (lf 16242221170) (lf 114909770817679) (lf 114909770817679)) (lf 1482901) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 1269787) (lf 1745097) (lf 68727060930605) (lf 3219847)) (node (lf 30239724216359) (lf 44535523139599) (lf 1990871) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 136903762043093) (lf 3260711)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 57731273482279) (lf 3342685)) (node (lf 10478164982626875768844) (lf 98531217821732469624815622) (lf 62129722695729) (lf 95667175669776)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 13872528070710125199448) (lf 16107044894))) (node (node (node (lf 112710479093899) (lf 827470) (lf 112710479093899) (lf 112710479093899)) (lf 16174686381) (lf 14094516378) (lf 3309875)) (node (lf 47830836387863) (lf 172627285393450) (lf 66528037642313) (lf 3506535)) (node (lf 18144022470681) (lf 14027399305) (lf 1666395641519816786) (lf 10200834072)) (node (lf 15637749897) (lf 12470512450370236071954) (lf 139104664527069) (lf 1876003)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 6862972516324592599178) (lf 14832836821) (lf 3449251)) (node (node (lf 81605370723237347941498886) (lf 15704342624) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 133603213631667) (lf 6375989279) (lf 3195205)) (node (lf 84628054252200188107210772) (lf 1135009372759752860) (lf 129758144512202) (lf 3424627)) (node (lf 1859747) (lf 7315628109) (lf 112434676557187076642734132) (lf 95667980976156))) (node (node (node (lf 92918464454791) (lf 128655075131446) (lf 92918464454791) (lf 92918464454791)) (lf 26941189349415) (lf 53332287348821) (lf 3359007)) (node (node (lf 7674638256168252850312) (lf 16913309820) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772698647) (lf 1089999767986790562) (lf 3490127)) (node (lf 32437673615379) (lf 1876181) (lf 110016824881924623227781164) (lf 3441021)) (node (lf 56628540203047) (lf 100948774286038799349235726) (lf 1761463) (lf 1335326))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 62125695688745) (lf 136903762043033) (lf 3260715)) (node (lf 14161436819) (lf 11511025036863824265240) (lf 1612345848116068390) (lf 3440993)) (node (lf 14832345237) (lf 5973286983) (lf 13577380161132188794928) (lf 9664315408)) (node (lf 2751782921) (lf 62128917192721) (lf 16712114409) (lf 11677319203))) (node (node (node (lf 918828892453707914) (lf 16107044942) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 68725987057741) (lf 3424567)) (node (lf 47832446984211) (lf 12550824107) (lf 136905372803303) (lf 3309929)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 16443662563) (lf 102264782405656)) (node (lf 58827026571307) (lf 16309215443) (lf 139104597410012) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 16443416725) (lf 3383707)) (node (node (lf 95667176464522) (lf 16912449632) (lf 95667176464522) (lf 95667176464522)) (lf 8929061900174174208146) (lf 53332287299617) (lf 3342661)) (node (lf 119307280507029) (lf 12349472928) (lf 1941613) (lf 3178869)) (node (lf 1417379) (lf 15906480331) (lf 139104933028021) (lf 10469621788))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417102) (lf 53332287348761) (lf 3490079)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 1396146674501730326) (lf 893029) (lf 3342675)) (node (lf 10537361547) (lf 56630151028807) (lf 139104127639757) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 70926621122649) (lf 548894))) (node (node (node (lf 13624270987) (lf 1876035) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 977398781112287384) (lf 3408175)) (node (lf 86321931657363) (lf 16711622839) (lf 15504007335) (lf 3162467)) (node (lf 18144022454287) (lf 5436416009) (lf 132506990739632) (lf 126453501706256)) (node (lf 7046897705) (lf 114912656949392) (lf 1121530463204868280) (lf 12482723875))) (node (node (node (lf 17043571204103) (lf 14362083414) (lf 17043571204103) (lf 17043571204103)) (lf 63225610018867) (lf 68725718491165) (lf 3211577)) (node (lf 47832446984199) (lf 1532085) (lf 136905372803273) (lf 3457387)) (node (lf 53328528744465) (lf 12175202411205714526218) (lf 16309182643) (lf 10201333784)) (node (lf 58827026554891) (lf 1744981) (lf 8658067553) (lf 16241279011))))) (node (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 7852466261) (lf 3187075)) (node (node (lf 25840603750411) (lf 131955757547606) (lf 25840603750411) (lf 25840603750411)) (lf 63225610002451) (lf 14832738461) (lf 3440955)) (node (lf 118207768879239) (lf 16980074677) (lf 1925227) (lf 3342701)) (node (lf 319523) (lf 128656552321162) (lf 66528306159701) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 12617996333166656897094) (lf 3326229)) (node (node (lf 82208726765350394861289480) (lf 16107044965) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11363716797751741530132) (lf 1859683) (lf 3195211)) (node (lf 7969822186296669536392) (lf 630857) (lf 68726792478765) (lf 3424633)) (node (lf 1876149) (lf 15906611405) (lf 2040023) (lf 126454307012636))) (node (node (node (lf 2885787659) (lf 12483076154) (lf 2885787659) (lf 2885787659)) (lf 96768768688294) (lf 66526963769417) (lf 3309861)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 2007269) (lf 3490135)) (node (lf 51129505521691) (lf 56630687883271) (lf 9298240007367613317292) (lf 85771570872336)) (node (lf 127005875364007) (lf 53331750412305) (lf 70926621024345) (lf 1875998))) (node (node (node (lf 24740957921293) (lf 16643981379) (lf 24740957921293) (lf 24740957921293)) (lf 16174686383) (lf 14765670554) (lf 3178801)) (node (lf 17044108140563) (lf 16711622809) (lf 62129454243881) (lf 3408231)) (node (lf 10551960966121102950414) (lf 15638012103) (lf 64329148555315) (lf 138548129792016)) (node (lf 11879653513) (lf 63227623530515) (lf 1711438235534524508) (lf 14362632278)))) (node (node (node (node (lf 89070240874630) (lf 11677581358) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 14832804051) (lf 3293443)) (node (node (lf 43432789794823) (lf 827488) (lf 43432789794823) (lf 43432789794823)) (lf 92487031319405306755432466) (lf 6510338079) (lf 3350935)) (node (lf 1253401) (lf 1417373) (lf 1630362445917274154) (lf 3457393)) (node (lf 1368227) (lf 7315497035) (lf 68727597867093) (lf 10469228572))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 118211661586583) (lf 3244315)) (node (node (lf 114910844559503) (lf 16643981413) (lf 114910844559503) (lf 114910844559503)) (lf 2007221) (lf 106994141370980030466244642) (lf 3408207)) (node (lf 17044376608787) (lf 1876169) (lf 68726792233005) (lf 3375485)) (node (lf 56628003282983) (lf 44535523106831) (lf 1990839) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 119311441764505) (lf 3309863)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 57731273252903) (lf 3318163)) (node (lf 10537361557) (lf 127008023060679) (lf 62129454063665) (lf 100065222246416)) (node (lf 1384489) (lf 62127843418129) (lf 13872528070710125199416) (lf 16241279006))) (node (node (node (lf 95118293082253) (lf 1876046) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 1810525) (lf 3424565)) (node (lf 47832447000599) (lf 172627285393434) (lf 66528037642281) (lf 3539303)) (node (lf 18144022470673) (lf 15638143177) (lf 1666395641519816754) (lf 10939990040)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 16980549869) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 8633913991695816810658) (lf 16443449557) (lf 3482023)) (node (node (lf 96216999387275) (lf 16107044960) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 53332555800657) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 1515697) (lf 129758144512170) (lf 3473779)) (node (lf 434221) (lf 7315496973) (lf 139104933028083) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 131953610063926) (lf 92919001325703) (lf 92919001325703)) (lf 26941189316623) (lf 66526426882133) (lf 3408159)) (node (node (lf 7674638256168252833928) (lf 128658296356966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239992635415) (lf 1876069) (lf 3539279)) (node (lf 32437673615371) (lf 125358554317000) (lf 139104396091627) (lf 3359103)) (node (lf 56628003266567) (lf 12322848423588720623630) (lf 1117025763931635894) (lf 11677319198))) (node (node (node (lf 13624254603) (lf 639043) (lf 13624254603) (lf 13624254603)) (lf 62125695688721) (lf 136903762026649) (lf 3309867)) (node (lf 7748434236364146507923) (lf 11511308765289616048152) (lf 1612345298024710182) (lf 3490145)) (node (lf 14832345229) (lf 7047028807) (lf 13577380161131920359472) (lf 117657408552976)) (node (lf 7046766631) (lf 132505178579089) (lf 16712016089) (lf 11678277678))) (node (node (node (lf 1171471) (lf 16241279054) (lf 1171471) (lf 1171471)) (lf 16174686353) (lf 53332555702301) (lf 3506487)) (node (lf 30238650327047) (lf 12550824091) (lf 132506789404873) (lf 3342697)) (node (lf 53328528793617) (lf 1663051) (lf 16443662547) (lf 10201096216)) (node (lf 58827831877675) (lf 14430134419) (lf 25636634718) (lf 15704809578)))) (node (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 1761367) (lf 3244301)) (node (node (lf 95667176464518) (lf 15435874405) (lf 95667176464518) (lf 95667176464518)) (lf 1482805) (lf 106390194929471084095537232) (lf 3211591)) (node (lf 101715094462601) (lf 581699) (lf 68727060930667) (lf 3309941)) (node (lf 1417385) (lf 13758980237) (lf 9150688575524852891828) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 12482797626) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 66526426882121) (lf 3522847)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 958565) (lf 3359063)) (node (lf 12550643867) (lf 43435608825863) (lf 139104396091597) (lf 3473791)) (node (lf 100617059377319) (lf 53331750412365) (lf 70926621122617) (lf 639006))) (node (node (node (lf 11476885643) (lf 15435874371) (lf 11476885643) (lf 11476885643)) (lf 11879702697) (lf 1117012018828214424) (lf 3440943)) (node (lf 99516339658901) (lf 12416622745) (lf 1044962122311188646) (lf 3260771)) (node (lf 18144022421519) (lf 7047159881) (lf 132506990543024) (lf 128652524994576)) (node (lf 11879653543) (lf 131955422757008) (lf 2072701) (lf 12483584058))) (node (node (node (lf 43431850270727) (lf 14362124374) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 12839492372788570325020) (lf 3277113)) (node (lf 84023517546404981246148614) (lf 1532077) (lf 136905372803241) (lf 3539307)) (node (lf 10805813401) (lf 12175328511995280900106) (lf 133605898215603) (lf 10201374744)) (node (lf 58827831861259) (lf 5973385299) (lf 8658034801) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23563ac82571025 0xeca46bc4bd0a65 0x134246cc3c5091a 0x134a46dc31f064a) (w 0xcda46ec187031a 0x20411e48df86d2 0x1b9639c86e491c3 0x197a31ac7390c69)) (q (w 0x138c44d48e38e52 0x112c3c148e59126 0x225c225878691cf 0x239c44948e99196) (w 0x1ca439348e7917a 0x1c9c394870c91d7 0x23be229833691db 0x1b5232dc7390cb5))) (q (q (w 0x1732393c7270e52 0x18d436848f189c6 0x187439b85f691e7 0x23d639c86d08c3b) (w 0x1b4447bc7390e6d 0x23ee25288f98bee 0x1d7247ec6e50e49 0x1d2247fc8b907aa)) (q (w 0x1baa480c7cd07aa 0x241626b89038c2e 0x17dc47bc8f70e49 0x24261cc88de920f) (w 0x242e39b87390e15 0x1c0a486c61b0c7d 0xca429986970e46 0x188e36c86228a67)))) (q (q (q (w 0x8ea487c20f0499 0x196c3854911836a 0x24563a085f69227 0x18fc2fb861b0e85) (w 0x1984388863a8c7f 0x24660fd823c922f 0x246e0c98297001d 0x17e448ec5910bc9)) (q (w 0x92402e8518923f 0x248e48b81649243 0x24960ba80eb02cd 0x2152493c5370ab5) (w 0xb7c0d449298602 0x24a618989289257 0x24b639887330da5 0x1f4a497c7e7001d))) (q (q (w 0x1b6436b49318626 0x24d638886b29267 0x24de2fb83b90e7e 0xc7249cc2eb057d) (w 0x1b6435a493b84e6 0x24f630a86748d6b 0x1a1249fc8f30945 0x250e31b89418e66)) (q (w 0x3a4a2c807001d 0x1f7c00747eb8fd6 0xca4309869c8fbf 0x1cf42fb49478c92) (w 0x24ae171892a8e7b 0x1982227c44f11dd 0x1fbc00748ef8c2e 0x19c639c86708fdf))))) (q (q (q (q (w 0xaf44a4c6190ced 0x131c2fa494b8c7a 0x1ca4361494d898a 0x10ac4a7c6390d87) (w 0x1afe39c86be92a3 0x24f431c49538e4a 0x18f44a482be92ab 0x1f6e3ed800e9293)) (q (w 0x19844abc7110e7d 0x256611f86618bee 0xcda332c61b0cc9 0x10ec41d495b890a) (w 0x1b424aec82d1056 0x1ccc398495f8d7e 0x18f630c863c92c3 0x66433e872d0c85))) (q (q (w 0x186436b84a292c7 0xbf412f81a88c33 0x210c44087e71022 0x96c0d446d7845a) (w 0x259645a88071046 0x25964b2825f1045 0x1f9e44087e70351 0x6a24b3c6930651)) (q (w 0x1922403c8b5100e 0x119a309c1990c26 0x196c3684649819e 0x2504339465b847e) (w 0x25ae15f82ef12d3 0x1b44356c7390d59 0x25b637484d48e73 0x25b24b7c9350c75)))) (q (q (q (w 0x17e444d46158c2a 0x18043e8496d8bfa 0x180c44d49718f86 0x180441d49738bfe) (w 0x240c3624975905a 0x19d6471867492ef 0xab420d815501c5 0x25e64a8816691c7)) (q (w 0x25ee40784950f6d 0x3a4bec4e309a9 0x1f8c007497f8fae 0x260625487ca8fc7) (w 0x12a444a49838f9e 0x261e2438158930b 0x262644986011179 0x59a4c5c20d0491))) (q (q (w 0x14124c6c23f122e 0x263e2af855d06d6 0x26460df825f0495 0x212c3e481330f4d) (w 0x1d0636c87409327 0x232a4cac63f02cd 0x25ce4b988970c02 0x265e197833508b5)) (q (w 0x26661b4836f0ac1 0x208230bc6170e1d 0x1462387c8110876 0xbc24cdc2290462) (w 0x1254435499d83f6 0x1ca438a499f8f86 0x268e28e855c9343 0x267c247848d0f7d)))))) (q (q (q (q (q (w 0x26961558314933f 0x15124d3c7250ba5 0x16b445d49a9898a 0x16ac44449ab8b62) (w 0x9024d5c9ab1106 0x1cac30246758cea 0x6640008641135b 0x26c60fa81fd135f)) (q (w 0x17424d9c5870ba1 0x16143e849b58896 0x26e63998712936f 0x1b9a4ddc1fb0481) (w 0x10a373c7130e66 0x16c4445471386e2 0x169c44149bd917a 0x1f4a4dec9bd0b4a))) (q (q (w 0x169c44449b7936e 0x222a4e0c5a3137f 0x270e4e088cf0b5a 0x271641585af1111) (w 0x27142da85ad1071 0x181c3028000938b 0xb3c14289c28c0b 0x15c2303c2bd057e)) (q (w 0x25a415f49c78b0a 0x86a4e4c28505da 0x1ccc32e4227844e 0x89c125465d8d0a) (w 0x6441264227849a 0xc52113c227031e 0x20824e5c19f0342 0x1a324e6c85303f6)))) (q (q (q (w 0xb3c4da461b8c36 0x26d60da84d68d1b 0x273e0ca84c10965 0x17924e8c4790bc5) (w 0x161444c49d38a3a 0x27562d385ad1136 0x15742af836b07b9 0x16c02e851a93af)) (q (w 0x276e29b851693b3 0x9224eec5830be9 0x79c09449df841e 0x278e1ea855693c3) (w 0x25a415c49e589c6 0x279e29b85f492d3 0x27a641685a91135 0x27ae2d485a71055))) (q (q (w 0x12ca4f6c2850ae5 0x12ca4f7c5a50b46 0x256a4f8c5af0b66 0x27ce232895b8902) (w 0x27d622781030861 0x27762b6851d13b9 0x119a10cc2290431 0x1c4437e49f78282)) (q (w 0x27e628886890dfb 0x9224fdc2af0be9 0xbba4fec229045a 0x1ccc37c49ff850a) (w 0x280613880b08df3 0x142c38a87290df5 0x186c17646fb8ada 0x244e489823c8e2b))))) (q (q (q (q (w 0x156a501c1ab09bd 0x1cac35c4a058a3a 0x1a92503c6930d73 0x161443d46a58e56) (w 0x282e28f85e89413 0x1552506c3f508d9 0x1ca43744a0f8a3e 0x284620a83368dd3)) (q (w 0x156c2af81e90a09 0x18603083869427 0x1aba50ac4410ba1 0x142a342c6850e66) (w 0x1dbc00749dd93ba 0x285e127831c8edf 0x1a4a50cc2ab0639 0x1a4e1948001135a))) (q (q (w 0x26b613d8283135d 0x17c62f882af0b41 0xbea0cdc19b001d 0x251c0cc4295852a) (w 0x286e116831c928f 0x12c250ec4170be9 0xfc19b44b18982 0xf54252403f8346)) (q (w 0x2024040874e943f 0x11b41cd84669443 0x124c07681628737 0x17dc47b85d09447) (w 0x1282512c58511ef 0x16c42594a2791f2 0x250c17844b38b5a 0x28ae0998a231453)))) (q (q (q (w 0x186233806108c9 0x28b615d895502cd 0x15722a2c3a70a89 0x147c2854a2f84e6) (w 0x28ce27a85609463 0x257e215895f0949 0x58a51ac4e10ac1 0x10f44a84a378266)) (q (w 0x145251cca2301da 0xf442a8453d8a7a 0xe1428d4a3b89ca 0x28fe1e28550947b) (w 0x254607d895102c5 0xc72520c3c30949 0x1d043634a4384e2 0x17da3a0c42b0bee))) (q (q (w 0x11e45134a458e76 0x1cc4399873a948f 0x1cce2f185f70e63 0x179239dc69d0651) (w 0x255c3754a498e5e 0x207427184d10bee 0x1cdc47a849e8dd7 0x1b1e36c86c68e6f)) (q (w 0x1cc62fb87310bd1 0x1d0a3a0c0fb0e81 0x17dc17988f58c36 0x24ae495831c85e7) (w 0x19e24abc3031015 0xaec3a186798d22 0x3bc1678a4b8bee 0x293e3878812949b))))))) (q (q (q (q (q (q (w 0x204a528c679057d 0x58a529c8230bfa 0x242c2fb4a5581f6 0x295e27184d09217) (w 0x1d343b882771255 0x1f5c0b5817702ea 0x1a5c19447d7902e 0x24ae0b887b68d2f)) (q (w 0x14ca34dc69b0651 0x75c2794a598446 0x17da52dc4d109ae 0x1ce425147378e6e) (w 0x59252ec083076e 0xee435987110c76 0x281c19446b38106 0x5dc13b874c8e23))) (q (q (w 0x297e0a1846c940f 0xaea47ac8f50bed 0x1bac40c4a6181f6 0x298e24085f48dd7) (w 0x204a532c8f505dd 0x17d44114a678c02 0x1a74295832894d3 0x29ae270855c8d3b)) (q (w 0x156a536c34111b1 0x20c0b24a6f89ea 0x12c60ca84b094e3 0x73214ec1930539) (w 0x131c2cf41cd831e 0x12d60ca84b48b3f 0x85214dc1930535 0x64410b42158322)))) (q (q (q (w 0x86e0c8821a842f 0xa620e5c18f0395 0x131c2d042998326 0x150e26285428b43) (w 0x151a281c4c30a05 0x130c2824547898a 0x27be0ca89ee8a0b 0x17c24f8c19513e1)) (q (w 0x65425944198832 0x80e0c482028967 0x13c22f8c5ff11e1 0x12fc2c944f18976) (w 0xd3618f834c8b27 0xdf21bfc32106fd 0x624102437d8642 0x13ce25d84f2840b))) (q (q (w 0xa3a2cac4bf0b29 0x62c146428f8316 0xa2e0c5828a851b 0x14d20ddc1870375) (w 0x12f42984535897a 0xfb619183ec8a63 0x8021f5c32307d5 0x61c0de42018312)) (q (w 0xd2e18f834a837b 0x12b21a4c31f0691 0x63425544ad831a 0x12be0c684ae8957) (w 0x1a32478c48f1249 0x180c50f468d8c02 0x26c60c489b0924b 0x28e24afc48b12bd))))) (q (q (q (q (w 0x12543594a1f891e 0x8660c882188d67 0x2307c60f0001 0x182400046118c22) (w 0x182e30580008c13 0x662000c60d0001 0x190c0cc460d8c82 0x190e32281988c83)) (q (w 0xa9a0ccc6470331 0x1a5419442a78cde 0xca634c83288c8b 0x17da1b1c6a306c5) (w 0x1cfc2fb46478e86 0x18ae394862a8bef 0xd8a153c729054d 0x1b6431643638e52))) (q (q (w 0x18ce34886328c5b 0x1942337c72b0db9 0x1cb435346518e56 0x182639686088d23) (w 0x1912320c72d0c81 0x1c8c30546458e5a 0x190e39186428c17 0x1b7a34ac7230d2d)) (q (w 0x1c2432646978e12 0x195638486548c9b 0xca2000c7090001 0x1b3c30743298e12) (w 0x1a66367869a8c1f 0x1962313c68f0c4d 0x1a3c34146598d1e 0x184634786108d07)))) (q (q (q (w 0x3a0c7c18f001d 0x6440074195832a 0x64e0c9800e8323 0x3a0cec19d001d) (w 0x1fcc007468f8f6a 0x1a8e3ff800e8d37 0x3a353c7fb001d 0x200c00746cf8f26)) (q (w 0x1b763fb800e8db3 0x6a2007c74b001d 0x2c0d44007800e 0x3600681a88017) (w 0x12aa0d4c3250959 0xc9425744ab864a 0x6a625c81a8895b 0x12b2255c4b90955))) (q (q (w 0x130425a44ad8972 0x10662638418895f 0x28aa25ac49314a9 0x5d450f46df82da) (w 0x1c8e24987408e13 0x1582394c97709a1 0x26a4117819f0a0a 0x29144b085e48e57)) (q (w 0x2c00381928e5b 0x13a427589468e7f 0x1d0e10c82fa8e83 0x15523a5c00901a6) (w 0x183c33647939216 0x17444a984288f6b 0x158411789a88fe7 0x1bf42fb47f78ab6)))))) (q (q (q (q (q (w 0x1fee40d881d1462 0x18422a1c2310a85 0x1ffe0b380f901e6 0x25fa401c6110d79) (w 0x254e005800d000e 0x119a3c9c51f0f25 0x287e096897787c6 0x18f40b14a2b8852)) (q (w 0x3bc3f94a39922a 0xb8417289528fe7 0x8ac2a34a55902e 0x29d6077842894e7) (w 0x1fca53bc02b031d 0x184437b47f3859e 0x29ee4dc856c94f3 0x14c629886990e09))) (q (q (w 0xcc40481050245 0x4f4405897f050a 0x41c4bf4105827e 0x14ac4a3470593ea) (w 0xd0449b49f58a5a 0x29f64858550926f 0xd2a53fc51f0aa1 0x17d21a5c6110d42)) (q (w 0x2a062cd85438a86 0x1192541c12d08cd 0x10b41d983e306ee 0x1cf448a86c30d6a) (w 0x2a1e17c8214950b 0x29a2544c53b0ab9 0x167a534c5830b0a 0x254a545c5f5055e)))) (q (q (q (w 0x23c3494953902e 0x1cde1e28736951b 0x1734547c1dd09e1 0x1594549c8f71523) (w 0x2a5639e88eb0952 0xc3418e82e312a5 0x155c1278311152f 0x1c1a54cc3c509c6)) (q (w 0x105450e4a9b8c26 0x9d41378952943b 0x2a7e50e8a8a953b 0x13bc2ab81d90b9d) (w 0x29144b085e69543 0x2812552c5851547 0x1f5c3db4a0589c2 0x2aa61898794954f))) (q (q (w 0x12ac2b74aab82f2 0xb8c16f8952955b 0xd9c1b2855a955f 0x157c1b5855c86cb) (w 0x2ac613b856086cf 0xd0c21580170775 0x157c50387b69567 0x174c1528592956b)) (q (w 0x143c40d4ab78b9a 0xeea55cc51d0a6e 0x1cec308837b0112 0x1f5c25283c3077e) (w 0x14dc40d87b701f2 0x1f5440688150a82 0x4c15a81ba8faf 0xee426a85d303aa))))) (q (q (q (q (w 0xca41e184e906c6 0x1ba440688150c9a 0x16142f2401391d6 0x4c35d83ed03ab) (w 0x14743eb882308ea 0x24cc35a8a4512c2 0x10ac05f8401122a 0xd0439e86c3084e)) (q (w 0xe441c683b286c7 0x157454e83dc8c9b 0x2a2c19683310ab6 0x160c15785cd09c2) (w 0x184254ec8210bea 0xecc3a6804d00fe 0x156c1de83d90772 0x284a55dc7d5101a))) (q (q (w 0x2af62648817077a 0xecc02680170c21 0x2aec55e4abf8772 0x10ac21380bf157e) (w 0x1f5440883410e1e 0x1384274873b101a 0x2a7441185850b9a 0x4c35d83ed0ac6)) (q (w 0x100405f83630c9a 0x23ac35a84270856 0xd0439e89150d86 0x11bc410880d102a) (w 0x207a009c70f1022 0x2aee40c83638b56 0x13e455ec30d12a5 0x2b063a682770ac2)))) (q (q (q (w 0xacc561c5b31011 0x10044d985710852 0x150456049b38b0e 0xfb2560c3bd1032) (w 0x2b16213842b017e 0x2aec2c28a911449 0x208c23886450de6 0xf0c1df83c71582)) (q (w 0x1c3c410880d102a 0x1cf447580130a92 0x1d3413b8a969523 0x2aac3b8816b02f6) (w 0x10ac1f48abe952f 0x1b3434a833b084e 0x26cc560c47f0d96 0x1f5440688151576))) (q (q (w 0x23ac4d086c31032 0x2a5c2ef86b50e7a 0x245449984a50a82 0xfa453c8a949367) (w 0x57e0af87b694f3 0x12c55d8a790852 0xedc5598ab90a16 0x206c4d98327071a)) (q (w 0x15243ea880d0a6e 0x291437c873d0d86 0x24cc252851d0d6a 0x2afc35e49b3922a) (w 0x109c21580bf07da 0x208c0ea8aba94f3 0x20444108a911366 0x29144b080130e1e)))))))) (q (q (q (q (q (q (q (w 0x23ac54949b38a3a 0x2a4632286f30e7a 0x1294215815f0771 0x161454883c30676) (w 0x158c54e882308ea 0x208440688151576 0x1524387881108de 0x1cf447586c30026)) (q (w 0x26cc48a89330d6a 0x208c2d58a9c9527 0x23ac4d98a9308e2 0x2064387846f0e7a) (w 0x1c4456240138026 0x173454785d08e23 0xa2e159828a9367 0x1792547c30b12a5))) (q (q (w 0x15bc15081990a5a 0x13b434c86e10956 0x16145128aa10b9a 0x258439e88eb1342) (w 0x2a4e2fb8617148a 0x2a562a885e10b99 0x20542838a9306c5 0x2ae640c87d5101a)) (q (w 0x143410f891f0331 0x147c2aa81d50352 0x1f5440a8ab91036 0x185c52289610df2) (w 0x138c370881d0bee 0x2a5427784ed0d32 0x203440a847508e2 0x17dc30b873d11d6)))) (q (q (q (w 0x254a48fc81d078a 0xc4418e830d04e2 0x2a560b5817b0e9a 0x2b1e1628ab99552) (w 0x8745574ac99046 0x5e454a81990ee2 0x203440a8ac10d32 0x2b0a560c8230faa)) (q (w 0x57c21485690576 0x2b020afc38d076e 0x1624277815f09da 0x19e456488f70ba6) (w 0x1cf447586c30c8e 0x245449984a50d6a 0x247c40e8363078a 0x2084408870f0026))) (q (q (w 0x1a54365847e82bf 0x57e0af881886c7 0x1bac213856514f1 0x57c26483410be2) (w 0x204441087d5101a 0x23ac36183c50e1e 0x207448a86b50e7a 0x11cc554415f8026)) (q (w 0x4c48f882302be 0xfaa009c8210e1e 0x57e2b7856d018a 0x159629c83810a29) (w 0x4a365c30b0015 0x9dc18e46eb8b62 0x1d34560c181123f 0xb1423c8795078e))))) (q (q (q (q (w 0xecc026837e9587 0x132c2548ac98772 0x1aa435c8ac302be 0x1734274869512ce) (w 0x203440a8a250b0a 0x1ad439e88eb1342 0x2b0e2388475122a 0xf0c1e28a91103a)) (q (w 0x11c423a880d102a 0x2b0c40c4a918b0a 0x207c20f88210dd6 0x752375c0130b5a) (w 0x17c45498ac38a3e 0x161454886eb103a 0x11d423885ad103e 0x20843ea880d102a))) (q (q (w 0x1cf44758013083e 0x1eda375ca4512c2 0x2a5c25283ad02ca 0xde42348363025a) (w 0x15b4285858706ee 0xd442d888190952 0x1841f183ef066e 0x14dc2a0853f1036)) (q (w 0x205440b8a9d0a3a 0x4c2378821101a 0x23ac4d08647121a 0x24cc52286f90e7a) (w 0x158c3758823122a 0x208c56388f69523 0x2a4e48a8933094a 0x5e454a8aaf0ee1)))) (q (q (q (w 0x2a4c53482311552 0xf14252882308de 0x2a4440e89151266 0x207a375c6eb1042) (w 0x4c3758a918b5a 0x2a4e2d888188dd7 0xc74139826d151d 0x132c2e782c502fe)) (q (w 0x125c54984a91592 0x203440a86950d52 0x112c3b884470886 0x11e43ca858508ea) (w 0x2a562da8808951f 0x173c29681990592 0x2a8454984e30aa2 0x185c0af8a8f103a))) (q (q (w 0x17dc4d088eb0d6a 0x259c35c873d122a 0x205423a85850d32 0x111c20f87d5101a) (w 0x4a547c4970886 0xe5452c4a939526 0x296627185510aae 0x8a41c28a8708cd)) (q (w 0x2a2c28a85170822 0x296440e853713ce 0x208440688150a0e 0x13244e7882308de) (w 0x6640fb8956950f 0x134c28e81b10a1a 0x57c2c485c114d2 0x205434c89670d72)))))) (q (q (q (q (q (w 0x255e25487d5101a 0x29a61ca838d0a15 0x107c41089571529 0x1be439e89a10dd2) (w 0x12a4534881b148a 0x185c5498a871036 0x208c52285f70df2 0x4c2378563151e)) (q (w 0x1bac24b8443088e 0x4c2d6881f1042 0x125e2c285e68027 0x208c54e8541154d) (w 0x289c4758961092e 0x2074410873d148a 0x1bae2b180130e6e 0x208c244892b0f29))) (q (q (w 0x29145138961092e 0x1bae00988210dd6 0x2aea495c6130ded 0x163c38849578dd6) (w 0x20544ab83411546 0x1bac4088821101a 0xefc1e1873d0d86 0x4c48a8933093e)) (q (w 0x100c3eb85f48e23 0x2ae416288f70b06 0xd04213842b017e 0x1cf43618a271576) (w 0x208c48a89330d6a 0x2a5a3ebc737103a 0x255e24487950622 0x289c38888230fae)))) (q (q (q (w 0x204439b881d0dd6 0x2a42375c0131042 0x182388caa30b0a 0x2ad23ebca9d0a7e) (w 0x53c0824a878a6e 0x15cc1bb879508d2 0xfdc2858a97089e 0x14742a0853f07c6)) (q (w 0x5ac40b8a9d0fae 0x206c2b18aab0ee2 0x2a1c40d84a912ae 0x23ac4d085b11032) (w 0x2a4452286f90e7a 0xf1c3a687111046 0x289c499849f077a 0x208439b881d122a))) (q (q (w 0x1282082c6eb0026 0x1c42375c5e7125a 0x2084082870f0026 0xbe411482148e23) (w 0x1c1421847d788ce 0x205c3eb895b06ca 0xfbc2308a8a86cb 0x145c1c0838506ca)) (q (w 0x14dc2d889cf0a2a 0xde4294850a86cb 0x12c10044618c1a 0xedc28585110a52) (w 0x195419483bf06f2 0x15bc0af82850d76 0x259a294c80d102a 0x114302446188c2))))) (q (q (q (q (w 0x41c525897f050e 0x1f5440680e50206 0x14742318a8a8cab 0xdec10c850b05f6) (w 0xa14302880b008a 0xfbc2b98279050e 0x118432a843107c6 0x134c19c83450362)) (q (w 0x17042e2858909a2 0x12a42da88090a52 0x1be435a85b11032 0x291448a86e91342) (w 0x207c1b2881b0e7a 0x10cc3ea880d102a 0x1c3c221843b088e 0x2084082844b0ee2))) (q (q (w 0x1c3c2d687111046 0x16c43874045820a 0x86454c88188433 0x112c3b88aa51046) (w 0x17dc30b8821020a 0x245449984a302d6 0x11440e83c50026 0x41438785ad103e)) (q (w 0x11628e85f48027 0xa6a082c0890d25 0xd9617d82198552 0x10c61b4836f124d) (w 0x118623480d307f5 0x11a2231c0d50e95 0xe1c234452986ee 0xfec00480d30b8b)))) (q (q (q (w 0x4c409465580c2 0x1c1623c84a28027 0xcda387c1f105d9 0x29ca241c4870906) (w 0x1c4628a851b074e 0x1d2e56486a512cd 0x142a30cc6191229 0x24b42f447d78bc2)) (q (w 0x24b623c84a31017 0x11a41f1837713b9 0x13f4558495788ce 0xf141e3881d0e9a) (w 0x4c23784a3077a 0x10b24bfc9151266 0x4124eec3e901e6 0xeec1f283c3077e))) (q (q (w 0x2acc4ee84270766 0x113419b41058682 0x1694009444d88a2 0x11c421a849e88a3) (w 0x116422b833694e7 0xf8c54184b488af 0x1c8c542842d093a 0xd042d4880901f6)) (q (w 0x18f439e86c30026 0xb9c18e4459922a 0x2a1e2d388109507 0x1edc409801308b2) (w 0x2a3222cc4511032 0x4141dd84350112 0xefc1e1834113ba 0x10541d088de820b))))))) (q (q (q (q (q (q (w 0xeb424e899491bf 0xd04082842b093b 0x169c404881101f6 0x1f5440688150b52) (w 0x1cf4361881f0026 0x114440c85f7126a 0xb9c0aa812a951b 0x1d343b88483007a)) (q (w 0x5c40bb81750f2a 0x2a343a6c4a302d6 0x24cc009846f102e 0x281c4cc4771922a) (w 0x10cc20a84a1066e 0x159448a89330ee2 0x11bc40b8451139e 0x10cc499874c8ee3))) (q (q (w 0x20741e28737122a 0x204c00988170ee2 0x11663db845908de 0x25fa230c46108c9) (w 0x256c244879502e2 0x2a1424e81048e9b 0x204407d83410856 0x20542d485a71012)) (q (w 0x1ad400987d5101a 0x114440c89150d8e 0x15ba24ec81f1026 0x184c100858d04fe) (w 0x1dc63ea88150cb2 0x1cec238858b0bc5 0x155410f84e70ee2 0xde451d850d0aa2)))) (q (q (q (w 0x1fec1e2851f06f6 0x12a44068815103a 0x268430e872f0e16 0x206c52286f90e7a) (w 0xeac3eb815e8bc7 0x1eda3b8ca5b0682 0x4141d9449d893a 0x4161a086c70d6a)) (q (w 0x740dd860f0c9d 0x1c8c215837b03ae 0x41426884d713ba 0x1f5440688150682) (w 0x296a00ec6c70952 0x10e421a86990dea 0xd04082801d06f2 0x12a43ea880d102a))) (q (q (w 0x1cf42a486e9150e 0x114440c85e3122a 0x206c40f80130b72 0x116424e874d1046) (w 0x763db8813102e 0x1aaa082c3810a79 0x2b24044808f0c22 0x6ee1a089dd0772)) (q (w 0x75e39e89a10ad9 0x157a228c3bd0ac1 0x3ac0b14459877a 0x14f61d08336893b) (w 0x722f1c3c514fd 0x1652009c0130b46 0x762b685730546 0xcda3a6c43d14e9))))) (q (q (q (q (w 0x4c43ff47959502 0x160c2ee47b782ca 0x1f5e24184688fab 0x1fee2c6827d0add) (w 0x1a7a393c7270941 0xc4455e48158c8a 0x13ac0d884d292ff 0x15a62b482ba8363)) (q (w 0x156a4eec0fb02cd 0x287419b4a07873a 0x116a218c5370862 0x116a50ec32b0662) (w 0xe743954a7586de 0x1fde50387f68e57 0x28ba395c72b1425 0xa5c17d4a0789f2))) (q (q (w 0x2a0634c871e94ff 0x1442542c43b0949 0x1b1c38c4a8783fe 0xcc429f8a8a8e33) (w 0x4e009880e951b 0x25fa407c4ff12fd 0x2a3e407856104e6 0x28b2548ca2f12fd)) (q (w 0x29542ee4a2d81d6 0x29ec36045ed8bda 0x29ee30d82f094ab 0x25fa549c6790579) (w 0x2a5640785dd05ca 0x20743008a8f1041 0x2a3e2fe88230c06 0x2a5e19b840d00c1)))) (q (q (q (w 0x203c548853f0a6e 0x208c547836911be 0x180c2fe8821103a 0x204c00988170c02) (w 0x208e5298012902f 0x14fc29b85a70ca9 0x2a542cb859b1522 0x15042f64597901e)) (q (w 0x207440785971522 0x205c00988130c06 0x299c41045979046 0x156a009c0130b2e) (w 0x165e29f85f50bb6 0x1baa2cdc80b0941 0x27d22edc47902f6 0x1ca2f6c5910b1e))) (q (q (w 0x19441024073873e 0x83c17d46eb8c1a 0x203e0f882489017 0x13be27684ef13e9) (w 0x289a40bc0931051 0x4dc30848238896 0xaa417d4a53826a 0x3400587da94cf)) (q (w 0x99c1234a8f9062 0x2a3e0038a8e9523 0x92a26dc4db048d 0x9741244a958132) (w 0x11a406984649533 0x25e6076897881a7 0x119a22cc51d08b1 0x16042db4a9d881a)))))) (q (q (q (q (q (w 0x2a0455b4aa38962 0x2a3e4188a8e9503 0x2a9e3dc81751059 0x2aa613882e30639) (w 0x112c21e89eb1075 0xc3c1858a8e9557 0x174c47e84d4955f 0x2ace0f181ca91fb)) (q (w 0x20a255ac8eb0be1 0x70c1234ab7878a 0x2aee116855e9573 0x2af616f82e3151d) (w 0x2b1e2bb84110b3d 0xf041d9838f0aa1 0x1b9438586ed0d6a 0x1b960bd878e8783))) (q (q (w 0x134a565c95b08cd 0x1b9c2b64acd8dd2 0x67c12e898e8dcf 0x283c0fd8912959f) (w 0x2b461cc83dc9227 0x14f20c9c0cd0325 0x14f62368469081e 0x932569c20d06c9)) (q (w 0x225256ac191031e 0xbba56bc84503f6 0x1974176496992d2 0x6dc0d789ae8cbb) (w 0x2b6e12b875095b3 0x205618f88150691 0x8ea56ec9b90ae1 0xa1415c4adf8cca)))) (q (q (q (w 0xc9425c89ae95c3 0x182c30f806895c7 0x187e118854680d3 0x232232ec65d0481) (w 0x103c2344ae587aa 0x224a573ca5f07f6 0xef451a4ae9836a 0x2bae13d82ec946b)) (q (w 0x15ba14ec2a90539 0xe7428d4aed8952 0x24c3a44aef8a2e 0x2043aa4af1810a) (w 0x4a579caf10f7e 0xd041dc497b92f6 0x2bde1e4855695eb 0x20b257cc0931329))) (q (q (w 0x3ec4c64ae995d2 0x2bf607d842895f7 0x21043df81330f39 0x1f3409987aa95ff) (w 0x11e42504b01909e 0x2c1629d85169607 0xeda583c5fb0aa1 0x180c51f4b09878a)) (q (w 0x2bbc30f8516947f 0x185630a86b08c3f 0x195a38ac7150c8d 0x1d8a100c2010c1e) (w 0x1c3514b0b84ca 0x1a586c8ad0016 0x1cfa587c25f04b6 0x1f7a588c25f04b6))))) (q (q (q (q (w 0x2c4e424800b000e 0x1c0c8818f048d 0x1f1c0054b158016 0x2c663e38006962f) (w 0x2c5e58c8b170d1d 0x924123805914ed 0x2c4e0068b1294ef 0x29da58ac00d1629)) (q (w 0x3458b4b198282 0xe8c4d44b178f8e 0x17421d1c55d0ac2 0x78412345d18e4e) (w 0xe4091472783ca 0x2c6e11885f48073 0x21d258ec541159d 0x1da258fc3c707aa))) (q (q (w 0xeda590c7af0896 0x14dc2ae4b238d5a 0x2c9e37181a8964b 0xe6e236839b070d) (w 0x2ca643c83c70ec9 0x1d8a595ca0910ed 0x20a2596c7670b0a 0x12a44194b2f8682)) (q (w 0x2d41d280749663 0x83c28d4b338162 0xbf43938b14966b 0xb9418e4b3785fe) (w 0x2a560e08a949673 0xbe014802f0495 0x2cee131825d162d 0x179259ec2091609)))) (q (q (q (w 0x4f42344b3f8bf6 0xcc41ee4b41870a 0xcac1f04b43865a 0xd0452d43df87be) (w 0x2d161e284a287c3 0x1c9c125805b0435 0x2d1e0f281e1033e 0x2c5a5a4c4e30aa5)) (q (w 0xa2a137c26f04ea 0x279a13ac2a1017a 0x13d42ae428b855e 0x2d3613985609697) (w 0x28ba5a7c2e50bb9 0x13fc5a784ff0bde 0x2d461868b16969f 0x175e2eb8b4f969e))) (q (q (w 0x1f1c46f85f30ab5 0x2a5a5a9c5d7169e 0x9cc2ae8b250a7e 0x2c5c5a683690f8e) (w 0x175e5a985d7169e 0x175a2cec59d0be9 0xf6419b45d7861a 0x1b9e37384d0969b)) (q (w 0x29f62fd851f14f9 0x1fca5a7c1fb0a19 0x180446947f38882 0x17da4b6c96d113a) (w 0x1dea482c4a9120a 0x1df25a9c7730b6a 0x226a5aac43b0882 0x2d5e5aa878b087a))))))))) (q (q (q (q (q (q (q (q (w 0x2d6643e844b0ef5 0xc725adc44b0ed5 0x2d7e12f8b5d85b2 0x2d865ab8b591115) (w 0x2d8e3bc843d10d1 0x1e125b2c70b0aa1 0x22625b3c895087a 0x91a5b4c789087a)) (q (w 0x10ec3e0405b80b6 0x2dae2d485b50fa2 0x1d243c783d50e09 0x1c160b5818302fe) (w 0x2db6187830b162d 0x2dbe01b81070251 0x92a490c2111241 0x9b458b405b80b6))) (q (q (w 0xb8458b4b7184e6 0x16ac3e74b7385ca 0x7a40f1824a96eb 0x2de627f83a296ef) (w 0x2c5224ec16d0939 0x2dee26084b10386 0x17da5bec46f08cd 0x8f25bfc603126a)) (q (w 0x17dc1bf88ef00a6 0xc8453989670d4a 0x155425d852b11f2 0xcec48586030aae) (w 0x12345bf83b70772 0x17c2295c3c50c06 0xf1c41448f9920e 0x9cc1368a8e920f)))) (q (q (q (w 0x14e41c085189217 0x2ade55b883696ff 0x2a3a5c0c05700e9 0x20b25c1c26b04e2) (w 0x27ba5c2c7b902ee 0x13044f849ef8982 0x12ce26084b293e3 0x151202bc05700e5)) (q (w 0xb6c55e4073898a 0x2aa60c18aa88a8b 0x298a55ecb5516b1 0x17ec5074a638b32) (w 0x1cfe006873e941f 0x282a24bc5f9092d 0x124c57e4b558bf6 0x2c760d28b1c95fb))) (q (q (w 0x29ca538c49514e1 0x124c4ee4a738916 0x2b8e0c68ae293bb 0x178a5a2c6031689) (w 0x62410045e38c06 0x2d660cf8b788403 0x289247cc5ff11f1 0x180c39b4a258bf2)) (q (w 0x2a862ff8aa08e6f 0x13ba4fac4bd13e9 0x17f42ed44ef8976 0x17b625e85ec8bb7) (w 0x1d0256cc18715b1 0x124c4bc47418976 0x1ffe24987fe92f3 0x1cb2382c6030e09))))) (q (q (q (q (w 0x12540dd4b798bf2 0x274001809e8377 0x27e3018a3a813b 0x1d3251dc5fd14e5) (w 0x1234584474d8916 0x2c262468b4494e7 0x2b4a567c1a5159d 0x123439b4ad38012)) (q (w 0x24b62fe892c8e6f 0x2962489c5fb1225 0x2141dc4a598bfe 0x2d162458341078e) (w 0x2e1e30586210129 0x2e2644e81710f61 0x20da589c8491625 0x12a42694b8b89c6))) (q (q (w 0x11e449984a0971b 0x21ec1e38766971f 0x1d1c1e3879c9723 0x16c115821a9727) (w 0xf1c3df4b95848e 0x26a619589a8972f 0x92a5ccc34109a9 0x12b25cdc0770356)) (q (w 0x13142ae4b9d8dc6 0xd0445f4b9f8986 0x6fc4c74ba190f6 0x26c1254ba3838e) (w 0x16bc14e4ba580b6 0xa7600280290586 0x26a42824ba7974a 0x2ea61a087be9353)))) (q (q (q (w 0x2eae369896116a9 0x1f0a02fc05f14ed 0xf143df4bad878a 0x2ec6162831c975f) (w 0x2ece45f84e311a5 0x8522edc5850bb5 0x18e28b851500c6 0x21aa03fc07f0155)) (q (w 0x151a055c7590792 0x233a10ac51715de 0x2b522a3c8bb09c6 0x97c587800b001a) (w 0x3434d4bb584b6 0x97c12d8b0f0016 0x2c00686d8976f 0x22325dcc8b1000e))) (q (q (w 0x91a5ddc8890b0a 0xbf458a4bbd8412 0xd044204bbf85fe 0x11e43e14bc18856) (w 0x2f1646f84669787 0x22c445685851169 0x25142c28b0c916b 0x1c005800d0db2)) (q (w 0x340ca48b5916a 0x2f1e26080070016 0x2f2646685851191 0x20ea5e5c0831051) (w 0x26dc3e74bcd8b0a 0x2f4627185ce979f 0x2f4e098812f0c21 0x2c5a5eac0e90c21)))))) (q (q (q (q (q (w 0xbfc17e8bd784e2 0x5ac0bd8749063a 0x16bc2d48bce97b3 0x2f6e1c28a5e979f) (w 0x15c25eec2690491 0x17423447198e32 0x854117851697bf 0x2f8612b8748845f)) (q (w 0xe8a5f1c3c90f7d 0xf8c5be49a99352 0x2a962fc8aa496fb 0x1f445e18be5933e) (w 0x1e3c2d785a90f9e 0x2f0e18187d30602 0x1daa5f3c25f1571 0x1e3c0bc8bd905c6))) (q (q (w 0xbfc17e8b170602 0x2fa64ec809a97b3 0x1efc53cc34114f1 0x157428e85e897d7) (w 0xbfc17e8b1704e6 0xef425186d312c2 0x1f0c23c85fd17b2 0xc043c783030fa6)) (q (w 0x163c5f54bed933e 0x16b43e0843b0b9a 0x1f443e48aa50f9e 0x2fb427084ff09f2) (w 0x1b5435686bf11d6 0x1ef41de84a30da2 0xbfc17e8b170f66 0x1f4c23c85fd133e)))) (q (q (q (w 0x2f64180878f0606 0xf1c53c4beb8f86 0x1dac0c187490f7e 0x17ac2e9858f059e) (w 0x1ab435f896111d6 0x128436886d30daa 0x1ef42d687c10876 0x1f3c3e485fd0f66)) (q (w 0x147418e87d1154a 0x13840f584ff09f2 0x1ee45f585610abe 0x1f4c23c899f1786) (w 0x9cc180878f0606 0x2f6417f82fd162e 0xf1430c458f8f86 0x267c5ec87bf0bfa))) (q (q (w 0xc0c3e987c308f2 0x163c3e683010f1e 0x2f0e1078be68b1f 0x27d4277843f0b99) (w 0xa1415d4bd98bf2 0x2c006876e97cf 0x1dbe3c080070f02 0x3400580070db9)) (q (w 0x1c0c846dd914a 0x1c3f14beb801a 0x2fb6437800d0016 0x9cc5f7c1c1048d) (w 0x21c40da882897e3 0xafc212857297e7 0x240c49e89a109ae 0x6d417686890d0e))))) (q (q (q (q (w 0x12a4548895303f6 0x64434d89db0dba 0x2c4c1428bc7031e 0x63e18683030622) (w 0x10962eb808115f5 0x2e7c2ad827707b9 0xcbc19984c3098a 0xc4418680070667)) (q (w 0x63c199800a92a7 0x1f9c2d285a3161a 0xc342d48a8f0b4e 0x10924a9c9530622) (w 0x267c44881b502f6 0x9dc133875b12fe 0x2e7c45087a5049e 0x1f9c5478953001a))) (q (q (w 0xc442d385a90b4a 0x2a5a212c30d0626 0x14fc2f985dd1332 0x2c940d1855d0bde) (w 0x1096212827309fe 0x2a3c586818f0fcd 0x1504005800d000e 0xb9416e82e1098a)) (q (w 0x16942d385a3084a 0x63c18b855c831f 0x2c520c7c4250bb2 0x3541cd4425973e) (w 0x3ec075877a8bb3 0x20940fd883492a7 0x2666300861892ff 0x22643c486011045)))) (q (q (q (w 0x1c3f54823933e 0x1d12548c00b001a 0x23ea54bc17b02f2 0x86c1244afb8c02) (w 0x210a5fac0030056 0x2fde3ba87bb01da 0x254c3b980ed1055 0x6d4075878292a7)) (q (w 0x5cc0ba875897f3 0x2fee005800e82e7 0x1a6a548c8911521 0x2284005800d000e) (w 0x2c360068b0c8d37 0x17da56fcadf0c8d 0x3ec15e4bfd8bf6 0x1276099849c97ff))) (q (q (w 0x1f0c600c09310d5 0x3016600823e9807 0x2ec603c283057d 0xbbc02782029813) (w 0xa940cc4c0b85da 0x642606c4bf03a6 0x2632607c103020e 0x6d445b4c118126)) (q (w 0x304e11f8919106a 0x157a60ac51f169d 0x1b5260bc53704ee 0x7041254c198c56) (w 0x307604081649837 0x187260fc0810f81 0xf144344c21933e 0x309623886989847))))))) (q (q (q (q (q (q (w 0x1cea613c3cb0e75 0x2902614c47508e2 0x11d46124a41888e 0x30ae37081a8984b) (w 0x30b616682c90c25 0x30be1bb8a7310d1 0x1792618c09310d1 0x27da619c5530b86)) (q (w 0xe542994c3587f2 0x25e04b898a8a67 0x1f024c5c6fd0a19 0x11e43cf4c3782ee) (w 0x59261cc30116aa 0x4dc3024c3b8126 0x308e61188fa987b 0x1e7a61fc0e51329))) (q (q (w 0x8ac1d14c418266 0x262c5fe4c439696 0x29ec3234c458a3e 0x98c12e87e694f7) (w 0x268e27089a2988f 0x1862624c3ab09a1 0x312e3cf8479078e 0x1f9a626c1ab057d)) (q (w 0x27943ab4c4f861e 0x93c1338265110e 0xbc403b880e93cb 0x1f9a628c165101f) (w 0xc741878c5385c6 0x92a62ac17f0616 0x2e6c4784c5780ee 0x31543bd89530c0e)))) (q (q (q (w 0x279462881330f3e 0x191c30d8679121a 0x21f441585f70c2e 0x16ac44185631386) (w 0x181c2fc89c28c0f 0x23d462846078ac6 0x181c3e049e58c7e 0x6ac12346079086)) (q (w 0x181e4cf860698a3 0xc2c12f825b0fcd 0x19641014c5998aa 0x11d41af852d0e76) (w 0x155c2aa82ed080a 0x186c47d8619141e 0x191c1ea81370c2e 0x267c43e8a6517fa))) (q (q (w 0x1d5c2fd887f10b2 0x93c1338265110e 0x20ac3e082850466 0x912101c8431112) (w 0x23c415f80770356 0x31640f8877b12a6 0x19e430d879f05da 0x29943238133121a)) (q (w 0xa144cf887d0bfa 0x1f04101882b1112 0xc2c62742039086 0x80e30382028cb3) (w 0x5d43cf8c590ef5 0x250c0b4460782e2 0x181c43e494385e2 0x1862101c7c10406))))) (q (q (q (q (w 0x267c43e83d508f2 0x3dc3024c4f8bf6 0xdcc1b6856098b7 0x484013871286db) (w 0x9e15582ad024a 0xdce2f9836712b5 0x23da4adc02b1565 0x7c46284ab396c2)) (q (w 0x26e450f857098bb 0x9222b8ca4514ca 0x267c5594c5f80ee 0x97c18687e69567) (w 0x80c4468c6184b6 0x7ac5928b4698c7 0x80c189888c98cb 0xe6405689d698cf))) (q (q (w 0x4cc30089e498d3 0x222c43e8607133e 0x210c6318c670f3e 0x17fc5e849e58f82) (w 0x18fe31f8a7098c7 0x21f4301899f10d2 0x63c44381830eae 0x1f9c59c887d0c0e)) (q (w 0x1e7c099830d0622 0x2702303c8430626 0x127431b894113fe 0x318441586070ef6) (w 0x1e7c09989e5133e 0x210c101888d0626 0xc443f342038f82 0x135c1ab84f28c0f)))) (q (q (q (w 0x302453249e589a6 0x302632386790506 0x183437084ad0361 0x15ba630c6050c1e) (w 0x1b8c0cc84ab0b1a 0x6b405d86110c1e 0xa145708be70366 0x319e16689ae8b1b)) (q (w 0x158c12081b51355 0x5a407b8c6098d7 0x319a630c27b05d6 0xafc15c80f70592) (w 0x18f40da8c0918c2 0x1ba43238679122a 0x26ac0f981f90e7a 0x2164434809318d6))) (q (q (w 0x204441587e510fe 0x267c32386651116 0x158c446887d0bfa 0x93c62a4c618a0e) (w 0xb340d682b898ab 0x210c1018c6098cf 0xaf40c08bb098c3 0x93c04081610eae)) (q (w 0x220c0da823b0482 0x6a41118b4e98d7 0x294c30286e30c1a 0x246412081b3035a) (w 0x31ac26488690126 0x4d409981370f3e 0x1f9443f885905e2 0x22140fd8aeb0ac6)))))) (q (q (q (q (q (w 0x80c408882b18c2 0x191c30d86790cca 0x21f42fe8a450df2 0x3186421899f111a) (w 0x31ae1208161057d 0xa14552846f0ae1 0x222c63088891776 0x267c3e088431056)) (q (w 0x15c6446887d0bfa 0x8fa61ec1351879 0x4cc3cf866518aa 0x1f04323861b13fe) (w 0x1b8c6068aac98ab 0x6cc2c68a530c1e 0x23c43bd8c55036a 0x18f44ff81351862))) (q (q (w 0x191c30d8679122a 0x7cc0fc873d1342 0x17f4142871503f6 0x216443f87e50f82) (w 0x21f42b885a31112 0x80c408882b133e 0x316a2b8c843111a 0x6b44d6458d81e2)) (q (w 0x2ab60f981f90366 0x6c2618c1fb0e29 0xa0c4d68611173a 0x316e592888698ab) (w 0x1f02630c5ab1105 0x4cc3e04c6d82c2 0x31be17883130f3e 0x93c27084e318b5)))) (q (q (q (w 0x5c00f823f09aa 0x8fc1278b2489ab 0x1384271801b110e 0x1b8c25684d309ae) (w 0x315426a82bd185a 0x221463781f903e6 0x6d43f2887f10b2 0x316e0fd8c6e98ab)) (q (w 0x7cc16484d5135d 0x319c15c82bf03f2 0x1f9443f885905da 0xa1462a44d5836a) (w 0x1ba462d888509aa 0x30244a086650cf2 0x6d452286470e7a 0x181e186860689ab))) (q (q (w 0xb24306858d0f81 0x180426a8c609813 0x2b8460482be98ab 0x319c3f2887f10b2) (w 0x16242b74c09850a 0x316e37081990956 0x316c30781350f81 0x7e40f98c090366)) (q (w 0x27fc61882ed18ce 0x19e462a8889050a 0x291432389411372 0x1f9443f885909aa) (w 0x80c408882b1086 0x222c300899f0ae2 0x30bc28d44d590fa 0xafc636888503e2))))) (q (q (q (q (w 0xa144ff8c3105da 0x19e42d18889139e 0x291432386b51282 0x20ac26481b5122a) (w 0x26f40c788870c06 0x20442dc899f1086 0x21f42b884d50406 0x234043860e8407)) (q (w 0x15c629b855e89ab 0x2d32604c9530f81 0x7ec17643d787ae 0xcf41e183b2969b) (w 0xcf6355873b06fe 0x3192617c4a91889 0x2e8c1234c5584c6 0x16c10d82469747))) (q (q (w 0x1142632c1bf18c3 0x307c3ab4451849e 0x2a6e54d853498cf 0x13de27b83d90ac1) (w 0x12a452286f90a21 0x1bde37b89e498db 0xb0a637c6f9169d 0x9e15481a1004e)) (q (w 0xe5c023822500d1 0xbc42f480e701d2 0x186c4b08a370296 0x1b6c369890d0c66) (w 0xb6432c40478266 0x9c432c40698406 0x181a034c069063a 0x181a074c20305b2)))) (q (q (q (w 0x3a6074831d04e2 0x52e3d685850f61 0x21e2112c7b5051d 0x20c43c4607878e) (w 0x128c21d86068cb3 0x2c2443c46078942 0x182c31781388f6b 0x18be04988788273)) (q (w 0x245e0b389170481 0x21aa638c3e315f9 0x13fc41b4c738106 0x241c3a74c75951e) (w 0xc7c191842c920f 0x8dc125801298ef 0x8de12780770356 0x8960c580c10449))) (q (q (w 0x30a263cc20f16b1 0x31ee25084a507a6 0x26d263ec433024d 0x8b45a54c7f8682) (w 0xf0c4af4b4b8462 0x1d924afc33b0872 0x181e30384a10876 0x32063d78b931509)) (q (w 0x11e44698b911509 0x1d82303c6071902 0x2a1658f8755078a 0x265435a84230771) (w 0x2c5258fc91511f6 0x10ec4654c81976a 0x320e25184a107aa 0x1ee2642c5fb112d)))))))) (q (q (q (q (q (q (q (w 0x3bc3b54817902e 0x59a643c41f12a6 0x322e0768c898126 0x49a5f5c00b17d5) (w 0x6d44ac4c8d81c6 0x6d41a0890492b3 0x2c364568b0c991f 0x324623b84730e75)) (q (w 0x29ea607cc0f024d 0x12ec2e64c9383f6 0x7c41204c95897e 0x326601d80b0992f) (w 0x2fee003800d17f5 0x230264dc4790f59 0x231264ec84f1232 0x18a407f49cd939a))) (q (q (w 0x18a633a82be81ff 0x48233ac28514c9 0x1afc53c4c9f8076 0x6d45cc4a798d5a) (w 0x105420d81229733 0x32861a084d68247 0x328e439851f10e9 0x2c003800d0d9d)) (q (w 0x1c00686a6994b 0x218c4a346a78016 0xe8a4a3c7f9114e 0xb5a653c55d0462) (w 0x1474537496392c6 0xddc237846a9953 0x11ae1f1846a9957 0x1e62656c3e50d25)))) (q (q (q (w 0x2bd43e44caf82e2 0x2c7c57f4cb18f7e 0x2bcc5428cb102ca 0x24340b5817f0306) (w 0x2c7e2fb89350c8e 0x2462658c1b51719 0x4cc0b24cb395e6 0x312c4464cb582e2)) (q (w 0x63c4624c4b8eae 0x32d265bc8c71182 0x21cc3e587a90126 0xc345e34cb5909a) (w 0x5dc3a34cb98622 0x2f843e64cbb82e2 0x1f44099899c97c3 0x233265ec8530f5e))) (q (q (w 0x1f4a65fc6030bfa 0x7ec4604cc19712 0x60c48f4cc3909e 0x32ec3728748923f) (w 0x210404987ba8dcb 0x19760fd865c998b 0x29c256dcadb109d 0x5fc3d087c30266)) (q (w 0x13145f54cc782d6 0x5c451b4cc9842a 0x333626280629997 0x1d5a625cc4b10d1) (w 0x5bc3d04ccf810a 0x3106620884299a3 0x24da663ccc70eb1 0x227444980ab0bf6))))) (q (q (q (q (w 0x24de435889710fa 0x29ea669c3850335 0x5c43b44cd58266 0x5e43c74cd782ea) (w 0x281a66cccd70ed6 0x22a43534cdb8a6e 0x21a46208c3a8d4f 0x1de422588789877)) (q (w 0x1d94225874499bb 0x12842518cdd078e 0x33863ad8bfa99bf 0x2a5c3b4817d0e8d) (w 0x1e3422588d2952f 0x1de457f8a2299c7 0x11e43d74ce58f7e 0x1e7423c887a99cf))) (q (q (w 0x233423c87aa99d3 0x9ac13b86a699d7 0x339e67388d299db 0x30763ab8c1d0f81) (w 0x33be13881811671 0x9c4678c1810639 0x33741e288e899e7 0x1daa474c4a10946)) (q (w 0x1d1266ec17702fa 0x33d666e874902ea 0x21ea67bc2d91275 0x28945864cf99946) (w 0x222c5dd85e699f7 0x9b45424cfd911a 0xc2c5864cff84d6 0x28e43618a2a9a03)))) (q (q (q (w 0x156a515c0ed0e7a 0x274e2e684e113a6 0x23ac399854b0b99 0x11bc5154d038e7a) (w 0x28ae21e8175144e 0x18a540c4091501 0xc444e78d058a6e 0x1c42684c5b31a0f)) (q (w 0x15fe234846d0afe 0x59c0b1809315fd 0x34361e288fa9a17 0x2041ea82571225) (w 0x1a60c080689227 0x343e1388cf11395 0x2ee222fc33108bd 0x1b2a67dc80719f6))) (q (q (w 0x32f446246cb861e 0x34461e28cea997b 0x344e43b83c70ec5 0x221c4418bbb11f1) (w 0x232268ac88b16c2 0x23ea68bc8cd144a 0x17c43d34d19950a 0x7ec4634d1b8296)) (q (w 0x1cbc4e94d1d90aa 0x23ec30e83bd0e4a 0x222c5b08d150b0a 0x16a42d989c5111a) (w 0x5d408782b10b6a 0x232a4e9c5af1456 0x22f446289cd185e 0x222a617c8d3119e)))))) (q (q (q (q (q (w 0x112c68fc5b50b52 0x345e68b88ca9a43 0x23fc3b08b2d0be1 0x2eac2504b2d8eca) (w 0x234446187ad08f2 0x11e4180879e9757 0x1b441e38b229a47 0x3496109851a9647)) (q (w 0x2a2a4d3c61d134d 0x143428e8a13065a 0x12a423786f9077a 0x289c52288fb03f6) (w 0xc0c6828843110a 0x27c418888811106 0x16d42d785b3138a 0x28ac0ba82330562))) (q (q (w 0x28ac69089d3031e 0x284e27189a693a7 0x1a9a611cc23110d 0x308a693cbed1a1a) (w 0x28ac0ba8d210b6a 0x2e3c34549d393a6 0x1d24560878e9457 0x289c5c7c3c708f2)) (q (w 0x1efc3e982dd11f6 0xb145c74d2193a6 0x1f3c51288fb144e 0x1f4c69087d10b5e) (w 0x1f325c7c9d30f7e 0x274c3df8b8f1a1a 0x2b0416c8b6c971f 0x33be6778b6c9a43)))) (q (q (q (w 0x1cdc30e85e116c9 0x2d961e284e311f2 0x1f445b285b30f91 0x1d2469087cd19de) (w 0x43c5c78cd919ba 0x2dac4e987bf0fa6 0x13e41d14b6593a6 0x33760cf8273171f)) (q (w 0x24544998d03093d 0x34861898cd89a07 0x2a025d7cbaf0f99 0x23e439283cb07a2) (w 0x138c30e8afb144e 0x34a61888b509503 0x147469482730abd 0x34243e58983169e))) (q (q (w 0x260e3e487bb0466 0x66412980451691 0x161c2c482d30d32 0x23e41e889a70b06) (w 0xe444c187cd09c6 0x2bec51383bd08de 0x2d943e287b30f7a 0x1be430e870b0896)) (q (w 0x1f242d787cf148a 0x274c2d487d10b66 0x1165b2810f1a42 0x116022830316c9) (w 0xc2c169c30f0d4d 0x1eac515899c8b0f 0x213c46085871602 0xc3c36e4983919a))))) (q (q (q (q (w 0x33624e9c30b133b 0x1d14687876f0616 0x28ae0b5831d045a 0x1d6e3ad830b17f5) (w 0x30725b2c1771976 0xc2c3b74bfb9882 0x2f1c6648062983b 0x32f2620c30b061e)) (q (w 0x95c2ab48f591ea 0x31ea65ec4e307aa 0x16d45a98b610ffe 0x1b4431e8165026e) (w 0x5dc040861d122a 0x1ddc3ba878d0e8a 0x114158877f0eda 0x18c28e872c8e8b))) (q (q (w 0xc3c1398807116a 0x8cc0bf830b063a 0x1dfe3038bfa8e5b 0x187448a86d10c7a) (w 0x1cb63968c7b8dca 0x8bc0f88af30479 0x33260bf831d049e 0x199466486e50efd)) (q (w 0x245432386d10c7a 0x16bc4f8872d0c3a 0x1cb62d487450b6a 0x1d161878d0f1839) (w 0x2d8451384790ed1 0x2843c68a2b0e8a 0x331457f8a7a8e8b 0x7c4332823d0126)))) (q (q (q (w 0x3104127822f0c8e 0x60c554891f063a 0x1cb42da89f10e8a 0x1cb602282330b52) (w 0x22fc45b89130eb9 0x2d223a2c8b91096 0x1d7c3b0877f8a3e 0x2f2457649138ece)) (q (w 0x22da515c8c91182 0x22e445f88bb1586 0x149c1f287409587 0x15bc2e682a1071e) (w 0x28946368b4f03ae 0x1e2c0fd84a90b0a 0x1e0c5a98b610f12 0x1ddc3ba878d0f0a))) (q (q (w 0x1be430e87250eda 0x2c4a5a9ca451372 0x191c33289d31966 0x32f464e4c1d861e) (w 0x30bc3a289130102 0x1c2c1198c1d04e6 0x93c32386650c3a 0x30542548ac28e8b)) (q (w 0x2c344e98b13100e 0x2b045548ced185e 0xc2c18e830f0e8a 0x1874397823302fe) (w 0x31ec3a2ca450df2 0x16bc158804516a6 0x1cb42d485b30b6a 0x215468e8cd4983b))))))) (q (q (q (q (q (q (w 0x289c4c18d1b08f2 0x1eaa4c1c61d0e4a 0x1c944c181711a36 0x11e444649838c3a) (w 0x260c21d879f19fa 0x23d460e891f1552 0x18743978b530e8a 0x1cb42da85af0b52)) (q (w 0x1cb602282b10b66 0x5fc1858b710639 0x1f345b588f88e8b 0x16a43e889b70e8a) (w 0x16bc3e780450ed6 0x1d1639685b30f92 0x1e3c23c8bcf0bcd 0x1f4c30e872f0e8a))) (q (q (w 0x16d4559472d8e5a 0x16bc3c48585058a 0x11416d878b0f1a 0xc4c16ec72d05ba) (w 0x59404987788e5b 0x1da409989150c7a 0x1143b5877519ae 0x9c465247458e5a)) (q (w 0x286c3d2830d11eb 0x5ac0b88cbb063a 0x3a60c180e89307 0x245431e862f02c9) (w 0x16a442987af0266 0x9c46934ab38e5a 0xc745428cff061a 0x30ec21d8b1f11f6)))) (q (q (q (w 0x2fea58fc9150c7a 0x16d458f40e981d2 0x1cb416e82331a12 0x16cc559874505b6) (w 0x12a44ab4b1f8b5e 0x594096899312af 0x2d4e65a8af31a26 0x4cc3d689570f51)) (q (w 0x2d4a4abc12d1326 0x255c6494b5388de 0xc4418686dd1626 0x23ec2378b531552) (w 0x16d4074843b144e 0x291431e86f91372 0x2acc2d98b1f122a 0x16bc3a2872d05ba))) (q (q (w 0xb6c39682dd1306 0x2dac57d40e98e8a 0x247c3a487bf078e 0x1d142d487d105b6) (w 0xc345eb495781d2 0x260e0c1831d0622 0x16a43858cbd0fa1 0x255c3e487cd0c3a)) (q (w 0x260c3a486e50b66 0x1cb43a282db01d2 0x16a43c540e985ba 0x33ac51342dd808a) (w 0x1d1667387b48e5b 0x21e23dac91f1651 0x18643da88cb078a 0x3a418085a919ce))))) (q (q (q (q (w 0x1eba16ec2dd05b6 0xb740b885a90602 0xc0407442dd81d2 0x16bc55287888f6b) (w 0x1e343da876908f2 0x1e92022c2dd008a 0x60c52147b588f2 0x1b443038c4a92af)) (q (w 0x2c7e2dc8ab38c3a 0x2c7a491c9230479 0x3a42da82dd0602 0x11416d891f1653) (w 0x2dae3d28ca496a7 0x201c5f587b51549 0xbf417f822f161a 0xc0458f8183063a))) (q (q (w 0x2cb41ea8cea8f6b 0x18743928a2711f6 0x1e7c627888c963f 0x2c7c21d8757110e) (w 0x1dfc4034b1f8b72 0x93c6768ac30dba 0x2c7c0c1831d05fe 0x1c2c39787b505fa)) (q (w 0x11416d83010c3a 0xb742d789cf01d2 0xb762d98b530b6a 0x11416e8aa91651) (w 0xe04388846085bb 0x23fc507477f8662 0xb7418086e48f6b 0xbfc47a48ff81d2)))) (q (q (q (w 0xc043d2831d05fa 0xb740b588ff02e2 0xc0c074804505b6 0x116074858f01d2) (w 0x3a65c884791725 0x221216eca2711f6 0x10f442148f596ce 0x161447c48ff8eea)) (q (w 0x1d9404288789653 0x2d4e0c38c0c965b 0x33b25b3c2b1190d 0x22845db4b7184e2) (w 0x2bd62488af49143 0xa72247c48f1995 0x1254608429d8056 0x29062468a409723))) (q (q (w 0x2d224e8c5fd13a1 0x2e7c4c74b498bfe 0x14c625e8530931f 0x14ca013c2ab004d) (w 0x62c5564533897a 0x2e4e2488c8a955b 0x2a6a4a8c49312a1 0x62c4d64a9b897a)) (q (w 0x2be624a8af8935b 0x323a5dbc48b1905 0x125431f4bcf8922 0x124e24987b6892b) (w 0x29e2245c48b0c0d 0x180452044918922 0x18fe2fd87928c0f 0xcf23bfc5650efd)))))) (q (q (q (q (q (w 0x176c4a2433d891a 0x1a8c367800f0db2 0x176e1e383b6891b 0x22d45b5851f13a1) (w 0x1e4e36e86a7100e 0x1ede4658a2b1171 0xfec20783310b89 0x8ac5f543fb8736)) (q (w 0x17161388b5c881f 0x17924a2c51f1129 0x11ec2e68a2b89de 0x2a9416888eb12c2) (w 0x1614512873d148a 0x21c1f4834a85a3 0x59c214842b011a 0x17340768b9309da))) (q (q (w 0x216c5ab877d11f2 0x187439287e91136 0x1cf43618647121a 0x10dc21f869c8697) (w 0x224c24988f91692 0x23543d085b30102 0xd2c0c1817f0eb2 0x1874323870b121a)) (q (w 0x1fa442d816b0466 0x11444d8585111e 0xf9413f87408697 0x75c2b785250a4e) (w 0x1bf42c284a9169e 0x75e39e89a10bee 0xbf41d182731521 0x22540eb884505fe)))) (q (q (q (w 0x173427087e910b6 0x227430e87250b0a 0x133412041d7808a 0x9d40cb856f040a) (w 0x19f4329866b05aa 0x4c4304860b0002 0x3b43be817f0f42 0x26540b280f301f2)) (q (w 0x23bc3f4885b02d6 0x2684323890d0bee 0x1e82000c1dd0e7a 0x3b4099877d02fe) (w 0x26540b2800104eb 0x17340eb85071802 0x16140b582b111ee 0x191c486861d0e4a))) (q (q (w 0x2a92000c045113a 0x204249873b08fa 0x60c0bf87590f42 0x45b08437087e) (w 0x16cc4498647121a 0x227444c834b112e 0x1fa4447887d0f86 0x5ac022885b1136)) (q (w 0x29c22880a88003 0x62d78000814f 0x1f0a054cba90f91 0xc0c00041d7808a) (w 0xd2e57c886a8003 0x5ac4ca827502c9 0xd2a13ac9150c7a 0x1d640c1877d01da))))) (q (q (q (q (w 0x442282750102 0x75c0b5804510fa 0x75e2d988928003 0x2228c0ed146d) (w 0x95c3af40018b52 0x2a4223ec1fb1986 0x133667b82ff05fa 0x2ee43f3844111ed)) (q (w 0x2eca292c76f116a 0x1492329c9a7144a 0x2ee2292c2c505b2 0x2ee233ec30b061e) (w 0x2c3234ec2ff05fa 0x2a4246ac2ff05fa 0x23e40eb4a418616 0x227444b8b610b0a))) (q (q (w 0x28da0ebc0451136 0x75c44c4a7982da 0x20449b41d7808a 0x3012552c7590b66) (w 0x2f6427785cf03a6 0xa7c18587a108f6 0x179455285c51522 0x1f0c44b8585092e)) (q (w 0x216c3f4887d113a 0x18743978725008a 0x8b412785f711de 0x40eb82db063a) (w 0x11444c80451136 0x67c4f8806283af 0x8b452087a088f7 0xb1431e831d14f2)))) (q (q (q (w 0x211451280ed122a 0x1f0c2668b610efa 0x226c43e8899113a 0x75c000804519ee) (w 0x18f40b78a3681db 0x9c48a87a101ca 0x1d6454888450616 0x247c67b87c3099a)) (q (w 0x3b416d831d045a 0x16a40eb8001008a 0x9fc03d8ad881db 0x24642918adf0512) (w 0x11ec44a81fb1862 0x1c2c4778b490a3a 0x18742fb87591126 0x211454885c50b66))) (q (q (w 0x226c4478899112e 0x93c022823310b6 0xc341818311063a 0x2a4203dc00101da) (w 0x11403d82d90622 0x2a4203dc0ed061a 0x11403d831119ee 0x16a400080ed061a)) (q (w 0xf2457a40018b5e 0x1ee63b8858808b 0x17c2076c25f12f5 0x147c5278b4911da) (w 0x208440d88190b0a 0x97c4b2881f103a 0xe6a0ebc1a1049e 0x1232085c10b019e)))))))))) (q (w 0x1fac49786d90876 0xbc08581010306 0xbd418082f90586 0x6fc02d82470436) (w 0x16cc0eb819f12f6 0x85c2d90002 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,963870934161932335),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(14,921139219441970303187357958226),(19,6752323570481449058448),(23,96768768532615),(28,65289410570967669760229511),(31,954875282531164297),(34,100949475365900790123339790),(35,32245807291462555348314668855016078309596625838096),(43,111611974123661),(45,96768768655499),(47,792729752087707787),(48,128657626120396),(49,8707921672960638042284),(52,963872585375948886),(57,1135037413930541228),(61,1540348726613663766),(63,673463562802440916150167601159),(75,842269899086766219),(78,11678122127),(79,13577312604388663763017),(83,673512227711312025688995889160),(84,126449676247070),(85,79172421288017),(105,14765605011),(116,9297861653862831333457),(118,11879653422),(127,118477903405421912725274630),(130,139103993348301),(133,343045836833112709595759325608283193999454),(145,8154420235271450837128),(156,163425615864559321056148537350),(165,9298248970029465772060),(175,111838108835827811588161620),(185,79167052046361),(199,16980582641),(200,94018043199622),(201,98416425255046),(202,124804368777350),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(212,194621209362531),(216,13208413748962376736809),(221,3813882065300745560857892824355396323750723615),(222,10847144907794660253702),(229,1035927981128999046),(230,1035927981531652230),(234,14020102025499160502380),(256,163425616307353245215308726278),(257,117660227911766),(258,10994736881380184383498),(266,9298240006267967209642),(267,1053944579064430763),(268,133053122240658),(269,1053944578930204810),(274,282270278373146871828672757766),(275,8633913992245169733770),(279,9298240006267967250602),(283,51680335159311),(311,1085466478122246174),(314,398655381818318365001030819854),(325,1139543212648267957),(326,11289920813158069854226),(327,11289920815357093109778),(330,1094477526070542490),(332,837769598330101906),(333,1089971177462849682),(334,837770698042761351),(339,15532680958410100195348),(360,174245343505410955010272468103411364241433),(361,1080962877890994288),(366,623968933220035436400249339936),(377,4722789853673566847002),(404,14794739153262386675778),(409,1974501),(414,555396320233986056471815483610283811291146),(420,12027664488512367419398),(421,4722798854274543771670),(422,12027736550504451858438),(433,307039356319737415769300418588),(434,8929066404872709161106),(435,132506990485680),(438,132504641470601),(441,1139543212178514096),(446,1486230763086635018),(447,1486246156249423882),(461,128656954572938),(465,9298244509318241452204),(480,888879638002563292213115723846),(491,1085492868750647441),(495,16107839632),(496,59822521210098784730603259450071048264),(501,1522263958689046546),(502,1522279351851835410),(509,8929278091646307811466),(519,1067478468093370536),(524,16645005533),(530,8892141388229699272872),(536,9335137998015148269772),(550,1121521666105204940),(551,1026940026482163865),(552,708130115437997659825648148505),(555,1121521666105114777),(556,132502963200081),(559,1117012018358452376),(560,1089992070465749194),(561,1053958323832209555),(565,120959836307539),(574,594281947880267333963476230187),(577,125359158263965),(581,7140032177224344669734709418975264),(583,10551974491763392094230),(584,68623707732133345900019043124610875426),(585,8296213655892576140887563882962958),(586,4722722284834474115089),(587,1711436585998639196),(590,86441664356074460052430873),(597,194620672491619),(598,194621209395299),(599,16242262243),(600,15705358563),(601,1859799),(602,10551929453568162258970),(618,122406174417886809864421391),(621,1049465718582927530),(631,2535600816102142132265419658395682),(632,13282160193960348811304),(633,13282196226605859799080),(635,1085494517279621265),(641,1117024664621465800),(642,1117020816129196200),(658,343045836833048321903231483913060838539358),(660,14765211723),(661,2535581006945450578930107907694606),(664,277331515939597768003812868140),(665,307042076882487431396084695084),(666,13429788193594314162220),(670,1026935627563204762),(673,9335151511563212128460),(674,101716369547318),(675,9150675058121249792105),(690,132506923581645),(692,93696068076206599713513494),(696,1139543212648169648),(703,76171292834334577591214234),(707,131952670908528),(710,117570471175457090184601610),(711,1531934),(713,13724936101522781667380),(714,13724936103172250435636),(715,76473745654662473696542925),(717,316950432973853928304224698400),(718,1139547610761887925),(719,1117027414004367540),(720,1135043461982617780),(744,2596448045819348736855267885908000),(747,1139547611097038878),(748,1053940729431351434),(749,100948885029553636389298190),(753,111225787599529900205940815),(758,2535600817311215543840439949131810),(760,13872496542763753201752),(763,28455207006),(770,14351864145614343323654),(771,12987052816778052313120),(772,14499438098204019736582),(773,14647012050793696149510),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,1508763056686546982),(779,3481969),(780,4722803383716721328160),(781,3547451),(782,27717009502),(783,1135039063265132714),(785,3514641),(787,3350805),(788,16624574905800796888285198),(789,3449113),(790,3514649),(791,1116958681439920143),(793,3547421),(794,3383583),(798,3514655),(799,4612194984015461744688),(800,14499591230488700059682),(801,14647165183078376472610),(802,14499591248083033849922),(803,28992077918),(804,120956615057555),(806,12322848430735546228806),(808,3186987),(809,41875712474297663772867697827912548408),(810,8929278094948869767372),(812,1116958680366063631),(813,1589797059895279630),(814,3947868971642804027406),(816,20335034462),(818,3547439),(823,3187043),(824,3383607),(826,4722884448507799199770),(828,3547447),(830,136350717419640),(833,3350841),(834,2744635),(838,13872496542762679066649),(839,80273610948638),(840,3219787),(841,2028448957264014187361744988487686),(842,14647165200672710262850),(843,3285347),(844,14942313105852063088706),(845,1035926881885814886),(846,136351992578168),(849,1089951383434608754),(850,3187019),(851,1080962878159519856),(854,3383631),(857,24181431293125797785845777),(858,3514703),(860,3187027),(863,3383639),(865,3449175),(867,3514711),(869,125355601141899),(871,702641815480746012),(875,963867632808181806),(876,1116972981198831736),(878,1053941280395296874),(879,3209999204295301636121),(882,85771571437601),(883,35063091988392191936053318),(884,3449191),(885,2150183023526277184971203076702218),(891,1010267275345448851108805279782),(892,3416427),(893,35063092006408789468790858),(894,3481963),(898,871558452566413900990726783006),(900,3579060201952221806617),(903,172634801659954),(904,9298240006267967611082),(905,977373487780929670),(906,576512433309761578),(908,1544798451580682290),(913,4722762847470307696671),(915,101716571013289),(916,1544791853705740358),(917,5111781311226121239412233716981960),(918,5111761478491907765276557250854944),(920,576529479028686940),(921,4722929496601989464156),(923,508960090381549647),(924,2892111),(925,15052993570294320398402),(926,28186771550),(927,1026919683100868776),(928,2454431560583041301546289728946210),(929,8633918497494601515146),(930,871585959133831123247079104544),(933,454634856505791655805331191643960242651202),(934,12618009843415447429145),(941,774711505421729808),(951,810742502202212376),(952,1247046469598402444111371694857565554346160134192789567779444947017800),(959,9298249013467222294733),(969,517271073432330506543137326257404762095713),(970,626472924366164552817562976456),(986,61149356153906950567452909233089814576),(987,7505115550093248009750285254524978),(1002,1121523865061097589),(1003,1026931779137937562),(1005,819735405792378934),(1007,837749804301860922),(1009,80273610948686),(1011,963869287847886934),(1013,80273610948704),(1015,125903880405126),(1017,316949224343168704206558650393),(1019,9298244509318241714379),(1021,13651153627726985224245),(1023,8296213655892576140887563882840074),(1025,12507189738243388162054),(1027,1135006073687965820),(1029,1058448728716075162),(1031,11585348008035242688527),(1034,247614002861602096447494873094),(1035,100059182391311),(1041,8928908745346887942176),(1104,1035926882221416550),(1114,76171477310752275358351477),(1130,133053457694834),(1131,13429788191944845393964),(1132,12322934001327489499206),(1133,196819561537603),(1134,196819561537571),(1135,125359158403281),(1136,11142049619144025038865),(1137,14832279698),(1138,1117019159009239136),(1139,1117019161626460249),(1140,7140022271286031101436025530712096),(1141,3449209),(1143,3481903),(1144,10551974489564368805902),(1145,2892063),(1146,1053959970750283865),(1147,4722911482202540408888),(1148,4464634545523806421080),(1149,4722803383716452892704),(1150,316949223900487379383126261798),(1151,7896044216647773003834),(1152,1080943081916342302),(1153,3481959),(1154,38689869460746878073749542),(1155,819734303528853558),(1156,1026940026280878283),(1157,1085467577835462710),(1158,3547423),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,61149599567608196705190767746540240912),(1162,28723642462),(1163,232746933813729620145547165710),(1164,11142315338119512449038),(1165,1094477525801844870),(1166,14020102025499160444981),(1167,132503500431505),(1168,1062978716488294539),(1169,232747236229669978938445873166),(1170,106389641527148872540094481),(1171,1139543212648366288),(1172,10537107514),(1173,13318999609771288756258),(1174,37782916796577929243131933),(1176,10537107486),(1177,3514721),(1178,3481935),(1179,623994323835474659697572429838),(1180,93693927983656080322551830),(1181,132503500562592),(1182,3449143),(1183,86745150360733360006496288),(1184,3416379),(1185,28411933665912711857487886),(1186,1053911039865626720),(1187,594245071879327059109264850984),(1188,1292563332980850710),(1189,1292563883072208918),(1190,16980418780),(1191,2810143),(1192,26599578080272879938953242),(1193,963870386016215063),(1194,2547999),(1195,101166412406929),(1196,38689426680315922522431502),(1197,1049465169229701263),(1198,1117010367546597430),(1199,38689205287875036433350678),(1200,3416445),(1201,297135834677144667480610062360),(1203,14315123807345938333762),(1204,2176968032516785356826),(1205,2176963526167573512214),(1206,16913465473),(1207,2744607),(1208,16644055070),(1209,16644964481),(1210,136351656714294),(1211,14765211731),(1212,26599578080260235488075790),(1213,1425454),(1214,13208413754460270542886),(1215,8633913996085943459883),(1216,1053905541636317214),(1217,1139511871063334942),(1218,1053905541636317280),(1219,7563885732483294199948),(1220,136354877939814),(1221,1914089222441812010),(1222,232747236229651964539936358414),(1223,9150670557827942449320),(1224,100617059377294),(1225,1035930179346415643),(1226,4722789838828884639758),(1227,136354811551958),(1228,4464548966684787605536),(1229,15772237997),(1230,1053941280126771306),(1231,95),(1232,3449203),(1233,132502963200105),(1234,1135009373095297180),(1235,4722911475605470642232),(1236,5111781311226231937892171847663784),(1237,7651246166),(1238,2028404386284037923462673126735878),(1239,2028404384168011861222355525255174),(1240,2170465435547780508135207559380998),(1241,7627077366491404415415201427030088),(1242,13208332681418425950255),(1243,1135043453391888414),(1244,3416435),(1245,11142315338119445266446),(1246,8053899350),(1247,136905438937174),(1248,16711041110),(1249,8053997654),(1250,7651115062),(1251,13651153631026661179442),(1252,4243016879570600378390),(1253,138550948733084),(1254,9150639005139001606187),(1255,16242229475),(1256,14020088509751603503133),(1257,128654136025194),(1258,118205889552480),(1259,1085497266260017296),(1260,129207784038539),(1261,1139543212648317098),(1262,10551929453568162258958),(1263,1058448728581857422),(1264,65288783458239154064924822),(1265,111225898279992692725645329),(1266,891425031574052344718489354278),(1267,1139544862318485724),(1268,8053850166),(1269,16710811702),(1270,13651108582383788974135),(1271,2040035),(1272,1859767),(1273,1139536064144818376),(1274,2535581007851665260734022372622370),(1275,120960373448851),(1276,1418692713071067178),(1277,139104060407989),(1278,11745468558),(1279,1414193508872806426),(1280,6235720152578331345032),(1281,1044962122311188519),(1282,132505110683753),(1283,132506990731433),(1284,1134973634403524686),(1285,14020102025498623565916),(1286,133605092835482),(1287,13577366650333239574576),(1288,1026942225639637192),(1289,38690090848697360352739384),(1290,113643749955257344492765209),(1291,12349341745),(1292,12148146336),(1293,12349448352),(1294,136354006221005),(1295,14764630043),(1296,6715398548333900587023),(1297,10551929440923711389721),(1298,4612231017210527285304),(1299,4722803383716721393696),(1300,157783878352922),(1301,517250467903359840127279935138233382764578),(1302,232749654376493142173167067150),(1303,132506990739625),(1304,13356005721448725102666),(1305,1121528813870252208),(1306,132502963167313),(1307,86441664356061815668711446),(1308,4722789838828884672534),(1309,12987070831177098764368),(1310,129207784259723),(1311,13577312604388730871887),(1312,94569275564128),(1313,101166412464273),(1314,27918336094),(1315,38690238350587407785787421),(1316,1855553423610380396),(1317,4722789852024635015190),(1318,38690090763120168722120729),(1320,1950088878576943126),(1321,123615100291544634567647238),(1322,1544798451580813394),(1323,13208413754460270772294),(1324,4103505916690493054526937070523963172245274690),(1325,7302553858654636807934968194465862),(1326,21269615559050743809829540848082346001),(1327,115462278439051),(1328,11437373169657520209951),(1329,139104530301141),(1330,576512433309761562),(1331,102816485294234),(1332,1630361895557636173),(1333,132506990280809),(1334,100949475365906288218857546),(1335,1121528814205984976),(1336,10551893412126692425745),(1337,12322934001327489499150),(1338,1117020815256895700),(1339,792729753094414482),(1341,576512433309696026),(1342,4612194984016132948048),(1343,1094477525197996179),(1344,1427416492866838577283415079489927483971092512),(1345,136901010129049),(1346,131951059804241),(1347,13355924648406880313355),(1348,1085496718383251629),(1349,9335169527061367455956),(1350,9335169527061703000269),(1351,819754099772031030),(1352,98967590600800),(1353,1950089428668301334),(1354,792729753027223687),(1355,702645114417979425),(1356,1085463729074946190),(1357,307042983687456028022492430370),(1358,120960843423898),(1359,9335169527061367455961),(1360,113652604392412726822567977),(1361,614092012594657280801826586802),(1363,100059182276633),(1364,11342651537),(1365,819708464468508697),(1366,247607957310063223079140941863),(1367,100066833702966),(1368,132506722107537),(1369,5111781303062993877573437112434720),(1370,15532703509397612847192),(1371,1080963972637270070),(1372,1040428282691272873),(1373,132506990543021),(1374,117657945710681),(1375,67963555842068352477073370509482319890),(1376,132503500464273),(1377,7707939644316302170567715534610534),(1378,846853145309238579751365017670),(1379,136355885244596),(1380,827043686533885356516693344326),(1381,1139536064144801946),(1382,1896072624640639014),(1383,9150670557827942441133),(1384,114912589840528),(1385,8929066404873044705419),(1386,788210208669253766),(1387,1053944573828915243),(1388,2089335797133173826439968242941962),(1389,8855274904080005603375),(1390,1878064824006098994),(1391,4722789847626051567654),(1392,11437499272096421175334),(1393,29922832695026112912244742),(1394,8929305058264664907793),(1395,73147908202978552159813771),(1396,1035927976296177703),(1397,1414162722278776874),(1398,13651113095330943262770),(1399,129207784546474),(1400,79170139185167),(1401,9664061455),(1402,12322888959833724805134),(1403,111225898279992691517685777),(1404,4722722293080878473238),(1405,4464548966684519170080),(1406,12617969311018801094687),(1407,102265051004955),(1408,1080966175620202523),(1409,871548477895258300936769241117),(1410,1085496717980573866),(1411,13577366650333306880080),(1412,12987016787981905813536),(1413,1089968428347703312),(1414,1089970077414260850),(1415,1026919682966675591),(1416,8412526043962652614802),(1417,837768498281513018),(1418,8412526042313250930856),(1419,98967590600734),(1420,842269899086971035),(1421,139104597278893),(1422,9335169526511208620205),(1423,2810223328227543341907939354631955879845150752),(1424,9150287705671201398812),(1425,106691282672723124969152526),(1426,1139543212648366256),(1427,224308023312483),(1428,37783396492999085888618584),(1429,1135040155125456974),(1430,1116971880478531599),(1431,819711762869313590),(1432,8486321992267675230262),(1433,435806883542358030672054009992),(1434,1058470170803527855),(1435,8412557572458511982762),(1436,136901010202784),(1437,1085466478122491934),(1438,1085496717980590253),(1439,1711436585663078508),(1440,129207381500043),(1441,14295900304),(1442,100949106403997718168330257),(1443,1053944579802652841),(1444,13577348635934797389872),(1445,136905372786861),(1446,1414189110826254383),(1447,13355929156955920621615),(1448,139099765014558),(1449,1819518574713471015),(1450,1711436585461702748),(1451,136349643120727),(1452,9298280541963685331113),(1453,684613670324084766),(1455,100617059377312),(1456,136353804386393),(1457,963853889651286094),(1458,6346436645264831029279),(1459,83568722632727),(1460,1089954680358510679),(1461,810742502202245148),(1462,11275575326),(1463,65289927187896921448718471),(1464,98967925956720),(1465,136901614207006),(1466,15503081502),(1467,128104850071694),(1468,563016481660305502),(1469,70730536080009972552138919),(1470,10335526995),(1471,132506923409578),(1472,918845935957803149),(1473,819754100107386934),(1474,100059182276625),(1475,1582191371073917348503010435743750),(1476,1134992876326101023),(1477,8855256877040266960950),(1478,13208386729564038815782),(1479,76171219020334484220641449),(1480,23878056036510077672480790),(1482,8744810635517526139046),(1483,53331750010897),(1484,108202698242195238399959087),(1485,96768767614991),(1486,224308023345251),(1487,16175112368),(1488,1135033558256771143),(1489,614091105974070521880817033386),(1490,792729752825888902),(1491,460569311954164795935032475791),(1493,343044839749648588112817456581251049390112),(1494,62127843434526),(1495,131947905556510),(1496,11812470841),(1498,1026919682966675598),(1499,7140022271285145518106149774426129),(1500,1116991675178483832),(1501,9298249001915302977622),(1502,1058442681200779430),(1503,1026923531190263976),(1504,846807205722264854221115834390),(1505,1058472918575866025),(1506,1026940026146660506),(1507,124806650757288),(1508,9298249016208954138736),(1509,819684821075894287),(1510,9150404784419448447030),(1511,316947410622438421332469669935),(1512,113643749955257346237980728),(1513,123615100178952994481725446),(1514,1012654900665982928595003260938),(1517,129206710657163),(1518,1085463728873414798),(1519,120956614992011),(1520,1080943078694838302),(1521,62127843033105),(1522,68727597850716),(1523,11437499272096421175318),(1524,1058470166910853254),(1525,1026919682631098536),(1526,98967590600782),(1527,792729753094529159),(1528,1085463728873611399),(1529,1035927975088218151),(1530,70729023428980979902242951),(1531,963872585039691799),(1532,69518842685763405895426071),(1534,233104854622302),(1535,11437373169657520111647),(1537,6442835983),(1539,11437247068317056942099),(1540,963870386016665623),(1541,94911671576630320557309996),(1543,534855083523260583858530238600),(1545,747786514375139103323181146126),(1546,109412398870107956040917039),(1547,1139543212648169617),(1548,2892057),(1549,792729753027199111),(1551,963817602411536399),(1552,3383424),(1553,594275901111135298328879349792),(1554,122408351372412926619615298),(1555,1010193227901060127682560852034),(1556,123315045737123898500644930),(1557,222109000056931),(1558,123617129618052973334986786),(1560,4722848419710780194863),(1561,7708226811946787259666526789640240),(1562,133605428256915),(1563,963823652342865937),(1564,940899114287883687234563219542),(1566,117570471193471488694116358),(1567,5571493222691782254606),(1569,623997044324487282614945054891),(1570,4612194984015730294826),(1571,8892294512816187367510),(1572,108202698242201285848326219),(1574,1396207697397170198),(1575,64682143544355127275266065),(1576,96768768688167),(1577,7896039728446342111318),(1578,9335137971074227364009),(1579,96768768655375),(1580,963866538062061654),(1581,549957784193497929607120731413282958934050),(1582,96768767647783),(1583,96768768688143),(1584,8633913992795529773222),(1585,13872496542763753201720),(1586,70729023460506727251017897),(1587,963849490866233359),(1588,72846488436348133047541903),(1589,6288294709540321106910483858055195),(1591,15385071005063971299375),(1592,12618523254323059023903),(1593,52778638647311),(1594,75264229273503114548084790),(1595,1540282755446235158),(1596,623997044324275582642374926505),(1598,6789090952341407989849),(1599,108202661326189092844003375),(1600,8412526041763293757582),(1602,131950053400672),(1604,86441664446142054620454934),(1606,4381525416582647045594305558364296),(1608,123314123386407213708361757),(1610,1693423836756484184),(1611,1360181098864492558),(1612,53198971783200660266270860),(1613,8928926761944420720733),(1615,55616823422429918951276689),(1616,13208332681419566997542),(1617,1080992561818869838),(1619,1135039612953886896),(1620,1121528813870252141),(1621,115459056443467),(1622,156546505898354161178027518096747805097990),(1623,6862891410292029530143),(1624,108203104088588605979025455),(1627,1053910490579599466),(1628,16980402344),(1631,138554572284001),(1632,138548935098401),(1633,8855491099955487432747),(1634,102258474082319),(1635,86444136643167634735095867),(1638,8671001163215454716076),(1639,7895855029178331422735),(1640,702614320642777105),(1641,1058457524204880006),(1644,85772108308513),(1645,1139543212648358057),(1646,1135039612953878697),(1647,7140022244689367922009004334350368),(1648,810742502202146832),(1649,9298275989428407902297),(1650,86445058993886516537311264),(1651,9298275991627162722397),(1652,1134992874514653262),(1655,136899734937630),(1656,101166882201745),(1657,101166412439697),(1658,83572548182049),(1659,132503433453728),(1660,1135039063197065294),(1661,5111781311526360184714158991409208),(1664,1089965679099224178),(1665,2596457950851521356261696612302936),(1666,76473450479738993033724076),(1667,76473487400253688972263598),(1669,708157923277657112701946814486),(1670,38689795628729638756933664),(1672,76171181775491893016797263),(1673,1089950282312065105),(1674,5111781311528574055237075184894038),(1675,623996742129952822722942402616),(1676,72540862415685063759560736),(1677,7626810005901326202649757012918300),(1678,9298212957725321977899),(1679,12281905238),(1681,7896048705403993432150),(1682,1058470170803527819),(1683,4868224015280552564598209841397792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569746,get4 s2569746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a0ebc00101d9 0x83c18a829d0302 0x6fc125824700b6 0xb640cf81a112f6) (w 0x42e0eb810b0002 0x226444b8b291125 0x10ec42241d7913a 0x5fc55e42899086)) (q (w 0x5ac5428ab311f6 0x269c32985468793 0x12360998a2288f7 0x17c439286bf1781) (w 0x212c5fb84410b0a 0x210c42a8851109e 0x340a266c8530eea 0x201c35384790876))) (q (q (w 0x2a445b587e7116a 0x171618082fd05fe 0x2152329cbab1131 0x16144db878d091a) (w 0x123668d88f90ca6 0x3454246872d112d 0x245431e872516c2 0x123630e872f1586)) (q (w 0x22542c2851f167d 0x2c7c44e8899112e 0x1874397848d0306 0x349c548448d82d6) (w 0xc2c1878b610ca7 0x5ac2e2848d02fe 0x226c6738730891b 0x231428f867d11a6)))) (q (q (q (w 0x123624688d31196 0x171617f820f0429 0x225c3be82d10f41 0x216c3f4889d1132) (w 0x1df2396cb610792 0x216c3f4889905a2 0x11443c642d1948e 0x18f468d82d10fa6)) (q (w 0xb4630e89150e4a 0x1eac23c80470941 0x218c46687870f9a 0x133416888970ff2) (w 0x2d8468a872d0142 0x31cc3e1404782d6 0x60c1e489370eb2 0xf245484047808e))) (q (q (w 0x11c0c0830b061e 0xb463a288ca808f 0x19f41e4c61d0da2 0x12342e280471136) (w 0x25ec2d9816b139e 0x1a6a023c10b0002 0x179439a88eb0be2 0x1a9c3b7851f0882)) (q (w 0x1b743f388b5100e 0x1eaa085c2fd05fe 0x12363c387cd08a2 0x163c17a8c3f0585) (w 0x6fc4c8824700ee 0x40098b9f177e 0xc6c18c804702d6 0x19f64d4898e899b))))) (q (q (q (q (w 0x1cbc44e81d51131 0x166a0eac61d05ba 0xb7644d88d319ce 0x291c397814b0bc9) (w 0x1b7c422414b8c3a 0x21f43be87c30f42 0x147412481f10296 0x1f0c13a88448b37)) (q (w 0x166c03b814b10fa 0x1c220a5c51d02d6 0x1e3442a81331742 0x227444687b10fa6) (w 0x263c28e82dd0296 0x4009831b02d6 0x11c26689cb16c2 0x6fc5d389908297))) (q (q (w 0x604185830f162a 0x16cc18d8b9f0296 0xc6400084cd0026 0x75416e414b808e) (w 0x7562d9898f0a3a 0x1f7c36781331285 0xa7407281010d1e 0x16c16181f100ee)) (q (w 0x10a080c2470496 0xb04093404386da 0x10cc08081c50086 0xc5415482ad03aa) (w 0x5fc4e5898f0462 0x4c2d9814b0306 0x418c831b099a 0x1a72021c04702d6)))) (q (q (q (w 0x273c12f85c50216 0xb1416c8cfa808f 0x11c50c831d05fe 0x10ec55a404796c2) (w 0x22d445087350203 0x1a9c54887931772 0x97c17e85c50dae 0x11c16d831d05fe)) (q (w 0xc04174897b139e 0x11e00080430b66 0x42e0eb8a97163d 0x42c44d8a970791) (w 0x28da085cb6104ca 0x1f0c3d088450c7a 0x1f0a093cb1f122a 0x52e372875919a2))) (q (q (w 0xf2444d4127824e 0x9c072814b024e 0x96c2d9810b062a 0x339c505402784ca) (w 0x11ec44d88d3118a 0x145c30e8d170e5e 0x2d841148231139e 0x42c0e382468217)) (q (w 0xc5416282db0452 0x9e0138a19063a 0x2ee445a88f91141 0x9c5b0830b0d4e) (w 0x42e2d9825b04be 0x22d4450843b11f1 0xc2c2c38a911772 0x96c2d9810b18b2)))))) (q (q (q (q (q (w 0x1492085c02704be 0x286418e830f05b6 0x25ec02380270216 0x1092013c0430002) (w 0x33dc00982671432 0x8c41148ba2808f 0x11c0d2826d0026 0x9e0008043004e)) (q (w 0x1e0c3d384510f91 0x213a021c8831096 0x1d42085c887091a 0x9a093c845124a) (w 0x8440a40278b5e 0x5b43d041c589a6 0x9e2da8026838f 0x1f320eacb210f41))) (q (q (w 0xfd423241d78102 0x16d40008012853b 0xab618180268003 0x213a160c25f18c9) (w 0xc343294127824e 0xc44160816b16c2 0xb0e1568001004e 0xb541e886831921)) (q (w 0x162446d84d303a6 0x138c50988fb0942 0x2a442548c950be2 0x1b743538bb90d36) (w 0x24544998b6b161a 0xc3439e86e911d6 0x9c18882c10562 0x2a4216ac2ad0002)))) (q (q (q (w 0xb663f38bb90876 0x3cc64880790c21 0x123c5db816501f2 0x1f443b284390266) (w 0x219c45788530f5e 0xb6216dc88b1002 0x43c0bf82d5061a 0xc44160816b0586)) (q (w 0xb0e1568001004e 0xd0457a89791759 0x21f216ac16b19ca 0xf143be42dd9846) (w 0xb7467282d515ea 0x18f435a80770086 0x5ac32989151322 0x18f4085404396c2))) (q (q (w 0x5ac18689150086 0x9c15680010622 0x2c52021c0270626 0x9d403b830d1322) (w 0x22443e1831b10fa 0x24cc09380011a32 0x60c0138311122a 0x42e156816b0086)) (q (w 0x1d5c1ea8a591331 0x10ec42c887f1106 0x18f416d8443088e 0x17dc30b89151266) (w 0x8dc1e78556824f 0x3cc302897d12ce 0x28dc00b80790846 0x239413a843f086e))))) (q (q (q (q (w 0x1fa43d087c30eb2 0x224c44d888f10b6 0x5ac093884510fa 0x1cf437489150c7a) (w 0x225a03cc5f70c2e 0x49e46588870876 0x60c0bf810b00f2 0x141c15685df0086)) (q (w 0x214a021c2c3004e 0x16bc02140798512 0x42e12f831c8087 0xc4c13286e51a31) (w 0x2ee450982c5063a 0x2d7c54886a70d36 0x10c18680010622 0xc4418682d9004e))) (q (q (w 0x40218b5f004e 0x6ac11340438b6a 0x9d60568ad0844f 0x14dc2b88c690a29) (w 0x11c4e789910582 0x2e7c18685af162a 0x41198267163a 0x16cc01382ad0086)) (q (w 0x138c4f189128003 0x22fc3da88b6804f 0x6fc02d4027804e 0x11e0c882148087) (w 0x21c2144c3c515e9 0x24c43a42ad8126 0xb0e01d800a8583 0x119a108c2111479)))) (q (q (q (w 0x1c4c09042d58912 0xd0443b42db824a 0x10e131804285bb 0xdb6682822913b5) (w 0x6fe13181bf048d 0x2b1a1e4cb9f06e5 0x32b21e7c9e70516 0x9fc56c442587d2)) (q (w 0x13040d28ccc886f 0x240a18ae6887f 0x16e0d5805a88a3 0x11ee198839d08c1) (w 0x123639584c30fed 0x123e26184c50ab5 0x3022266c3f713ed 0x674023452596ce))) (q (q (w 0x2e542af4047832a 0x6760418766832b 0x33d43be81730f85 0x156e5b28a9082e7) (w 0xf1c0428b230945 0x9cc59c4587933e 0x6d433082408b37 0x14ec58b461d933e)) (q (w 0x194e2b0855f09fe 0x267c1e3893f14e1 0x166c1878a408cc3 0x1c4e4a288968e13) (w 0x92a395c2e30215 0x252c0b1472d84d2 0x14dc1b34731933e 0x21ac300887886cf))))))) (q (q (q (q (q (q (w 0x2a443008bb88e6b 0x273430088948e8b 0x267c174801303f6 0x1e4e1388b388027) (w 0x1d3a3dac0930c39 0x29723efc75d036a 0x67c5c747f7878e 0x1fde4cf87f6902b)) (q (w 0x21ea3a1c91b0e85 0x143240cc86b0bfa 0x206e43d88731946 0x1fda389c7131139) (w 0x8340c847f782ee 0x22e40da8836903b 0x20dc3da87cc9087 0x321444e47b59172))) (q (q (w 0x252c64448a1997e 0x2cac43c48db933e 0x17464cf85d091db 0x59a0b1c99f02c5) (w 0x267c2134167933e 0x12964cf84a4884f 0x592250c99f0941 0x267c0b44165933e)) (q (w 0x128e4cf84a282d3 0x10aa24fc99f093d 0x267c216442b933e 0x10a64cf8428885b) (w 0xee21dbc99f076d 0x267c1da43b9933e 0xece4cf83b2876b 0x26521ddc99f0775)))) (q (q (q (w 0x267c4c64913933e 0x24be4cf8a26924b 0x28da49bc99f1449 0x267c525493f933e) (w 0x25164cf8a4c9287 0x2de247bc99f11ed 0x267c323494b933e 0x1cf64cf873c8c8f)) (q (w 0x24524b2c99f1489 0x267c2fb4915933e 0x26364cf8ac88bef 0x2afa3f9c99f0fe5) (w 0x267c1794995933e 0x26a64cf8ac485e7 0x19324f1c99f1471 0x267c496464d933e))) (q (q (w 0x1d2e4cf874a925b 0xf0247dc99f11f5 0x267c53e43c1933e 0x24164cf89049417) (w 0x23e230cc99f0c31 0x267c38248f9933e 0x1cce4cf87328e0b 0x1272511c99f14c9)) (q (w 0x267c57d449d933e 0x26664cf8998944b 0x3112513c99f17f9 0x267c6184a37933e) (w 0x18fe4cf863e9473 0x2b7a38ac99f0e29 0x267c4ac4a3d933e 0x8de4cf823692b3))))) (q (q (q (q (w 0x31da522c99f14f5 0x267c66f4a4b933e 0x23a64cf88e8949b 0x19d2516c99f1459) (w 0x267c5404675933e 0x248e4cf8922949f 0x245a509c99f1425 0x267c2ed4917933e)) (q (w 0x29764cf8b028bb7 0x342a4d3c99f134d 0x267c5234a65933e 0x1ee4cf807a948f) (w 0x3432000c99f0001 0x267c6444a79933e 0x23240c788d0933f 0x25ea53dc6030bfa))) (q (q (w 0x1b1c2154a7d8492 0x254c29287b89503 0x1ca639484268a4b 0x10b24a9c94f0859) (w 0xac0e54a978682 0x2ace0e58ba4954b 0x2ad617282e11629 0x256e123895b0491)) (q (w 0x128a55fc08302cd 0x112439d48f391e6 0x24c43b4ac3888a 0x128c1ca8554958b) (w 0x2b1e1e586d10e16 0x21da564cac50f9d 0x24c1dc4adf878a 0x2b7e56f88c895cf)))) (q (q (q (w 0xee21edc39907b5 0x4cc0b24afb92de 0x2c7e0508d129607 0x1a4a590c0e70c21) (w 0x8ea591c4010186 0x2e4349423b83a6 0x1ce425140b98816 0x2454499849e8817)) (q (w 0x22ea349c6010876 0x280458647398b4a 0x2806187830b02a2 0x2ca617182df1619) (w 0x1a8c01480251401 0x1eb43b180cb027a 0xda454e845a9403 0x41c05a812b08ae))) (q (q (w 0x1a8a012c8ad004a 0x55c01286498c92 0x2ca4038806b02a6 0x9c4680402580de) (w 0x1eb40378025153b 0x2c341388c98804b 0x1eb4012830f0616 0x56446f812a804b)) (q (w 0x238c5ef86a280df 0x22b405b806f018e 0x55c32440c78052 0x2c3401d80c700aa) (w 0x2a7459480290616 0x1eb45008025061e 0x5dc0b887890ec6 0x960b587cf02ea)))))) (q (q (q (q (q (w 0x2dc1b489090a79 0x2c34138803b0252 0x2ca445680e101be 0xec68040c7861e) (w 0x2ca4063853d8242 0x54c29e40c7861e 0x1eb41878b29018e 0x1f3c0bb81710ec6)) (q (w 0x14f2063c02502d6 0x14f6187814f1652 0x1eb2324cc9f1619 0x5dc0b887630a7a) (w 0x1f3c063802502d6 0x1e240ba87ce804b 0x24343234025804a 0x226229ec169018f))) (q (q (w 0x2402f4025804a 0x1a8e0fd82f280bf 0x233a470c25711c1 0x2852471c60114f6) (w 0x92c4bd49098b0a 0x175e2eb87d09403 0x59250ac4a91189 0x2a6235bc6b7121a)) (q (w 0x2afa53dcc810412 0x249254cc08315f6 0x2954213492581f6 0x2a7614282be94ab) (w 0x10da54cc0fb1531 0x280a21bc0c100a2 0x1bcc52d4afb8672 0xde438b86451206)))) (q (q (q (w 0x12ec2e3835f0642 0x1b9c52a86fb0ada 0x29c21bcc4a90682 0xeda2e3c3b712de) (w 0x4b40b246b78d6e 0x1bee04081648dcf 0x304c42589591049 0x295623784a292df)) (q (w 0x26a595c6170bed 0x1b1c2164b3f8056 0x2b7656e896496bb 0x2d7e0c4818d0a21) (w 0xc725b2c09302d1 0x2cde1078267166e 0x2d9e3e08c6702c9 0x2ae426c8a890fcd))) (q (q (w 0x13661078c47048e 0xb8c3bd817910f9 0x5c443e4b798f3e 0x1a603487c10f3e) (w 0xc045bc4b8f85fa 0x2e3c3f38271063a 0x1a60b5806905fe 0x1a43ab8c3710f9)) (q (w 0x2de627c856080d3 0x1f9a5c7c9331229 0x17da5c9c2fd05fe 0x30845244ba38dfa) (w 0x21f2524c51f0bf6 0x2a941234ba59872 0x2c644054aa58492 0x2ea601581cc974f))))) (q (q (q (q (w 0x2eae18e82711725 0x1a41808c4f0f3d 0x22325d6c7570406 0x80c5d68bb38606) (w 0x2345e98c26975b 0x278c30c8359088a 0x223423c8a471226 0x1494301879f0606)) (q (w 0x60c43e81810ef6 0x21fc1018bad1756 0x204403488590fca 0x35414d44458f82) (w 0x2eae1ea84a28537 0x314a5d6c3030405 0x149446d4bb785be 0x236e41580690f82))) (q (q (w 0xaf255ecabd126d 0x20ac32386790a4a 0x2eb444685fb058a 0x111410182ff176e) (w 0x16ac55e88888bf7 0x222c2fd81b51106 0xbfc5c98b39176e 0x20ac10183170632)) (q (w 0x223422282c51022 0xf142524317975a 0x11164f785168633 0x22141018ba51765) (w 0x21f22fdcc210e5e 0x2c622fdc5fb0c06 0x8542bd880b0dae 0x8cc2a482e90606)))) (q (q (q (w 0xc5c2fd82ff041e 0x2f0c4e74abd8406 0x83c1818b93042a 0xc5c2fd8abd05fe) (w 0x11aa18bc2030a92 0x180443e45fb88de 0x2e965c98202957b 0x2ece18b8267110d)) (q (w 0x83c5d98ab91749 0x20545c94ba58406 0x221c1018ba51766 0x2fa240acbad062e) (w 0x15841d1831d015a 0x9240cf8bf10e4e 0x1c9e1338aa512b6 0x21f45d2c47917c9))) (q (q (w 0x223410183010f3e 0x2e4a5e0cbad1112 0x1c9c133820f16b2 0x221c1018bc11116) (w 0x1c9e40a8bad062e 0x13645d982a9174d 0x83c18b8887139e 0xaa61018727095e)) (q (w 0x136610183070fcd 0x2d9a393c2cf11ed 0x2eec4a54815825a 0x281c2d2851d1116) (w 0xc5c44382031726 0x252e5d6888d139e 0x18641818d231119 0xef4034820310fa)))))))) (q (q (q (q (q (q (q (w 0x280e5018882974f 0x136240ac0691029 0x15c4493820b03d2 0xc5c443820313b6) (w 0x333c11e44d99296 0x17925d9c24f04ee 0x2e4c27f888b1776 0x14742b08bbb911a)) (q (w 0x1cbc5d98bc18abe 0x7c432386651842 0x136418b88870406 0x2e9c43482a91022) (w 0x2eee28e8bba97af 0xce411f89591405 0x2ac46674a038776 0x2eec2b0824f1406))) (q (q (w 0x2f5c28d851706ee 0x1cbc33286b509b2 0x80c6108647122a 0x252c18b88871056) (w 0xaa44088869174e 0x271c0618b6689b3 0x26c42d282871116 0x25640d681b31106)) (q (w 0x1f9c042829f047e 0x9dc1398bb30eae 0x216443f824f04da 0xc5c443882b00d2) (w 0x191c48686651112 0xaa4408873d1342 0xc5c443888d1782 0x30843978885174e)))) (q (q (q (w 0xc0c101886909b2 0x17f443e42a98406 0x63c55e888a89b3 0xc5c44384d9111a) (w 0x3dc5e942a98552 0x19aa4a5c16502ce 0x2f414784ad0d2e 0x6d415c82bd09a6)) (q (w 0x19ae1148b04851f 0x19841bb812d08d9 0xcdc1f888690b0e 0x21f4440806916fe) (w 0x252c5ce45878eae 0x198c374863d09a6 0x161c0f882410cbe 0x247c43e8c6708f2))) (q (q (w 0x1f94167877b0f82 0xaa42b1806910b2 0x13845d6888d09b2 0x7ac27f888b0a02) (w 0x221c27c8883036a 0x1a5e442882b062e 0x11e43328c970b0d 0x12b4269887d0dde)) (q (w 0x21643f2894b0dc6 0x1364154856300d2 0x14042708bad111a 0x221c27c8883036a) (w 0x1f04442882b062e 0x1644147458798ce 0x23ac49e86e90b9e 0x21f45b08a5c851f))))) (q (q (q (q (w 0x161c3bdc0690306 0x1a5c14786390daa 0xaa42b182e91056 0x13845d6888d09b2) (w 0x7ac18e84ff1116 0x13e444182730406 0x1832147c317110e 0x16341288509123a)) (q (w 0x4c411f824102ce 0x1f045b3875718ce 0x2434481877b09a6 0x17dc368872f0cca) (w 0x6d41478c210c8e 0x1e7c4458883063a 0x9cc27f84f903d6 0x21fc5c98301039e))) (q (q (w 0x20ac03488590fca 0x221c5d6888d09b2 0xa3e2708203062e 0xfe41f8845b1919) (w 0x1f0448980e50a4a 0x1dc10782f51546 0x7b42808b7712b6 0xc0427f84f903d6)) (q (w 0x1a436b8b9305fa 0x223426c82a905d2 0x25ec18b8887175a 0x2e4a1f8c203051e) (w 0x221c101888309f2 0x1044233445b862e 0x1f9c27f85a10832 0x311c4ad820705f2)))) (q (q (q (w 0x221c5d6828f12f6 0xfc41578203062e 0x592147c45b0992 0x9cc5c943f1818e) (w 0x116e1018317110e 0xb14284c91f0a49 0x221c41582b9057e 0x348c2514587862e)) (q (w 0x21f41de80690b43 0x161c33b89330ac2 0x221c5d6888d09b2 0x116c1478203062e) (w 0xe8e17f83a28d2f 0x90402982510dd5 0x21a404285db047e 0x1ab44b085eb054a))) (q (q (w 0x11e425186d10da6 0x19e415c83010f3e 0x1a43f2887f0cca 0xef4283875705d2) (w 0x16822edc4d9036a 0x1f9c0e785db0db6 0x157428e83a30a76 0x1a5c43e8561077a)) (q (w 0x223426c806904f2 0x80c18b8887175a 0x20ac0da845b051e 0x223426c86468747) (w 0x267c3e044d9975a 0x221a159c0690566 0x2eda284c3170a12 0xaf428488db05fe)))))) (q (q (q (q (q (w 0x6d42c388690566 0x902159c2031056 0x205417d81f1183e 0x243433c82b30eae) (w 0x6d410184d90cca 0xddc1db42b39056 0xe8e1d182b289b3 0xaa41d182930565)) (q (w 0xaa42b189ab0406 0x22040568b368567 0x329c10782490ac2 0x221c22d8bad051e) (w 0x80c1598811062e 0x92402f809a8747 0x246c2bd89d880bf 0xac1d1805f1016))) (q (q (w 0x329c10782470492 0x221c1548bad051e 0xacc408845b062e 0x11f456d405f8406) (w 0xdf2101c23f0482 0x7dc4d7428f8716 0x594178804b002e 0x250448a863d13c6)) (q (w 0x10e439d42a992ca 0x20c2e342b3886a 0xe8e0c7883c862f 0x116e2d584af09bd) (w 0x11f62fe84790c31 0xd04284ca811229 0xf341e989668a77 0x15ee4b9800087a7)))) (q (q (q (w 0x2c4412345878b52 0x171e5d185108b43 0x20e43e7802513b9 0x15dc20c84668bb7) (w 0x17cc03944198b46 0x294432340738462 0x1504136898e8aef 0x168c0cf896d12e6)) (q (w 0x27e45a645eb8b56 0x2a94142881303f6 0x12a42dc85a913d2 0x31444bd46979126) (w 0x171c37481fb09a6 0x225c4b988e50e7a 0x224c2548697131e 0xafc07d87c28d2f))) (q (q (w 0x19e44bd82470356 0x1ab614286471472 0x236ac31112d9 0x1ab441646d78b52) (w 0x22542d885b310fa 0x28e421b82f08d5b 0x6ac123881303f6 0x23944a0890309a6)) (q (w 0x12a444b89650bee 0x1ab4449898f0d2e 0x216c10e819f0daa 0x8c41168895111e) (w 0x29ac658421d8452 0x1a2418889031142 0xa144098a39169a 0x16944f48aa51126))))) (q (q (q (q (w 0x8a410e85b90b52 0x8b444a819f0462 0x87417f8844843b 0x240c5cc886a843b) (w 0x8a455288130bee 0x20b42f5822d033e 0x224c2d6887d0b5e 0x22642d585a311ca)) (q (w 0x8c44c74437843a 0x168c2d58437112e 0x8b40cf821d1132 0x10de14282f2843b) (w 0x21822f5c2631571 0x1a5e19083250a16 0x10ac21683ff07d9 0x1b561aa83488d5b))) (q (q (w 0xe6a02ac05500e9 0x118e004814108c6 0x1bae13682731619 0x249a3abc44b1385) (w 0x25ea3bdc57103d2 0x204491479f849a 0x9240ef890e8fcb 0x13ec1ba4811841e)) (q (w 0x4941b88a1089f7 0x24c1dd43718242 0x20560c180b69027 0x20ae07d895313b9) (w 0x1cfa434cacd0e79 0xf1431f487f84ba 0x1c6638c84288c7f 0x22063e686030f85)))) (q (q (q (w 0x220e3e68af70e91 0x1f2444981750f05 0x22364c28892910f 0x1f4a1a5c34b0f85) (w 0x1f2c3df87cd0bc6 0x24bc5be842891b7 0x2e02472c73d0d86 0xcc43ca439f873e)) (q (w 0x2a1405588968663 0xdae1b583da8f2b 0x17421edc20f0a2d 0x31c58145d18c02) (w 0x9c3db40c780ee 0x17dc39e86171342 0x4c3008844804f 0x63c40c490f939a))) (q (q (w 0x17f43e947358e6a 0x10f4077842a923b 0x249e6328b149247 0x254e43a860310d5) (w 0x25b400049858dae 0x1d643008764931f 0xc441868744938f 0x27660c78cf7139b)) (q (w 0x341a3f2c1330fc9 0x1b5a4f4c5b30b5e 0x249a36bc9850e6a 0x2e7c0d089cb0a6e) (w 0x104432a492784ce 0x2c624c2ca8d00c2 0x121454649f985f2 0x118e1198462890b))))))) (q (q (q (q (q (q (w 0x1282501c3f70735 0x9a42b04a118876 0xebc212842694a3 0x32442498089011e) (w 0xcb41f78aca8927 0x3ac4cf887294d7 0x2a1627f85609503 0x2312551c34110e5)) (q (w 0x13142074abd8876 0x29762fe8a5c881f 0xc62566c6031755 0xe9c23d43198c06) (w 0x11ee2fc8908874f 0x29aa484c603158d 0x4143bf4a6b866a 0x19860bb86608eff))) (q (q (w 0x291a493c19f124d 0xc8c5914a478bfa 0x10961918424958f 0x284a013c601004d) (w 0x180c53c4a138bfe 0x9e2dc802694f3 0x2b6e17182df000d 0x160257bc09312f5)) (q (w 0x10ec2e844198832 0x2a5e07d8a968ba3 0xde42dd85bd0e51 0x22342fa83fd0a3a) (w 0x152444a89850caa 0x121443e88930682 0x16bc300889912da 0x25b41e786d707c6)))) (q (q (q (w 0x1842da85b30002 0xde62d78973090a 0x167c4c880ad1685 0x279c4f485710b5e) (w 0xc4418d8a9106f2 0x18044ec830d0606 0xde64c7800112e6 0x1dec1b382750a29)) (q (w 0xc0c189821b124e 0x2c544c88043037e 0x99c58e89f1061a 0x263c00089d90b66) (w 0x147463786ae8087 0x347c25489d7168a 0x22f42d788cf090a 0x20844f488c50b66))) (q (q (w 0x226c42988b10086 0x6fe3b286d7131e 0x198c35a8b451a3d 0x1d940df824f047a) (w 0x22f444d86d7165a 0x442980131042 0x263c458804313d2 0x28a458141bf8b66)) (q (w 0x1f443d781330126 0x27a400981bf0302 0x27640b586d710a6 0x10c410898f0002) (w 0x15ec4c783031162 0x6fe186898e8027 0x87210dc303131d 0x2244021821b13d2))))) (q (q (q (q (w 0x4c00086011522 0x10e2bd898f037e 0x2244021827306e5 0x15ec000898f0c02) (w 0x25f2000c01306f2 0x1f443e687c90152 0x266c18a40138f82 0x62d480008087)) (q (w 0x24b20cec19d0fa5 0x2bd20dfc3c50a3e 0x21a210dc3410c2a 0x9d64498899111a) (w 0x3a647d80e9125d 0x71e66c81c70ef9 0xde60b5872b110d 0x26a104c2091549))) (q (q (w 0x1f0a1e7c0050012 0x3ac4f143fd923a 0x18622bdc82d0efa 0x8922cfc177078e) (w 0x2e3c47445af8542 0xedc53980aa8b77 0xb0616087cc8157 0x21fa2decabf0eb1)) (q (w 0xd04213461584c6 0x154c1e28cf88d5f 0xc2c0a545538aae 0x20cc07d87c88daf) (w 0x2086000805e8e53 0x213a434c08f02cd 0x98c542487d878a 0xe34190874a90ff)))) (q (q (q (w 0x24fa48ec3b311d3 0x2cbc394492781f6 0x2a4214842715fa 0xf0c6144729884e) (w 0x14ea496c4a1094a 0x11063e085250882 0x1daa4c2ccd90f85 0x147c58344418882)) (q (w 0x15602a80b4931f 0x26464148a710e9d 0x278c48a80fb0c7a 0x27660fd8a4493af) (w 0x27fa4f4c27316f1 0x13424f8c6371282 0x43cb41c5838a 0x1872542c769059e))) (q (q (w 0x301a045c1f90116 0x15a42144b0581ea 0x134a2b4c6bf0ce2 0x212a583c1dd03a6) (w 0x20d2588c84d0952 0x10ec47d4b239662 0x2cbe0fd8910965b 0xeea05cc35d0171)) (q (w 0x195c102435d8d6a 0x2cc648d880a840b 0x2d0e5118aad1489 0x5f61e3817d11f5) (w 0x155a2cac7210b29 0x10ec21347219656 0x75e0eb8760884f 0x2cae30085fd196d)))))) (q (q (q (q (q (w 0x2d9e23884430e6d 0x316a5becc2d17a1 0x2d9c5154b7f8d32 0x1c942e6872f0592) (w 0xa8462d4a2b9842 0x179428f852d09de 0x17340ee84ed184a 0x1e6c3c887a311f2)) (q (w 0x1cbc39284710b0a 0x17fc39e89a11842 0x4616879696cf 0x111c61485e50a5a) (w 0x1e8c610872f16ce 0x16142ff879b0f22 0x2e0649b87ae96cf 0x26840af8a490955))) (q (q (w 0x30843928bd10e7a 0x30944b386e10d72 0x2d9c5c0843b088e 0x1e6c3d1847108ea) (w 0x1e843d785850bfe 0x17fc5f287ae8bff 0x244426a8c2a8bff 0x6a25b3c1fb1232)) (q (w 0x66433784d50c3a 0x2d9c12982550c1a 0x1e82337c1fb182a 0x282c3e64b678bfa) (w 0xef45024b818fa6 0x2e3e18d8bbe940b 0x2e4e1148b4b12b5 0x2c52018c03100fd)))) (q (q (q (w 0xc7450c82ff03d6 0x1f461e407f973e 0x14325cec16702c6 0x23525d1c189031a) (w 0x2e9e2e289cf1786 0x11b423783770fed 0x21dc44c88e308ce 0x1d8c06a80d10f9e)) (q (w 0xafc0da873881a3 0x2ca206ac639127a 0xbfc32447f785fe 0x2c32324c1830fee) (w 0x22623fbc2ff1486 0x290e43b809311e2 0xb1415d86770c7a 0x20e43c480eb0fee))) (q (q (w 0x2b1451647f78002 0x233c06a8a42945b 0x1fdc0b58a2d059e 0x344324878901d6) (w 0x207c06682910192 0x1f3c13c80011072 0x33647188988193 0x862068c43b14b9)) (q (w 0x233a064c0010192 0x17e432340d58e72 0x2434467830311a2 0x2ca44ab88d48c93) (w 0x5bc37d47f785fe 0x28b43fb8762945b 0x1eb2516c649103e 0x26aa516ca2d0602))))) (q (q (q (q (w 0x441c85db0c3a 0x1d8c04088cf0bf2 0x1fdc32482fb03e2 0x4b418188d1103e) (w 0x3263e780c9145a 0x169c0da89251111 0x2a0c12785a51176 0x1eb40b780011072)) (q (w 0x1d8c3e780810602 0x17e640f80c90fee 0x192612b865b1599 0x15842ed83bd11e5) (w 0x192446484ff1382 0x169423c88bb036a 0xc0c46a831b11a2 0x2040b780011072))) (q (q (w 0x17e444c88e30f9e 0xc043d687f70ec6 0x244a064c0c9103e 0x1e24000883901d6) (w 0x17e606680c90f9e 0x1f3c3c481751131 0x207c56480c90bf2 0x17e6375831c8193)) (q (w 0x20e407581751225 0x192604988e30002 0x10141c6835512cd 0x29e45398b0915ce) (w 0x17e232dc093078a 0x2324187830b1652 0x30f43d6817f0cb6 0x24cc07b81651606)))) (q (q (q (w 0x2454489863d0d6a 0x24c3248789004a 0x21943fe88e30f9e 0x214400088391156) (w 0x32644c881f0192 0xc722fcc40307d9 0x10ec46746499652 0x32443b465b9356)) (q (w 0x11bc2948a728193 0xd0421d842a8a53 0x11bc20583b68dd7 0x102e236846706ee) (w 0xddc3688a5508c9 0x4b40b286b70c6a 0xb3c15e440b8816 0x9240f88a448d6f))) (q (q (w 0x1eb43e781330192 0x2c2a3fbc851019a 0x4cc0648877092a 0x1f3c06687f702d6) (w 0x31a3fbc8510f5a 0x3343d687cf02d6 0x11f2063c8510fee 0xc0c5d347f7878a)) (q (w 0xdcc4f3481f8192 0x3360668a4491ab 0x23ce0cf81e318c1 0x2b92492c5470aad) (w 0x28b60648b0b04ce 0x1d5e3c48b690ead 0x2df2521cb211585 0x14842fa873b0b06))))))))) (q (q (q (q (q (q (q (q (w 0x15444e2851d0a46 0x233c2a3843b088e 0x23ac45588650ffa 0x11bc610870b0e7a) (w 0x238c47d8619080a 0x196a2fac8bb004a 0xcc232dc4c90b4a 0x29b41bb8461065a)) (q (w 0x17d44e085a710ee 0x24d4456865b1176 0x186423788fb0bee 0x230c2a488e3004a) (w 0xb143ea85e4865b 0x176c07d8237057a 0x27042d488390f9e 0x3084397873d127a))) (q (q (w 0x23ec21989150c7a 0x147c11bc02511c6 0x1c2c5078a0b09c2 0x230c19688d11842) (w 0x196c2a3433191c6 0xcb44688a0b0662 0x238c01288fb1186 0xcc62a685e4865b)) (q (w 0x184c27784e701a9 0x20e44288c0b04f6 0x15542968001174e 0x8cc45588650ffa) (w 0x2504610870b0192 0x2344283854912ca 0x170411b88ce81ab 0x138406a854d0662)))) (q (q (q (w 0x23ec2028c210e5e 0x309432b8c29065a 0x238c012861910ca 0x302a11bc8d11156) (w 0x2e9c41c885104f6 0x141c06482330002 0x1ce2198c9651282 0x2a840e888cf09a6)) (q (w 0x88c2f083310c26 0x12b411b85510aae 0x309461486e10cae 0x23ac45588650ffa) (w 0x3084385873d0dd2 0x152447180250c32 0x8de468832d0a0e 0x111c21c89bf119d))) (q (q (w 0x238c01288fb046e 0x111c21c89c2846f 0x233c52c89aa8663 0x1c2c45588651382) (w 0x11862ef85071842 0x5fc3d689270f9d 0x9440f8a8310a2 0x10ec46785a91072)) (q (w 0x8dc3ab833108c2 0x245431e8549065a 0x238c47d8619080a 0x17544f34237804a) (w 0xb7452d432d964a 0x1bd42d284ad1176 0xcb44688c250dc2 0x219421d8439119e))))) (q (q (q (q (w 0x23ec39e86e91156 0x238c012861908de 0xb7628382371192 0x2cf4198c17f0c91) (w 0x233c22587890966 0x32423e87ad1382 0x2324471802511f6 0x118616e8889046e)) (q (w 0x7ac20e8c0f13b5 0x7b44908a8b0966 0x1d5c2d8832d0a0a 0x2c9429b836713ce) (w 0xb74444846111a2 0x11bc47d84330192 0x232447180250c32 0x12c06641ed846e))) (q (q (w 0x4cc4a589670b1a 0x1eb46488477127e 0xc0c3e7817f10a2 0x22ac43287fd0c92) (w 0x186420289150c7a 0x23ec2258789088e 0x271458e802511c6 0x8dc46480c90cb6)) (q (w 0x238c47d88cf0876 0x8dc464818f004a 0xa8461e8224819b 0x72c5ff82bf0022) (w 0x1dc024824b0356 0x1f3c2ed80fb096a 0x16a421c883912ce 0x21943fe865b1382)))) (q (q (q (w 0xb7601280c91156 0xb72196c4f51885 0x101423a81ed16b2 0x24f448a863d11f6) (w 0x234411b88c90e7a 0x238c0128619019a 0x8de0bf872a83db 0x112c3c4830f0661)) (q (w 0x11f43d681ed119e 0x9447d80cd11a2 0x196c49240cd91c6 0x1c2c06482671192) (w 0x9447188fb1842 0x230a0f6c0cd049e 0x194446880d5141e 0x14744b3873b0b3a))) (q (q (w 0x155c2aa890906be 0x96c12f88c9161a 0x324455886504ce 0x10142378c210e16) (w 0x9447188fb0c32 0x3360f680cd049e 0x28645608b8f018d 0x256c115840f156a)) (q (w 0x158443f8a330abe 0x2b7c00080c9115a 0x33451683bd0ec6 0x2c32063c0cd163e) (w 0x28b42af8541061a 0x208a06ac0cd077a 0x940c181811936 0x2c32012c0c7119e)))))) (q (q (q (q (q (w 0x23440128a190462 0x23242af8d1301aa 0xef45168877078a 0x23c43c44025819a) (w 0x7ac03b891f0f9e 0x23242b0802516ee 0x32443b8d13078a 0xef447189150c7a)) (q (w 0x3340008839145a 0x31e35e86ac804b 0x2262064c55912b5 0xf9c2b94025804a) (w 0x1c0c30286950502 0x153429a8a9b0e02 0x13400d822303b6 0x2e341208a3d06ae))) (q (q (w 0x17dc48186470cca 0x171c1c789651372 0x51c24b40cd8952 0x51e2c28a4881ab) (w 0x7ae29181f70a19 0xbb20f6c2c90e81 0x186c570822b98ba 0x92140c2850cf2)) (q (w 0x168c01242dd8b56 0xf9e11a82ec8663 0xa1413d82830cdd 0x17dc51c86650dfa) (w 0x16b401242838c8e 0x1e2c0c78786881f 0x2b7220ec6010c06 0x11861428437143e)))) (q (q (q (w 0xa1433a815b1285 0x1dac162840f09eb 0x43b983010eea 0xc2c3b78271063a) (w 0xc4c3c685fd061e 0x33640b9877d02d6 0x10743c645058efa 0x2f2c3a7441d8bfa)) (q (w 0x150632c87648a6b 0x151e3e88a250f85 0x153641b86031059 0x226a20ec41d0ef9) (w 0x16763e8876502ee 0x1b422e0c6010949 0x174c44d45698ad2 0x23ac36884e10942))) (q (q (w 0x18e431a81ab09be 0x254425a87310672 0x180c56b4339838e 0x25ec487818f1986) (w 0x22543018b2a89bf 0x21142fe8d1c8ba7 0x174c0fd823309be 0xa1c13e89b089bf)) (q (w 0xaf415d81ad0366 0x2a442fe88068bb7 0x166c324c2fd0beb 0x25b2328c2ff031e) (w 0x196632886578606 0x196432dc3031141 0x196c26f465989be 0x224c2fe88be8cb7))))) (q (q (q (q (w 0x1a560da85a50cdf 0xc84380c81310ad 0x18ec49a8703863e 0x22cc2fe888e8e73) (w 0x176c16e8ae88eaf 0x19023b1c001057a 0xafc320c6f30542 0x22345748b0713ca)) (q (w 0x168c01285a51126 0x7d40c480010ec6 0x1ba449e85490ba6 0x196c0c787570b72) (w 0x77432089e48de7 0x6d465884a9057e 0x942ed85a5117e 0x15242e981f50312))) (q (q (w 0x196c0c787570b72 0x19062d3805e8bb7 0x16ac45f8819168a 0x63c37985fd0bb6) (w 0x1ba449e865b0002 0x18ec49a87390cae 0x5ac04081670c72 0x25b22edc4df0cb2)) (q (w 0x17f43ac46578d2a 0x9645c888188d2b 0x17d40e786430cd2 0xaf415f82a105fa) (w 0x7d40c482ff0cae 0x1d5c2a4816b0ba6 0x196c26f85db0606 0x1d9a2edc93d0cb2)))) (q (q (q (w 0x267c40c46438d2a 0xc0c0b585db0c72 0xe8a2edc65909be 0x441689750bfa) (w 0x195e2d3896c8747 0x176c07d805f0606 0x137c000865b0746 0xff226fc9710747)) (q (w 0x196c26f818f0746 0x137e17f86488747 0x441685fd1079 0x176c07d83fc8bb7) (w 0x19660b787e48c93 0x1cd232dc09312e1 0x24c40c46698126 0x1804429469587fa))) (q (q (w 0x17f442a46f3908a 0x195c02f45fd908a 0x1ce65b387b08caf 0x1c2232bc9dd0cad) (w 0x245c0b581c702ea 0x169433781b50d2a 0x107407583a312da 0x1ce23abc3fd0bb6)) (q (w 0x190c2fe830b0cb2 0x9cc13b86510bea 0x25b4127831b045a 0xc740b586568cb3) (w 0x1a5412086630c7a 0x6d43ab82e70cb2 0x176c1fe85a50cde 0x195e1d1800112da))))))) (q (q (q (q (q (q (w 0x6d4142865b0cb9 0x86a32cc00112ea 0x13841de805f0cb6 0x94517855f0b5a) (w 0x26240da82730cb2 0x1bcc0008975140e 0x63c39a85d30606 0x28d457a421b8cae)) (q (w 0x1ad42d6805f1732 0x90432f86630dd2 0x9cc39a83a30cb6 0x195c0c78975036a) (w 0x16ac4c446598002 0x16ae32b818f0cb2 0x196c32e8afb0771 0x262427c8b79077a))) (q (q (w 0x24d437e850d0952 0x1bcc14282ed0d12 0x40c789750606 0x16ac01284af04e6) (w 0x1cd41d1821b0a3a 0x63c4e686570ba6 0x180c422421b8cae 0x180c3d044f9909e)) (q (w 0x26b417645ab8f56 0x15ae2b583308caf 0x196635386031521 0x8f43ef82571085) (w 0xe8c00082578482 0x180c0eb465b8436 0x75e44080810eb2 0x197613582710cb1)))) (q (q (q (w 0x228459c83110cb1 0x224c30188b88cbf 0x198e09988808c07 0x1a9e10d80010a99) (w 0x169410d81d70cb5 0xa14176868911de 0xe8c2d1802509f2 0x75e35383030436)) (q (w 0x18f424e8aa90839 0x220414282ed0d16 0x19642d585a3004a 0xc4410d83a309f2) (w 0x1a9c1898303061a 0x228410d897303ae 0x93c51a41d78436 0x240c11f8af51732))) (q (q (w 0x1b243628665126a 0x86e1a0842b036a 0x2a221d1c2e10cb1 0x2bd439a426d84da) (w 0x19a44ee863b126a 0xff42ed816b077a 0x1694337800100be 0x63c15785f50b36)) (q (w 0xb9417085f48c77 0x9cc31d85608cb7 0x175413682af0bea 0x9b62d3818f03ae) (w 0x8cc51784df00c5 0xabe0eb818f13de 0x19bc40c86950435 0x107407784330b4a))))) (q (q (q (q (w 0x1dfc15784c508ae 0x17740eb85a313de 0x9b432d85a700be 0x86e0c785db0002) (w 0x1944541855900c5 0x27bc10d81d70466 0x9b609989f080c7 0x2040b382fd0bfa)) (q (w 0x1ce4031816b07fa 0x176c48f830b0c86 0x17c32485a3004a 0x13fc2fa80010b4e) (w 0x18e0c7865b0436 0x19dc185863d14c9 0x6d42fe8285057e 0x17d426f85db0cde))) (q (q (w 0xabc18581c6855f 0x192403185f507fa 0x168c2d3802500be 0x42d2821b09fe) (w 0x19ac0eb4063831e 0xe8a031c9ef00c6 0xc44450421b85ca 0xc4c2d542af80c6)) (q (w 0x228418184f9127e 0x18c2a6888101f6 0xe8e00085a700be 0xc4c186865d0295) (w 0x18f41d1816b063a 0x220407d82bf0cee 0xa14157821b00be 0xc0c27c85a3004a)))) (q (q (q (w 0x18c2a688a10b4e 0x153430181b50002 0x18e2d280630002 0x75c4b68cdb1399) (w 0xdb2157c06312e6 0x25cc0eb82330606 0x1eba1d1c06312da 0xdca2acc7a10c02)) (q (w 0x25cc65c82730982 0x1756031896d0746 0x2b440428c970a31 0x16641eb89c70e6a) (w 0x1bbc33285d513ce 0x28bc1b384e109a6 0x14dc65c82730ef6 0x6d44b981d712da))) (q (q (w 0x403189751312 0xe8c4e784c1094e 0x63c10d4063855e 0x75e1b98972810b) (w 0x86e2f989ef0a29 0xd0417686850765 0x254c301805f050a 0x169c2a684f90f2a)) (q (w 0xddc2d180250b4a 0xc0c000818f0436 0x68c3a2421b83e2 0x75e186831103ae) (w 0x1d144b98b771649 0x18c4bd830d0622 0x86e10d81d6855f 0x17cc28b89ef03ad)))))) (q (q (q (q (q (w 0x220436f864086e7 0x75c0c784f90b56 0x7c410d8183083a 0xc0c189800106e6) (w 0xc74188808483af 0x31544b9408583ae 0x75c18e80850e8a 0xc34188806312f6)) (q (w 0x15d401240858606 0xd0454c897083af 0x25cc00089750e6a 0x2b44e3816b077a) (w 0x15c454683dc8437 0x86c02f437386ce 0x262405683730b5a 0x15c462a8cdb063a))) (q (q (w 0xc0c00082af12e6 0xc44042894d162a 0x86e186806312f6 0x1a2c31e89dd1101) (w 0x63c12381f105da 0x253458a8b3902d6 0x18c4bd8311010a 0x42d3805f061a)) (q (w 0x168c012828500ee 0x115c0c242af8436 0x111457785ef0bba 0xc4c157824303c6) (w 0x2ad41868b151672 0x25ec1888085129a 0x13e410d89ef00c6 0x153410d818f0606)))) (q (q (q (w 0x61610d818f0002 0x220420e826d0939 0x60c2a684f90b56 0x78e18183130002) (w 0x169c02f80fb1101 0x20c02242438002 0x90c4e484f8808b 0x7c412581ab0606)) (q (w 0x940f181850492 0x253458a8b390b46 0x63c1868311010a 0x1534031897b0436) (w 0x21610d818f0002 0x616133825f0cb1 0xc44031897b010a 0x6144bd4085861a))) (q (q (w 0x616186831100c6 0x7dc05f82a5135d 0x15bc25d801f03fe 0x14345d186970ae6) (w 0x1bf44d08b8d09ae 0x25ac34486871206 0x14740e789ff12d2 0x174c25482850356)) (q (w 0x15745ca81c31312 0x214181897311e6 0x2734031897b030a 0x1f4409987ae83c7) (w 0xc4c4818b8d0b92 0xa9430985948437 0x7dc20184bf0b7e 0xbb42b9856f0312))))) (q (q (q (q (w 0x177c10d86890e2e 0xddc235421b8952 0x1bfc38d850b0ae6 0x78c096821b0502) (w 0x73c2e982850952 0x26240d580730a3a 0x23cc2ae8b950386 0x614042830312e6)) (q (w 0x1ce4e6806312f6 0xc4c2ac813312e1 0xd1c45789ac83c7 0x7dc57e842d0b96) (w 0xbc434b83e303fe 0x250437c86c30b02 0x1cc431b863904f2 0x25c407d84b512d6))) (q (q (w 0x942d6805f03c6 0x2dec0e1898900e6 0x14742f78b950356 0x23cc18e855d02d6) (w 0x25cc4e68c55039e 0xc44031897b0002 0x174c0c28303061a 0x12d43204073810a)) (q (w 0x1a2c31e88810002 0x61432f816b13fe 0x1cc0c785a3004a 0x63c2d58663061a) (w 0x1532039c31300e6 0x1cc0008975031e 0x1cc0c784f880e7 0xc0c03986f30606)))) (q (q (q (w 0x1fe03f8ca680e7 0x2282042c07312d9 0x2d2c552418580e6 0x2b44f78be883c7) (w 0x256c552856116b2 0xac04280730002 0x25ec1338249048e 0x86e04285a500c6)) (q (w 0xc742cd81e30cb5 0x21403980010436 0x2284031897b04ce 0x8a455a41e380e6) (w 0x2e7c0f18085063a 0x86e031897b04ce 0x2722121c5a30109 0x1a2c31e89dd1736))) (q (q (w 0x78c0f8828505da 0x5ac031897b04ce 0x1cc10d85db01f6 0x17f463c84de8437) (w 0x942d3805f0436 0x78c03980010486 0x614031897b04ce 0x18e03983fd010a)) (q (w 0x222a039c2650ec9 0x1682042c0fb141a 0x22c453382fb14fe 0x2144a48abe830b) (w 0x1d9418087af02de 0x77c124809700ba 0x1f440c281ab0396 0x9e414a883b10f2)))))))) (q (q (q (q (q (q (q (w 0x1a72042c00305f6 0x299c4588b0f17de 0x21617d80851236 0x1404280010431) (w 0x25c2ec86d8812f 0x17cc2f488d282df 0xd0444584cd08de 0x2ee440880770776)) (q (w 0xf6c1bb851d0462 0x1ad4397816f166a 0x22f443c89151842 0x1b641488085139e) (w 0x28c204bc063012e 0x2b4a0b7cb551956 0xbec04280970002 0x18c04983f0810b))) (q (q (w 0x61618781c6812f 0x1c820efc2651505 0x61c31441e380c6 0x1cca10cc1890316) (w 0x1aac4c6864d071e 0xee4026808f0c22 0x18c48a86b50766 0x90e12e8bbc8437)) (q (w 0x10dc14282390aed 0x3ec320423980c6 0xa465ad87d084db 0x9214ac3f50049) (w 0x160401242938526 0xbc62b184ae855f 0x12921b9c5790049 0x18c25043a380c6)))) (q (q (q (w 0xfc603185cc87bb 0x921fac0630b9d 0x15f401243f987f2 0x1076031855487fb) (w 0x17a221bc0630aa1 0x18c2f2446b80c6 0x128603184a2893b 0x179a24fc063093d)) (q (w 0x158c2db44a380c6 0xa5e14b8024894b 0x244a257c0630aad 0x283401244cd80c6) (w 0x13e62b189ce89bf 0x250a28cc063125d 0x18c4a2454d80c6 0x155603187228aa3))) (q (q (w 0x23da2abc0631841 0x18c4d9455980c6 0x15de03186468aeb 0x25922bcc0630e79) (w 0x18c48a457d80c6 0x165603185f68b03 0xbca2ccc0630fe5 0x298c01242f380c6)) (q (w 0x168e03189e28b43 0x2a7a2d5c5630ca9 0x158c54645ad8ac6 0x16fe03188fa8b6f) (w 0xf022e4c56315a5 0x18c48243c180c6 0x173603186188b97 0x22d22e7c5631791))))) (q (q (q (q (w 0x18c51145d38ac6 0x176e0318a388bab 0x922f2c0630e29 0x18c24a45e7986a) (w 0x17a60318a3c892b 0x25622f7c0631929 0x18c57c45f380c6 0x17de0318a448beb)) (q (w 0x122a2fec06312bd 0x18c5e7448b80c6 0x180e0318a4c8c03 0x19d230cc06311f9) (w 0x18c527462980c6 0x15fe2bf80248c77 0x269a321c5630f6d 0x158c1d3464780c6))) (q (q (w 0x12162b18484874f 0x1982228c56308a1 0x18c30e464980c6 0xa7614e80248c3b) (w 0x92328c0630f69 0x158c47646558e86 0xfee2b183fa8cb3 0xaa232dc06312dd)) (q (w 0x18c29d42a980c6 0x171e03185c68a77 0x239232ec0631421 0x18c29e465f80c6) (w 0x142603185088a7b 0x220a1a5c0630695 0x158c1b2466180c6 0x18c2b1827486cb)))) (q (q (q (w 0x3a603180e884eb 0x92331c06315b9 0x158c01344198832 0x19a603189d6804f) (w 0x11022ddc0630b75 0x18c351444180c6 0x19d603187268cdf 0x15ea342c0631259)) (q (w 0x18c2a9457b80c6 0x22e031808a8aa7 0x2d0a343c06313b1 0x18c2cf468980c6) (w 0x9659880248b3f 0xa6a34ac0631455 0x18c0be429b8ac6 0x102e031840a82fb))) (q (q (w 0x3322b1c0631659 0x18c61940cd80c6 0xa0e03182828d2f 0x13d2230c06308c1) (w 0x18c19c44f580c6 0x80e579820280c7 0x262a03fc26700fd 0x21cc19cc5950952)) (q (w 0x159c24e46a390e2 0x21342e5884a8acf 0x1f2c4c08b4e8d4f 0x138c5c646d98f92) (w 0x212c65888248dbf 0x29e442046ef909a 0x1532379c84f108a 0x5c43e546ff850a)))))) (q (q (q (q (q (w 0xa1433747158f52 0x1c5e04781688cdf 0x146438dc1710f71 0x1c8e23785188e43) (w 0x291a393c82d0866 0x147424e473382f2 0x1ce6133855d0e6b 0x1e5a39eca791051)) (q (w 0x20f23a1c83b174a 0x169c41687430606 0xc6618c88288e87 0x3122195c32b08bd) (w 0x7dc2c4828f0e82 0xce40af850b03fe 0x1ba43ec88331646 0x165437e85791342))) (q (q (w 0x259c35283290d76 0xa3e2838827105e 0x117e4148a79106d 0x16fc20f85b1051d) (w 0x117a147c3510866 0xa3c41a86a58862 0x1a92147c4331062 0x2c8a352c4331062)) (q (w 0x20d42a1850b13d2 0xc341bb8a8f0d4a 0x105c1f78b1b13e6 0x1474195828f066e) (w 0x11dc23983bd0b5a 0x16fc37e883d08de 0x20ec2ca87330a32 0x1d0c41284331062)))) (q (q (q (w 0x1e5c4168179021e 0x20f40c7845e851f 0x20b40bc84330e66 0x1cf20bcc28f0f2e) (w 0x20f424288370e36 0x113c22a883b174a 0x20c441681790ee6 0x124a0bcc7970866)) (q (w 0x20bc3dc88290c0e 0xe8c23b88270fb2 0x18420685aa851f 0x2434363828e8657) (w 0x17c41d85770b02 0xa3e219879702f2 0x29bc4198b2307c1 0xcac2bc83a70dd2))) (q (q (w 0x20dc0bc805f105e 0x10c20bcc8290b72 0x1bd40bc43e18b2e 0x20bc41483c30d32) (w 0xf842398477104e 0xe8c1de8837051e 0x20c423787970866 0x20cc292853a82f3)) (q (w 0x10cc18c8178851f 0x5e42ab86d082f3 0x1c820bcc7970e36 0x20b40bc87970866) (w 0x20b438d8a4682f3 0x5e441e87970866 0xc66361857882f3 0x20521f0c30102f1))))) (q (q (q (q (w 0xc2c5578b830076 0x5dc3b9874f02ae 0x20b40bc872702ea 0x105e41888df0f72) (w 0x5e418984971079 0x10c62ab872f1076 0x2dfa22ac90b0639 0x51c276852d04fe)) (q (w 0x115441b84ef11f2 0x1f64417830b093a 0xfc416281dd104e 0x2f3449b847508e2) (w 0x10cc2188313107a 0x1c9441d882d02f2 0x15e44d085570e5e 0x115622f882c8863))) (q (q (w 0xf861f084311049 0x1dca218c16b1505 0x5c4416445f954e 0xc4c249c7970f72) (w 0x150e5c2874e8a5b 0x20a440b863f0a55 0x9dc13288371012 0x20c4095844f00be)) (q (w 0x93c296883d02d6 0x37c5c1452b905a 0x2cc05a80710a56 0x124a059c49302d6) (w 0x5445e240b582a6 0x4ac1b48337081a 0xe940b58831016a 0xc2c5c141518926)))) (q (q (q (w 0x544058849306d3 0xa72058c16b0166 0x4a41b58a7507c2 0x2abc015802903de) (w 0x1f6a015c16b0926 0x5540a7802b17be 0x38406e83d70862 0x20c424980b1015e)) (q (w 0x32c01487da8057 0xac037812100b2 0x124c0b5883102a2 0xda405b402b8162) (w 0x119a037c49302d6 0x33c065806f02ae 0xa401584930fb6 0x1be058816b0242))) (q (q (w 0x4340ac841709bd 0x24035805d00b2 0x4ac090802900de 0x166058849302d6) (w 0xac0b580b5016d 0x16406f8b8300b2 0xc3c2a2402b8926 0x124a015c4930056)) (q (w 0x150c015803b155e 0x4cc314402b88be 0x67c1038aa480b3 0x1be297846a80d7) (w 0x22443e381710f49 0xcdc01e8814815f 0x1204058c27707ae 0x2d600480750167))))))) (q (q (q (w 0x9dc29f83a10abd 0x2bc05a81c68197 0x1224188814b0196 0x1f0c0598cd8816b) (w 0x2bc0658075016a 0x24244814b0622 0x2b6c019812a8167 0xb7c171800a816b)) (q (w 0x4ac18682c281bf 0x106c05a868f01be 0xf402a40b5882a 0x2d41eb83370162) (w 0x2bc05987c319b2 0x5ac0a580cb04ee 0x37c18e403d8622 0x1fac0b886ce80ab))) (q (q (w 0x48c0148b32816b 0x1d405a80330162 0xc4401e81c700aa 0x52c05782770196) (w 0x3a01ec0b302d6 0xf2007c7eb02ee 0x1224057403d8912 0x1d63958b1680ab)) (q (w 0x14f2058c43b1425 0x5ec5b540b38472 0xc3454840b599c2 0x48e02c88448197) (w 0x53e2558b530add 0x546188872b16a1 0xf1424884030d5d 0x1578d7e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825597983),(9,108208011521560239841525790),(14,921139219441970303187357958226),(18,71031291772857637833588850),(19,41875550224955183330764771581166501936),(21,12214255649),(23,96768768532615),(24,673463562802440916150704545799),(28,65289410570967669760229511),(30,139104395960353),(31,954875282531164297),(33,9298217470125204209820),(34,100949475365900790123454481),(35,9298240006262598221958),(42,139103590653985),(43,111611974123661),(44,517946396431867933),(45,96768768434215),(47,14362787926),(48,128657626120396),(49,22655851422340608244730206434835578679463547977750),(52,14362001441),(53,8486344547104082747565),(55,1711436584052170797),(57,1116990026111975440),(58,6641616091038967078942),(60,1117010367815032890),(61,188030850195478),(63,9298244509315221545120),(66,74961887160650264221007992),(69,3800385095994014294027),(75,355810211233259546),(78,11678122127),(79,13577312604388663763017),(83,673512227711312025688995889160),(84,126449676247070),(85,12323073621712031006734),(87,15369207841),(88,4464621029226963460152),(89,34758794277445106609111062),(90,54408008319310177917214753),(92,136128400686889749762659555718424179056646),(99,123323051687096784127180818),(100,72846525437937515333279914),(101,139099765014624),(102,1382802750310584181911351040286974821047517218),(104,106390084357094681826557981),(105,14765605011),(106,114852565094406978030247963),(111,1026922431410020491),(116,9297861653862831292448),(118,11879653422),(127,118477903405421912725274630),(128,127243907148985244444270679),(130,139103993348301),(133,101166815191200),(145,6862706762157350182941),(147,1117024663345430617),(156,163425615864559321056148537350),(163,563016481593237611),(165,10470162465),(167,67133519155187911042231414372339908647),(168,1139506923730837534),(171,562165912425303196434723913719253702295586),(175,111838108835827811588161620),(177,1288047087694594070),(178,1288047087694594062),(179,1288047087694561294),(180,1288046537603203086),(183,940943845391890266891332968546),(185,10201727009),(188,977381185167450166),(190,436897547668365329),(194,95117956620319),(199,16980582641),(200,94018043199622),(201,98416425255046),(202,72846414644858892733243558),(204,14905419600110310195234),(205,92918531571846),(206,1134986279256711183),(212,194621209362531),(216,13208413748962376736809),(221,3813882065300745560857892824355396323750723615),(222,10847144907794660253702),(223,37783101309056311812685853),(226,59485062437019639940397353020015870024),(227,85772107784223),(229,1035927981128999046),(230,1035927981531652230),(234,1116978479696125980),(235,16443531378),(239,1121492525221355665),(241,62129386946608),(245,13355951674954057474093),(246,20106703344296274342267208209044701218),(256,163425616307353245215308726278),(257,91282754872004460325232678),(258,14905446625006609326090),(260,71032878224385271357874344),(264,129207784300683),(266,9298240006267967209642),(267,1053944579064430763),(268,247723820377620494),(269,20771540456120803867684925966328782866),(270,15704891488),(274,282270278373146871828672757766),(275,8633913992243559088167),(277,11585348008035242885159),(279,9298240006267967250602),(283,96218610114713),(285,11142090152090762821673),(289,1085496714558021798),(299,747788327763868571996120236046),(310,1121496366464622615),(311,1085466478122246174),(314,8634112117639264075814),(320,130872714015390714592428087),(321,20771479611373917140677596261455773727),(324,100949475365906288218857486),(325,1139543212648267957),(326,11289920813158069854226),(327,569517102317923747472431767606),(328,1116976276981882910),(329,102816485367922),(330,14430134386),(331,102816350888050),(332,837769598330101906),(333,950359589014364275),(334,120960709116018),(339,15532680958410100195348),(340,145657469730894100293893100078064612884498),(342,1035883992542601231),(343,1099002567986659442),(345,123314123386405015691821122),(352,131948911910927),(360,871585959134209445407457288224),(361,1080962877890994288),(362,139102315061402),(364,9150548929847785488473),(365,455612715245090992391564951686),(366,1892466),(376,15705333875),(377,32438948806682),(395,24181431311140196295327761),(396,343),(404,14794739153262386675778),(405,8634067137725466247283),(406,76171514199766513923522731),(408,2039922),(409,1974501),(412,517973337956999210),(414,555396320233986056471815483610283811291146),(420,12027664488512367419398),(421,52779712512022),(422,12027736550504451858438),(430,1932087675817869326),(433,307039356319737415769300418588),(434,6899902032168378056819),(435,1139543212648112304),(438,9335137998015013798062),(440,564567458592767445992035500180),(441,15235440754),(444,1035924132904878113),(446,1486230763086635018),(447,1486246156249423882),(461,128656954572938),(463,111611974221965),(465,1585320401054597152),(467,130306490867827),(473,1504246261309063238),(474,12322785372643846045710),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(480,13245271208861257801798),(484,139104395960496),(487,9866182799),(489,117269494288329120636485649),(491,1085492868750647441),(493,1062978719843836079),(494,1585320401323098144),(495,16107839632),(496,9150562441745373487158),(499,11584821018158692687911),(501,1522263958689046546),(502,1522279351851835410),(504,1693419988130267224),(506,1693419988130267192),(508,14161174642),(509,8634040081488521805939),(510,14161436786),(517,63472184558449734371762190),(519,1761394),(524,1017928976453288050),(526,1657386792527724592),(530,2332724718724998253256490438705158),(531,12618117935304398225478),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(539,1657386792527921232),(543,129207985717422),(544,64684246648839161850224670),(546,136905037275306),(550,1121521666105204940),(551,1026940026482163865),(552,963881383482187891),(554,1080963972033069088),(555,1121521666105114777),(556,132502963200081),(557,1053969871657287846),(560,8117089873214856159274),(561,128655411011631),(565,208915598770268),(573,113643639274792352479641625),(574,563003285104230429),(577,125359158263965),(578,1139547061341495411),(581,871585959133831136440144814112),(582,623996742093032377856596467912),(583,16175112400),(586,355801964828901393),(587,1711436585998639196),(590,208915598835820),(591,1585320401323098192),(592,1585320401323032608),(593,208915598835804),(594,1117019165787865203),(597,194620672491619),(598,194621209395299),(599,1657386792259289136),(600,15705358563),(601,1859799),(602,10551929453568162258970),(614,17594266599438),(618,122406174417886809864421391),(620,1504313881341321230),(621,1049465718582927530),(631,2535600816102142132265419658395682),(632,13282160193960348811304),(633,13282196226605859799080),(634,4243016880121228566559),(635,1085494517279621265),(636,15436898419),(637,69823436013043914066174088),(641,1117024664621465800),(642,118207700803608),(644,48384350666774),(652,53332488683552),(658,117659959230487),(660,100950988043956329078448142),(664,277331515939597768003812868140),(665,307042076882487431396084695084),(666,819734300642762767),(669,463919145969901590),(670,17044175241230),(672,1116971880478400527),(674,101716369547318),(675,1116941091468476446),(678,30790016974870),(680,544983387359035417),(681,911200040096166663786538475568),(682,396364600662482975),(683,413),(684,66528238829624),(685,6641602578039986987039),(689,544988887064903712),(690,132506923581645),(691,14020088509201847705651),(692,874021033058849703535061688342),(693,136895842115635),(696,1139543212648169648),(698,931039717331005828323848421448),(699,432),(700,420),(701,6715299442752342974490),(702,416),(703,76171182131333993711485042),(704,428),(707,1966263),(710,117570471175457090184601610),(711,1531934),(713,13724936101522781667380),(714,424),(715,76473745654662473696542925),(716,4464634531228745654297),(717,136905372278944),(718,136349106503713),(719,436899746691670033),(720,139104060350578),(721,17594266632214),(725,8634067136076064587891),(727,282270278373169389826809610246),(731,9335169526510537777267),(733,9150666008039900545056),(734,86443509197128211426959382),(735,53332220182560),(736,12987052816778656350240),(738,9298240006267967332527),(739,58830449360938),(740,6899902034917157068915),(741,517972787932479526),(742,53332488618016),(743,9298239943588489093232),(744,36574286124867380379582496),(745,76171477031524700146016371),(746,3959832602),(747,1139543208419590174),(748,1053940729431351434),(749,58827831918639),(753,111225787599529900205940815),(754,3959832618),(755,120958829617266),(756,26391433527334),(757,1085494515534741673),(758,2535600817311215543840439949131810),(759,206716307021912),(760,13872496542763753201752),(761,463901001410535438),(762,355810211233259542),(763,3959767066),(764,1522281003132542994),(765,111061009932371),(766,3579060206902842753046),(767,9150287690829002579996),(768,34760565381070958293868591),(769,106394622395774242019573792),(770,14351864145614343323654),(771,12987052816778052313120),(772,14499438098204019736582),(773,14647012050793696149510),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,8892357563211104788655),(779,3481969),(780,36573843430029008950460454),(781,3547451),(782,463901001343385614),(783,1135039063265132714),(785,3514641),(787,3350805),(788,63225878470682),(789,3449113),(790,3514649),(791,1116958681439920143),(793,3547421),(794,3383583),(797,20605488388512722794080815482061471776),(798,3514655),(800,16711598166),(801,7505115550093174195750185911320626),(802,14499591248083033849922),(803,66527433523256),(804,3579082724898160984081),(806,1504253408134668358),(808,72544035498868367010684970),(809,75264524660114467851730974),(810,70729060313450380912541810),(811,52174227238944232049366363492227039238),(812,1135043453391888462),(813,747786514375157185341655736334),(814,12987052816778924843040),(815,5682034072250747191318),(816,111230030490276790905733150),(817,63779392602162),(818,3547439),(820,6715263409007521685530),(821,132506923581613),(823,4243233054552609906714),(824,3383607),(826,544999332492271641),(828,3547447),(830,623996742093032377854448730280),(833,3350841),(834,8276094665860160089353458796740640),(835,58827831894042),(836,30225580726326076767526938),(838,13872496542762679066649),(839,80273610948638),(840,3219787),(841,544988887400505424),(842,170161290386944796376435347350067836543010),(843,940945655644524570919362306096),(844,14942313105852063088706),(845,1035926881885814886),(846,136351992578168),(849,8634112117639532363818),(851,70730646787462470421659686),(854,103375628089502813068115986),(855,12618036865563303231567),(857,24181431293125797785845777),(858,3514703),(859,11437526291493953937430),(860,3187027),(863,3383639),(865,3449175),(867,3514711),(869,125355601141899),(874,12027678003709698695174),(875,12147884065),(876,896339319089083022074815307806),(878,1053941280395296874),(879,108203325485551235583762470),(882,85771571437601),(883,1288114707726852110),(884,3449191),(885,103367622153040725921095702),(887,7261682063565781206096727329161263),(889,1080966171056357408),(891,1010267275345448851108805279782),(892,3416427),(893,10551749296938616569873),(894,3481963),(895,517946396499173398),(896,12322758346097809547295),(897,183622938517535),(898,106391412666798571898282014),(900,1121528809105104992),(903,172634801659954),(904,9298240006267967611082),(905,1135039063197065312),(906,1053928081825996833),(907,10551893411576601034759),(908,35063091916325800731099158),(913,121502545149984),(916,12618608874393092939858),(917,96218610139289),(918,1085463728604979342),(920,16926990787607296603275286),(922,208923115102324),(923,508960090381549647),(924,14020610991084549415028),(925,15052993570294320398402),(926,6715123802920389623840),(927,1026919683100868776),(933,55497419007051623021921723318199173186),(934,12618009843415447429145),(941,774711505421729808),(951,810742502202212376),(952,1247046469598402444111371694857565554346160134192789567779444947017800),(957,1139543212648169641),(969,136900540366993),(970,16107307089),(975,93469629595694),(1003,1026931779137937562),(1009,80273610948686),(1011,963869287847886934),(1015,125903880405126),(1019,4612194978516896579613),(1021,13651153627726985224245),(1023,8296213655892576140887563882840074),(1025,12507189738243388162054),(1027,1135006073687965820),(1029,1058448728716075162),(1031,11585348008035242688527),(1032,1058448728514699406),(1033,12322780866295170981919),(1035,100059182391311),(1037,109417084915129649931599914),(1038,842269349062525062),(1040,1753174),(1045,26297162157928485549760526),(1057,8855473083357954695207),(1076,10551893412126692392967),(1086,8855274878243026100282),(1091,126454038577185),(1094,1053968764360220768),(1130,9335151512113035116720),(1131,13429788191944845393964),(1132,12322934001327489499206),(1133,111230473644551594096467998),(1134,196819561537571),(1136,11142342353119804121105),(1139,1117019161626460249),(1140,55497419007054343252594314072614830150),(1141,3449209),(1143,3481903),(1144,10551974489564368805902),(1146,1053959970750283865),(1151,7896044216647773003834),(1152,1080943081916342302),(1153,3481959),(1155,819734303528853558),(1157,1085467577835462710),(1158,3547423),(1160,11142297321521979711530),(1164,11142315338119512449038),(1166,6774587281134563385326454354542662),(1167,132503500431505),(1169,12618009843414642122777),(1172,10537107514),(1173,13318999609771288756258),(1176,10537107486),(1177,3514721),(1178,3481935),(1179,563016481593032760),(1180,93693927983656080322551830),(1181,132503500562592),(1182,3449143),(1183,10551803340134145040406),(1184,3416379),(1187,594245071879327059109264850984),(1189,8296213649545309759541139105619982),(1190,16980418780),(1191,2810143),(1194,2547999),(1195,101166412406929),(1197,8597218666330316988586),(1198,1117010367546597430),(1200,3416445),(1201,297135834677144667480610062360),(1203,14315123807345938333762),(1204,2176968032516785356826),(1211,14765211731),(1212,26599578080260235488075790),(1213,1425454),(1214,13208413754460270542886),(1215,8633913996085943459883),(1216,1053905541636317214),(1217,1139511871063334942),(1218,85772107784222),(1219,7563885732483294199948),(1222,100957481266335730660638790),(1223,13577366650333239771216),(1224,86444911365836851571318810),(1225,1035930179346415643),(1226,8296332496021207130562548075782162),(1227,136354811551958),(1228,544988887400448032),(1229,15772237997),(1230,1053941280126771306),(1231,10551893420373096783894),(1232,3449203),(1233,132502963200105),(1234,1135009373095297180),(1236,103375628089503363965288518),(1238,2028404386284037923462673126735878),(1240,2170465435547780508135207559380998),(1242,13208332681418425950255),(1243,1135043453391888414),(1244,3416435),(1245,11142315338119445266446),(1246,8053899350),(1253,138550948733084),(1256,14020088509751603503133),(1257,128654136025194),(1258,118205889552480),(1262,10551929453568162258958),(1263,1058448728581857422),(1264,65288783458239154064924822),(1266,891425031574052344718489354278),(1267,1139544862318485724),(1269,16710811702),(1270,13651108582383788974135),(1274,2535581007851665260734022372622370),(1275,120960373448851),(1276,102816149790875),(1277,139104060407989),(1278,11745468558),(1279,1414193508872806426),(1280,96768164479022),(1281,1053960520640651402),(1282,132498466873425),(1283,132506990731433),(1284,1134973634403524686),(1289,544997684231733304),(1290,9150638968851158327395),(1291,12349341745),(1292,12148146336),(1293,12349448352),(1294,136354006221005),(1296,6715398548333900587023),(1299,28455182449),(1300,157783878352922),(1303,132506990739625),(1304,13356005721448725102666),(1306,132502963167313),(1307,563012083009732650),(1309,12987070831177098764368),(1311,13577312604388730871887),(1312,94569275564128),(1313,136129065463146919049809389030130734678022),(1315,563003285641101341),(1316,68727262290027),(1317,188022327369750),(1320,1085495067505189009),(1321,123615100291544634567647238),(1323,13208413754460270772294),(1324,4103505916690493054526937070523963172245274690),(1325,7302553858654636807934968194465862),(1326,12987070831177165439005),(1327,115462278439051),(1328,11437373169657520209951),(1331,102816485294234),(1332,1630361895557636173),(1333,139102651064474),(1334,100949475365906288218857546),(1336,10551893412126692425745),(1337,12322934001327489499150),(1339,792729753094414482),(1340,508960090113040416),(1341,72846451628415734097707150),(1342,96768432914478),(1344,708172428542642440495620677657),(1345,136901010129049),(1346,702645112874147868),(1347,13355924648406880313355),(1351,819754099772031030),(1352,98967590600800),(1353,1950089428668301334),(1354,792729753027223687),(1355,103366957998188231465033759),(1358,11437499272096353927190),(1361,1053900593833893959),(1362,8486322025807343861928),(1364,11342651537),(1365,819708464468508697),(1366,247607957310063223079140941863),(1367,100066833702966),(1368,132506722107537),(1369,69519950035413760782499974),(1370,9187505471139035340972),(1371,1080963972637270070),(1372,1040428282691272873),(1373,132506990543021),(1374,9150638961153368858711),(1375,10551893412126692392977),(1376,132503500464273),(1377,123314123386405014953541657),(1379,2028471242300489109506482273075206),(1381,1139536064144801946),(1382,12987016787981905428497),(1383,9150670557827942441133),(1386,788210208669253766),(1388,2089335797133173826439968242941962),(1389,1026922431410020487),(1392,11437499272096421175334),(1393,29922832695026112912244742),(1396,1035927976296177703),(1397,1414162722278776874),(1398,13651113095330943262770),(1400,79170139185167),(1401,9664061455),(1402,12322888959833724805134),(1403,95662813470735),(1406,12617969311018801094687),(1407,102265051004955),(1408,1080966175620202523),(1409,10551803340134145040398),(1410,11437373171306787553299),(1411,1612345298024603689),(1412,12987016787981905813536),(1415,1026919682966675591),(1416,8634112156672665083962),(1417,837768498281513018),(1418,8412526042313250930856),(1419,98967590600734),(1420,842269899086971035),(1425,8634112154473641828406),(1427,224308023312483),(1431,91277847448039477437923375),(1433,435806883542358030672054009992),(1435,8892389114797312303264),(1437,1085466478122491934),(1438,1085496717980590253),(1439,91818885767306),(1440,129207381500043),(1442,100949106403997718168330257),(1443,1053944579802652841),(1444,13577348635934797389872),(1446,1414189110826254383),(1447,13355929156955920621615),(1448,139099765014558),(1449,1819518574713471015),(1450,1711436585461702748),(1451,136349643120727),(1452,9298280541963685331113),(1454,1932092074401251350),(1455,199018785882147),(1456,136353804386393),(1457,963853889651286094),(1458,10551893420373029634070),(1461,810742502202245148),(1462,11275575326),(1463,65289927187896921448718471),(1464,98967925956720),(1465,136901614207006),(1466,15503081502),(1467,128104850071694),(1472,9298239935891034996766),(1475,1582191371073917348503010435743750),(1476,1134992876326101023),(1477,8855256877040266960950),(1478,13208386729564038815782),(1479,1026923531123097761),(1481,75264524651092974677385389),(1482,8744810635517526139046),(1483,53331750010897),(1484,108202698242195238399959087),(1485,96768767614991),(1486,7890565457472423925014783756255249),(1488,1135033558256771143),(1490,563016481593106461),(1492,1035927981531652239),(1495,131947905556510),(1496,11812470841),(1498,1026919682966675598),(1503,1026923531190263976),(1507,124806650757288),(1510,9150404784419448447030),(1513,123615100178952994481725446),(1514,1012654900665982928595003260938),(1517,129206710657163),(1518,1085463728873414798),(1520,1080943078694838302),(1521,62127843033105),(1522,68727597850716),(1523,11437499272096421175318),(1525,1026919682631098536),(1526,98967590600782),(1529,1035927975088218151),(1530,70729023428980979902242951),(1532,69518842685763405895426071),(1535,11437373169657520111647),(1537,6442835983),(1546,109412398870107956040917039),(1547,1139543212648169617),(1548,2892057),(1549,792729753027199111),(1554,122408351372412926619615298),(1556,123315045737123898500644930),(1558,123617129618052973334986786),(1566,117570471193471488694116358),(1574,1396207697397170198),(1578,9335137971074227364009),(1579,96768768655375),(1583,96768768688143),(1584,8633913992795529773222),(1585,13872496542763753201720),(1589,6288294709540321106910483858055195),(1592,12618523254323059023903),(1594,75264229273503114548084790),(1598,6789090952341407989849),(1599,108202661326189092844003375),(1600,8412526041763293757582),(1608,123314123386407213708361757),(1616,13208332681419566997542),(1619,1135039612953886896),(1620,1121528813870252141),(1623,6862891410292029530143),(1624,108203104088588605979025455),(1628,16980402344),(1632,138548935098401),(1634,102258474082319),(1635,86444136643167634735095867),(1641,1058457524204880006),(1644,85772108308513),(1645,1139543212648358057),(1646,1135039612953878697),(1648,810742502202146832),(1649,9298275989428407902297),(1652,1134992874514653262),(1655,136899734937630),(1656,101166882201745),(1657,101166412439697),(1660,1135039063197065294),(1666,76473450479738993033724076),(1672,76171181775491893016797263),(1682,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5920bdc9350b29 0x1ae404489a9129e 0x1cec4b38a530c22 0x181c1df80f301f2) (w 0x20bc41d895d0ac6 0x17c01588270fb2 0x8e62c08933081e 0x8e432e84010d5d)) (q (w 0x17c015883b12ba 0x160449986c7081e 0x209416e88330662 0xb744194239905a) (w 0x103c02f82390682 0xb0e37a85748473 0x23ac1f8835b0d32 0x15e42df839108e2))) (q (q (w 0x169441d8bcd0a32 0xac413882f0992 0x17a1b4c82d0866 0x11342d28433051e) (w 0xa3e414883108ae 0x1a6437a81470ae9 0x11c45e683f106b6 0x20b42198827105e)) (q (w 0x12121b5c83b0722 0xda441e43a18b2e 0xef428c846f0742 0xac53c88370b7e) (w 0xb0a1d0c433105a 0x209c4178c25179a 0x16c419542c39076 0xac28c846f0742)))) (q (q (q (w 0x241a195c82d0866 0xa3c0bc83e10302 0xac219882d0b7e 0x2c8c1958828851f) (w 0x10042b684a7020a 0x209c41783630812 0xa3c0bc8389028a 0x10cc4168519107a)) (q (w 0x5162bc89a10056 0x16fc0a283c31051 0x516416802b0866 0x1aec0af84a906d5) (w 0x23ac1f8835b0652 0xe2441785bf1076 0x11c42bc89a1104e 0x10cc4168bcd0a32))) (q (q (w 0xa3c50e841f0056 0x12ac2b28b8a8657 0x57c253832b106a 0x309419486e10d76) (w 0x23ac4d083f106b6 0x14642bc85bf08e2 0x20ec50e8bcd083e 0xac413882f0866)) (q (w 0x5141478389105a 0x10cc015873c8657 0xda45914363905a 0x51414784a70aca) (w 0x20ca1b5c363106e 0x16e441a83690ee2 0x15e44d086e90656 0x1bd41b5857d0df2))))) (q (q (q (q (w 0xf0c19486bb184a 0x20bc2df83631052 0xac219851908e2 0xa3c1c48145105a) (w 0x14e41d44145904e 0x1d3c03881450702 0xd8c41b8829078e 0x14642df846f077a)) (q (w 0x20b40bc802b0866 0x16142cc4071851e 0x5e60158454828b 0x15da147c9a10af1) (w 0xd8e15f832b8cf2 0x21aa01bc0370241 0x25842be436996c6 0x10f429d869a86d7))) (q (q (w 0x68c0d388910b4a 0x3bc4378781034a 0x130c2ee82e70f02 0x7ec4524389898e) (w 0x25ec424843f08c2 0x15602a894c8743 0xcc420782d90a31 0x22440d281a3034e)) (q (w 0x18a409987c6874b 0x441883130f4a 0x25342378055074a 0xce202ac3031092) (w 0x10cc1c443a58a3e 0x169c3f388910b7e 0x20c40d181a7034a 0xf1443743a98b52)))) (q (q (q (w 0x123c1f0c8911152 0xea61d48409877a 0x16c4206c5630fcd 0x22440d281a3034e) (w 0x212220ac3a91162 0x145c0f884610602 0x1aec0af84a9114a 0x26843d284470652)) (q (w 0x16fc237847108ea 0x26642bc856308fa 0x131425b84c10ba6 0x20c41d488b110ba) (w 0x15440388910002 0x69420484150d36 0x10320afc1a70346 0x2244204815f081e))) (q (q (w 0x22c40d381a50346 0x1ce41d0415f8752 0x1e9427783011152 0x1274237847908e2) (w 0x258416483f1092e 0x15e42be855911d6 0x16c42e9883105b2 0x1fb426182dd0b66)) (q (w 0x154403889110ba 0x22c40d381a50346 0x49416286468743 0xfe406e82af0326) (w 0x5ac26384c10fde 0x1b0c638419382be 0x69c14c8579055e 0xc0441884c70982)))))) (q (q (q (q (q (w 0xea600080090533 0xea40c980050531 0x6940d181a7162e 0xb3c05841938002) (w 0x265c44881930f02 0x4252883105b2 0x1f9c19988a909c6 0x68c0d283a10d36)) (q (w 0x57c05788b1034e 0xfc411081ec8327 0x11d424c846109ea 0x1274424846f08e2) (w 0x21743f68301092e 0x25841d0869b100e 0x20c42bc88eb0afa 0x174c44888b10b6a))) (q (q (w 0x6940d38055081e 0x1f1c0af81930346 0x127a057c15f015e 0x2d423c891f07c2) (w 0x57c40388910f4a 0x69c02a85570da2 0x177421981a50346 0x131c26180af05ce)) (q (w 0x99c0b788a8816b 0x2cbc2b9897b07c6 0x7c428b88a50952 0xa1431482ed025a) (w 0x93c05a83011092 0x201c26284c11506 0x169434d815f02d6 0x186c33285a91062)))) (q (q (q (w 0x1be42bc89a10aee 0x2bc198857d12c2 0x6940d181a700aa 0x15422e838880ab) (w 0x169c2d487e71062 0x68c19781a7015e 0x160202ac335034a 0x32c43af40af96ba)) (q (w 0x2e0205ac74f0eba 0x1f2c3a487cd17c6 0x5660bf815882bf 0x1dd2007c00f0d1d) (w 0x261a0b7c7bb02ea 0x154227806d02fe 0x424086811d027a 0xc72036c0010006))) (q (q (w 0x42408f817f03ce 0x1b2a08ec0010006 0x47608e811f80aa 0x474095830f01bd) (w 0x4001810902fe 0x286a06fc05500da 0x10bc233411d82fe 0x23820c9c1e906ea)) (q (w 0x57c05a8843046a 0x2d0420782030cb6 0x19942bc86e915e6 0x64c0f784e10aee) (w 0xc4c0018001039a 0xf7c180897b023e 0x2d41a784fa816b 0x19205ac3df023e))))) (q (q (q (q (w 0xcdc5a08383042e 0xc04187809d016a 0x5fc086872b00aa 0x38408c811b00da) (w 0x47c00080030212 0x33cc06f815302aa 0x42406f811b023e 0x19609e80010006)) (q (w 0x5fc036c2e31275 0xc0848065023e 0xc3c58a40658002 0x99c4bd409d80aa) (w 0x37e02a8336816b 0x2a006c0550019 0x154003400b80aa 0x38602a8482800f))) (q (q (w 0x2b2a084c0550e7d 0x154587411980aa 0x54e02a8b148237 0x2efa0aac0551769) (w 0x1545f5415f80aa 0x68e02a87d68327 0xf5a0d2c05514f5 0x15464041a780aa)) (q (w 0x7a602a8ab4839b 0xdc20f6c055166d 0x15456d420380aa 0x8d602a8614842f) (w 0x235214cc055171d 0x3bc35b405580aa 0xc745a3815285b3 0xcb40e5432f9432)))) (q (q (q (w 0x72e000818f16b2 0xc4418e825f0195 0xc7412786968197 0x97c520432d858a) (w 0x15ea199c30f063a 0x1e8417f88450266 0xb94548830f030a 0xcd600082e105ce)) (q (w 0x2a4417e81230661 0xccc12f825b0f42 0x44168335063a 0x16c447343338f86) (w 0x161449b805f18c6 0xb74449433588f6 0x226c44b824f1692 0x227438983351432))) (q (q (w 0x155c475870b061a 0x225c16f877d0af2 0xb14199889b0002 0xcde10e8a90866b) (w 0xc040e34335866a 0x1df40758c57099a 0x794000882d0f86 0x2d1c19a81e105c6)) (q (w 0x93c5a441e1866a 0x226c16e831d1126 0x32c2ab870b0e26 0x51c44b833303c2) (w 0x226c0f080cb113a 0x78644a88970666 0xcda03fc30300fd 0x286418e807f168e))))))) (q (q (q (q (q (q (w 0x1e820f0c1e104ce 0x2a44185833100b2 0x329c14c8b93108a 0x4416818f16b2) (w 0x79613381e10f86 0x161413a82b507e9 0x27740b3805f081e 0x2ddc31e88eb00ee)) (q (w 0x19f42c0857909c2 0x1f0c416889d194e 0x413381e102d6 0x17a0f2c1e51136) (w 0x18f425a8629081e 0x21143d085810266 0x441683030626 0x794114895a84eb))) (q (q (w 0x5ac3e18275194e 0x796000826703c2 0x136c13ac1f10bed 0x211418587a10266) (w 0x329c66e82991522 0x79413381e10f86 0x70c5ca4333843a 0xc341818a91140e)) (q (w 0x99c0f2821d0666 0x27744ea805e83cb 0xfe4157421d905a 0x7c417a881d074a) (w 0x87403b82491836 0x29242c085830c7a 0x1f0c1818299113a 0x79444b81e102d6)))) (q (q (q (w 0x444984b1112a 0x226a10ec1e10636 0x225c44a81470b4a 0xb740f2889d043a) (w 0x20c055421d843a 0x872055c86b0eb2 0x16f4435421d8606 0x18f409987a10302)) (q (w 0x17c07d85810b46 0x5ac3e18001105a 0xabe0f0821d108a 0x6f430684a903d5) (w 0x2f9c15f82cb058e 0x1824325840f050a 0x1df43ac8b9d00fa 0x4d43d0817f0302))) (q (q (w 0x168c266893f026e 0x20b4447885b0fd2 0x18f4422816b0002 0x1be42bc893d0b02) (w 0x7ae44a88970afa 0x3ac3be8183198d 0x20b42c081eb0c7a 0xabc43588450002)) (q (w 0x7843e18233043a 0x200c1f641e183ca 0x14ec05783ff0186 0x168c024808f0682) (w 0x2e408b40c3899a 0x197205cc391022a 0x15c20f2c7c30296 0x2404237828b1676))))) (q (q (q (q (w 0xe8c1ee87d3077a 0x1d20f5c43b01a2 0x1d60bf830f0616 0x1eea10ec47d0fa5) (w 0x1c0c3de42af8b1e 0xc6e2c082c78d6a 0xc6c406826702bd 0x57e283830319ba)) (q (w 0xc844bd81fb0b8d 0xeea18dc83f064a 0x171c35a81f118be 0xc6c13388570b02) (w 0xc94190831f02be 0x8dc185809c82bf 0x277c41f409d84ce 0x1d4c4868269127e))) (q (q (w 0x292c03b80830d92 0xc8c18f80fb1056 0xc6c2d888588637 0x57c430879b02e2) (w 0x8dc0a9431b90b6 0x1ddc133830f1432 0x27b211bc16b02ea 0x20fc199c323064a)) (q (w 0x1d4c13489df05ba 0x1b0403b80831372 0x216407d8a4b1056 0x216c18d82370b62) (w 0x57c4308323063e 0x24d4380415f90ae 0x216407d807b0d8a 0xc7c0af880d0b62)))) (q (q (q (w 0x1d4a0afc7bd0642 0x20c1de84e114a2 0x240c1dd83b309a2 0x3ec03d86c5126a) (w 0x21641928321063e 0x215c3de815f10be 0xa3c199407b881e 0x99c2b0423780f6)) (q (w 0x20fc10783db0192 0x1ec27c82b1046e 0x5ec1d9407b82be 0xef4190831f10ae) (w 0xb1c376407b80f6 0x6d418f832509ae 0x57c42f807b101a 0x8de481859480f7))) (q (q (w 0x13441d98a050a15 0x165437489350dfa 0xc94190831f0af2 0x1ec430815f10be) (w 0x5ec46c407b90ae 0x215c42d8321063e 0x109a03dc07b10c6 0x21644338323063e)) (q (w 0x1ec41385b50b52 0x1ee42d85810d8e 0x2f520afc1831505 0x157a073c07b01ce) (w 0x30b4383417b834e 0x33144bd428f91ae 0x1a3c56a8af68563 0x732163c0770fc6)))))) (q (q (q (q (q (w 0x83c40889fd14ce 0xc6e2258518839b 0x58a0cfc19f0411 0x1242d742099452) (w 0x12d44ee82bf17fe 0xc7e03d890d0cf2 0x1ec04b804f0b19 0x13441aa83f08643)) (q (w 0x32843f8432389d2 0x1d22192c187031a 0x10ec2e04333968a 0xcde2b187d0866b) (w 0x15da1a7c43d0745 0x60c0ef4371921a 0xaec4aa816283bf 0x1f340b888968577))) (q (q (w 0xb8c16943758f56 0xebc2df42d385be 0x6e430743838a12 0x3ec53082bf16a6) (w 0x12a4460438980f6 0xb660da82d88743 0xea63e682c10a79 0x182a1ebc07b1361)) (q (w 0x1ec30743df80f6 0xfb603d861087c3 0x29621fcc07b0ffd 0x1ec194440980f6) (w 0x103603d86988653 0x1cea20ac07b12cd 0x1ec322441780f6 0x10be03d8604884f)))) (q (q (q (w 0x2652218c07b0c11 0x1ec0dd443f80f6 0x113603d874a8377 0x17b2227c07b13e9) (w 0x1ec529445580f6 0x80603d820088af 0x2f4a22ec07b15b1 0x1ec298445f80f6)) (q (w 0x120603d8c2488c3 0xcf2241c07b1851 0x1ec26a433d80f6 0x124603d858c891f) (w 0x30f2249c07b1359 0x1ec299449980f6 0x129e03d8aac893f 0x4e225bc07b1921))) (q (q (w 0x1ec112413980f6 0x130603d863a844b 0xaa2261c07b1585 0x1ec4a542a980f6) (w 0xace03d82b2898b 0x2e1a1e9c07b07a5 0x1ec34244c780f6 0x135603d868889a3)) (q (w 0x2e7226dc07b0d29 0x1ec14144df80f6 0x33603d80cc8507 0x290a277c07b0cad) (w 0x1ec10d44f580f6 0x55e03d81568437 0x2e2061c07b0185 0x2a4c2bb407b80f6))))) (q (q (q (q (w 0x2e641b897b1086 0x242a27dc001155d 0x24032452b8002 0x14b60e3898480cb) (w 0x1e3a297cbf518c1 0x119a10ec7c3043a 0x8841004295852a 0x8de11b8b8c8a63)) (q (w 0x10fc299c64d0565 0x2b1a07ac0f50846 0x2a1a29cc3530722 0x13c177437b86f6) (w 0xb3c3bc453f85da 0x10bc306454390f2 0x1596187875a8ab3 0xce2205c3c50815))) (q (q (w 0x10f44bc4571819a 0xd742c0457b8682 0x3ac15d435d8682 0x27fa2c6c285059e) (w 0xe342e645978d16 0x160435a83bf076e 0x3fe21880fe8b33 0x1f422d4ccaf0f75)) (q (w 0x24c22d6c78b02ea 0xb3c66c8175126e 0xa4420780010056 0xafa2d7c1750b5a) (w 0x4461428ae10222 0x16bc0b98cef19b1 0x1832282c50502ea 0x7e42b7842f097e)))) (q (q (q (w 0x16be0c4828503e6 0x124a2dac2cf126d 0xbbc2fb81f303f2 0x103a177c5770c36) (w 0x123c0cc45bd8dfe 0x160e2c1849c8bdb 0xc72302cae906c5 0xc04422460982d6)) (q (w 0x3ac30482c50b7a 0x1df4000802b0f86 0x9ac52045bd8a0a 0x14b428285bd04e2) (w 0x16f6218869e8a0b 0x1eaa0b9c50502e5 0x14f2282c7b10bfe 0x14f2059c0b3198a))) (q (q (w 0xc3c40346098922 0x292436e460b8616 0x64c13b8b71045e 0x25a40ad86fe845f) (w 0x54c162897b036a 0x174c142822f063a 0xc04189860b1626 0xc3c000802b02d6)) (q (w 0xc3c554869b162e 0x103c2d3830b0966 0x2a42117c1730b62 0x12ce5b58b1702e2) (w 0x33042e9cba5081d 0xb9c25987d10622 0x1e3c3e1817305c6 0x9ac18e460b845e)))))))) (q (q (q (q (q (q (q (w 0xc52307c60b02d6 0x183c117858f1306 0x13e218ac1730c16 0x5ca305cd0519b6) (w 0x183e11784b31552 0x91a308c7151129 0x25ec0ad8679189a 0xa142ed85d50aee)) (q (w 0x1856000802b0b52 0x1854091c1230f41 0x1856000802b0c22 0x57435a84d91335) (w 0x16a43ce86290b02 0x157c1de812302e2 0x401583150c2a 0x8c411482ff04d6))) (q (q (w 0x141226cc60f045e 0x8bc0b9817102be 0x183c188826b062a 0x183c17f812309b2) (w 0xc5411780010056 0xb7c48f4123881e 0x28620afc1730246 0x103a135c12302d6)) (q (w 0xc3466085a70bfe 0x5c40af83750246 0x300c11f415f845e 0x4cc2bb84d50cca) (w 0x57c44787a1108a 0x8bc12780010056 0x57e135826512f6 0x1f0c2d385d30fa1)))) (q (q (q (w 0x9ac4c18cc084d7 0x48c16f815f0f1e 0x48c17e822f02e6 0x183424c86088247) (w 0x7e40f981ad0366 0x15dc332823d047e 0x8be09186d682bf 0x41c10b8037000d)) (q (w 0x40c032800e806f 0x196091814b02e6 0xc3c171855b16d9 0x4ec00741038296) (w 0x68a09dc14b027a 0x10409d815900ae 0x19408182db0242 0x5cc0b5830f006e))) (q (q (w 0xde11781230296 0xe622981070071 0xe403281030405 0x5cc0b580e1090e) (w 0xdc11781230296 0x1c005800e806f 0x1d9c0bb87d28073 0x41c0324041913a)) (q (w 0x79c08f405782e6 0xdc06e800f063a 0x15c09481230296 0xe2007c17302d6) (w 0x5ac0078b6f023a 0x5cc01b80dd045e 0xa9a007c1230296 0xb2413d80578b22))))) (q (q (q (q (w 0x1f0c422815f0af2 0x19604087e9111e 0x8bc0b58a1b0071 0x5cc0a5803701ba) (w 0x1943ac40dd8246 0xb2402b40658f86 0x1d243a8815f094e 0x8f40c4823f0af2)) (q (w 0x1f2202bc5770cca 0x15c0bb81078b62 0x17bc0328af30be6 0x167412785570e4a) (w 0x4015831d0866 0xdc06c85a7001e 0x25ec091814b0602 0x5ac0b980dd0e56))) (q (q (w 0x48c1178102801f 0x52a007c173001e 0x3c02080378626 0x9144bd400f8246) (w 0x10dc24d846a8083 0x178421b405788aa 0xfc402b83d10d26 0x25843858725059a)) (q (w 0x10ec2be85570c8e 0xc2c55486dc80af 0x5d43af8785061e 0x1963e5861102ee) (w 0x16c42d28abd1109 0x3761f1866281b3 0x9a081c2e31339 0x93c4e98aa900da)))) (q (q (q (w 0x5fc1858103063a 0x23144638ba50f52 0x40e181884c804f 0x20d418987a900b2) (w 0x213202cc7cb0002 0xa143d4811d8602 0x1644638027174a 0x231400088350b62)) (q (w 0x1aa41bf40278b4e 0x9c207405987be 0x3ec03285a2804f 0x20d43e58027110a) (w 0xc4c3d4411f8002 0x21343e5811f0266 0x19fc03783288243 0x128a037c2d712c6))) (q (q (w 0x1be0378123854a 0xf942c584350e31 0x1942fe88728277 0x20d4013888501f6) (w 0xd8a09ec7cb0002 0xdac09e806f03a6 0x484463813b021e 0x221407d884d050a)) (q (w 0x441a87cb004e 0xdac24b87f51146 0xa142a68121118e 0x441a80fb109a) (w 0x4f601388850f96 0x1d7c0acc1df12f5 0x115c26f808d02bf 0x1fd421c82b3082a)))))) (q (q (q (q (q (w 0x221407d80651146 0x1f2c0008835004e 0xd4c00d8ac682e7 0x5cc25a41e78746) (w 0x1f2c000883500ca 0x9c442843b118a 0x2134142813b06e2 0x1f2c000883501f6)) (q (w 0x4f423a8027110a 0x21ca09dc121118e 0x1b4421583a3075e 0x19431c86350d86) (w 0x2bf40f3842a82e7 0x4dc2c086c71266 0x19409d8173096a 0x1f2c013888501f6))) (q (q (w 0x20d442688a30fea 0x231c09e84750002 0xd4c1d1413b8242 0x11d424182b30856) (w 0x10ac06c88b682e7 0x221407d80210372 0x1f2c0008835004e 0x36422b89fe81b3)) (q (w 0x1b0c36882bf02e6 0x18e431a8941127a 0x4f409d89dd0c6e 0x21341428121118e) (w 0x3ec03288a30fea 0x441a8027110a 0x247c3af40d98f96 0x4861e583cd1182)))) (q (q (q (w 0x5345ff893d0c61 0x22dc3af80670372 0x16944ab82d70c26 0x36c17e86dd039e) (w 0x228c3fa827d05fe 0x189c0878001106a 0x231418087a90d06 0x277400c82be80cf)) (q (w 0x4ee07d86350ce2 0xafc0e9812305ad 0x57a091c0fb14c2 0x48a03ec08d00fa) (w 0x1f44ee8639127a 0x117c033813b0e5e 0x231418087a9025e 0x1943fa84350876))) (q (q (w 0x1f2c0878001106a 0x36418188c7110a 0x19e341811f004e 0x1241f4801b07d9) (w 0x1afc4ee8afd0856 0xf7436d86d1121a 0xb9c462413b81f6 0x1fd409d843b00ce)) (q (w 0x1f2c000883500ca 0x19e08f8027110a 0xb9c46285850ba1 0x231c4428065058a) (w 0x4ee01380d90606 0x2214032843b0a31 0x19428c413d804e 0x5341cb846a82bf))))) (q (q (q (q (w 0x19ec091827d01b6 0x277403e842f0c4a 0x2434319867912c2 0x48425086db0da6) (w 0x4bc0af84350566 0x231418087a90262 0x1fd4033813b027a 0x441a80651146)) (q (w 0x231c44287cb021e 0x47c01380d90606 0x11e418087a880cf 0x36418188c700ce) (w 0x25ec2fa887280cf 0x221403ec0fb00ca 0xc2c36e82e30216 0x1f2c0008835061e))) (q (q (w 0x11e43d4817f004e 0x403e883481b3 0x1f601388850f96 0x1f4188872b0db9) (w 0x364463830d02fe 0x1ea4099811e80fb 0x231c181884d00fa 0xcc203ec7cb01b2)) (q (w 0x221421d88c500ce 0xb7445b40d9804e 0x1afc033842b1546 0x1f403283dd0da2) (w 0x1f2c000883501f6 0x9e06c8027110a 0x112c46285a711e9 0x115a033c0270f0a)))) (q (q (q (w 0x89c15f407d811e 0x15dc266867900ee 0x22dc1c1857a81b3 0x3ac2d388850b4a) (w 0x441a80650f96 0x21cc03380270f0a 0x1d7c1ea85be81b7 0x19413382651182)) (q (w 0x22dc29d88728217 0x16fc51a8646821f 0x42c50988c1023f 0x23141678065116e) (w 0x441a80270f0a 0x42e2d8806701b6 0x4b4426858d0f95 0x19e45f3884c8243))) (q (q (w 0x51436488c70606 0x1e1407782cf0e9a 0x48e0008835004e 0x1f2c03184790f51) (w 0x484181813f118e 0x48c1f18467025a 0x221407782cf00ca 0x231416e82f10216)) (q (w 0x9c3c2806701b6 0x1742031c001106a 0x18c23783dd0ad2 0xb3c033806505ba) (w 0x221407780db118a 0x20d401387850216 0x2214077810f0002 0x9c3c280670216))))))) (q (q (q (q (q (q (w 0x47a031c001106a 0x129c1044067859e 0x3ac16782bb0e62 0xf7400a807a81df) (w 0x1b4408b82bd0b82 0x18e431a862b127a 0x4dc540844b059e 0x19445187f501de)) (q (w 0x36c462806312f6 0x441a87cb01d6 0x1ea408e80270f0a 0x20d407587ca802b) (w 0x18e01387850002 0x1c7c2c982a30a99 0x306408b407b881a 0x1ec1ad83610746))) (q (q (w 0x18c22582cf0c8e 0x9c3c280db118a 0x228c0328001106a 0x5423c847708e6) (w 0x36c462844b0cea 0x441a80270f0a 0x36c462844b0a32 0x1ee03280270f0a)) (q (w 0x1e1406d831b1189 0x27fa077c065004e 0x18b44a081150292 0x40c5f386770ce6) (w 0x1ec0778479118e 0xb3c225801500c6 0x9c3c280db118a 0x560328001106a)))) (q (q (q (w 0x9e00c801b0b95 0x18e02780510b8d 0x10fa032c1d90475 0x25ea03dc0f30846) (w 0x15ac15f40db840e 0x1982077c1b518fe 0xe0c26640f389c2 0x42e2d6889a8207)) (q (w 0x24da087c1cd12f5 0x1f8429c411589b6 0x40c28c85bf10da 0x168c26680490036) (w 0x6e2c086c70852 0x6c21541178a12 0x160429d86c710d6 0x21c408188928037))) (q (q (w 0x1ae420a401b8036 0x193423883c31352 0x14642df86c3126a 0x21aa08ec5790b2a) (w 0xec451841218a76 0x412d819e8247 0x594028835c825f 0xf0c35784250112)) (q (w 0x243436189350c9a 0x165428c85bf01f2 0xd0429d85770af2 0x6f41f0864e8277) (w 0x22409b853c827b 0xb340de864b0862 0x19e41428be7057e 0x3ec54e41458aee))))) (q (q (q (q (w 0xd0432681ba8293 0x23a20a6cb09078a 0x2c241e284350872 0x211c3798a6d0682) (w 0x57e427884b1082 0x1aa0b9c13b1051 0x29e445c406b84ba 0x14cc584419f90e2)) (q (w 0xf442df41bb80f6 0xce44d18236839b 0x9020e7c1f10356 0x5e20f3c189030e) (w 0x3401c420392ba 0x81e11481528073 0x20ea104c43b0981 0x89e419882f0982))) (q (q (w 0x5ea114c4e300ad 0x3ec2d1417b84d2 0x20d40df8836845f 0x8720dfc8290f2e) (w 0x2afc3b2423b975e 0x158c31e87d110f2 0x10ec2a042458b02 0x15041dc425d899a)) (q (w 0x1ad421187d110f2 0x160412285bf0ac6 0x3ec11c8828848b 0x2c2432e88788473) (w 0x257429d883284d3 0x6a135c8211052 0x30c43c425d84ba 0x10ec40082a7917a)))) (q (q (q (w 0xa9424e42bb8036 0x1ee03d82b285b7 0x12b4178c3ed0dc5 0xc6e2078820862b) (w 0x33c086432981f6 0x33e09581250066 0x4361df84750941 0x37c02a84110231)) (q (w 0x208202ac48506ce 0xcfc1da41258b62 0xf84240808f0786 0xddc2b984ab0dc2) (w 0x11bc233846907c6 0x434159412b8a0e 0x168c04786d108ae 0x40e26681030aae))) (q (q (w 0x208421d80fb022d 0x213c1e28998867f 0xd4e4208853108a 0x9a632e82691195) (w 0x28fa1adc2b309a1 0x13421aec4bb097a 0x43430384170886 0x59e07b816686c3)) (q (w 0x1f6266807d0b45 0x1f407b80f107d9 0xa5614a882086c7 0x1c2c22184470811) (w 0x155c1a98a7906cf 0x213c42083c5108e 0x181c221840886a7 0xd741e28a791612)))))) (q (q (q (q (q (w 0x7dc293850c86d7 0xdfe2c2849c86e3 0x20921c1c4b50405 0x5ec4bd43978652) (w 0xe8e11c831a82f7 0xed6465840b1135 0x16204cc09912f5 0x2bd41dd838b00a2)) (q (w 0x12fc25e849c80b3 0x29e41b389988717 0xe4420443678aae 0xe4421b4327864e) (w 0xfb406343918a42 0x1c5c2168089018a 0x316363863d02d2 0x14dc3bd85a1034d))) (q (q (w 0x1ac436186ac818f 0x4d422b80590d7a 0x1a41a0815b02ba 0x55c0804059801e) (w 0x40621d870b0e1a 0x55e366859908fd 0x4dc22b80e710d1 0x56e43e884081cf)) (q (w 0xd541af898f1319 0x59a0b4c691084e 0x4d422e4167811e 0x1c4423441a7826e) (w 0x3e422b835a8777 0x229c4668103021a 0xacc09d435b8ff2 0x30c0dd8a788277)))) (q (q (q (w 0x212c427815b0682 0x1ad42ab86d1108e 0x15e437483250b02 0xc961bb88128377) (w 0x20120abc40502ad 0x6240c687f5146e 0x40c086807a877f 0x1f6441e8179156e)) (q (w 0x1b44414882f104a 0x1ee2c086b50aae 0x40e0e981870279 0x54a09ec1e112f5) (w 0x1cac1888265061a 0x3ec09243c38306 0x267c09a814487ab 0x18f40b383d50b46))) (q (q (w 0x226c42287e90b02 0x2743b643dd8992 0x1ca1f4c7f90f22 0x6ac0c3824b028a) (w 0x23c09a897b057e 0x17d449e80770106 0xa142bc84cd0b46 0xf0c42a40738992)) (q (w 0xb3c1f6877506c2 0x6ac15f82bd050e 0x25ec3a882650496 0x1dc0448083011e) (w 0x13342fa86d1127a 0x1f7442385570af2 0xf741ea807310a6 0x12ac0fc82f080e7))))) (q (q (q (q (w 0x19642ed85e50ade 0x15e44d082850fc2 0x10c432581bd0626 0x4d457f82cd0032) (w 0x168c2a682bf0092 0x15e449e83d5099a 0x21e442087e1050a 0x45a039c4c900e6)) (q (w 0x1cc16e41458876 0x4d408182be80e7 0x1ca081c28517ce 0x104c06740738b4a) (w 0x60c2d580610a8a 0x1d3c2db8311182e 0xef41e3846f107a 0x158c32e85490586))) (q (q (w 0x2084101895d0a4a 0x1c9403884c90b62 0x20b42ab86d10c0e 0x1cc000883b1052) (w 0x1e5c189883c80c3 0x18403e893f06c2 0x155c2c086d10c7a 0x20bc414882d1076)) (q (w 0x403987d9104a 0x20b2030c2dd0b4a 0x1ce41d8821028a 0x2d7c2e383ed164d) (w 0x1f62be86f903f6 0x33e5ab809d0f41 0x99412d86d70071 0x6f60b5831d04be)))) (q (q (q (w 0x1cac01c826502a5 0xe60b5830f0616 0x8f448c84ab0b5d 0x15dc33285791342) (w 0x12ac152856e83f3 0x1b8c1f3891903f2 0x5240d981ad08ae 0x2684332861b0432)) (q (w 0x15340ae8135127a 0xa1405985790aee 0x401580fb0992 0x7e6030800f00d2) (w 0xd0c57e838d158d 0x1b1c2aa87370676 0x1e212dc0510b02 0x1ad4539825b0b4a))) (q (q (w 0x331442280b30b02 0x211c3ee8841109e 0x401580fb03f2 0x2ce030800f00d2) (w 0xa142a682c50379 0x1a4000802b01f6 0x161408a41f9801e 0x5bc3a883c310aa)) (q (w 0x2114429807902ee 0x7e43ee8841109e 0x4030802b001e 0x2ce2d280b312f6) (w 0x7cc1f086e3029d 0x14fc176813508ae 0x26841428629169a 0x61c2bb861b0af2))))))))) (q (q (q (q (q (q (q (q (w 0x6f44bd81158366 0x153449e82c50292 0x3c03480fb0af2 0x1324000802b050a) (w 0x25dc57e414f80c2 0x38436385a500f2 0x2d94096827709ee 0x3ec0bb87511082)) (q (w 0x3c03485810c7a 0xe44bd80010056 0x53c42285a902de 0x1532030c0610166) (w 0x52414280fb022a 0x3c0348579127a 0x13ba059c0010056 0x1e8c0e882530366))) (q (q (w 0x4cc09b823d1376 0x15dc30d866502ba 0x11a4244837503f6 0x26ec0d9807d06ee) (w 0x4b40ae8137026a 0xb7203ec5770cca 0x8ac15f406180c2 0x15dc30d8579127a)) (q (w 0x25fc51b883c81c3 0x4565918835106e 0x176a00ac0151129 0x45608a814f850a) (w 0x2c0c0e8c3130f2d 0x55a0fcc001102e 0xd8c0cf8b090126 0x2ba442181b517e6)))) (q (q (q (w 0x31ac0998137030e 0x7ec0fc82850cde 0x160431e85570da2 0x15dc3328579127a) (w 0x18400a81150bbe 0x6d40a441158002 0x3c034802b0166 0x24f408a80b38002)) (q (w 0x1ec41041158af2 0x20b408a807b881e 0x20ea0abc00112f6 0x177c0cfc2090662) (w 0x20bc416883702ae 0x420788211066 0x55e030897b022a 0x7e644f8283117d))) (q (q (w 0xafc249838b1165 0x2cbc0da825504a6 0x82609b83bf03f2 0x1a04115c43d05ad) (w 0x197c0a2806515d6 0x1fe444b80b9091e 0x540fd80010412 0x15e449e85570e5e)) (q (w 0x3ec2bb861b0cca 0x23425a8135025a 0x25ec2c0863d13ba 0x95412984928173) (w 0x6d415f8b010413 0xc4c3d387a3165e 0x24fc09b808d0172 0x55c07d84b513ba))))) (q (q (q (q (w 0x4542078821002a 0x24f42c0863d12f6 0x1842bb86650af2 0x8640fc88b88173) (w 0x1a1a0abc1fb0c3a 0x4015815702ba 0x57430e807c82af 0x3ec0ab868703f6)) (q (w 0x103c41080b90056 0x45400a80610002 0x17ec5aa407d92f6 0x28c417583770ae6) (w 0x4b44198b23074a 0x1f40f0801500f6 0x26842ab872f106e 0x1842be86f90af2))) (q (q (w 0x20ea05cc001107a 0x60427187731506 0x178c08684f504ca 0x20a40bc8535037e) (w 0x78400a83a503fe 0x1f64417883300fa 0x1c2c3688001106e 0x1ec00b80610aae)) (q (w 0x20f405c85a302ca 0x160431e807d03c2 0x4cc0e8407b8002 0x6ac12640b98002) (w 0x9fc15484e7046e 0x17dc0f885d5017a 0x1f6441780611066 0x18f40b280770002)))) (q (q (q (w 0x208208ac5a30b02 0x2e408a840f033e 0x78400a807b0bbe 0x20bc030883300fa) (w 0x26f203dc001106e 0x18445f851f06fe 0xfaa05cc5570e5e 0x4562b9856f0806)) (q (w 0x115c35e80b90952 0x15e44d080fb01ee 0x2e61df8285026a 0x2d4c29181f70671) (w 0xf8408184a90ade 0x13345f382bf0032 0x24f411983bf0172 0x4d409b85791342))) (q (q (w 0x169c41040b9850a 0xdc42b783890207 0x1fe446686430952 0x24f414280b91172) (w 0x15f437c85791342 0x2e609a813700c2 0x55e03083311179 0xddc234846f08d5)) (q (w 0x1be42ab872f0a1e 0x29220cfc51f0afa 0x67c17581f70712 0x4d409b8579127a) (w 0xefc061887b025a 0x21d20cfc0fb002a 0x5140ab819f06b6 0x2e4207882101f6)))))) (q (q (q (q (q (w 0x1b4403e81e1002a 0x103a05cc07b0aae 0x2520abc8210c52 0x18842418b09159a) (w 0x55a04ac3df07da 0x18f405c819f896a 0x264a05cc07b0b02 0x7120dfc0610626)) (q (w 0x7dc1c9854b0712 0x144428585cd1612 0x1e441a8837708de 0xb5408c846d08ce) (w 0x15bc1f184bf0806 0x1b4414284a90ae6 0x2684374893d0aae 0x4662be86f90af2))) (q (q (w 0x11fc53484cb0721 0x1af43668acd0d5a 0x1c2c3688457098e 0x1be42c086c70aae) (w 0x4d409b81330afa 0xc4c3d741c58186 0x135c057856b03ef 0x24f40dc8347057e)) (q (w 0x1e420fcc5790dd2 0x10d40e241ff8626 0x27740a2865f03f2 0x464207882101f6) (w 0x4dc2ef85810c7a 0x4b409981ff026a 0x7161898b008233 0x46611981bf0232)))) (q (q (q (w 0xc3c0bf872b0d35 0x4640cf41bf8616 0x1ec2c0863d0172 0x1ee03e81e1002a) (w 0x2e644381bf0f4d 0xb9417081850edd 0x1eba08cc1bd05ce 0x2c408c810b0072)) (q (w 0x3c03481bd058a 0x1e1a085c17502e2 0x42c0de837505a6 0x7840b880b902ea) (w 0x1ee030807d00f6 0xa14438812b1611 0x227c09a8137025a 0x155c36888b90fe2))) (q (q (w 0x15e44d085810d6a 0x103c19f407d917e 0x44198331117a 0xc4c03e410b80c2) (w 0x441989930216 0x1ec030889300c2 0x186c142870e80fb 0x13e409782150aee)) (q (w 0x252085c07b00c2 0x29cc04788d906aa 0xeec1bb882902f2 0x20bc3ec8837107a) (w 0x160436886b50216 0x18400084f90aae 0x4dc096807b0466 0x3ec15d408f826a))))) (q (q (q (q (w 0x42e198840f1042 0x5e6047812b80c2 0xcc40bc840f0405 0x1732047c001011e) (w 0x101c20a83cb064e 0x12e415a8c631426 0x1af41a4811512fa 0x237424884570d42)) (q (w 0x3dc0fb84e306d6 0x177c09a81370266 0x155c392870b0da2 0xa142bc89a10dd2) (w 0x92c186815482f3 0x133415f80770356 0x15e449e850702f2 0x37c1a881c5050a))) (q (q (w 0x1f441085a714d6 0x13e40478105025a 0xb5a082c07b00c2 0x12640aa867b053e) (w 0x640e9843d0496 0x45c03b81ab030e 0x27740a48a61028a 0x18f4142810501f6)) (q (w 0x7442bc893d0b02 0x6604781330002 0x4ac41b895d044d 0x177c00c840f0662) (w 0x660308001011e 0x20b4142870f0429 0x4bc27c83130002 0x15dc30d81330f42)))) (q (q (q (w 0x3ec061886a811f 0x1fa4047840f1042 0x1840008019105a 0x85200cc07d00f6) (w 0x18427c812f04ea 0x20a203ec07b0032 0x141c4f5883b06d6 0x534414408f8bbe)) (q (w 0x1f6441b807d011e 0x1ad436386291066 0x155c2c086d10e16 0x1ec28380610002) (w 0xe8c2d1407d8032 0x1f600c800100fa 0x20b42d180fb02ad 0x6600c800100fa))) (q (q (w 0x1f62fa8bf3057d 0xa9443c80dd0769 0x7cc0ec8ae30592 0x6d430e85f315c2) (w 0x1b8c35e81150956 0x5840f384570b4e 0x26842838137026a 0x208407b85770cca)) (q (w 0xa1403d807d01f6 0x644bd8579127a 0x23e314800100c2 0x21d417582091221) (w 0x23403e887110da 0x4dc19484cd0bea 0x15dc3328579127a 0x37625a831a8187))))))) (q (q (q (q (q (q (w 0x30e2c0863d0186 0x30a082c18d0629 0x644bd8001011e 0x14a4584408f80c2) (w 0x25ec0968829102e 0x52622381cc8187 0x30c0a6c0971051 0x155c2c086d10d6a)) (q (w 0x20b4000883712f6 0x6600c8001011e 0x97c13285650295 0x3ec000802b01c2) (w 0xa140bb800f00d2 0x2ca047c0010056 0x23c061c97b0656 0x10ec12d8a72811f))) (q (q (w 0x1fc445c88bd10e2 0xe43ce4155913e 0x3c03482890ef2 0x21d20abc5810d6a) (w 0x5540ab81270a76 0x5c4015806901f6 0x3c2c086b502ea 0x49e198815d0002)) (q (w 0x38205cc1710171 0x21e41328341018a 0x1a407d88010b3a 0x1604000802b001e) (w 0x15c1898ba082af 0x3c015806909c6 0x1f843ce88750002 0x55c21d86eb0aaa)))) (q (q (q (w 0x160436381710172 0xac007806901f6 0x23c19881270002 0x187205cc0610032) (w 0x552093c1b51272 0x1ad401580690662 0x184000800f0b02 0x3ec0ae812702ba)) (q (w 0x25ec047802b00d2 0x3c05c8579127a 0xb5a0aac0010032 0x1a042698b0709c6) (w 0x2c1413d848f020a 0x1f845f982bf057a 0x24f400083a910e2 0x18f45b285790dd2))) (q (q (w 0x14f4043808d0b02 0x2e44bd815501f6 0x1ec2838175011e 0xac007806900c2) (w 0x2aa047c0010032 0x4b413283bb06ee 0xb1431480e10196 0xa140598be712f6)) (q (w 0x1a407d816b09f2 0x160435a88970056 0x40078579127a 0xd040dc897c8157) (w 0x21ac007806900b2 0x38202cc7e90a0e 0x114062875904ca 0x1ad43f480fb0682))))) (q (q (q (q (w 0x226c02c886b0b02 0x224c01580690662 0x400785790dd2 0x3ec0ae8126808b) (w 0x14f202cc00f00d2 0x1144bd80591806 0x225c2bc893d0156 0x18403d808f1126)) (q (w 0xac007806901f6 0x1a200cc0010032 0x1e0a022c00f0452 0x4542548993013a) (w 0x3ac1f484570d7a 0x1842a480fb01ee 0x1ee09a8133050a 0x1ec06c805b057d))) (q (q (w 0x99c2bc893d1342 0x6400a805b850a 0x23e0f882f280f7 0x18f40b280770492) (w 0x99c142807b0b2e 0x39c261407b8032 0x20a429a859902fa 0x18f43a787d9105e)) (q (w 0x2743b980ab8b02 0x264400081330f2e 0x403d85810c7a 0xcc412e407b8032) (w 0x1ec194840f1042 0xca42d140b380c2 0xcc429280728173 0x4cc3cb840f013a)))) (q (q (q (w 0xa7441040738002 0xc5c237834106ee 0x20a432483c70d66 0x2cc419874f00e6) (w 0x64030800100f6 0x1dc0478bdc80f7 0x16c2cb863d02ca 0x2d1c27d405b850a)) (q (w 0x268c19c408f9582 0x1cb40e78bdc8167 0x23c3cb8b0300ee 0x16c41985810c7a) (w 0x16e13380610002 0x2a1429781cb0f5d 0xb14560891f13fa 0x1cb45ee81ab057a))) (q (q (w 0x15e4266893d00ee 0x2e4099832904ce 0x28644fe8a8e811f 0x149403b81831552) (w 0x160431e840f02ca 0x1cc2d182670002 0x6403d805b011e 0x19ec115405b802a)) (q (w 0x7644108117028a 0x103c13d82bd0932 0x1f45f987e1165e 0x15e449e800110e2) (w 0x18f44cf85770cca 0xca4266808d0b02 0x53c06e8061029e 0x1ce4bd85810c7a)))))) (q (q (q (q (q (w 0x25ec00088171375 0x4ec27a80fe80f7 0xdf441e85f509a2 0x115c3cb86ab0626) (w 0x20bc0998137026a 0xe3c2ab86d10fb2 0x40fd88330672 0x1ec0db814d00c2)) (q (w 0x2c8c2bb85c70cca 0x1cc419897b03f6 0x16fa03dc00100c2 0x11c423a83d30566) (w 0x12642ed82a30946 0xfe412880f9034e 0x288432d84cd1376 0x20bc419897b0e9e))) (q (q (w 0x155c39781370fb2 0x15dc33285810c7a 0x65c14685da811f 0x6bc333866d04b2) (w 0x196c4dd849907c2 0x1f64419816101f2 0x103c4108135026e 0x403085770cca)) (q (w 0x3144cf8828818b 0xc4c41e808f0142 0x103c41085810c7a 0x152400081330f2e) (w 0x1ec039897b00c2 0x5402d897b0d0e 0x2cfc123405b8032 0x84417681f10492)))) (q (q (q (w 0x16c00c828504ce 0x18427c85770c36 0x13345cd82be80e7 0x272a03dc579127a) (w 0x7c41628aa51582 0x18400082ed0502 0x23e142861b04ce 0x1cc047818f00a9)) (q (w 0x4b400c826700b6 0x1ce030810b0aee 0x1ce03980b90c52 0x47c047c2c51581) (w 0x99c2d3883b0156 0x1e5c04e87731556 0x2082050c0010266 0x18441980a102e6))) (q (q (w 0x1dcc55587d9105e 0x40998797013a 0xcc4292826a8143 0x1e5c04e80a1081e) (w 0x6403080010266 0x203c0b2407380e6 0x16042bb863d0c36 0x1ce039801904ce)) (q (w 0xfac1ff84010a31 0x7640cc82a50cc6 0x18742f98ae103e6 0x45425c84ab036a) (w 0x115c1f086e30d7a 0xa1407b816103ce 0x268449e8135026e 0x2862bb86650af2))))) (q (q (q (q (w 0x28203ec07d12f5 0x15e449e807d01f6 0x18a4142897b0a0e 0x18402d80730002) (w 0x18419882ba80fb 0x1f409540a19042 0x2ae20f89ea80fb 0x147400f83250a29)) (q (w 0x3161b0837f08ae 0x2ac41083f90275 0x17d42cc80c51076 0x20bc09b8829102e) (w 0x155c39786d10fb2 0x18f427c836d107a 0x25ec41985810d6a 0x282055c97b029a))) (q (q (w 0x2ac20788210472 0x18400c807300fa 0x25ea02dc05b0002 0x20b400a81e1029e) (w 0x3ac03d40738002 0x20b4133809d0efa 0x147416d407d8002 0x2b840ec85170c1a)) (q (w 0x24f42f981f103e6 0x300c24885e50e5e 0x2ba444e85570af2 0x1f44bd836d0c0a) (w 0x223c09981370f42 0x18427c88930fd2 0x1cc000882d050a 0x20b2039c01900b6)))) (q (q (q (w 0x1cc02d80010c52 0x1334601897a80e7 0x2d84090882080fb 0x224c04e8331081e) (w 0x4416832900c2 0x1e84194807d0143 0x441680190266 0x20b203ec07300b6)) (q (w 0x1f402d80010172 0x99c070405b80e6 0xac007806901f6 0xac14280c30002) (w 0x1ce02d80190002 0x28645a382071549 0x1840008267037a 0x6a41b8407d82d6))) (q (q (w 0x22fc33386e304b2 0x6cc189849908ae 0x8f44dd8993035a 0x3ec0ae80590432) (w 0x24f40fd802b00d2 0x1be42bb86650af2 0x184000800f0afa 0x5403e897b0d0e)) (q (w 0x16c0bb80190a92 0x14ec3bc40ab80e6 0x54c1bc82e316c2 0x6f408c812f1432) (w 0x1a407d816b04ce 0x2e6000802b001e 0x1bc435e85f90ae9 0xd0c19d849908ae)))))))) (q (q (q (q (q (w 0x15542148871026a 0x16419888bd0876 0x86439286c7127a 0x15242ab85810af2) (w 0xac007806901f6 0x5d405c897b0002 0x6403980ab00c2 0xbba061c05b02ba)) (q (w 0x2c1415e8105160e 0x4438886d17e6 0x21c2bc86e9127a 0x3ec29e8093011a) (w 0x4015800f00d2 0x2e44bd80c3018b 0x5d403980ab0a0e 0x1ce02d801900c2))) (q (q (w 0x24f40fd80590bed 0x540f0857912f6 0x2ae44980010056 0x405087090949) (w 0xcac02c40a180c2 0x4cc3d080a112f6 0x3c015816b0032 0x16c03988930002)) (q (w 0x33c090405980c2 0x2e409781e902da 0x1a407d8267037a 0x224c000802b001e) (w 0x181414280c48143 0x141c02c80a112f6 0xac07d80730156 0x402d800f00d2)))) (q (q (q (w 0x12da00cc01900c2 0x2c2409c83b906aa 0x211c420815b0de6 0x1ad42ab86d1108a) (w 0xfb40b0884f0b02 0x18c41280f101ee 0x1663ee884d1622 0x171c28582870a61)) (q (w 0x11a41f183770ae6 0x2104584846f08ce 0x155c3688845104a 0x15f437c85791342) (w 0x13340138b11109e 0x64425884d0002 0x2c44031805900c2 0x640308001109a))) (q (q (w 0xa5202cc12d0466 0x2104584846f0376 0x4b442785570da2 0xcc40a2885280b7) (w 0x64422840f1042 0x211402c805a80e7 0x214a02cc01900c2 0x12440ef84150c0e)) (q (w 0x2243a8840514d2 0x210437984951612 0x213442287dd108e 0x15f437c85570da2) (w 0x160431e8165109e 0x1642d180eb0eea 0x1845888001104a 0x12d4410840f0032))))) (q (q (q (w 0x160431e882500b2 0xd2202cc0190002 0x3ec07b80f10b7a 0x2861d2857080b7) (w 0x234143827d07ad 0x15e449e84cd057e 0x2ac07d81028157 0x1b7c27388530142)) (q (w 0x1f7442386ef0d4e 0x6d42bc86e9109a 0x1844258001104a 0x30e00083968157) (w 0x213c02c897b0156 0xa8411240c58032 0xafc15e808d010e 0x2ac06285a3099a))) (q (w 0x212c02c897b036a 0x42bc893d104a 0x16600c884f00c2 0x24a4022833110a5) (w 0x213c030884b0fba 0x2ae2d48001104a 0x31600c884500b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1761313),(9,108208011521560239841525790),(10,1917034),(12,12482732063),(13,8485898638504505892886),(14,921139219441970303187357958226),(18,71031291772857637833588850),(19,517972787932028935),(21,12214255649),(23,96768768532615),(24,673463562802440916150704545799),(27,16979722273),(28,96217804775457),(30,139104395960353),(31,954875282531164297),(32,792727004046802990),(33,9298217470125204209820),(34,309521583996816496007298957345),(35,9298240006262598221958),(42,76473708761182569862742131),(43,2535600816101957628797534073012257),(44,1080992565911879711),(45,193140409412957761349448032266),(47,14362787926),(48,15503671327),(49,58830448975883),(50,1360118426701742121),(51,596740296136165299568834248729),(52,14362001441),(53,8892366574258851537069),(54,132502493855897),(55,517249969341397372029294280641620700577816),(56,119309226369078),(57,837732205001433110),(58,96217804775454),(60,1117010367815032890),(61,53199192671194951473946646),(62,8892384588107134279711),(63,1085496165607530656),(66,74961887160650264221007992),(69,3800385095994014294027),(71,132501688426553),(74,32154429971679019530210918059777461275238670090246),(75,355810211233259546),(76,79724190687278),(78,132502896484505),(79,13577312604388663763017),(80,19109944616643680248345184217382305826),(83,673512227711312025688995889160),(84,126449676247070),(85,72542411879136858162339871),(87,47834259308566),(88,4464621029226963460152),(89,72844274403668141605183530),(90,16174686254),(92,72846451637420175042797592),(97,837732206746263575),(98,1080992565912551455),(99,9335137998011188256882),(100,72846525437937515333279914),(102,168799163856272483143475468774585410043938),(104,106390084357094681826557981),(105,14765605011),(106,114852565094406978030247963),(109,102815948431406),(111,14228750536),(116,9297861653862831292448),(118,11879653422),(119,59489240974877389944358554225391034390),(121,111230030891119147974262814),(122,454633859523945113938808465196839636058135),(127,212942008510136900825406062598),(128,7484508759695528735564744922619938),(129,2039894),(130,4206335084793312657414),(131,14429241374),(132,98968060395688),(134,12987070831176561827872),(135,1058448727105191982),(136,93695994037013331371630617),(139,3579064714897765163030),(140,1121492516697530392),(141,98967926202503),(142,2535583481012140424776713698328608),(145,896306371543924375888534757391),(146,1892438),(151,129208052736173),(156,17530678889124769464139782),(158,15704260654),(162,4464548962832469975062),(163,563016481593237611),(164,544997683828957216),(165,10470162465),(166,6714858063050825785370),(167,517972784979566639),(168,1139506923730837534),(169,810744701695393960),(172,136899466502190),(175,58492806733624657019965712475997290528),(177,1288047087694594070),(178,1288047087694594062),(179,10551893424771143294983),(180,534985032062155697479901878469187024314444),(183,837753100084658209),(189,1085497266796634158),(190,436897547668365329),(199,16980582641),(200,94018043199622),(201,98967590625448),(202,72846414644858892733243558),(204,14905419600110310195234),(205,92918531571846),(206,1134986279256711183),(209,111064097464474),(210,8892389088408227872910),(212,194621209362531),(216,13208413748962376736809),(222,12349464609),(227,85772107784223),(234,1116978479696125980),(235,16443531378),(239,136900942962833),(240,15704907872),(241,62129386946608),(242,106391228158823237723807774),(243,166029410197518),(244,1121498023853416620),(245,58490798614115696094255323953840242717),(246,1085496715363344544),(256,17531121683048928624328710),(257,1117024663346004022),(258,14905446625006609326090),(267,101716369547399),(269,2535588434585059065879505416740882),(270,1134992873373302814),(279,391843406298734618),(282,1085466478256726191),(285,9298239962828599722014),(289,1085496714558021798),(290,9150233632238432026656),(299,747788327763868571996120236046),(308,106394622792065170369339424),(310,1121496366464622615),(311,1085466478122246174),(324,100949475365906288218857486),(325,1139543212648267957),(327,20605488376131206670254114306252963874),(328,1116976276981882910),(329,102816485367922),(331,102816350888050),(332,102816082624673),(333,950359589014364275),(339,5030607070395666377984914361671702),(342,1035883992542601231),(343,475166),(344,102266258800655),(352,131948911910927),(355,80273610948623),(360,871585959134209445407457288224),(364,93696215596118192817561625),(366,1892466),(396,343),(397,933974),(399,71946777681972486200700469567958466566),(400,7890052946971171092316472484290583),(401,113652235457531251960594505),(406,940945656935814674875922874425),(407,8633913992795529773216),(408,2039922),(409,826987471372606326464984768542),(410,12987052816778589241376),(411,9150021957557917319198),(412,517973337956999210),(414,67797402372312751034157163526645973002),(421,52779712512022),(422,12027736550504451858438),(423,12986944724889504055321),(425,41210936108188444240078786005461057568),(430,1657386792058101839),(432,1010265462141227400649450840096),(434,6899902032168378056819),(435,20605488386034727095325729330670723104),(436,117657945448526),(438,9335137998015013798062),(441,15235440754),(442,131951865233441),(445,13355924648407215857675),(449,5801383237447308492909525088854042),(461,128656954572938),(463,111611974221965),(464,8855491060922825105507),(466,4612203994514123972650),(467,130306490867827),(473,1504246261309063238),(475,1504246261309063182),(477,9298240006267967455386),(480,13245271208861257801798),(484,139104395960496),(487,9866182799),(491,264949393471234821048244518918),(493,1062978719843836079),(496,1823976541990764550),(501,1522263958689046546),(502,1841990940500246534),(504,1693419988130267224),(506,1693419988130267192),(509,8634040081488521805939),(510,14161436786),(518,1824012830304206920),(519,1761394),(523,1837523629186318408),(524,1017928976453288050),(526,1657386792527724592),(530,2332724718724998253256490438705158),(544,64684246648839161850224670),(546,136905037275306),(550,6774587281134231325918179115991110),(551,309519165997517732022256468002),(552,963881383482187891),(556,132502963200081),(557,1053969871657287846),(560,33853944816845430664527916),(561,128655411011631),(565,208915598770268),(573,113643639274792352479641625),(574,563003285104230429),(576,14942425704640249831496),(577,15053106169082507141192),(578,1139547061341495411),(581,871585959133831136440144814112),(582,623996742093032377856596467912),(583,14942074387581001416719),(584,14351814606019314769930),(586,355801964828901393),(590,208915598835820),(591,37480722275694266527842348),(592,1585320401323032608),(593,208915598835804),(594,1117019165787865203),(597,194620672491619),(599,1657386792259289136),(600,15705358563),(601,810742502202245153),(602,10551929453568162258970),(603,15052993577442286829597),(610,1012721392360838498943123038222),(614,17594266599438),(632,13282160193960348811304),(633,13282196226605859799080),(636,15436898419),(641,1117024664621465800),(642,9298276037809067155484),(658,117659959230487),(661,132503232192566),(662,10470228001),(669,463919145969901590),(670,17044175241230),(673,1116976275706552375),(674,101716369547318),(675,1116941091468476446),(680,544983387359035417),(681,911200040096166663786538475568),(683,413),(684,247603725516224686323537100806),(689,544988887064903712),(691,14020088509201847705651),(693,136895842115635),(699,432),(700,420),(701,255044967754003262176997089294),(702,416),(703,76171182131333993711485042),(704,428),(705,208923651973228),(707,1966263),(711,1531934),(714,424),(716,436892599731879950),(717,136905372278944),(719,436899746691670033),(721,17594266632214),(724,837755299107913761),(725,8634067136076064587891),(730,4612231017210124361753),(733,9150666008039900545056),(735,53332220182560),(738,9298240006267967332527),(739,58830449360938),(740,6899902034917157068915),(741,517972787932479526),(742,53332488618016),(743,9298239943588489093232),(747,1139543208419590174),(748,1053940729431351434),(755,120958829617266),(756,26391433527334),(757,1085494515534741673),(758,2028369720335754596056372753874959),(760,13872496542763753201752),(761,463901001410535438),(762,355810211233259542),(768,34760565381070958293868591),(769,106394622395774242019573792),(771,12987052816778052313120),(773,626470506329841680349968801907),(777,15089887040847405711394),(779,3481969),(780,36573843430029008950460454),(781,3547451),(782,463901001343385614),(783,1135039063265132714),(785,3514641),(791,1116958681439920143),(798,3514655),(800,16711598166),(801,7505115550093174195750185911320626),(803,66527433523256),(808,72544035498868367010684970),(809,75264524660114467851730974),(810,70729060313450380912541810),(812,1135043453391888462),(814,12987052816778924843040),(817,63779392602162),(818,3547439),(820,6715263409007521685530),(821,132506923581613),(828,3547447),(830,623996742093032377854448730280),(838,13872496542762679066649),(839,80273610948638),(845,1035926881885814886),(846,136351992578168),(849,8634112117639532363818),(851,70730646787462470421659686),(858,3514703),(860,3187027),(865,3449175),(867,3514711),(874,12027678003709698695174),(876,896339319089083022074815307806),(879,108203325485551235583762470),(882,85771571437601),(883,1288114707726852110),(884,3449191),(885,103367622153040725921095702),(887,7261682063565781206096727329161263),(889,1080966171056357408),(891,1010267275345448851108805279782),(892,3416427),(893,10551749296938616569873),(894,3481963),(898,106391412666798571898282014),(903,172634801659954),(913,121502545149984),(916,12618608874393092939858),(922,208923115102324),(969,136900540366993),(970,16107307089),(975,93469629595694),(1019,4612194978516896579613),(1021,13651153627726985224245),(1029,1058448728716075162),(1035,100059182391311),(1037,109417084915129649931599914),(1038,842269349062525062),(1040,1753174),(1094,1053968764360220768),(1133,111230473644551594096467998),(1143,3481903),(1144,10551974489564368805902),(1151,7896044216647773003834),(1153,3481959),(1158,3547423),(1160,11142297321521979711530),(1166,6774587281134563385326454354542662),(1167,132503500431505),(1169,12618009843414642122777),(1172,10537107514),(1173,13318999609771288756258),(1177,3514721),(1178,3481935),(1179,563016481593032760),(1182,3449143),(1187,594245071879327059109264850984),(1191,2810143),(1198,1117010367546597430),(1213,1425454),(1214,13208413754460270542886),(1216,1053905541636317214),(1217,1139511871063334942),(1231,10551893420373096783894),(1232,3449203),(1234,1135009373095297180),(1242,13208332681418425950255),(1243,1135043453391888414),(1246,8053899350),(1256,14020088509751603503133),(1262,10551929453568162258958),(1264,65288783458239154064924822),(1266,891425031574052344718489354278),(1267,1139544862318485724),(1275,120960373448851),(1276,102816149790875),(1277,139104060407989),(1280,96768164479022),(1281,1053960520640651402),(1284,1134973634403524686),(1290,9150638968851158327395),(1291,12349341745),(1292,12148146336),(1299,28455182449),(1303,132506990739625),(1309,12987070831177098764368),(1311,13577312604388730871887),(1315,563003285641101341),(1323,13208413754460270772294),(1325,7302553858654636807934968194465862),(1326,12987070831177165439005),(1327,115462278439051),(1331,102816485294234),(1332,1630361895557636173),(1334,100949475365906288218857546),(1336,10551893412126692425745),(1337,12322934001327489499150),(1339,792729753094414482),(1340,508960090113040416),(1342,96768432914478),(1345,136901010129049),(1351,819754099772031030),(1352,98967590600800),(1354,792729753027223687),(1355,103366957998188231465033759),(1362,8486322025807343861928),(1364,11342651537),(1368,132506722107537),(1369,69519950035413760782499974),(1372,1040428282691272873),(1373,132506990543021),(1375,10551893412126692392977),(1379,2028471242300489109506482273075206),(1383,9150670557827942441133),(1392,11437499272096421175334),(1393,29922832695026112912244742),(1396,1035927976296177703),(1397,1414162722278776874),(1398,13651113095330943262770),(1400,79170139185167),(1401,9664061455),(1406,12617969311018801094687),(1410,11437373171306787553299),(1411,1612345298024603689),(1412,12987016787981905813536),(1416,8634112156672665083962),(1419,98967590600734),(1420,842269899086971035),(1425,8634112154473641828406),(1431,91277847448039477437923375),(1433,435806883542358030672054009992),(1438,1085496717980590253),(1446,1414189110826254383),(1447,13355929156955920621615),(1448,139099765014558),(1452,9298280541963685331113),(1456,136353804386393),(1458,10551893420373029634070),(1462,11275575326),(1465,136901614207006),(1466,15503081502),(1476,1134992876326101023),(1478,13208386729564038815782),(1481,75264524651092974677385389),(1483,53331750010897),(1484,108202698242195238399959087),(1490,563016481593106461),(1492,1035927981531652239),(1495,131947905556510),(1496,11812470841),(1507,124806650757288),(1510,9150404784419448447030),(1517,129206710657163),(1520,1080943078694838302),(1522,68727597850716),(1526,98967590600782),(1529,1035927975088218151),(1532,69518842685763405895426071),(1535,11437373169657520111647),(1537,6442835983),(1546,109412398870107956040917039),(1547,1139543212648169617),(1549,792729753027199111),(1578,9335137971074227364009),(1584,8633913992795529773222),(1594,75264229273503114548084790),(1598,6789090952341407989849),(1599,108202661326189092844003375),(1619,1135039612953886896),(1620,1121528813870252141),(1624,108203104088588605979025455),(1628,16980402344),(1632,138548935098401),(1634,102258474082319),(1641,1058457524204880006),(1645,1139543212648358057),(1646,1135039612953878697),(1648,810742502202146832),(1649,9298275989428407902297),(1652,1134992874514653262),(1656,101166882201745),(1660,1135039063197065294),(1672,76171181775491893016797263),(1682,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c42980451251 0xd1c1eb40cb92f6 0x139c143827d0142 0x6d437782bf0d4e) (w 0x209442587dd108e 0x15e4374893d109a 0x3ec3a880c50196 0x1a40bb85a902de)) (q (w 0x1f744278059001e 0x211400088251096 0x30a02cc0610032 0x167a039c0730032) (w 0xfb43338259096e 0x7d419081db0272 0x25c30e85f300c6 0x1a9c1ab8841198a))) (q (q (w 0x1f7442381b50dde 0x1ba442688451096 0x2c4402c85490af2 0x3c407b806100e6) (w 0x2860008019104a 0xef4188847d10a9 0xfb2061c19518c2 0xce428584b700a6)) (q (w 0x15741de851d0b9a 0x2e341ab84e10ac2 0x1e6406181ab0d4e 0x2844bd8267013a) (w 0x3dc07580f10eea 0x209442587dd108e 0x15e4374884d108a 0x164000857d0df2)))) (q (q (q (w 0x6403080731622 0x7c40598b8c80a7 0x99c12582490356 0x133403b8cc512f6) (w 0x2134425807300a6 0x18400c85790dd2 0x2ec415e405380b2 0x25ec13b81b50143)) (q (w 0x5dc03e80fb0ea2 0x14c0b5800f00d2 0x212c2bc893d00b2 0x2114000882500c2) (w 0x2ac03940538032 0xaf202cc019108a 0x6d42bc893d011e 0x1d4402c80b912f6))) (q (q (w 0x5dc0ba85a901f6 0x212c039800f00d2 0x2114000882500c2 0x81202cc0530032) (w 0x17cc027821f07c2 0x3c407b81610c3a 0x13c6628164809f 0x14c283884b0fba)) (q (w 0x209403085810c7a 0xcf2039c0190002 0x1664202805107da 0x21043798b0914e6) (w 0x212c3ee884702c2 0x213c0298507108a 0x160435a85570da2 0x209407880f700c2))))) (q (q (q (q (w 0xd4a03ec0010032 0x77c429808f86c2 0x1254044875107da 0x211c03e81651082) (w 0x141c422884b0fba 0x18f42ab86d100a6 0x3c407b80610b02 0x441280eb0eea)) (q (w 0x1ce039897b0032 0x2240b2805114e5 0x214c1f6808e80a3 0x208403d85a7050e) (w 0x25ec3a8815f04ca 0x21046628abf02ce 0x1cc2d184cd0092 0x209442587dd108e))) (q (q (w 0x1640298507108a 0x1ad431e85570da2 0x18400080190b02 0x1e4662815880e7) (w 0x1d44420853b0512 0x1a40bb816f01f6 0x160435a8073001e 0x2094030884b109e)) (q (w 0x1ce00c88450002 0x154429836110a9 0x594262812d0b4e 0x1563cc87dd108e) (w 0x60c5548a190349 0x15403b80830ea2 0x14c4228267013a 0x155c368807300b2)))) (q (q (q (w 0x3ec41085810c7a 0x441280eb0eea 0x25a02ac0191082 0x210402a897b009e) (w 0x2094030884b0fba 0x14c28380010032 0x208447f8afc80a7 0x214c4f285a70ad6)) (q (w 0x1bd43ba82cf0596 0x59c3a883e10306 0xb1418e8841157e 0x92c14381ab057a) (w 0x212c3ee826700f6 0x152402c8845104a 0x1604363863d00e6 0x1dc2bc86e9127a))) (q (q (w 0x14c2d184cd0092 0xac403080010032 0x12600c8053099a 0x6d42bc893d0141) (w 0x3ec3a8897b04ee 0x5dc2d4816f0072 0x1240b5800f00d2 0x2094030884b00e6)) (q (w 0x6600c88450002 0x1a343c780750ed5 0x1f4c3e889b7174a 0x12621e88208073) (w 0x6d4029c0cd1369 0x1ba43e486d90952 0x1f142be86f90af2 0x54a02ac1fb0f66)))))) (q (q (q (q (q (w 0x99c18e8a1918aa 0xd7c24f405986da 0xbb40f1841d0442 0x1f445b9831d049e) (w 0x1f142ef831106ce 0x173420285770c36 0x1243b5406194f2 0x1c9401c80750b4e)) (q (w 0x2db2024c0190aae 0x44c18e876b13c2 0xafc57080e5058a 0xa14024897b036a) (w 0x642bb86790f76 0x1c2c030821d0866 0xa142ab8baf14f2 0x1f0c3df87c90f9a))) (q (q (w 0x18628380190f76 0x2c241a0835d1239 0x1ce21c8435078a 0x2c5a02cc31100b1) (w 0x1d6187830b00da 0x2e94346878f0ed6 0x155c39287d1136e 0xccc4bd40798fa6)) (q (w 0x1dac541826704ee 0x169c41080a91246 0x160435a86c700f2 0x643e187bf0f92) (w 0xc7203dc4f900b2 0x1f6097826703d2 0x492030c07b00c1 0x20e3e88baf0ac6)))) (q (q (q (w 0x1f0c03085a50032 0x32e402c40898032 0x6403c405999b6 0x18404480590b4a) (w 0xcda02cc0190f86 0x148c3094061975e 0x101451f84170b12 0x5240d88a690ade)) (q (w 0x260453c8b0909c6 0x1f243e687d1050a 0x1f143d987bb0f7e 0x155c38585811266) (w 0x1be42bc89a10dd2 0x282457640898afa 0x222047c87110f2 0x27602c80150032))) (q (q (w 0xa2421c80270849 0x29a42b985a71042 0x29e4584898106f6 0x1efc3e487cd050a) (w 0x1ad43e287b30f76 0x15e44d085811266 0x274050c57d0df2 0x27602c80150032)) (q (w 0x7ec60a8053169d 0x224c446897b15d2 0x21143f4889703c2 0x1ba400a8001111e) (w 0x14e2be86f90af2 0x14a044c0a10111 0x16c4029c059013a 0x2740308820813b))))) (q (q (q (q (w 0x1f0c02985a50032 0x99c19740538032 0x154050c97b013b 0x1f0c03c85df0622) (w 0x2ae00a80190f76 0xc746538b9316e5 0x2ce0c7800104ce 0x2cc05ccb4d12f5)) (q (w 0x2ac00c87bb050a 0x2ae00a85770c36 0xc4430d809d0171 0x1f0c03c82850aee) (w 0x169400a80190f76 0x14e02980590156 0x2ebc02cc5630635 0x19e416c409d8032))) (q (q (w 0x3bc05740ab8d92 0x22c582810501fa 0x141c0da834118fe 0x15e437485770cf2) (w 0xcc402c87d0815f 0x1f0c0298019175e 0x1b45a840598032 0x1efc3e887c90882)) (q (w 0x2ce0c780190002 0x2e616e8311081e 0x1f42061c0190f85 0x2a408e843b0662) (w 0x1f1416e840f1042 0x643e980190f7e 0x14c02c80c30172 0x1b840d485c680a7)))) (q (q (q (w 0x47424083ab0682 0x181c2b1843b0cba 0x1ee202cc5811266 0x14e00c800100a6) (w 0x208205cc47908d5 0x1f440308367020e 0x2ebc3df87cd0f8a 0x15ca030c5df0a0e)) (q (w 0x113437084210956 0x20840398439081a 0x1e3c23b80610b4e 0x24cc35a87c502fe) (w 0x26842ab870b0b02 0x2ebc2e684050af2 0x643df87cd14f2 0x10f408140618a0e))) (q (q (w 0x1843b5829100e7 0x1f3453c87bb050a 0xd32030c0190f7e 0x2f8457880310be6) (w 0x12434f844d12f6 0x5a43a4843d0892 0x1c1423a81810ed6 0x141c03087d3043a)) (q (w 0x1ad431187c500a6 0x155c38585811266 0x29e45d785cd080a 0x643df87c30f9a) (w 0x2242d280828063 0x643e18031002a 0x6404e87d08063 0xc601883310062))))))) (q (q (q (q (q (q (w 0x1262df847d19c5 0xc600c80310f85 0x16fa030c34f0635 0x305c0c183bd0522) (w 0x1c3c28b4083831e 0x22629b828509f2 0x11bc1b681d713cd 0x1e3c41081e503d6)) (q (w 0x186c0448313081e 0x16042bb80831266 0x6418885d70f76 0xa2a041c03100a6) (w 0x208458b843b0e46 0x175c04185b119b6 0x20e00c80310622 0x1e3c10e84590171))) (q (q (w 0x1cbc3e982770302 0xa442da40898aae 0x1efa04ec76b0fa2 0x1cc00c80c382fa) (w 0x1d243e9876b013a 0x14c01880830112 0x2e5c10e40738032 0x2243a4807302fe)) (q (w 0x6402980310106 0x1dac14880c280e7 0x20c04487490662 0x1cc00c80530062) (w 0x25ec0f9891080e7 0x101c127826708c2 0xf3428e84a30abe 0x11e452383bd06b2)))) (q (q (q (w 0x5fc3c7821d0172 0x141c2a487c900e6 0x1cbc2bb86650fa6 0x20c04487490aae) (w 0x6402980310f76 0xef465487d08113 0x1e3c10e8ba50172 0x2245ba807302fe)) (q (w 0x20c3e985570e5e 0x1ce00c803100a6 0x6ac5c685c315c1 0x25ec2b7826718c2) (w 0x1eec02a8981050a 0x1ba42bb86790f92 0x175c2ef85791342 0x2a9202ac0190622))) (q (q (w 0x99c01c8b590e1e 0x40a7828512f6 0x155c39285770c36 0x208402a840e8073) (w 0x60c3a483c7048a 0x1efc039801500a6 0x1560188019031e 0xef43a484e11561)) (q (w 0xb3c2a3817d0c8e 0x175c02a876b0522 0x1efc0188311031e 0xf1c10e40558032) (w 0x20e0c1817f0e92 0x1e3c523843d0635 0x1841e387490302 0x1f4c041876b0072))))) (q (q (q (q (w 0x1efc2c0893300aa 0xc402980190f76 0x1e7201cc073002a 0x1da43a381d502fa) (w 0x338c23c860280ab 0x49202ac0e900aa 0x1efc3a483c7048a 0x1dac148806680c3)) (q (w 0x184033c2770306 0x175c0c7803900a6 0x18600c80310622 0x19c148817d0e91) (w 0x20c2d2876b0fa2 0x18402980190f7e 0x643e180310072 0x2f8457985f28063))) (q (q (w 0x14e107897a8073 0x25ea030c1c912f5 0x91c4bd40678382 0x20e131897a80e7) (w 0x25ea044c20d12f5 0x9844bd40c38386 0x32e567897a818b 0x25ea066c5c912f5)) (q (w 0x2ae44bd40cf8236 0x37653b897a81b3 0x25ea070cb3d12f5 0x306c4bd402f805e) (w 0x3be58c897a81cf 0x25ea07cc2330ca9 0x202c4bd41039566 0x41e0f6897a820b)))) (q (q (q (w 0x2ea2085c3db12f5 0x17ac4bd41158466 0x4764fc897a8237 0x25ea08fc23512f5) (w 0xa644bd4121952a 0x96012897a824b 0x25ea093c5c512f5 0x2144bd40c98192)) (q (w 0x4ae121897a810b 0x25ea097c81d12f5 0x1ac4bd413382a2 0x1fe03f897a80d7) (w 0x25ea09ac2330c15 0x1f44bd41198232 0x4de0de897a80fb 0x4a034c00f00d1))) (q (q (w 0x42524013836a 0xf041474139801e 0x4cc0da8b990c32 0x12bc11183130a5a) (w 0x2a45d78101147e 0x1ecc0b585df0f7e 0x1a421d85070f8a 0x1f243e887cd09c6)) (q (w 0xc400c87c30272 0x1ecc02287d28203 0x1f443e487cd0202 0x40601880190f86) (w 0x12cc0998135018d 0xc4c4fd852d0dca 0x5ac1888537007a 0xf600c87c30062)))))) (q (q (q (q (q (w 0x1b9448f82ab0085 0x10e0b5801900ea 0xef428e8abb1349 0x1b941d980b9123e) (w 0x10c03a83770f1e 0x110400c87d302d6 0x1cbc35a87bf0152 0x1f2400085570b02)) (q (w 0x1f0c080803d0fa2 0xc400780690032 0xc445b98136807b 0xb144c1876a8087) (w 0x1eec57081110072 0xcc400c87c9036a 0xc42bb86790086 0x1ba01cc019007a))) (q (q (w 0x139c27283ed0906 0x2e640488ae1160a 0x1dac1738137036a 0x29b44918a3b009a) (w 0x1efc0548baf0512 0x16e43e487c50f66 0x19e42ab872f0da2 0x15e437486c30aee)) (q (w 0x1a43e185810d6a 0x1efa021c7d30f9a 0x10c198406f815e 0xc400c87bb0072) (w 0x5ac03d8039807a 0x1eec034806f0062 0xe403e80190f92 0xe6018816b007a)))) (q (q (q (w 0x2c41628013026d 0x1f243e1800f0f9a 0xc403485790dd2 0x2ca009c0190fa2) (w 0x4c007816b0622 0x8c4065403d8062 0x11aa021c16b0142 0x2b8c1f682230906)) (q (w 0x22c57584e909d6 0x7ec5978b9918fe 0x1bac05f80fd0086 0xf43e987bf0e52) (w 0x1f243e287b30002 0x19942ab872f0f96 0x1ba436185770c36 0x10ec3dd80390af2))) (q (q (w 0x1a400c87c30fa2 0x2cba009c0130062 0x1dac1738137142e 0x1b0c00980a91246) (w 0x1f2c2bb85790cca 0x1eec3e187c90072 0xc4034816b0032 0x2c5c55480368027)) (q (w 0xc442a8876b061a 0x1eec142803100d2 0x643e8801316ea 0xcb41f2844e806f) (w 0x774276872f0592 0x155c49b86630c2e 0xa140b58a2700ae 0x1f3201cc0690876))))) (q (q (q (q (w 0x1f4c4db803900f2 0xc40b587d1006e 0x2dd43e187b30f76 0x4c2d280190026) (w 0x4e00c80010f72 0x17a00cc0f50c81 0xe8445c40318b62 0xe649584f2806f)) (q (w 0x4a01ec527128d 0xc0c093404385d2 0x1b9c34740578026 0x15a037c01306ca) (w 0xc0c009405789f2 0x4141c2857e80eb 0x1cc0778067004a 0xbfc17e8bc701da))) (q (q (w 0x1d4009812700a6 0x131425b405780ae 0x4a03ccb090762 0xe94469407b8602) (w 0x5c42c7407d917a 0x1f4c40280788117 0x171c52b84bd107a 0x12a419c83a51036)) (q (w 0x15dc48685570da2 0x5242ca86fd1206 0x22fc3fb887080f3 0x131203cc0790123) (w 0xd8423e85c7075a 0x21d43e688cd006e 0x1e441b87f9114e 0x15dc48685570da2)))) (q (q (q (w 0x28603e88ca80f3 0x1414050808b00f1 0x7c400a813d00f6 0x18c10040a18026) (w 0x1dc0b284cd0176 0x84127821f0082 0x295c46d85530356 0x1c2c25484e30dbe)) (q (w 0x240c2bb890d0aae 0x1e404880430b2a 0x10604580128043 0x9f44e884430079) (w 0x4343038a5d0362 0x233401b86430b9e 0x8441b88751172 0x240c2ab872f0da2))) (q (q (w 0xb442bc89a10b2a 0x4f403d85050082 0x2842ab86d1002a 0x462010c05700ea) (w 0xbe4234403d82ea 0x12a423785c706ee 0x1b4443d88bf1612 0x1e600981f10aae)) (q (w 0xe9443887f70f4d 0x1e60f880790117 0xeb40ac88f10f0d 0x1eac2e3847d0f2a) (w 0x20dc43a88cd006e 0x7c403a807b00f2 0xf400a8577121a 0x841578057027a)))))))) (q (q (q (q (q (q (q (w 0x124438e40378086 0x4b41f185a3003a 0x171c1bb846908ca 0x144254846f080a) (w 0x21ec45f8a791612 0x155c368883d100a 0x165449a8577121a 0x7604585791342)) (q (w 0xbec066829b0735 0x1e32028c01314ce 0x21ec075819d02b2 0x3c404a4079907a) (w 0x5c3cb87a30117 0x20a4436808a8123 0x22e00b80910fee 0x27c1e8847d0f4d))) (q (q (w 0x624025851f0116 0x155c38586d1003a 0x1e1c0ac8760803b 0x20dc43a80eb14e2) (w 0x5942d18079003a 0x1ec03a8051025a 0x5409e803d006e 0x15c2bb890d055e)) (q (w 0x5602180210b72 0x4a00ec3a50fa5 0xbf400940218526 0x12e1838012806f) (w 0x4a03cc3050025 0x84c009408b8416 0x14e02980128123 0x4a04ac1430025)))) (q (q (q (w 0x4fc009409f8282 0x2be17b80128143 0x4a058c2fb0025 0x22400940b381b6) (w 0x2e617f80128113 0x4a063c2970025 0xc2400940cb85ea 0x3d617c801281b7)) (q (w 0x4a07ec9f70025 0x334009410194be 0x4365ed8012819b 0x4a088c58f0025) (w 0x179c00940ef81de 0x4ce34e80128233 0x4a09ac4510025 0x349400940f981f2))) (q (q (w 0x4160828012826f 0x4a083c1070025 0x118c009410b8216 0x47608e80128273) (w 0x4a09dc3650025 0x940094125824a 0x49e0938012804b 0x4a042c0850025)) (q (w 0x4bc009413f94ce 0x1ae0358012825f 0x4a03fc07f0025 0x10c18f4013821e) (w 0x10e021804e821f 0x2f405f8b230ae5 0x8ec3e1404f81e2 0x20f40688796817b))))) (q (q (q (q (w 0x31409040bf9076 0x5140c382a68243 0x43e2bb80fb021e 0x1f443e980590f95) (w 0x4408787c50f7e 0x9a423781190322 0x4f42ab86d103e2 0x224207805f0406)) (q (w 0xcc402b801500ea 0x542074011802a 0x10ec07d801a80b3 0x216042813d0222) (w 0x4b405084b50179 0x15dc101890d010a 0x564292408580be 0x17c08881630cd2))) (q (q (w 0x21205ec577121a 0x4403a80590662 0x112008c01500ae 0x33043d787a70f22) (w 0x1d403d804106ea 0x4402b802b027a 0x44401e813c8023 0x541988010807b)) (q (w 0x2a5c43c40118b0e 0x257421d87d1117a 0x11a200ac05f0e52 0x64c1c380830792) (w 0x224029804b090a 0x37c1cc848c808b 0x20c65385010346 0xe6c1f780790326)))) (q (q (q (w 0x1ac022808900a6 0x20f45e6856c80af 0xdc00340599646 0x85c0118c7c80f3) (w 0x39c01780e900aa 0x684041812101c6 0x644022805700f2 0x1b1c00a83f707de)) (q (w 0xf8c2ab85810da2 0x44035813d0736 0x8e07a80530112 0xf8c09e83190029) (w 0x12c4011840f0832 0x22f200ac0f500a6 0x32c00a4023942a 0x2c405a811c802b))) (q (q (w 0x2ac40568106805f 0x2bc009813b079e 0x42c022c0c9005e 0x15600a801109f2) (w 0x334c0868373026d 0x1cc06e8067004a 0x84063811f0212 0x440358055005e)) (q (w 0x2d40774025802a 0x54012805100ab 0xff408040258022 0x29f4033819b00ba) (w 0x31c08f810900e6 0x54012802f0042 0x4200ac01100d6 0x1292010c16b020e)))))) (q (q (q (q (q (w 0x8403f400f801e 0x56008801502d6 0xcc402980450889 0x16aa010c0150022) (w 0xf242ae80d3073a 0x12c006808309fe 0x37a012c3310b4e 0x40c27e817b074e)) (q (w 0x940028b59194e 0x3341fd839b07e6 0x2d403583310b4e 0x4601080150022) (w 0x169c008812d0179 0x54010803d002a 0xe9441e40118002 0x1bc452d40159066))) (q (q (w 0x1a8a010c49100b6 0x36c006402599f2 0x14c501812e805f 0x1f2400e87ca807b) (w 0x20d400a8836803b 0x7600e87cc802b 0x20d441e8147106d 0x1dc50040459076)) (q (w 0x59400b85a28097 0x231200bc5810c7a 0x3b4025405780fa 0x1140c989dd0186) (w 0x2cc03a80370222 0x1ec0208504808b 0x414020c075027a 0x442d883fa8097)))) (q (q (q (w 0x19e082805d8112 0x224022803d00bd 0x4142c0863d0022 0xb740258067000a) (w 0x17201ec0b10022 0x22402985d900a6 0xf600882dd007a 0xbc06c80c5079d)) (q (w 0x4ec09f80130022 0x1374039402f807a 0x4ec09f800d045a 0x4401e802f024e) (w 0xbc06280d8805f 0x33409d80050136 0x1601e80110026 0x16002803d00a1))) (q (q (w 0x1600282dd0021 0x1d466e812500fd 0x4e02980050022 0x382017c0bf1059) (w 0x4fc084812b09ba 0x44002811b020a 0x4c02840058026 0x1600882dd000a)) (q (w 0x4e3e8822f1075 0x17c2c0863d0705 0x11607a8004807b 0x25404f8075008d) (w 0xdc067404b800a 0x11400280ef0096 0x146163806e8097 0xf422d80f30f7d))))) (q (q (q (q (w 0x16c43cf802d0132 0x18f4385805100c2 0x3bc12785810aae 0x4b4008809f012a) (w 0xb60258045000a 0x11401680550009 0xb60258041000b 0x5ac016810700fd)) (q (w 0x16cc00882dd000a 0x1600885a50022 0x16544778af304ad 0xedc5f982408023) (w 0x2dc59983bd00ee 0x33a2016c39f06ee 0xf62dd80491a22 0x20b4020cc030c39))) (q (q (w 0xb40c1803d1126 0x16042ca86b511de 0x104449402d8a0a 0xeea020c02b02e2) (w 0x13e40888041005a 0x9c401a802d8a0a 0x24403a81f1000a 0x11c03d808b0326)) (q (w 0x7c403a80110122 0x51c45f4035800a 0x24c02b861d116e 0x5400e80250ca2) (w 0x1d40f88005006a 0x133401e8c02806b 0x3f420d80d701ca 0xeec1c0803f07e6)))) (q (q (q (w 0x444282800509f2 0x44401680410076 0x1400882710012 0x22c00680cb0a0a) (w 0x1d401a807b03e2 0x2600280350272 0xd2c2fa8369022d 0x2aa42d3805f0a4a)) (q (w 0x443c9811102d6 0x7c4002808b0326 0x4d41fd40118012 0x143c1bb85a70272) (w 0x187445b88bf0a3e 0x1bf401286510126 0x4400a801d0b2a 0x140f880750012))) (q (q (w 0x1d427c861e8013 0x4e409d40118012 0x2600480050022 0x46266804302c9) (w 0x56438826d0be9 0x1de42a180eb0579 0x24c5798bed1552 0x15e449e861d004b)) (q (w 0x42016c005036a 0x6d40168189004a 0x18f43358507000a 0xb62bc893d0b02) (w 0x11f405180a5014d 0x224c3d3875d09c2 0xad403d8aa907ea 0x133411e824117f2))))))) (q (q (q (q (q (q (w 0x155c39285810c46 0x1201ac59511de 0x1cd428b403b855a 0xec01a81f1007b) (w 0x22f445f869b0b0a 0x142ab872f005a 0x86a016c4f90cd6 0x13842678561077a)) (q (w 0x4c43cb40358a0e 0xfc408980ff00f6 0xd405d87d907ea 0x155c39287d9036e) (w 0x59412088290176 0x2f3441d841f099a 0x23bc2c0863d107a 0xf40f888170b2a))) (q (q (w 0x20f45e685570e5e 0x1401688330a56 0x2425284f900ea 0x2aa404e87c2805b) (w 0xf40f8861d15e6 0x1f4c58b85570e5e 0xb43e487b9136e 0x13e43358075000a)) (q (w 0x79c008402d8012 0x165447785810c7a 0x9f416482b88023 0x6c425d8198806b) (w 0x7d42548cb107c2 0x4402780f703fa 0x23bc26681e70c3a 0xd44d085951206)))) (q (q (q (w 0xee2bc893d036a 0x17a411187e10bd9 0xa1c0d883d70672 0x21cc047886d0952) (w 0xd401d808d0126 0x268449e85951206 0xee00281b50af2 0x76c0fe83ed0ded)) (q (w 0x17cc30e804f01ee 0x134c2bc89a1099a 0xf62ca8903036a 0x200401188c50c5e) (w 0x8e00285490076 0x13c437886b907d5 0xfd433183ff06be 0x6b415a82b7126e))) (q (q (w 0xee2c285570e4a 0xf5c16681db07e9 0xec01a823f0482 0x13344ee804f01ee) (w 0x155c39285810c7a 0x268449e859511de 0x161445b889f0af2 0x8c45e88bf055a)) (q (w 0x1562011c549000a 0x171c0138527009a 0x1efa013c61d0672 0xa1c01383d7068a) (w 0x6c44da856f006a 0x1f2c3e98981036a 0x1f143e489b70fa2 0x165448180230f66))))) (q (q (q (q (w 0x142bc89a1127a 0x12741ca8ac68047 0x7c2e5403597ca 0x5940318035036e) (w 0x1cbc2c0863d099a 0x1c942ca89030646 0x2f3441a88170aae 0x16441e8b231076)) (q (w 0x1f6441788330f72 0xb42bc89a10046 0x7e03a8009000a 0x28bc4f2851d0acd) (w 0x7c40c9806509fe 0x9e424780b10dea 0x12d45ff82bf0182 0x15242d3805f01f6))) (q (q (w 0x160431e81b50b72 0x240c47785570e5e 0x8e2bc893d0b2a 0x24f40da826d057d) (w 0x21ea016c0050af2 0x141c00880930046 0x54016818b000a 0x7c3358075000a)) (q (w 0x1efa00ac4f90012 0x146c1de8377076e 0x187412781f10ca6 0x16fa011c7c90be6) (w 0xef460185cd0032 0x2bcc3df826f0ca6 0x1ad401187c50f66 0x2400f80150b02)))) (q (q (q (w 0x68a00cc00509f2 0xf6410e80b10a26 0x9bc329855d077a 0x6415f827915e6) (w 0x15e435a893d0046 0x2c5c0da84ff0b02 0x1433580150f92 0x2400f807509f2)) (q (w 0x44254803c802b 0x462ca88ef03ce 0xa8458383d7004d 0x168c15e82bf0182) (w 0x32c42e583570042 0x21ec43687e10952 0x234049808710e6 0x16e42a481b50022))) (q (q (w 0x15e449e85951206 0x27744de4011800a 0x442c0863d0b72 0x460028011055a) (w 0x18740ed81f50071 0x2a432040198be6 0x443e48981136a 0x1400a85951206)) (q (w 0x46004801f00ea 0x28bc2ee851d0b05 0x15245478c7505ca 0x1cbc03880b9107a) (w 0x1d400f80110aae 0x285c2f940118012 0x338200ac2c502d6 0x2e418e827704e6)))))) (q (q (q (q (q (w 0xaf416280150102 0xac07d816b036a 0x142bc893d00d2 0x22f4162847a802b) (w 0x1b42cd831d0f06 0x2e445f869b04e6 0x155c392801500ea 0x44034816b0012)) (q (w 0x2c5c2cd800e802b 0x3e0b584f90cd6 0x3c3e586010f7d 0x1a401580150f92) (w 0xdc00480050022 0x3e1ab805a8013 0x1f24008c09710e1 0x56004812d000a))) (q (q (w 0x9200fc14d0f71 0xdc33581b504da 0x168c2bc893d09f2 0x542c0863d02ca) (w 0x20a4004812d000a 0x14004812d012e 0x2e45f640158222 0x1b544be40218f26)) (q (w 0x8432c88790be2 0x1f840c183ed0d42 0x6d416087550ef2 0x12d407580f110e2) (w 0x1c9400b8097006e 0x168c2ca89030aae 0x18f40b280870df6 0x2409680150b02)))) (q (q (q (w 0x4b404b8829000a 0x5608880050012 0x4609680110009 0x172a00ac0750029) (w 0x21cc3f08cb1001e 0x16544818011036a 0x59404385a3012e 0x4b400a85810c7a)) (q (w 0xf5a007c0050012 0x16140d8856f050e 0x26843fd861d0032 0x6d42e583570af2) (w 0x462ca89031962 0x153c3e184810941 0xd5c2c089330be6 0x7d40cc81b50b96))) (q (q (w 0x26043fd87c5003a 0x1ecc2bc89a10fa6 0x1f2c65887cd09ce 0x1f2400a85951206) (w 0x1e3a00bc005001e 0xebc3e1807b08fa 0x1f143d985490022 0x140da85cb068a)) (q (w 0x1f3409180168023 0x165437e87bf0022 0x1f2c2e587d31302 0x3c3e481b5002a) (w 0x4b400f8075000a 0xc2007c0050012 0xcd2008c4cd01f6 0x3a00ac7c3175e))))) (q (q (q (q (w 0x169400740118022 0x66068886a802f 0x17a008c0110221 0x24cc2d8879d0032) (w 0x21ec007858100f6 0x24c00b887900ea 0x1f0a008c011000a 0x16c43c787c101a2)) (q (w 0x24cc00b87d100f6 0x3c00887d30b02 0xdc010401180ea 0x169403d80be802f) (w 0x17c2c08933105a 0x1d4008800f0b62 0x267c4a786ea801f 0x3e000800e8023))) (q (q (w 0x226c43580d516c9 0x665c4850502e2 0xac07d807500f6 0x1cbc2c0863d0b4a) (w 0x1400780690aae 0x7e05c84b2803b 0x71c13b8aa91432 0x8603d816b0296)) (q (w 0x6200ec01d001e 0x18f43978093002e 0x52c2c085570a7a 0x1d403480fb02d6) (w 0x4b4002802b0142 0x84007801d0012 0x260888001001e 0x24207400f8662)))) (q (q (q (w 0x6600482dc802f 0x1dcc419857b1059 0x248a00ec8171052 0x1f243e887c30156) (w 0x1400d876b0152 0x6c00e87b88037 0x17c292800f16c2 0x640008005002e)) (q (w 0x6c03d852c8037 0x2e01b800a8037 0x4e00984b50029 0x7bc094836f0a05) (w 0x6c00281150052 0x33c459940158002 0x85c0038271002a 0x6c0c180030066))) (q (q (w 0x3400580468007 0x2e401b80031552 0x3ec00840078036 0x640078006801b) (w 0x34548400780ea 0x4440998bed0d36 0x1b405c82df0a8a 0x640028007123e)) (q (w 0x17c007801b0306 0x7a003c001002e 0x3600d8aa9006e 0x1ec00640118142) (w 0x2aa40054007800e 0xdc05c800301f2 0x24cc009812d0007 0x142c082030c7a))))))))) (q (q (w 0x6c007840f00be 0x400380090032 0x3c00180048017 0x1c00480190036) (w 0x19f2001c00b0022 0xc03680b904ee 0x6c0c18007001e 0x1f0a001c01900ea)) (q (w 0x18f4017848b13ba 0x155c2c086d100f6 0x17c002800315e6 0x1d4004800f081e) (w 0x1ec0a540018002 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h79 h94 h95 h96 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569746 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨⟨Z308,Z4117,Z308,Z308⟩,Z1245,(R u109 Z2361 109),Z3586⟩,⟨Z541,(R u96 (R u94 Z1529 94) 96),Z2692,Z3810⟩,⟨(R u96 Z817 96),(R u109 Z1886 109),(R Z2963 u125 125),Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z2172,Z3385⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R u18 Z1290 18),Z2458,Z3651⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2756,Z3849⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3017,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z187,(R Z4053 u103 103),Z187,Z187⟩,(R (R Z1155 u31 31) u55 55),Z2233,Z3488⟩,⟨⟨(R u1 Z423 1),Z4158,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u123 Z1387 123),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨(R u109 Z663 109),Z1763,Z2794,Z3885⟩,⟨Z949,Z2014,Z3085,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4093,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,(R u109 Z2307 109),Z3540⟩,⟨Z498,(R u96 Z1433 96),Z2647,Z3773⟩,⟨Z735,(R u34 Z1815 34),(R (R Z2910 u119 119) u128 128),Z3914⟩,⟨(R u82 Z998 82),(R (R Z2062 u103 103) u112 112),Z3194,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R u34 Z2134 34),Z3319⟩,⟨⟨Z315,Z4121,Z315,Z315⟩,Z1254,(R u109 Z2365 109),Z3594⟩,⟨(R Z559 u79 79),(R u94 Z1535 94),Z2707,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2969,Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4038 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2193 u59 59),Z3424⟩,⟨⟨Z375,Z4146,Z375,Z375⟩,(R u94 (R u82 Z1319 82) 94),Z2499,Z3665⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z2763,Z3861⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,(R u127 (R u123 Z3051 123) 127),Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),Z2241,Z3496⟩,⟨⟨(R u65 Z440 65),Z4162,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1398,Z2594,Z3724⟩,⟨Z678,Z1768,Z2859,(R Z3897 u79 79)⟩,⟨Z962,Z2021,Z3089,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4103 u103 103),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1218,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3547⟩,⟨Z517,Z1447,Z2655,Z3787⟩,⟨(R Z750 u31 31),(R u98 Z1836 98),Z2922,Z3918⟩,⟨(R u82 Z1009 82),Z2080,(R (R Z3201 u30 30) u61 61),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z1065,(R u98 Z2151 98),Z3327⟩,⟨⟨Z319,(R Z4134 u112 112),Z319,Z319⟩,Z1267,(R u63 Z2399 63),Z3620⟩,⟨Z571,(R u96 (R u94 Z1541 94) 96),(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2978,Z3941⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,(R u94 (R u82 Z1120 82) 94),(R Z2218 u111 111),Z3454⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1341,(R Z2537 u97 97),Z3683⟩,⟨Z620,(R u98 Z1739 98),Z2776,Z3874⟩,⟨Z926,Z1971,(R u127 (R u123 Z3061 123) 127),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,Z2257,Z3517⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1410,(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨(R u94 Z705 94),Z1799,(R Z2880 u55 55),Z3902⟩,⟨(R u18 Z971 18),Z2028,(R Z3094 u59 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z288,(R Z4108 u103 103),Z288,Z288⟩,(R u96 Z1225 96),Z2341,Z3572⟩,⟨Z524,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2670,Z3793⟩,⟨Z781,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z3922⟩,⟨Z1023,(R u109 Z2096 109),(R u94 Z3222 94),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1072,(R u98 Z2160 98),Z3337⟩,⟨⟨Z332,(R Z4138 u112 112),Z332,Z332⟩,Z1282,Z2448,Z3637⟩,⟨Z593,(R u96 (R u94 Z1644 94) 96),(R (R Z2750 u119 119) u125 125),Z3840⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2997,Z3945⟩⟩,⟨⟨⟨Z176,Z4047,Z176,Z176⟩,Z1141,Z2228,Z3463⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R Z643 u45 45),Z1746,Z2782,Z3881⟩,⟨Z937,(R Z1983 u55 55),Z3071,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1208 u32 32),Z2269,Z3525⟩,⟨Z459,(R u96 Z1425 96),Z2624,Z3763⟩,⟨Z719,(R u34 Z1810 34),Z2898,(R Z3909 u112 112)⟩,⟨(R u18 Z981 18),Z2056,(R u123 Z3106 123),Z3983⟩⟩,⟨⟨⟨Z302,(R Z4112 u103 103),Z302,Z302⟩,Z1235,Z2345,Z3579⟩,⟨Z530,(R u94 Z1481 94),Z2680,Z3803⟩,⟨Z790,Z1855,(R u123 Z2952 123),(R Z3928 u103 103)⟩,⟨Z1037,(R u109 Z2109 109),(R u63 Z3265 63),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨⟨Z309,Z4118,Z309,Z309⟩,Z1247,(R u109 Z2362 109),Z3587⟩,⟨Z542,(R u96 (R u94 Z1530 94) 96),Z2694,Z3813⟩,⟨(R u96 Z820 96),(R u109 Z1887 109),Z2965,Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z2179,Z3397⟩,⟨⟨Z369,Z4143,Z369,Z369⟩,(R u18 Z1297 18),Z2459,Z3654⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2757,Z3854⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u127 (R u123 Z3045 123) 127),Z3953⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1167,Z2235,Z3489⟩,⟨⟨(R u1 Z424 1),Z4159,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R u109 Z664 109),Z1764,Z2802,Z3886⟩,⟨Z950,Z2016,Z3086,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,(R u109 Z2309 109),Z3542⟩,⟨(R Z510 u66 66),(R u96 Z1437 96),Z2652,Z3774⟩,⟨(R Z747 u31 31),Z1824,Z2912,Z3915⟩,⟨(R u82 Z1000 82),Z2064,(R Z3198 u61 61),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R u34 Z2135 34),Z3321⟩,⟨⟨Z316,Z4122,Z316,Z316⟩,Z1256,(R u63 Z2388 63),Z3595⟩,⟨(R Z560 u79 79),(R u96 (R u94 Z1538 94) 96),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2971,Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),(R Z2195 u59 59),Z3434⟩,⟨⟨Z378,Z4147,Z378,Z378⟩,(R u94 (R u82 Z1325 82) 94),Z2511,Z3670⟩,⟨Z617,(R u98 Z1735 98),Z2767,Z3866⟩,⟨Z917,Z1959,(R u127 (R u123 Z3055 123) 127),Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),Z2242,Z3500⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,Z2597,Z3745⟩,⟨(R Z695 u30 30),Z1769,Z2871,Z3899⟩,⟨Z967,Z2025,Z3090,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z275,(R (R Z4105 u103 103) u112 112),Z275,Z275⟩,(R u96 Z1222 96),(R (R u109 Z2327 109) u125 125),Z3559⟩,⟨Z518,Z1464,Z2656,Z3789⟩,⟨Z777,(R u98 Z1837 98),Z2932,(R Z3919 u79 79)⟩,⟨(R u82 Z1011 82),(R Z2086 u45 45),(R Z3203 u30 30),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4025 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1069,(R u98 Z2152 98),Z3328⟩,⟨⟨Z320,(R Z4135 u112 112),Z320,Z320⟩,Z1268,(R u63 Z2401 63),Z3632⟩,⟨Z575,(R u96 (R u94 Z1542 94) 96),Z2736,Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2990,Z3942⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1129,Z2223,Z3458⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,Z1344,(R Z2538 u97 97),Z3684⟩,⟨Z621,(R u98 Z1740 98),Z2778,Z3875⟩,⟨Z934,(R Z1979 u55 55),(R u127 (R u123 Z3062 123) 127),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,Z2258,Z3521⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1414,(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨(R u94 Z714 94),(R u34 Z1800 34),(R Z2881 u55 55),Z3904⟩,⟨(R u18 Z972 18),Z2029,(R Z3096 u59 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4109 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1226 96),Z2342,Z3574⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),Z2673,Z3794⟩,⟨Z782,(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),Z3923⟩,⟨Z1025,(R u109 Z2097 109),(R u94 Z3223 94),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1074,(R u98 Z2161 98),Z3339⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4139 u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1285,Z2450,Z3639⟩,⟨Z594,(R u96 (R u94 Z1646 94) 96),(R (R Z2752 u119 119) u125 125),Z3841⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3003,Z3947⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),Z2229,Z3464⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨(R u109 Z651 109),Z1751,Z2783,Z3882⟩,⟨Z938,(R Z1984 u55 55),Z3082,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4085 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1210 96),(R Z2270 u112 112),Z3536⟩,⟨(R Z483 u2 2),(R u96 Z1426 96),(R u123 Z2629 123),Z3764⟩,⟨Z725,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3911⟩,⟨(R u18 Z983 18),(R (R Z2058 u103 103) u112 112),Z3111,Z3984⟩⟩,⟨⟨⟨Z303,(R Z4113 u103 103),Z303,Z303⟩,Z1236,Z2348,Z3581⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),Z2683,Z3805⟩,⟨Z792,Z1868,(R u123 Z2953 123),Z3929⟩,⟨Z1038,(R Z2114 u97 97),(R u63 Z3266 63),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u34 Z2128 34),Z3317⟩,⟨⟨Z310,Z4119,Z310,Z310⟩,Z1248,(R u109 Z2363 109),Z3591⟩,⟨Z546,(R u94 Z1532 94),Z2697,Z3816⟩,⟨(R (R Z825 u79 79) u112 112),(R u109 Z1898 109),Z2966,Z3935⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1095 18),Z2185,Z3412⟩,⟨⟨Z372,Z4144,Z372,Z372⟩,(R u18 Z1303 18),Z2460,Z3661⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2761,Z3858⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u127 (R u123 Z3049 123) 127),Z3954⟩⟩,⟨⟨⟨Z194,(R Z4056 u112 112),Z194,Z194⟩,(R Z1176 u95 95),Z2236,Z3491⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨Z671,Z1765,Z2804,Z3895⟩,⟨Z960,Z2019,Z3087,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z244,Z4097,Z244,Z244⟩,(R u96 Z1216 96),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3543⟩,⟨Z512,(R u96 Z1438 96),Z2653,Z3784⟩,⟨(R Z748 u31 31),(R u98 Z1826 98),Z2920,Z3916⟩,⟨(R u82 Z1007 82),Z2067,(R (R Z3199 u30 30) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u98 Z2145 98),Z3323⟩,⟨⟨Z317,Z4123,Z317,Z317⟩,Z1259,(R u63 Z2390 63),Z3596⟩,⟨(R Z564 u79 79),(R u96 (R u94 Z1539 94) 96),(R (R Z2722 u55 55) u61 61),Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2972,Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4041 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1113 82) 94),(R Z2196 u59 59),Z3437⟩,⟨⟨Z388,Z4148,Z388,Z388⟩,(R u94 (R u82 Z1331 82) 94),Z2512,Z3680⟩,⟨Z618,(R u98 Z1736 98),Z2768,Z3868⟩,⟨Z922,Z1962,(R u127 (R u123 Z3056 123) 127),Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),Z2252,Z3503⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,Z2598,Z3749⟩,⟨(R Z697 u30 30),Z1770,Z2872,Z3900⟩,⟨Z969,Z2026,(R Z3092 u59 59),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z282,(R Z4106 u103 103),Z282,Z282⟩,(R u96 Z1223 96),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3560⟩,⟨Z519,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2664,Z3791⟩,⟨Z778,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z3920⟩,⟨(R u82 Z1012 82),(R Z2089 u45 45),Z3220,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1070,(R u98 Z2154 98),Z3333⟩,⟨⟨Z323,(R Z4136 u112 112),Z323,Z323⟩,Z1274,(R u63 Z2402 63),Z3633⟩,⟨Z588,(R u94 Z1551 94),(R (R Z2747 u119 119) u125 125),Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z2991,Z3943⟩⟩,⟨⟨⟨Z173,Z4045,Z173,Z173⟩,Z1130,Z2224,Z3460⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,Z1349,(R Z2539 u97 97),Z3686⟩,⟨Z630,(R u98 Z1742 98),Z2779,Z3876⟩,⟨Z935,Z1980,(R u127 (R u123 Z3063 123) 127),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1189,Z2259,Z3522⟩,⟨(R u65 Z452 65),(R Z1415 u32 32),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R u94 Z716 94),(R u34 Z1801 34),(R Z2883 u55 55),(R Z3906 u103 103)⟩,⟨(R u18 Z973 18),Z2031,(R u123 Z3099 123),Z3981⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4110 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2343,Z3575⟩,⟨Z528,(R u94 Z1478 94),Z2678,Z3799⟩,⟨Z784,Z1850,(R u123 Z2940 123),Z3924⟩,⟨Z1027,(R u109 Z2102 109),(R (R Z3224 u125 125) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u98 Z2163 98),Z3341⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4140 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1286,Z2453,Z3641⟩,⟨Z595,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2753,Z3842⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3004,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z185,Z4049,Z185,Z185⟩,(R (R Z1153 u31 31) u55 55),Z2230,Z3465⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨(R u109 Z653 109),Z1752,Z2787,Z3883⟩,⟨Z940,Z2011,Z3083,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R Z2271 u112 112),Z3538⟩,⟨Z486,(R u96 Z1427 96),(R u123 Z2635 123),Z3765⟩,⟨Z726,(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z3912⟩,⟨(R u18 Z985 18),(R (R Z2059 u103 103) u112 112),(R Z3123 u128 128),Z3985⟩⟩,⟨⟨⟨Z305,(R Z4115 u112 112),Z305,Z305⟩,Z1239,Z2349,Z3582⟩,⟨Z532,(R u96 (R u94 Z1527 94) 96),Z2690,Z3806⟩,⟨Z795,(R Z1874 u45 45),(R u123 Z2954 123),(R Z3931 u112 112)⟩,⟨Z1039,Z2117,(R u63 Z3267 63),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u34 Z2131 34),Z3318⟩,⟨⟨Z314,Z4120,Z314,Z314⟩,Z1251,(R u109 Z2364 109),Z3593⟩,⟨Z547,(R u94 Z1533 94),Z2700,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u97 97) u103 103),Z2968,Z3936⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R Z2191 u59 59),Z3420⟩,⟨⟨Z374,Z4145,Z374,Z374⟩,(R Z1311 u30 30),Z2488,Z3663⟩,⟨Z615,(R u34 Z1719 34),Z2762,Z3860⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127),Z3955⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4057,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1177 u95 95) u119 119),Z2240,Z3495⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨Z675,Z1766,Z2805,Z3896⟩,⟨Z961,Z2020,Z3088,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z261,Z4099,Z261,Z261⟩,(R u96 Z1217 96),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3545⟩,⟨Z513,(R u96 Z1439 96),Z2654,Z3786⟩,⟨(R Z749 u31 31),(R u98 Z1828 98),Z2921,Z3917⟩,⟨(R u82 Z1008 82),Z2074,(R (R Z3200 u30 30) u61 61),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4022 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,(R u98 Z2148 98),Z3325⟩,⟨⟨Z318,(R Z4133 u112 112),Z318,Z318⟩,Z1260,(R u63 Z2392 63),Z3613⟩,⟨Z565,(R u96 (R u94 Z1540 94) 96),(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2977,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2211,Z3445⟩,⟨⟨Z389,Z4149,Z389,Z389⟩,(R u94 (R u82 Z1332 82) 94),Z2513,Z3682⟩,⟨Z619,(R u98 Z1737 98),Z2773,Z3873⟩,⟨Z924,Z1965,(R u127 (R u123 Z3057 123) 127),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2253,Z3505⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2604,Z3756⟩,⟨(R u94 Z703 94),Z1780,Z2878,Z3901⟩,⟨Z970,Z2027,(R Z3093 u59 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4107 u103 103),Z287,Z287⟩,Z1224,Z2329,Z3566⟩,⟨Z522,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2665,Z3792⟩,⟨Z779,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z3921⟩,⟨Z1021,(R u109 Z2091 109),(R u94 Z3221 94),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1071,(R u98 Z2157 98),Z3335⟩,⟨⟨Z329,(R Z4137 u112 112),Z329,Z329⟩,Z1280,Z2446,Z3635⟩,⟨Z590,(R u96 (R u94 Z1643 94) 96),(R (R Z2748 u119 119) u125 125),Z3839⟩,⟨(R u18 Z894 18),(R u34 Z1924 34),Z2992,Z3944⟩⟩,⟨⟨⟨Z175,Z4046,Z175,Z175⟩,Z1135,Z2226,Z3462⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,Z1355,Z2541,Z3688⟩,⟨Z632,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2781,Z3880⟩,⟨Z936,(R Z1982 u55 55),(R u123 Z3068 123),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4079 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1192,Z2265,Z3524⟩,⟨Z455,(R Z1420 u32 32),(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R u94 Z717 94),(R u34 Z1802 34),(R Z2884 u55 55),Z3907⟩,⟨(R u18 Z974 18),Z2053,(R u123 Z3105 123),Z3982⟩⟩,⟨⟨⟨Z300,(R Z4111 u103 103),Z300,Z300⟩,(R u96 Z1228 96),Z2344,Z3578⟩,⟨Z529,(R u94 Z1479 94),Z2679,Z3800⟩,⟨Z786,Z1852,(R u123 Z2941 123),Z3926⟩,⟨Z1032,(R u109 Z2103 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2170,Z3375⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4141,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1288,Z2456,Z3644⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),Z2755,Z3848⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3015,Z3950⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),Z2231,Z3467⟩,⟨⟨(R u1 Z421 1),Z4157,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u109 Z654 109),Z1753,Z2793,Z3884⟩,⟨Z948,Z2013,Z3084,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4091,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1213 96),(R Z2275 u112 112),Z3539⟩,⟨Z497,(R u96 Z1432 96),(R Z2643 u119 119),Z3771⟩,⟨Z729,(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z3913⟩,⟨(R u82 Z997 82),(R (R Z2061 u103 103) u112 112),Z3177,Z3986⟩⟩,⟨⟨⟨Z307,Z4116,Z307,Z307⟩,Z1242,(R Z2354 u45 45),Z3585⟩,⟨Z536,(R u96 (R u94 Z1528 94) 96),Z2691,Z3809⟩,⟨(R u96 Z815 96),(R Z1877 u45 45),Z2958,Z3932⟩,⟨Z1043,(R u34 Z2119 34),(R u63 Z3269 63),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
