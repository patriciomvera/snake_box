import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 8265082710607389065360) (lf 3350935)) (node (lf 113810124955783) (lf 16443220149) (lf 53332555702301) (lf 3359091)) (node (lf 32437673615371) (lf 12953559197) (lf 136904835915945) (lf 16107405340)) (node (lf 123705863938201) (lf 50033081294923) (lf 66528306077785) (lf 16107618358))) (node (node (lf 10134610055) (lf 11879702695) (lf 119860996235410) (lf 3408207)) (node (lf 5570224147) (lf 66524279136297) (lf 53332555735073) (lf 3383707)) (node (lf 1286173) (lf 35738222010417) (lf 129758144315562) (lf 16107421726)) (node (lf 1466531) (lf 1053955576194228362) (lf 1933500) (lf 126456722931776))) (node (node (lf 2885902347) (lf 106114751766673) (lf 1540282755513466950) (lf 3440987)) (node (lf 17044108140563) (lf 136902151184537) (lf 128658297348258) (lf 123154966773776)) (node (lf 10551960966121102983182) (lf 1679561) (lf 132506990739664) (lf 15435874339)) (node (lf 127005875314855) (lf 43435743043599) (lf 3514795) (lf 14630559834))) (node (node (lf 17043571204107) (lf 63225878437907) (lf 51133398278219) (lf 3457383)) (node (lf 101715094462613) (lf 12550824107) (lf 128108608413863) (lf 128653061865496)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 134156727763122) (lf 15033811040)) (node (lf 15637749927) (lf 123709085573325) (lf 3326245) (lf 128658296356966)))) (node (node (node (lf 1204363) (lf 4094042157) (lf 6107603027) (lf 3522881)) (node (lf 79724190736521) (lf 31339772698647) (lf 794719) (lf 3178869)) (node (lf 50031738707979) (lf 1581243) (lf 1080992019110232232) (lf 10940039198)) (node (lf 106113677861009) (lf 58829174300683) (lf 13872528070710125068344) (lf 113262180548666))) (node (node (lf 13355901063) (lf 11745419407) (lf 5973385299) (lf 3539279)) (node (lf 14161191059) (lf 66524816023593) (lf 106390194929471083827036192) (lf 3506559)) (node (lf 103914386137229) (lf 11806492703664302850080) (lf 16175177963) (lf 1425571)) (node (lf 1482915) (lf 7315497035) (lf 8658034785) (lf 136352327729216))) (node (node (lf 13624254603) (lf 132504104607913) (lf 1540282755110715414) (lf 3244381)) (node (lf 3691192343) (lf 33539064487979) (lf 860261) (lf 16107307024)) (node (lf 10805829775) (lf 1630279) (lf 1990771) (lf 1966115)) (node (lf 8486322021408760414342) (lf 12322848423038629232654) (lf 3244315) (lf 133055537627226))) (node (node (lf 43432789794823) (lf 3825639475) (lf 12765570287955624935450) (lf 3211625)) (node (lf 720660063086346376) (lf 35738222026797) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 35736342732817) (lf 5973286983) (lf 66528306159669) (lf 1966254)) (node (lf 15637881001) (lf 132505178595529) (lf 3309863) (lf 133056611369066)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 6107586579) (lf 3227973)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 6376087631) (lf 3252619)) (node (lf 120407194837147) (lf 1532087) (lf 1630362445917470794) (lf 105563719991326)) (node (lf 7084274890716363292816) (lf 129206509478091) (lf 136905574121656) (lf 126456320278586))) (node (node (lf 110511187370119) (lf 35737416572945) (lf 7852499029) (lf 3277139)) (node (lf 14161240211) (lf 101717107875993) (lf 15101198496) (lf 86871082516496)) (node (lf 846764701413228684) (lf 581699) (lf 15906726061) (lf 12483584058)) (node (lf 98967590600866) (lf 14027432139) (lf 3187075) (lf 123159127523406))) (node (node (lf 11476885643) (lf 8855301943827363070096) (lf 6510288969) (lf 3440993)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 57731273482311) (lf 86871619387416)) (node (lf 18144022470681) (lf 5302181895) (lf 1666395641519816786) (lf 16643981347)) (node (lf 2751782921) (lf 114363102478478) (lf 3473695) (lf 128657893703776))) (node (node (lf 113809185431691) (lf 7852204085) (lf 14698561690) (lf 3342697)) (node (lf 828750302635262088) (lf 11658617006051033448476) (lf 66527500755017) (lf 102265050841116)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 136905641320661) (lf 105565330604086)) (node (lf 58827831861259) (lf 132505178595473) (lf 3359031) (lf 136355683172466)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 133605361361107) (lf 3162439)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 6375989279) (lf 3187075)) (node (lf 120407194820747) (lf 1499295) (lf 130307900334283) (lf 123155906297886)) (node (lf 417827) (lf 120410416439435) (lf 16443613373) (lf 136351925076026))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 134154714497172) (lf 3424599)) (node (lf 99516339658901) (lf 136902151184565) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 18144022454295) (lf 630857) (lf 1080994218401956012) (lf 13825761358)) (node (lf 10846928731713944436742) (lf 1695823) (lf 3326211) (lf 16107814990))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 8120901657) (lf 3162467)) (node (lf 87421443301511) (lf 12685107379) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 18144022437905) (lf 127007486189767) (lf 134706483716307) (lf 12886327360)) (node (lf 7046897705) (lf 53331750412365) (lf 3195173) (lf 15704342629))) (node (node (lf 113810124972175) (lf 16443154611) (lf 53332555817045) (lf 3244397)) (node (lf 50029725442067) (lf 106115557138589) (lf 136905372803303) (lf 123155772080156)) (node (lf 123705863954577) (lf 15638077641) (lf 16712114357) (lf 123157516910646)) (node (lf 129204361715851) (lf 132506252353737) (lf 3391803) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 8855378520966094717072) (lf 3375425)) (node (lf 113811198697607) (lf 1499191) (lf 12839352759550854397980) (lf 3391859)) (node (lf 50029859659787) (lf 12685058205) (lf 136905372803273) (lf 133051376877596)) (node (lf 106113677893777) (lf 58829979623499) (lf 66528305946681) (lf 133053121708086))) (node (node (lf 11208351879) (lf 11879702671) (lf 133055135768722) (lf 3440975)) (node (lf 3422773267) (lf 66524279136281) (lf 106390194929471084095537232) (lf 3408255)) (node (lf 103914654638235) (lf 35738222010401) (lf 129207784521898) (lf 133051511095326)) (node (lf 1859747) (lf 1053962173263995018) (lf 16376496316) (lf 128655746220096))) (node (node (lf 5033385995) (lf 132504104607917) (lf 12617996333166321254422) (lf 3490139)) (node (lf 17044108140551) (lf 136901614182553) (lf 133056343859362) (lf 9664503824)) (node (lf 10551960966121102950414) (lf 1745097) (lf 132506990739632) (lf 15436374118)) (node (lf 127005338427527) (lf 12322848423588720623686) (lf 3547567) (lf 126458467762266))) (node (node (lf 17043571204103) (lf 133602810945683) (lf 51133398278171) (lf 3506535)) (node (lf 101715631349911) (lf 12550758555) (lf 127008828350631) (lf 16107372568)) (node (lf 53330676293663) (lf 126457260597382) (lf 133605831098546) (lf 1425509)) (node (lf 12416589993) (lf 132505178595533) (lf 3162407) (lf 16108011622)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 7718215763) (lf 3547567)) (node (lf 114908697059469) (lf 1396146674501828646) (lf 6510338127) (lf 3277173)) (node (lf 85232590957988797898440714) (lf 1581239) (lf 1117020816129196200) (lf 11678236702)) (node (lf 123705863905425) (lf 58829979607051) (lf 13872528070709319761976) (lf 119859250413626))) (node (node (lf 13356032135) (lf 792729753094504590) (lf 6241820755) (lf 3178833)) (node (lf 10403111059) (lf 66524816023577) (lf 1843408) (lf 3539327)) (node (lf 6936696433977169445004) (lf 12953559201) (lf 132507057873101) (lf 12214255651)) (node (lf 1417385) (lf 6241787981) (lf 8658034753) (lf 1966147))) (node (node (lf 10403045515) (lf 132503030800529) (lf 6510288981) (lf 3342685)) (node (lf 30238650327059) (lf 33539064487963) (lf 893029) (lf 133050571571216)) (node (lf 10671579279) (lf 5302198343) (lf 64329148555347) (lf 1966243)) (node (lf 1384489) (lf 114912858300615) (lf 3359007) (lf 136354072559706))) (node (node (lf 9961593089371192508422) (lf 4094074931) (lf 12765570287405265141786) (lf 3228009)) (node (lf 828750302635278484) (lf 35738222026781) (lf 127558852591782) (lf 10469269532)) (node (lf 53328528777233) (lf 7047028807) (lf 13724904574675183108148) (lf 16241770610)) (node (lf 15637749897) (lf 114912858284177) (lf 3244331) (lf 136355146301546)))) (node (node (node (lf 1006706695) (lf 15906218155) (lf 7718199315) (lf 3260741)) (node (lf 7674566190327676371080) (lf 12416639143) (lf 6376087583) (lf 3375481)) (node (lf 120407060603027) (lf 1532079) (lf 1630362445917470762) (lf 10603749406)) (node (lf 8265006124671624773776) (lf 129207314784459) (lf 16712106168) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 1369121227708629008) (lf 16443416787) (lf 3342675)) (node (lf 14161436819) (lf 136901614297257) (lf 15101198496) (lf 10939924496)) (node (lf 846763051944411276) (lf 614467) (lf 16175177933) (lf 12885426211)) (node (lf 1368103) (lf 15906480331) (lf 3195139) (lf 13825253454))) (node (node (lf 13624369291) (lf 1466419) (lf 8120967257) (lf 3490145)) (node (lf 2080563207) (lf 1414163272303001626) (lf 57731273252903) (lf 11678187544)) (node (lf 18144022470673) (lf 56630151012359) (lf 1666395641519816754) (lf 16644333688)) (node (lf 7046766631) (lf 114363102445710) (lf 3490079) (lf 16107962464))) (node (node (lf 87420906365063) (lf 12416622771) (lf 14698496154) (lf 3391851)) (node (lf 1269787) (lf 12685107381) (lf 66527500754985) (lf 105563585773596)) (node (lf 123705863954589) (lf 14027399367) (lf 16443662549) (lf 12214362166)) (node (lf 10994520700901422022666) (lf 132506252353741) (lf 3424567) (lf 10994520700901422022666)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 120410819158163) (lf 3342663)) (node (lf 1204243) (lf 35737953558569) (lf 1843297) (lf 3219847)) (node (lf 120409073868947) (lf 1433759) (lf 130307900137643) (lf 10604027934)) (node (lf 811043) (lf 129206509461643) (lf 1999084) (lf 113262583201856))) (node (node (lf 1812062219) (lf 132503030849705) (lf 5973368903) (lf 3490135)) (node (lf 117108525703317) (lf 136901614280857) (lf 106994141352965631956762658) (lf 105562780467216)) (node (lf 18144022421519) (lf 696393) (lf 132507057856721) (lf 14630469667)) (node (lf 10847144904496058220550) (lf 44535523139655) (lf 3350935) (lf 133054732320846))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 66526963769429) (lf 3309923)) (node (lf 819742003801809042) (lf 12685107371) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 35736342749209) (lf 113812943986823) (lf 133605898215603) (lf 1425475)) (node (lf 11879653543) (lf 53331750412361) (lf 3227941) (lf 1966181))) (node (node (lf 113811198713999) (lf 12685090997) (lf 53332555817037) (lf 3342701)) (node (lf 50031738724379) (lf 12953559221) (lf 132506789404873) (lf 10469810204)) (node (lf 123708011454623) (lf 15638012041) (lf 16443416757) (lf 12214640694)) (node (lf 6862972516324592599178) (lf 123709085524113) (lf 3506491) (lf 6862972516324592599178))))) (node (node (node (node (lf 1204359) (lf 4094009387) (lf 8855446076609772716176) (lf 3440961)) (node (lf 113811198828687) (lf 31339772796967) (lf 12839366271999003951132) (lf 3424627)) (node (lf 50031738740763) (lf 12684992669) (lf 136905372803241) (lf 136349911810076)) (node (lf 123705863938193) (lf 58829979639883) (lf 13872528070710125199448) (lf 136351656640566))) (node (node (lf 13355835527) (lf 11745452199) (lf 133055538421906) (lf 3457359)) (node (lf 5570256915) (lf 35737953542169) (lf 106390194929471084095537184) (lf 3441023)) (node (lf 86322065875085) (lf 11806492703664571351072) (lf 1941613) (lf 136350046027806)) (node (lf 434217) (lf 5436448843) (lf 1056863) (lf 16107700288))) (node (node (lf 5033517067) (lf 132503030833297) (lf 1540282755513466902) (lf 3539291)) (node (lf 30238650343447) (lf 7084382990303170461848) (lf 133056612294818) (lf 126453501706256)) (node (lf 10551960965571011592206) (lf 1745101) (lf 132506990543024) (lf 15704342563)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 3383707) (lf 128657491050586))) (node (node (lf 43432789811215) (lf 6863008549520194945170) (lf 12765570287955625001034) (lf 3539303)) (node (lf 101715094446217) (lf 1548349) (lf 127558852821190) (lf 133051108442136)) (node (lf 35736342732825) (lf 1646665) (lf 2007157) (lf 15436464230)) (node (lf 11879653513) (lf 114912858316945) (lf 3211559) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 63228026200147) (lf 3178821)) (node (lf 114908697043081) (lf 1396146674501828630) (lf 6510338079) (lf 3309941)) (node (lf 87421711769747) (lf 1581231) (lf 1117024664621220008) (lf 100066161770526)) (node (lf 123708011454617) (lf 99739700883462732043010058) (lf 136905641238713) (lf 123157785346106))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 7852433491) (lf 3211601)) (node (lf 14161207443) (lf 136901614297269) (lf 15101198496) (lf 83572547584016)) (node (lf 720662262378037388) (lf 106115557171361) (lf 132507057873069) (lf 12215148598)) (node (lf 1482921) (lf 7315529805) (lf 8657838145) (lf 16241279043))) (node (node (lf 11476787339) (lf 132504104607889) (lf 8120901717) (lf 3318163)) (node (lf 2080563219) (lf 33539064422427) (lf 958565) (lf 136349106503696)) (node (lf 720663361889681550) (lf 6912811079) (lf 64329148555315) (lf 16241279011)) (node (lf 3288670247) (lf 114912858267791) (lf 3408159) (lf 15033213024))) (node (node (lf 87420906365067) (lf 7852171315) (lf 120410684874907) (lf 3260777)) (node (lf 828746454143238280) (lf 35738221977629) (lf 127008761233574) (lf 11678220316)) (node (lf 53330676293661) (lf 5973352521) (lf 13724918087123332661300) (lf 16644423800)) (node (lf 1400875) (lf 132506252353743) (lf 3309867) (lf 16242311282)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 63228026183699) (lf 3293509)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 778319) (lf 3424633)) (node (lf 120407060603019) (lf 1532063) (lf 1630362445917274154) (lf 113260301500446)) (node (lf 319523) (lf 129206375243915) (lf 16712007864) (lf 16107651130))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 14295916693) (lf 3359063)) (node (lf 86321931657363) (lf 136901614297241) (lf 1859683) (lf 11678122000)) (node (lf 846764701413179532) (lf 680003) (lf 16175177901) (lf 12886237248)) (node (lf 56628540153895) (lf 13758980237) (lf 3227907) (lf 126457662455886))) (node (node (lf 13624500363) (lf 32439284441139) (lf 6510288921) (lf 3514795)) (node (lf 3691241495) (lf 1414163272302936090) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 35736342749213) (lf 6912794631) (lf 1666395641519685682) (lf 12215238710)) (node (lf 3825606697) (lf 113813011087502) (lf 3522847) (lf 133055940280416))) (node (node (lf 96216999387271) (lf 12685058227) (lf 120410617757850) (lf 3457387)) (node (lf 32437673631771) (lf 12685107373) (lf 13282128667113555558440) (lf 113260167282716)) (node (lf 123705863954585) (lf 15638012103) (lf 16443662517) (lf 113261912113206)) (node (lf 10994736873683535806474) (lf 123709085556881) (lf 3522871) (lf 10994736873683535806474)))) (node (node (node (lf 4764917767) (lf 8707709976289488486540) (lf 133604958691475) (lf 3424585)) (node (lf 1812127763) (lf 35737953558553) (lf 53332555800657) (lf 3416479)) (node (lf 120409073868939) (lf 864793395251757214) (lf 129758144512202) (lf 126454441230366)) (node (lf 1368227) (lf 129207314768011) (lf 16376496316) (lf 119859653066816))) (node (node (lf 2885804043) (lf 106114751783057) (lf 5973368855) (lf 3539287)) (node (lf 954862087519248530) (lf 106115288604825) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 17044242358287) (lf 696397) (lf 132507057856689) (lf 15033172003)) (node (lf 96218610196615) (lf 44535523139599) (lf 3449251) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 63225878470707) (lf 66526963769417) (lf 3342691)) (node (lf 819742003801809030) (lf 12685107355) (lf 128108608643271) (lf 119856968712216)) (node (lf 53328528793625) (lf 127007486173319) (lf 134156727894226) (lf 13825851470)) (node (lf 12416524455) (lf 53331750412305) (lf 3260709) (lf 16241279077))) (node (node (lf 113810124955787) (lf 16443187381) (lf 53332555816989) (lf 3285391)) (node (lf 32437673615379) (lf 106115557073053) (lf 132506789404841) (lf 126454307012636)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 1117027414004367540) (lf 126456051843126)) (node (lf 8633913991695816810658) (lf 132505178546321) (lf 3522875) (lf 8633913991695816810658))))) (node (node (node (node (lf 1335431) (lf 7315234859) (lf 1728595) (lf 3506497)) (node (lf 7600770206283894702214) (lf 31339772796951) (lf 6510338139) (lf 3539315)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 132506789159081) (lf 10603487262)) (node (lf 123708011454621) (lf 50033081278475) (lf 13872528070710125199416) (lf 105565599039546))) (node (node (lf 11208417415) (lf 11745452175) (lf 1744981) (lf 3490127)) (node (lf 10403094675) (lf 66524816023605) (lf 106390194929471084095471648) (lf 3473791)) (node (lf 103914386186381) (lf 11806492703664571285536) (lf 1639370194458083372) (lf 1425443)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 25636634718) (lf 133053792796736))) (node (node (lf 11476770955) (lf 106114751733905) (lf 1540282755513368598) (lf 3178845)) (node (lf 2080579607) (lf 9150449853405433594024) (lf 827491) (lf 128652524994576)) (node (lf 10805829787) (lf 14228750536) (lf 132506722107568) (lf 15704809578)) (node (lf 6715398561535624495238) (lf 12322848423588720590862) (lf 3244303) (lf 16107913306))) (node (node (lf 43432789794827) (lf 1482805) (lf 12765570287955625000986) (lf 3178857)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 127558852821158) (lf 136349643374616)) (node (lf 53328528777241) (lf 5436416071) (lf 66528306159701) (lf 15704899690)) (node (lf 15637815465) (lf 123709085573321) (lf 3260711) (lf 16108044394)))) (node (node (node (lf 89070240874630) (lf 11879686315) (lf 7718264915) (lf 3195205)) (node (lf 114910844690577) (lf 1396146674501730326) (lf 778331) (lf 3342709)) (node (lf 87421711769739) (lf 1581215) (lf 1925227) (lf 102265185058846)) (node (lf 123708011454609) (lf 120410416455883) (lf 16712106216) (lf 12483076154))) (node (node (lf 84122371432583) (lf 35737416605713) (lf 6241853525) (lf 3244369)) (node (lf 12013756563) (lf 136902151184567) (lf 1843360) (lf 85771570872336)) (node (lf 846764701413228692) (lf 869298094524989600) (lf 15906726093) (lf 12482723875)) (node (lf 1482925) (lf 7315628109) (lf 3162371) (lf 119860592590926))) (node (node (lf 13624270987) (lf 7084346957107568115856) (lf 5973385241) (lf 3375457)) (node (lf 3691175955) (lf 32439015923739) (lf 1892455) (lf 85772107743256)) (node (lf 1318945) (lf 6912860231) (lf 64329148424243) (lf 16241680498)) (node (lf 3825541159) (lf 114363102478534) (lf 3440927) (lf 126458870415456))) (node (node (lf 96216999387275) (lf 4094107701) (lf 14698561738) (lf 3309929)) (node (lf 828750302635278472) (lf 35738221912093) (lf 1908841) (lf 100066027552796)) (node (lf 53330676293657) (lf 7047094345) (lf 16712114419) (lf 102266795671606)) (node (lf 58827831877675) (lf 123709085573265) (lf 3211569) (lf 16644964472)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 102158438020455122562727954) (lf 3342661)) (node (lf 7674638256168252850312) (lf 1515577) (lf 778271) (lf 3449251)) (node (lf 120407194820755) (lf 1499311) (lf 1630361895557480490) (lf 119857371365406)) (node (lf 352291) (lf 129207314800843) (lf 136905574121656) (lf 133053390143546))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 16443416725) (lf 3408215)) (node (lf 117108525670547) (lf 106115288703129) (lf 63229100089443) (lf 100065222246416)) (node (lf 1302559) (lf 811075) (lf 132507057627309) (lf 13825064995)) (node (lf 56628540137479) (lf 15906513101) (lf 3293443) (lf 128656685744206))) (node (node (lf 86321394720907) (lf 63225610018867) (lf 8120901705) (lf 3539297)) (node (lf 3691175943) (lf 1414162721943142426) (lf 1612345848116297766) (lf 102264782405656)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 12483674170)) (node (lf 7046832169) (lf 1712209) (lf 3178789) (lf 136354475212896))) (node (node (lf 113809185431687) (lf 12148170901) (lf 120410617757850) (lf 3178861)) (node (lf 50029859676187) (lf 12685107357) (lf 13282196222757233557544) (lf 119857237147676)) (node (lf 106113677910161) (lf 13490512009) (lf 16712114389) (lf 119858981978166)) (node (lf 129204361732267) (lf 132505178579089) (lf 3359035) (lf 129204361732267)))) (node (node (node (lf 13355786375) (lf 11879702699) (lf 133605361344659) (lf 3244363)) (node (lf 3422740499) (lf 66524816023607) (lf 53332555800609) (lf 3359103)) (node (lf 6862900449933387776138) (lf 1581121) (lf 129758144512170) (lf 128653464518686)) (node (lf 1400995) (lf 981897982156300426) (lf 1999036) (lf 123158187999296))) (node (node (lf 5033287691) (lf 132503030849681) (lf 5570617367) (lf 3391835)) (node (lf 1237015) (lf 136902151184553) (lf 133606435250403) (lf 119856431841296)) (node (lf 10551960966121102983190) (lf 11953940565911115726914) (lf 132507057660081) (lf 15033720928)) (node (lf 127005338443943) (lf 44535523106831) (lf 3482023) (lf 123159932829786))) (node (node (lf 1171471) (lf 63225610002451) (lf 1794139) (lf 3424615)) (node (lf 819742003734659206) (lf 103916399648939) (lf 128108608643239) (lf 123155503644696)) (node (lf 35736342749201) (lf 113263121064070) (lf 134156727894194) (lf 14631157850)) (node (lf 11342766217) (lf 12396576851988690042896) (lf 3309861) (lf 16643981413))) (node (node (lf 113811198697611) (lf 12685058197) (lf 53332555767837) (lf 3482023)) (node (lf 50029859659795) (lf 12953559213) (lf 136904835915977) (lf 128653330300956)) (node (lf 106113677893785) (lf 1663051) (lf 2039929) (lf 128655075131446)) (node (lf 8633913990596238000266) (lf 132506252353681) (lf 3277117) (lf 8633913990596238000266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fce0ca819b09ad 0x1fd61ea837307a1 0x180c2e5c6a10b95 0x180a3fcc13f0fef) (w 0x41409f47fb8d42 0x1e6424381630ffb 0x18223ffc7cb0e4a 0x1a5c34a46098b86)) (q (w 0x161c401c6051003 0x201e082878c900b 0x1942404c4bf09c9 0x12a434ac6950d2e) (w 0x12a2406c5891017 0x193a407c163091a 0x1a7c2d348118b96 0x1a8434f45c58b8a))) (q (q (w 0x20562d3864f1027 0x1a842fb48178952 0x20660b884a88bef 0x136c2dfc5bf0cc1) (w 0x204e40986928cc3 0xe5c237481b8b4e 0x207e0f0850c903b 0x20861f283eb068d)) (q (w 0x169a411c5c30ba9 0x170c35548258d52 0xf522eac5d50b4e 0xbac38048278692) (w 0x20ae1a483d29053 0x20b619282eb0ded 0x1b02417c1050281 0xa2a418c16302be)))) (q (q (q (w 0x13842854833853e 0xf8c1a3483586ea 0x50a1b0c37306c2 0x99241bc15d018a) (w 0x17dc301483984e6 0x5fc0c0879e9077 0x20f6294854082ff 0x163a41fc5290a39)) (q (w 0xc3438548418a06 0x19543294843861e 0x189633f86248ca7 0x16b438848458d4e) (w 0x16b436f48478e32 0x195431348498db2 0x16f62de85f28c4f 0x17ea2f9c3010269))) (q (q (w 0x1a742fc484b8b82 0x190a426c5cd0bf3 0x16b43c6484b9096 0x16b43ce484f8f0e) (w 0x1cd400748518f7e 0x1cfe39f800e8e6b 0x169a398c731001d 0xe3c23946a58d4a)) (q (w 0x21561f0834690a7 0x215e24a84970e29 0x16222f8c6a10be1 0x94c16948599006) (w 0x18e634b863890b7 0x217e223885d8b9e 0x173a31ac6a10c69 0x1cb400748618b7a))))) (q (q (q (q (w 0x1de422987848e5b 0x219631a864e90c7 0x1f5a2e0c5c10ba5 0x174e3bc879f053e) (w 0x1782433c60d067d 0x11c22ddc1a70b76 0x15bc2c945e1815a 0x125c244871890d3)) (q (w 0x21b62b7855e90d7 0x129a437c4bf0a3d 0x1a7431f48718912 0x1c9243ac63710e7) (w 0x12aa43bc7110b56 0x140c1a3887987e6 0x21ee2c985950aee 0x174243ec56f0b1d))) (q (q (w 0x22061e3887f8c4a 0x1ea2441c5330a89 0x1f5a442c79f0b52 0x221644285ad0b56) (w 0x6fc443c4fd09d5 0x222e24b870a9113 0x11ba446c6970c45 0x1fec34f488f8732)) (q (w 0x3a3fdc5a7064e 0x1ce400748918e52 0x1c8c25b871e8e73 0x225625b87d09127) (w 0x225e37c80f70f7d 0x151a1b0c3610a8d 0x142a44cc1db03c2 0x226e2a2854306f2)))) (q (q (q (w 0x50a354c6550d51 0x114c3b6489d8baa 0xfa427d837c913f 0x84410d85209143) (w 0xd0c1a284049147 0x229e1ae83d2914b 0x1a02342c6970d09 0x6bc16346818d42)) (q (w 0x78c12742c78356 0x22a634c85ae849f 0x22ae0d380010bae 0x1e8a341c69d0d05) (w 0x2456c7eb053e 0xd8a2d7c5b10b5e 0xa41e945b186e6 0xf542d883d0915f))) (q (q (w 0xa7414f86e68b63 0x1d5414f87589163 0x22d61f483469167 0x130a2e1c5c30bf9) (w 0xe5c1ea44c38346 0x15141bc8400916f 0xa7c19448b98a86 0x22f6294851e9177)) (q (w 0x167a45fc5650b35 0x166a460c56505ca 0xa7c38848c38a52 0x16062c08550918b) (w 0x231e2a88525117d 0x19d2464c5650b3d 0xa042cd46758cfe 0x974169467f8b42)))))) (q (q (q (q (q (w 0x19ce34e86729197 0xf4a466c4330845 0x14fc29c48cf87d2 0x234e27d854091a3) (w 0x150246ac5250a21 0x8b42a348d78a4a 0x236e1f684aa91b3 0x20604080851121)) (q (w 0x1ea246ec5770b3d 0xc6c3ac48df8546 0x238e34b865e91c3 0x1c42025c04b07a1) (w 0x6bc12848e191c2 0x15140f3850a84a3 0x854183450b8a82 0x1e8425b87a291cb))) (q (q (w 0x231e463851091cf 0x1652474c5650b1d 0xb12475c29709de 0x7a428448ed84e6) (w 0x1452477c58f0b26 0xf9c42a48f18cea 0x23ce08b889090ab 0xcfc00088a90c19)) (q (w 0x95412d88aa8c1b 0x22a61fc834684ab 0x168247ac4950eb9 0x123c3af48f785ca) (w 0x1d74245876091f3 0x53402983d491f7 0xe4c23948fd80fa 0x240620c847091ff)))) (q (q (q (w 0x240e2c781e90b25 0x4fa482c8110949 0x130a483c497018e 0x1a742e644e389c6) (w 0x169c40985888d3b 0x242640a84a49027 0x169c23288730d45 0xe041c3860c9217)) (q (w 0xde41b984ea921b 0x244625f855c921f 0x166a489c84d05a9 0x14c1d049158436) (w 0x50a48bc47108de 0xc9248cc28d10c2 0x100a42cc5ab10b2 0xd0c25584af030a))) (q (q (w 0xb3c2ab491b868a 0x15942c2491d8a2e 0x247e272855d09de 0xe2490c2490a85) (w 0x151a00fc01f06ee 0x2194254437789f2 0x1a7431f4923888e 0x1044204860c8c7f)) (q (w 0x1a9e35385a68d3b 0x162c11684ef0a8d 0x22a2492c2ab0652 0x3dc23448a987e6) (w 0x20442544927870a 0x1941ee81411023 0x24ae07a813e9253 0x1472025c0530095))))) (q (q (q (q (w 0x2184146492d8a5e 0x24be126875890c3 0x50a498c5290ed1 0x4fa499c44510ba) (w 0x217c09f48119022 0x12a249ac0d510bf 0x1aa431d493787b6 0x24e622386a98b4e)) (q (w 0x169a49dc5d50ff9 0xbdc37646a38d46 0x167c49fc47d127b 0x1b4c05f80ea9283) (w 0x185e30b833e9287 0x4fa4a2c5730ab9 0x210c3ac49478baa 0x252e0c684ae9293))) (q (q (w 0x18ea4a6c53b0b1d 0x35449c463b8caa 0x253e2e186aa9273 0x1da24a8c5a705ae) (w 0xc54385495391b6 0x17d630585f492ab 0x255e2d3828d0d56 0x25661a483d7079d)) (q (w 0x961e88025079d 0x256e1eb88150945 0x1c2a4aec3ed0ed1 0xd8a4afc6b500f2) (w 0x1d624b0c3cf004a 0xacc2ca49638616 0x1bb40b9870a92cb 0x259e255876082e7)))) (q (q (q (w 0x1b4a4b4c1630e15 0x10cc477496b856a 0x35409f496d868e 0x25c6354844092df) (w 0x16524b9c6390889 0x25d628084e703ba 0x10824b5c96b0ea9 0xcfa4bbc55f0166)) (q (w 0xac1af46118c22 0x13b24bcc4e509ce 0x207c276497b86ba 0x13e42c7481f89ca) (w 0x25fe01183d292fb 0x25224c0c56f0b35 0x1ad44c1c16102e2 0x261e1c9846e930b))) (q (q (w 0x215425549898ebe 0x26360b886b49317 0x11a24c7c39112c1 0x185419f4991820a) (w 0x206e40d858a8c2b 0x252234ac6950b09 0x13da4c9c15d02de 0x74e26a84db03a6)) (q (w 0x257e0b1817112bd 0x1d6445981710649 0x41438588430632 0x182c30185fd05aa) (w 0x169c34f86ab0d42 0xb6c2d482e50eae 0x23ec2d086b503da 0x22a41fb85210ec2))))))) (q (q (q (q (q (q (w 0x1db428583e30762 0x1da41a389311302 0x3dc49e875685b7 0xb6c4c445fd820a) (w 0xc443aa42db868e 0xc9c3ac460b8eae 0x1d6412686b48d3f 0x190a350c16302c2)) (q (w 0x25543ab46438caa 0x23ee4a785a68cab 0xa324a7c4ef09a9 0x15cc16d498981aa) (w 0x23ee47d82d285b7 0xb6e16d89310b35 0x147c28e8055073d 0x197e446865e932b))) (q (q (w 0x1d52446c5730b35 0xd3c1e1499781aa 0xb7c10881fa9333 0x227c277858485bf) (w 0x16824cdc76d12f2 0x158c28e805505be 0x24c416d886f097e 0x13e42a042db8e52)) (q (w 0x1ca642285a685bf 0x1d5a422c0650281 0x22040a0499d85aa 0x19435a488180ca) (w 0x26864a9875c933f 0x71a260c1a30981 0x68c26241c7833a 0x7ee0cf81fa898b)))) (q (q (q (w 0x7fa0fec19f03f9 0x6740e441ff833e 0x9960d082648393 0x20241cc1a11071) (w 0x65c0fa407d80fa 0x7d626484f48103 0x203a27ac4cd0ad5 0xccc1c6456b8b5a)) (q (w 0x13de26484f6871b 0x6e22b6c4cd0ad9 0x132c29341b9832a 0x105e19a84168a4f) (w 0x6ea0f9c19703e5 0xcc41ab41bb832a 0x12ee0cd84ba86af 0x12f225cc19b0971))) (q (q (w 0x123441b44bd8336 0x20de1ac88a0901f 0x248a3fec4930ff9 0xccc48648a18912) (w 0x248e24c8928921b 0x204234ec3350d39 0x12644404811891a 0x16de2db80009103)) (q (w 0x22dcc5b90001 0x16d400045b38b66 0x16d62eb81a68003 0x69a2ebc5d9034d) (w 0x17740d345d98bb6 0x69e2ef81a68bb7 0xcfa2eec60f067d 0x18741b8433f8c26))))) (q (q (q (q (w 0x169e35585a686e3 0x19621b8c69706e1 0x1a6430c45df8d32 0x178e34c85e28c1f) (w 0x175a2d9c69b0b65 0x1a6c2ee45d78d36 0x184e348866a8bbb 0x1762000c6910001)) (q (w 0x1a4430845d98d22 0x179e33e85e68c23 0x176a30cc67d0cd9 0x19f419f45db8cfa) (w 0x16de32685b6867f 0x16e230ac64d0c29 0x67400745b98c02 0x6a60d4800e833b))) (q (q (w 0x3a0d1c1a3001d 0x684007419f833e 0x1806384800e8343 0x3a30ec743001d) (w 0x1d2c007464d8e9e 0x19ae3a9800e8cb3 0x3a336c747001d 0x1c0d8400f8d66)) (q (w 0x2e00581b0800f 0x12ea006c00d0361 0xcdc25c41b1866e 0xcde19b84bc8973) (w 0x12e20d8c4c70361 0x131c19b44b9898e 0x12ee0f08834866f 0x25ba25ec3b711a1)))) (q (q (q (w 0x584491467d892e 0x1a5e24b89388d23 0xb6c1a384330b35 0x113430a46999262) (w 0x1da2226c44108ae 0x1a6634c869b90f2 0xf22355c349079d 0x18942358449027a)) (q (w 0x1a9435388730c72 0xe144cc46b38d46 0xf5c1f6875d0e13 0x1a64260855c8e87) (w 0x18943a187688e8f 0x15cc3a347438d4e 0x1d0c3b34747868e 0x167a3a1c7650d32))) (q (q (w 0x1d2e2d587590656 0x25b43a7c94d0b35 0x12bc3a1874b0eda 0x23e4219875f0956) (w 0x245a3a1c3470e8e 0xd1c3a1841912a6 0x1c0d047438d32 0xbac19241a18016)) (q (w 0x1d0e34d87428e8f 0x142a3a9c5330b35 0x1ca438448358a66 0x171430147298922) (w 0x248e18c870a91a3 0x1c2c494c3190ea9 0x111406380c91273 0xbac07a82d292db)))))) (q (q (q (q (q (w 0x266607b867c92df 0x268e2af84330ac5 0x26961e4887f0281 0xe8a4d3c1410e15) (w 0x26a61e983cf009e 0x166a0f9c10703e5 0x12d4353867511aa 0x245c3af8573070a)) (q (w 0x1a641a387670772 0x23561a389451342 0x219c2f681f30b5d 0xd2c10383af0c2a) (w 0x1194235803d06a2 0xf141e185110a2e 0x209431286750c86 0x1c9c3ad87630d4e))) (q (q (w 0x86c29c41f3870a 0x26862cd859f128b 0x16dc07c80ff02e5 0x11ac32d83510076) (w 0x190c0d883c50786 0x1a9c41281f30c4a 0x1d741c287270eb6 0x109c26787670a92)) (q (w 0x254c25784ab07ae 0x235420384190ebe 0x3e634c8743068e 0x23e4445814708e1) (w 0x7ce20c88f882e7 0x3e40f98173095d 0x3342dc40f9868e 0x25f20b9c14301a6)))) (q (q (q (w 0xd2c30641f38ae2 0xd74448469986a2 0xffc4cf83c49117 0x12d428848d587ae) (w 0x3e634d80f891f3 0x18ca4cfc8d10651 0x1c44849ab8b72 0x241a4d6c00b001a)) (q (w 0x1b4c37689af81ee 0x26c60a7818d030e 0x25ce2e7845912e5 0x265a4d9c6730a21) (w 0x1da24cbc8430616 0x101c23849b58a82 0x12ba4dcc0f3136f 0x7cc3b685730e96))) (q (q (w 0x1d0c07c83470ed2 0x105448640f98d36 0x198e321866283e7 0x1a6e15c82bf1359) (w 0xf4a3a1c8d10649 0xd8e027800306c6 0x11323a5c9610746 0x12e440f865b0692)) (q (w 0x1a0c31d8551096a 0x113626786a3104a 0xf0448684570881 0x251c0a080cd01a6) (w 0x11ac412863b0b82 0x167a22bc6a310e6 0x31c4b948d18866 0x5ec385840f1362))))) (q (q (q (q (w 0x24ca4b9c18d0da6 0x24ce22c80c702b2 0x1d0a4d8c5b90ce1 0x26524ddc59f05ca) (w 0x3dc22b49bd8a52 0x5d40c0870b0dda 0x1d8c22c86d308af 0x115a4dfc14f0e4e)) (q (w 0x115e0a787270ec6 0x1a4c19288c10b11 0x25b431e86350c12 0x26fc22b86d30556) (w 0x53c20789730eb2 0x7d222bc8db0eba 0x115a4b6c5d70cd2 0x3e43b58347084e))) (q (q (w 0x25ce15589ba88af 0x1db43b48457095d 0x111c02f882a88af 0x12c01288909057) (w 0x189446a49bb88da 0x26fe03281410ba2 0x236c3ae81470e16 0xffc35a84af029e)) (q (w 0x11c41bf80f30956 0x194499414788de 0x6340bd86d30e16 0x1c2c2ea88449267) (w 0x1b4a2eac14f02ea 0x3cc2ea897392e6 0x101c4998759029e 0x209431388d48bab)))) (q (q (q (w 0x270606a860a91ab 0x1d740ba88d50e15 0x1754239837f12e6 0x101c21989330eb2) (w 0x236c3ae8347028e 0xffc35a84af029e 0x26fc35a41478956 0x51c3b445d587fe)) (q (w 0x51e22b875f0eda 0x51e0a3895311e9 0x1bb422bc301025d 0x23ce08c88f291ab) (w 0x14c44b9c27b1359 0x240c2c9859b0b3e 0xd1c0a389bf8aee 0x167c4a689449387))) (q (q (w 0x51c25585770b36 0xd5a4a2c9c3068e 0x26824e1c5b90c36 0x3cc23849c58aee) (w 0x27260798472938f 0x166a4b5c67d12d5 0xdfc23749cb8aee 0x16824e7c407139b)) (q (w 0xa042be49d18502 0x274e34286408afb 0x20042c284ef0a81 0x1682320c4650c82) (w 0xc9a2bec59b0afa 0x150411683f7131a 0xc043ac898d8a86 0x11f42d086ed05ca)))))))) (q (q (q (q (q (q (q (w 0x15024eac5330ebe 0x14cc4ea84a307ae 0x209432985a70c12 0x6c41a6844093ab) (w 0x69c2ef84070c2a 0x12d415385b50aba 0x1454288875903de 0x1bb429287570602)) (q (w 0x11f42cd89410b3e 0x1c9c3ad876308f6 0x133c0fa49d78ed6 0x17742ae86690982) (w 0x11941b783d9080e 0x109c2b989d70946 0x13bc0ec89d5068e 0x21cc33986530b0a))) (q (q (w 0x209440986391002 0x1d9c1c286a50d46 0x1d7c3ae875b0ec6 0x7ec28f49d58ed6) (w 0x1bb42ac893f060a 0x275e23e859b0b42 0x19061bf83b10c81 0xb6c49885590b35)) (q (w 0xe544eb864093b3 0x101c4ec89950a3a 0x1db44ea893105b6 0x1a621cac76b0ebe) (w 0x101c1698441020e 0x12d44d1855d04a6 0x1454288834703e2 0x1494299875705ca)))) (q (q (q (w 0x10c42cd89410b3e 0x1c9c3ad876308f6 0x149a320c3850aca 0x145c34cc511040e) (w 0x184425a867913ab 0x10241ed83d90aba 0x190423284a3080e 0x18e443986730ca6)) (q (w 0x1a9435188250b86 0x1d6c3b183850b4e 0x230c3b346418aca 0x1d741ca85650c82) (w 0x23e21cac76b0ebe 0x194c40c49d78a4a 0x26341fb86070d6a 0x13f42a083d70a82))) (q (q (w 0xc041828759135a 0x166c2d0857505ca 0x181e23e86ed0a66 0x16821cac3950ed1) (w 0x2742dc4819927e 0xe1428a846b0082 0xd4423d8617127f 0x110422284650696)) (q (w 0x1a8c31c88730ce6 0x1d9c21383850d4a 0x14942998529068e 0x2636393875b0ec6) (w 0xa5c15589430889 0x1d6435288130c72 0x168437684370602 0x11f42cd857d117e))))) (q (q (q (q (w 0x1db4207898d0a92 0x242a4a1c7610eba 0xeec251490b870a 0x21cc329844108ca) (w 0x1a9435188250c72 0x103c3b48943131b 0x18324a1c75d0ec2 0x7640fa49d980d2)) (q (w 0x152c409858513b7 0x152e3528801096e 0x1844334867913aa 0xe14485840d0bba) (w 0x1d52485c6a30ce6 0x275618c875704ba 0xe524eec40f1319 0xe563af87611286))) (q (q (w 0x1bb43ac83010b41 0x11924a1c15702c6 0x227c1ca49df86fe 0x16ec33d43958ec2) (w 0x1bb4181859c93c3 0x1d642c2816d0aca 0x91412684ef135a 0x1ad42a285410496)) (q (w 0x200425183d707ba 0x209435289090ca6 0x27964c984a493c7 0x92c4f3c2451359) (w 0x27ae48e846a93d3 0x242a4f6c16f0da5 0x242e25183db07b2 0x13924f7c40f0aa1)))) (q (q (q (w 0x14a44f149f189f6 0x235e27788d693c7 0x227c4f1890b0ecd 0x1d6c3b188250ca6) (w 0x15f2485c7690eda 0x249449749e38686 0x24fc3b349258a8a 0x1c9c3ad85250a52)) (q (w 0x5f449286d2925f 0x12a41eb83dd0d6a 0x24bc4f18395029e 0x11041a8834b0c2e) (w 0x2004339840f088a 0x18ec32186530c12 0x20942d386a50d46 0x126c1dc875b0ec6))) (q (q (w 0x11ec3b6854908be 0x242c23e86ed08f2 0x15021cac89f0ed2 0x150a485c37506e6) (w 0x151a492c54506f2 0xec1e4492f849a 0x6c48685af08d2 0x196c19b844709b6)) (q (w 0x128c1ec861510ce 0x238c43986270ca6 0x1a9435188250c72 0xd3c4c684090822) (w 0x111c00a83c8866f 0xf6434e893f86a2 0x1454251804107b6 0x19cc313865308d2)))))) (q (q (q (q (q (w 0x1a8c412863910e6 0x24c43b383850d4a 0x263439387630a4a 0x12fc3b249e3913e) (w 0xd041b28995066e 0x1d6c3b1850f05b6 0x1dac22f83b90e4e 0x6c219bc98d080e)) (q (w 0x1041e48517069e 0x196c49f85af0076 0xf6c1ec861510ce 0x189c32984690946) (w 0x209431c88730ce6 0x1d9c1c286a50d46 0x104420489e3066e 0x1c9c3ad8763131a))) (q (q (w 0x147219bc89f072a 0x9c427a4409897e 0x704275498d8b16 0x26364c6858493c7) (w 0x18541b286411335 0x144425a81b10cb6 0x14942948767070a 0x11ec1dc875b0ec6)) (q (w 0x1da43b2876b08f2 0x20041ca8337113e 0x190635186730d4a 0x13f4459890b13c5) (w 0x15cc4d68813068e 0xc1418083030aca 0x1bb432085a10b36 0x1d943b5860708fa)))) (q (q (q (w 0xe5419b889f0ed2 0x14543b343958eda 0x2672320c5250a52 0x19042d0881905ca) (w 0xf241ed869d007a 0x1184231893f0786 0x18e433986270882 0x1a9435188250b86)) (q (w 0x1da41ca834f0b4e 0xcdc23d87270ec6 0x15d42af4337913e 0x14a42998916872b) (w 0x6e24cec3b91337 0x162c0e880130512 0x13c41b883c709b2 0x1d8c2f3833f07b6))) (q (q (w 0x4e40088e30eb6 0x1104203899d0ebd 0x7461a786a50c72 0xa261d583a70785) (w 0x15042a189e90801 0x13bc2be8343068a 0x166c2b282810b0a 0x16e21b8c76d0b42)) (q (w 0xf1c1e1803f002a 0x278e2a483708bcf 0xa240098631082e 0x111c21580a103a2) (w 0x18e440086270882 0xee41a786a5104a 0x227c19b849b0eda 0x76427a88128027))))) (q (q (q (q (w 0x1a344c681f5034a 0x20042ee86150cd2 0x23e427241a58d4a 0x74627d83490776) (w 0x109c21583470882 0x1d943ad8763034a 0x1a8c33986a50c72 0xbbc15481a689eb)) (q (w 0x26b4193832904ce 0x8b4126824b0eb2 0x144a177c7270ec6 0x8cc10182d10a9a) (w 0x1d5c3ac83270552 0x167c17282f305f6 0x16142c589ad0aca 0xbbc2a384ef09fa))) (q (q (w 0x18542f786490906 0x1d6c3b185dd0c22 0xd2427242ef8d6a 0x10ac1a3844109f6) (w 0x1314177854d884e 0x14cc3b384f50a92 0x18243b285350a52 0x200431c85a70b86)) (q (w 0x149435186730d4a 0xf641ee84a107ae 0x227c19b876d07b6 0x10644ce42ef8026) (w 0x1d8c0d28365068e 0x13d63b585330eb6 0x33e06780cd1271 0x19bc28883890b6e)))) (q (q (q (w 0x76427281f5096a 0x161427d801d0692 0xd1c22284411026 0x109c19d842b0862) (w 0x1d94393875b09ea 0x19cc35288010c72 0x1d9c29985250d46 0x5b44a441f58a52)) (q (w 0x104c2f344f582ae 0x18441a58441088e 0x153424186490c96 0x1d8c0fa8549098a) (w 0x1d943af87270eb6 0x14a431386a50c72 0x194c25484f50a66 0x13bc4c641f5904a))) (q (q (w 0x6c42ef84e50d12 0x152a2a6c4b50eca 0x5322a5c4131362 0x177e09d870b0222) (w 0x15342a58445017e 0x14441a4805f007a 0xa241e2893f0c82 0x7d419c833d074e)) (q (w 0x14a43b384f50dda 0x18e43af87270eb6 0x1a8c33986a51002 0x12a40a785250c4e) (w 0x18ca0fac8250ca6 0x111c05084170bce 0x2734288433d8882 0x101c48f84bf0ece))))))) (q (q (q (q (q (q (w 0x1a8c33986a51002 0x152e1a4876b0ebe 0xcdc3b682ef03e9 0xcf20fac013113e) (w 0x177a177c3db0696 0xcf605f814f00be 0x189c17787630349 0x1c9c3528639104a)) (q (w 0x152c22242ef8eb6 0xf141a4833d0a9a 0xe9c14486ed0952 0xbbc24083af0756) (w 0x200431c87650ebe 0x209432986270d4a 0x126c3b683b913c6 0x2004009889f066e))) (q (q (w 0x26b2177c1f50d4a 0xc1418184eb03b6 0x16841a484ef0a86 0x10c437684410b0a) (w 0x7d4177847f0856 0x1db435286391002 0x4e0098765113e 0xd1c27e890b1011)) (q (w 0xa042b98393135a 0x166c43784090422 0x11ca0fac5290b42 0x150a177c115073a) (w 0x276c2c44409842a 0x1774334854b8b0a 0x177e18189ac8a9b 0x18c630886490905)))) (q (q (q (w 0x1392337c4070ab9 0x1da2344c551096a 0xe4c28e40138026 0xe9c28848f98a56) (w 0x184c33c491f875e 0x19e627e89e68c27 0x167c0f882f70ead 0x153430b85650b72)) (q (w 0xbde393875b0ec6 0x159c1a384fb0d11 0x145406782f7084e 0xd3c1a883bb0eca) (w 0x101c22084450692 0x1d9c27a89170dda 0xdc429285290a66 0x194c25183db07b2))) (q (q (w 0x18e434288010ce6 0x1a9435188251212 0x1d7c24d876d0772 0x15240098769066e) (w 0x1a8449188b2819f 0x16142778547125e 0xbde35288011026 0x11041a3852503a1)) (q (w 0x159421687530b36 0x7d4213876705ee 0x1d6c3b18765034a 0x1a9431c89090ed6) (w 0xf6c1eb86a30ce6 0x128c1ee86b507b2 0x6963b488250ca6 0x1bb419e89cd0791))))) (q (q (q (q (w 0x1104223840709ea 0x18e448481a5069e 0x33c41286270d4a 0x4c19b875f0eda) (w 0x33e2c185548027 0x1bb2009c89f0025 0xdfc1e241a582da 0x444039814c83a3)) (q (w 0x1b4c37686b501b2 0x53c4c9816d02e2 0x1ce42187590e16 0x36623980510a45) (w 0x53c0ab88d50eb1 0x139a0fac4a90ad6 0x183217bc4ed06ea 0xc243ac433780ce))) (q (q (w 0xdc63018328867b 0xeee23980b10845 0x1a261a28393130e 0x12aa46ac8a90955) (w 0x554193492386e6 0xc2c18c87590e16 0x4c46a87609273 0x22a425849878686)) (q (w 0x4c43c8760931b 0x21e44c3814690f3 0x1102009c0130ec2 0xfcc4a24147869e) (w 0x11ca43cc4ab07f2 0x14cc2be498786fe 0x2c41d08472933b 0xe8648b84230012)))) (q (q (q (w 0xc924d8c2f51359 0x1da2460c8131182 0x17ac04040138026 0x205425345d98bb2) (w 0x20560f185948bd7 0x150c2bc8215135a 0x14a446184f90b42 0x155427f88e8939b)) (q (w 0x11c447f8407068e 0xb4c17586ec91d3 0x26fc47480f30222 0x1a9435186850bf2) (w 0xc643ab875504ba 0x1c2c4218759062a 0x8b434f48e98026 0x26b428189251242))) (q (q (w 0xb941c98211068e 0x147428f85770af2 0x23fe29488c30b42 0x1d5412e82eb05a5) (w 0xc5418c87590eae 0x23fc3b449db861e 0x23a426185a70c12 0x23a6009875f0ed6)) (q (w 0x278e00989cd0ed1 0x84427a893d03f5 0x168428e851f073a 0x130c3b4839d8a52) (w 0x1d843af88e913c6 0x24f601581c691d3 0x231a18ac31513a9 0x11c4239840706fe)))))) (q (q (q (q (q (w 0x139c49e84e4918f 0x275627c8768927b 0x4c18c8975127a 0x4444ed86ec93cf) (w 0x17e433988c701e6 0x12dc35286a30d0a 0x13143b589e70eca 0x23a4385875f0ece)) (q (w 0x23a64ba893c8223 0x25d42ca82931279 0x33422449e789ce 0x14ac28e49e98826) (w 0x27d6281834693e7 0x102c1ed83d9066d 0x27a422083c30792 0x7ea19bc34f127e))) (q (q (w 0x13fc272493f80a2 0x112c03389d893ef 0xd3c4f483370792 0x24fa19bc3d907b6) (w 0xeec23742e385c6 0x14c445185a08777 0xe761ce88fe927f 0x11cc49f82e30a45)) (q (w 0x18241ce876885c7 0xe76009875f0b4e 0xe7247fc2c10b29 0xe763b089e30986) (w 0x279a4ecc11308e1 0xcdc1e149f989f2 0xcde1a7863b0c4e 0x11d4079890712d5)))) (q (q (q (w 0x1544203833706fe 0x13bc2ca858f0aca 0x1d6c3b1834f09aa 0x209400985c10e4e) (w 0x12dc352868511c6 0xc04160832e866f 0x1a8437686d30eb2 0x53c0ab815d02c6)) (q (w 0x4c4fc8765066e 0x4443b0876b0ed2 0x1d7c1ce8767098a 0x15e415685908223) (w 0xe762158616866f 0x1682483c3931259 0x25ae298892d85ea 0xbce2bc82f30b3d))) (q (q (w 0x44608888790ed1 0x15424fcc3b10775 0x16824fdc6a50d0a 0x177a4fec531060a) (w 0x15942efc59f1206 0x185c2f3809f0aaa 0x1104224849d08a2 0x1d6c3b1840f069e)) (q (w 0x1bb423c847b0e4e 0x20542a149ff88fa 0x27fa40ac5290a0a 0x1d8423e86ed13fa) (w 0x209431d86270026 0x1dac08886a50d0a 0x20f24ffc9e30eca 0xf5c26c876909de))))) (q (q (q (q (w 0x185c48685e70036 0x1144225809d0702 0x277423384650892 0x1d6c3b1840f069e) (w 0x190c31d86270e4e 0x44435288e3104a 0x15e44d644d98ed6 0x27764f687588bcf)) (q (w 0x13624f6c9fd0dd9 0x1d844f1876513fe 0xd144a244d990f2 0x13643b448798686) (w 0x278e261851c89b3 0x26b24ffc8a91079 0x4a500c303060a 0x10542dc4a0393aa))) (q (q (w 0x185c3ab89eb03e2 0x1d8c23d84791032 0x149428b87270eb6 0x280c4f349eb8a22) (w 0x280e00984d9098a 0x81c0e986130a4d 0x144428b836f075a 0x238c33983c309aa)) (q (w 0x209435286a30c4e 0x280c3b284b7069e 0x1d8c26c8767070a 0x1dac08880130afe) (w 0x7ce20681f28223 0x11f43768a010b3d 0xeb623e89ec840f 0x151a206ca010b45)))) (q (q (q (w 0x103c0a344d987ae 0x1a1435241478d52 0x1a841eb85448c27 0x1d62354c4a50946) (w 0x26b437682ff02da 0x4fa4f6c27b1402 0xecc2374a03818a 0x11540b784a8940b)) (q (w 0xad415786d30eb2 0x1a6c15d89dc855f 0x58c4aa49dd935a 0x281e29a859c92ab) (w 0x26c24eec9dd13da 0x14cc4c049b184f6 0x282620c89ed868e 0x26042cf821b12e5))) (q (q (w 0x4442b789030b26 0x25dc2ae40138026 0x1aae1bf86aa8223 0x269a4b9c04d03f5) (w 0x101c23b80f30296 0x193c41186350882 0x25de02f84a50cae 0x110423283d70d55)) (q (w 0x193c31d86430946 0x4c3ae85c5104a 0x17c03e89a68d57 0x28361c783ba9417) (w 0x269a355c40f0d55 0x101c23b80f311e6 0x941a4805f0882 0x7ea23bc3cf07a2))))))))) (q (q (q (q (q (q (q (q (w 0x175c2f749a78426 0x15dc47742338466 0x23be4df83468bdf 0xd1a2f7c3430bdd) (w 0x1c44484a0f8866 0x257c4a44a1180ee 0xf441a484490272 0x14a44f14139879e)) (q (w 0x25261bf8769139a 0x1c2c2d780d71251 0x17c2248173013a 0xf3c1e881390692) (w 0x4c3ae87270eb6 0x165415788e8813b 0xd5426a413993aa 0x28c2c785af09de))) (q (q (w 0x12dc2a885570aca 0x155c136856c8147 0x15dc1a341738aa2 0x28c09c876484db) (w 0x219c30b809d07ae 0x25243b384c50706 0x1144393875b0ec6 0x17042e2864f0896)) (q (w 0x1a9434288e30c76 0x119c021837f0d56 0x103c412864308ca 0x58c32a409d8ed6) (w 0x1d543ac80a384ba 0x15942c982af0582 0x279209cc5510aae 0x14c42ce435588aa)))) (q (q (q (w 0x196c25c81728cab 0xcfe19f86150d16 0xeea04ec09d0ec1 0x10cc40e4929937e) (w 0x24a61cb89289293 0x1d72149c293038d 0x2743af80131252 0x165415a88e89253)) (q (w 0x273636988e993aa 0x264c4e649d588aa 0x28424e6c9d51212 0xf441dd846f0836) (w 0x27164e2834693ab 0x27144f1c3451419 0x13144f384ff09f2 0x24a426289cc93cb))) (q (q (w 0xe5c17149298ec2 0xd1a4e6c4c305c7 0x140c3b449cb9396 0xe3c28885251396) (w 0x13541a483cf06fe 0x12dc009875d09de 0x1a8c33986a511c6 0x6d401d88aa93cf)) (q (w 0x251c147889d036e 0x95c38580d502c6 0x1d5420983150402 0x1d642a88553135a) (w 0x15e414b82b50586 0x163c2ca88ff0aca 0x1d8c1aa86d313ce 0x193c25b87270eb6))))) (q (q (q (q (w 0x1a9434285bd0b8a 0x1d944e6876b0ece 0x95e009875d0ebe 0x1d642a980a30ea9) (w 0x165447f8565055e 0x10ec26a84ef0b1e 0x128c4c986d30272 0x1a1412b83d7094e)) (q (w 0x1714352864f11c6 0x1d944e68767096e 0x1d7404e875f1252 0x2763b587610026) (w 0x1114220801d06ad 0x1d8444f86aa8147 0x15f209cc76b013a 0x1d7a12bc3470a5e))) (q (q (w 0x1341e841398272 0xabe1cd8523009b 0x25dc4c189d50d69 0x1d741e783d10692) (w 0x227c4ad83158026 0x4e4009875d072e 0x27ca09cc09d0ec2 0x2c44dd43558722)) (q (w 0xe5c40e84731253 0x1104505882692ef 0x11cc20380f30162 0x1d7a413c397103a) (w 0x1dac18a86ab8d56 0x257c4b181c6862b 0x13941e981e10046 0x44c0d2496389da)))) (q (q (q (w 0x101c4cb84710eb2 0xd7422084471122 0x209431d89630692 0x1aac009875d1212) (w 0x4c3ae83150732 0x6963b584c50d56 0x13bc29d88bf0b09 0x227c4ad81a4862b)) (q (w 0x69609c809d0ec2 0x1d6429286a91085 0xf4c1bf895f0a22 0x128c1eb8767079e) (w 0xe94022860c8d53 0x150429285110a26 0x104c00d84ef09e2 0x110422384d50816))) (q (q (w 0x1da4354834909b6 0x227c48484a307ae 0x1d74393875b0ec6 0x171432784b70026) (w 0x1a9447188250c76 0x1db43b286a30ce6 0x4e40d2876b0ece 0x26b200dc09d0ec2)) (q (w 0x135a022c2ff05f6 0x50204ec4f3036a 0x50a09cc70b01e6 0x255419e41a581aa) (w 0xb6c20e8346867b 0x128e1ae83591122 0xc2c18c89690eb1 0x1aae1db89288d53)))))) (q (q (q (q (q (w 0xf4c4aac34912e1 0x1bb24adc0130eba 0x107c385815713b2 0xa2a4b1ca1100f2) (w 0x15c42ae4969852e 0xa2c06b81ba8ae3 0xf8c45a40d7851a 0x25c61a0898e916b)) (q (w 0x26024c7c1e30a8d 0x24224ddc56f129a 0x15bc2c9890313ba 0x151410a859c939b) (w 0x1b4c15d89ad0a6a 0x240c4dd89cd08aa 0x1d843b6856f0b26 0x13b24ddc7690036))) (q (q (w 0x1ff24e6c8910046 0x27341e949d581aa 0xabc1a384a3083a 0x142c16d84bf06aa) (w 0xd5613a8264855f 0x111407989b70ebd 0x265c33e875713aa 0xc2c3aa83091086)) (q (w 0x265c41581428613 0x4144e044a39086 0xe5c0a081430ebe 0x20ae1e983cf00be) (w 0x210e2bf889f1211 0x250a157c529055d 0x1e44d4870b0a66 0x250e1f883d312c6)))) (q (q (q (w 0x151428585750cf1 0xfc429987530a82 0x26b413a859e8cf3 0x15042a385350496) (w 0x15cc2b0855d09ba 0xf4443989de8ea7 0x1104508875f0c6e 0x18de203841d0832)) (q (w 0x18dc2ae87530981 0xd2433c83470ae6 0xfc4157889f1286 0x15fc42189830d6a) (w 0x1582157c0130eba 0x26b4448857504c6 0x13ac29a88990046 0x249231bc4fb0a82))) (q (q (w 0x26a412686798a52 0xf4c4af89630eb2 0x256a126c3e90682 0x26b44af85750cde) (w 0x14d4260824b0eb2 0x227c41e8361125e 0x9341ba835b1216 0x1b4c35a8035106e)) (q (w 0xfa442189931306 0x26ec2bf82af0686 0x1d84009875d0ed2 0xd741ea401b8036) (w 0x208c31a8826806b 0x1d8425486570c9e 0x4c3ae897707ae 0x16141b7854c849b))))) (q (q (q (q (w 0x193c34984a9055f 0x3cc20d847086c3 0x8c1a381411122 0xf4c27684fb00be) (w 0x7c428b454d89ca 0x1d4e20f89d88cdf 0xfa427d897f09d5 0x1064448834706ba)) (q (w 0x11cc2388399071e 0x20bc407860a904f 0x2d40be812e8c17 0x182c0a086d30bfa) (w 0x17f602f80790e16 0x147428f839b03f5 0x182e29483ad1032 0xdf44d681df09d5))) (q (q (w 0x177c1a3857909fe 0x11f437683ad137e 0x1594349858483bf 0x78405182070c6a) (w 0x13b4272860f09de 0x15f41b2851910ce 0x11ec3ad876304ae 0x133c3b5840f08f2)) (q (w 0x22fc22645df8eda 0x177c1a1881f0a32 0x6c23d875b0ec6 0x1d7c3b5840f0ec2) (w 0x11363b680130a1e 0x1d741e7839103be 0x1d8400d875f0026 0xe4634a84a883bf)))) (q (q (q (w 0xeb440c89730a41 0x146429788ee8a33 0x23ba28cc76107aa 0xcfc1b285190762) (w 0x11ec3ad87630afe 0x143c3b0801b08f2 0xcfe26780130eba 0x284403c81390bf9)) (q (w 0x183c051413980be 0x11341ea451990ce 0x1bb412b88a50272 0x14641b2875d08fa) (w 0x11ec23c84cf0c6a 0x1d8c3ad80130036 0x208c3278681067e 0x1dac3af840f0cae))) (q (q (w 0x1d840ef83d70952 0xb94180869e83bf 0x103c4aa81de84af 0x95a0efc75f0ed6) (w 0x150c304833f845a 0x28042a884fd0d0e 0x230c25a85a10aca 0x1bb40ef860b0a52)) (q (w 0x103c3b0801b08fa 0x4c3ae875f0ed6 0x1136305876883bf 0x4c3ae81df0986) (w 0x77e3af87610036 0x85c4d68337038d 0xf5c2a3854103b6 0x110431c86510952))))))) (q (q (q (q (q (q (w 0x1394273834906ba 0xd144ce41db89f2 0x95c27e88d88bbf 0xd842b2859f040e) (w 0x110431e86350c12 0x1d8c2ef89a90692 0x1db423e86ed0eb6 0x11e4267876903b6)) (q (w 0x77c262801b08f6 0x1d843b5875f081e 0x10322fec0130eba 0x13b427281c10a76) (w 0x16142b289971166 0x14641a4836b0b16 0x18d440084450882 0xf5c254864f0ca2))) (q (q (w 0x1db4267875b0ec6 0x26b20e0c75d03b6 0xd1c2d0857b0a6a 0x13f427d8a01040e) (w 0x17f20edc47d0dda 0x11ec00987690382 0x6c23e86ed08f2 0x1d7c3b5840f0ec2)) (q (w 0x16e20e0c1df098a 0x27c30b89eb0716 0x11042ab801d069a 0x190c3398683088a) (w 0x12dc41286a30c76 0x77c3b381c10eca 0x11ec393875b0ec6 0x103c3b0801b08f2)))) (q (q (q (w 0x165200ec75f0ed6 0x81a04fc5010586 0x23a20e0c3ad0bce 0x6c04f81c1098a) (w 0x11343ae41c18ec2 0x77e00d87610026 0x12dc351868302e5 0x1d9426181df0ece)) (q (w 0x1854369868d0382 0x114c44f845108aa 0x11ec23c840f003a 0x1d843ad87630ebe) (w 0x227a00ec76b0036 0xe5c12683bb137e 0x74009875d0ec2 0x77e1ac89f68383))) (q (q (w 0xd741e588990525 0x15dc27284e70b22 0x77c4e2834709f2 0xd842a782d28527) (w 0x172c17584810bf2 0x1d643ab86ed0b9a 0xc2c18881130282 0x52c0e388910e16)) (q (w 0x1d6c3b1805f0046 0x1dac20584cf0ec2 0x1db423880f3111e 0x101c237838f0526) (w 0x13b40f0801d0036 0x1314009875d09ca 0x202c18a440d8382 0x139420683d307ae))))) (q (q (q (q (w 0xe3c149876d0ec2 0x704262840708de 0x4c3ae801d0ed2 0x80c0f888aa862b) (w 0xb4c16a81d504d2 0x34c1758327064a 0x18d4251813f0eb2 0x193c30488230b86)) (q (w 0x1c9c3ad87630cae 0x2162206c0130eba 0xa5416982970a9e 0x128c3ac831d05d6) (w 0x1d5c2e585f70c6a 0xa54022831c8bcf 0x162c2b282970b3e 0x12ec2f3869306c2))) (q (q (w 0x133c3ad876309de 0x1db4079876b0816 0x704262838f0526 0x46c479846f0796) (w 0x1bb424080af0156 0xc541ae88910226 0x1d742038471111e 0x6c3b0801d0026)) (q (w 0xb4c2a782ae852b 0x180c30285f71002 0xc2c3ac82eb1272 0xa542a3893d045a) (w 0x102c267875b0ec6 0x13141c782930eda 0x103425484810ed2 0x44c376811b0eae)))) (q (q (q (w 0x23cc385888f1122 0x11bc18a83cb06ba 0x6c203847101e6 0x1dac0e087670826) (w 0x1d84009875d003a 0x13f444c84e6852b 0x1da418a83cb052a 0x101c23781c1098a)) (q (w 0xa5600e80130eba 0x282c0a081170e15 0x2322157c05f01e6 0x15f42c285390436) (w 0x207c2e283430d26 0x146218ac4e509de 0x110425483670756 0xd1c31c864f084e))) (q (q (w 0x153427d85cf0b96 0x71c18c870b062a 0xa4c0f080230eda 0x1d6c3b184ed09ca) (w 0x1314267801b0ec2 0xe641e982950382 0x4c3ae83cf071e 0x8e14a8955003a)) (q (w 0x8c149c3d7102d 0x279444f40238ec2 0x743b081c10046 0x26d2011c0130eba) (w 0x14941a484d509de 0xabc28883d707a6 0x170433988e30952 0x209435186a50c9e)))))) (q (q (q (q (q (w 0xdfc3b384b70b8a 0x1d842378471103a 0x1d9400e80130eba 0x24a214ac76b0046) (w 0x1a0c25488c707ae 0x1714351864f0ce6 0x1d841718767096e 0x130c009875d003a)) (q (w 0xa543b580230eca 0xabe1db8346852b 0x5cc385843d128d 0x1854318868d13b6) (w 0x1d6c3b1845308a2 0xa54217845f0ec2 0x231c079891f0bf2 0x1a8c34184b70ce6))) (q (q (w 0x1d940e087670036 0x7600e876b0046 0x6c00e84bf0899 0x1d7c009875d0ec2) (w 0x15042838a008047 0xb6c3b485290b42 0x6c23e86ed003a 0x5ce3b084a907ae)) (q (w 0x52403e80a90259 0xe6c385805d0296 0xf4c1e7882b0272 0x5cc20384410692) (w 0x18ec25483d712e2 0x1714412864f0b82 0x11f437680130eba 0x1f63b0801b075a)))) (q (q (q (w 0xb6c28383e91079 0x230c2d085591402 0x11f4376860b0a52 0x1d7c011807c8153) (w 0x118c42d85608047 0x17dc31a8441080e 0xb9412b87570c06 0xd1c2b9859f1282)) (q (w 0x151c1a48359045a 0x1bb4009875d1352 0x1da430381db08fa 0x6c3af801d0046) (w 0x1842d7407d8ec2 0x1ff441780d3019a 0x22cc2da83190e16 0xa5c2c8876d054e))) (q (q (w 0xc243ac8325045e 0x208c393875b0ec6 0xb9412b81cb0eae 0x18d42cf82071282) (w 0x195c32785730c12 0xfa425486b5068e 0x76c03e83d707e2 0x4c3ae87690c0e)) (q (w 0x1d7c23e86ed003a 0x142a03ec7610036 0x4e61a385331302 0x4e41b183450745) (w 0x8142dd414992c2 0x204c0e5832704de 0x26b42308515045a 0x149429a85470eda))))) (q (q (q (q (w 0x15942b785750882 0x185c1a4890b06ea 0xd0c1b289a90222 0x128c3ac81490682) (w 0x19cc25483d70ed2 0x170431d86530c06 0x130441285c50d46 0x1c9c3ad876300fa)) (q (w 0x11ec00e80130eba 0x1d9c3b0801b08f2 0x81a011c75f0046 0x7444f856f1206) (w 0x8c3b0801b0ebe 0x214c3558a048047 0x214c494846e80fb 0x7144434111871e))) (q (q (w 0x224413289ad06ba 0x158416e80af04ea 0x24a20a5c88f08e2 0x107c1a3882707d2) (w 0x14d4299814b0832 0x18da0a5c59b0b3e 0xf4c27283990ab2 0xd1c1ac84fb079e)) (q (w 0x15cc45a85730222 0x1d7401187690296 0xcfa0a5c01d0026 0x171418385470c06) (w 0x9944d6830b0a0e 0x107c16c8275068e 0x14e42ae855f0832 0x86c009875d00fa)))) (q (q (q (w 0x1d84149859b0b3e 0x8c00e824d0982 0xe74220407d8296 0x14440f784d10b76) (w 0x13bc2a085250c82 0x12a42c2837f0756 0x19cc15482a708ee 0x170431d86531002)) (q (w 0x209435286a31026 0xc4418587570eb2 0x1d84393875b0ec6 0x9343b380130eba) (w 0x1db42b287650046 0x15cc09c83650ade 0x740a5876900fa 0x128c45940238036))) (q (q (w 0x209440985c10c76 0x159401180130eba 0x7403e856f0eda 0x1f42b98769116a) (w 0x8e00e80130eba 0xb044d8821b060d 0x1b4c2cf8a010576 0x15bc4c089030b26)) (q (w 0x74011889f08aa 0x106c4ec401d8ec2 0xe644454023868e 0x111203ec3d107a6) (w 0x2240744139881e 0x25a2044c1350156 0x191407381b30bea 0x2244235802f005a)))))))) (q (q (q (q (q (q (q (w 0x53447e837f01e6 0x11141a480bf07aa 0x4340a6402d8882 0x43605f8997063a) (w 0x25404981e51401 0x12e02580570262 0xd240a5c40f0881 0x2240fa414d87a6)) (q (w 0x1d6405a870b0602 0x5344af8a1100f2 0x127c0a789930da6 0x6c23e86ed0942) (w 0x4c3ae8761003a 0x1e641286530c76 0x265c086802d0639 0x97405d840f088a))) (q (q (w 0xcf43aa86d30eae 0x127c0a786a91326 0xd1c412863b003a 0x1bb403c83e507d6) (w 0x1dac00d876108fa 0xb6009875d0ebe 0x22c3ac80b70be5 0xd1c016895f1422)) (q (w 0x53c03c83e507d6 0x11f4376876b003a 0x1d7400d87610ebe 0x181c0a4402d8026) (w 0x1e63af80a90682 0x2261e8804b0745 0x24bc1ba81db0291 0x26a4044895f0eb2)))) (q (q (q (w 0xfc401680a900f2 0x1bb43b489830d6a 0x4c3ae875f08fa 0x6c00e849f029e) (w 0x8c03e401b8ec2 0x115a011c3d306b2 0x28443ac8113016a 0x235c288402d92be)) (q (w 0x1a8c471867309aa 0xd243b284b70d4a 0xf441e9802306fe 0x4c3ae89770ece) (w 0x1b4c0a7802c8047 0xb627a86ed1326 0xbc03986a1012d 0x8c3b587531122))) (q (q (w 0xfc4088802d0096 0x264c369814f0ed2 0x13d437680130eba 0x26143b0801d0036) (w 0x50a00dc01d0ec2 0x53c0bd870b018e 0x1d7443c898a803b 0x9b2009c01b0026)) (q (w 0x1142d0859f0a66 0x165a00dc5030a0a 0x92434d89ad0af2 0x6c2a085470a6a) (w 0x1db42d687590047 0x112016c7690b52 0x1672025c5a11242 0x90c02289ad0af2))))) (q (q (q (q (w 0x1652039c5431242 0x6c03985350d36 0x1db4039c5ad0eb2 0x1e63b087690b52) (w 0x246203ec0130956 0x14ec2cd4089818a 0x15dc2c788a90aee 0x13f4261408b9152)) (q (w 0x16844ca804b008a 0x17541c287671262 0x61c38586ed01ee 0x1db42d5875902f6) (w 0x3e4257814f0116 0x1da403e83f307f2 0x4c03c875d0ebe 0x1e62e182d48097))) (q (q (w 0x167c2cb82bf0089 0xfa41a385770036 0x1da4011801b87c6 0x16b42d487590eda) (w 0x259c011c04b0026 0x8c3b0804b12ba 0x11615f85948047 0x1d8400980730ed1)) (q (w 0x12c04587688097 0x18940e8404b80fa 0x7420385d108de 0x63436983d71266) (w 0x12bc0bd870b00ca 0x1d742d587590046 0x1f43b483ff0d6a 0x12c3b685a90ec2)))) (q (q (q (w 0x6c3b4401d8026 0x6e2d6802d0eb2 0x6c3b0895d12ce 0x16a44a987608037) (w 0x4c00e801b0eda 0x6e1da805c8027 0x207a00ec0fb08cd 0xaac3c24023897e)) (q (w 0x12e25f8522805b 0x1ce07e81010b71 0x1f617382a50649 0x1cb2054c3f71105) (w 0x13aa05bc00d0016 0x88c2a240f98442 0x2de00380b6821b 0xf52088c31b0ea9))) (q (q (w 0x21942b5414980fe 0x5ce2a484e2829b 0x5ee23980b108dd 0x1c320e0c3030b3d) (w 0x139a0e5c771061e 0x2141e941d1837e 0x11ac43a844083b7 0x81e1f784b083eb)) (q (w 0x24c04a81e5003d 0x4c40538134803f 0x85410b85a0814f 0x7260f081c88443) (w 0x172126c2150a89 0x176096812f0432 0x95e07b84930281 0x226a137c1b309d9)))))) (q (q (q (q (q (w 0x1002149c1ab046e 0x9e413242958762 0x21aa152c5630aba 0x7840e342c18636) (w 0xc9a0e3c4e509da 0x1d8216dc2eb02d2 0x269c28e42c18582 0x122416042dd8a46)) (q (w 0xb8e12e85548583 0xa2a180c6830aa9 0xcb4162428b84ba 0xc262c9890304f6) (w 0xd1a188c35b119d 0x234423843159202 0xcb627c84e68633 0x154a19ec4b70f89))) (q (q (w 0x140c2a0433f896e 0x14c417a859c86c3 0x240c41c82730342 0x157c2ae80b30b26) (w 0xecc291439d8ade 0x35422243ad8a3e 0x1c440b086ba8767 0x3d437a43b58f3e)) (q (w 0x1c021f5c7890e2a 0x10363ca872101ea 0xed2217c52d0a3d 0x11360a780991062) (w 0x193222bc0d51231 0x1cc2231c00b000e 0x11de006800b000e 0x34003800b0c01)))) (q (q (q (w 0x2c00687348913 0xbdc1af449f800e 0x128625f84ec86bf 0x139a251c34f0f41) (w 0x14d414944b1897e 0x7dc298851e8977 0x138e294854289a3 0x1dd227ac3850785)) (q (w 0x12dc3be4519869e 0xe1c1c0869c8a73 0xfd41fd8346870f 0x8ec11b848887f7) (w 0x15660fb842e8a9b 0x1756122824b0911 0x179e29489d11185 0x14d449282370e15))) (q (q (w 0x17f627c85428be7 0x11c2126c5350499 0x21c1cf8005023e 0x228c26f822b009e) (w 0xc1417a8211085e 0xfcc2d082150a86 0x22a42bb82930866 0x13e29a870b0b36)) (q (w 0x2094321840f08d5 0x1c5c24880fb070a 0x21dc027871f122e 0x15cc21985770e46) (w 0x1ba445483f30b36 0xbfc17a870f060a 0x13e29a85a10e2a 0xdc14e80f10da1))))) (q (q (q (q (w 0x47c18b80030e1a 0x6bc239817b017a 0x11f438b82970356 0x18243298325094e) (w 0x16b41a285a7104a 0x1c642008193052a 0xf5c385804f0582 0x1ac40b482f505ca)) (q (w 0xbfc38883050dd2 0x13e29a85f30b42 0x1594043c4530721 0xf5c4e5859b0e4a) (w 0xfb438c82c107c6 0x1c642d6854309de 0x1ac40b4804f07da 0x1c4418286e9042a))) (q (q (w 0x14d42f985a105fe 0x11c4029811e809f 0x13bc043405388de 0x166c2b287250a86) (w 0x1c640b685ad1396 0x13c1ff83f70582 0x85417f86e90e22 0xf5c2f985a1060a)) (q (w 0x15e42c7404f8a6a 0x2f6282898e810f 0x154a217c54d0e15 0x115440b44a78c26) (w 0x16b40b7854707ae 0x1b4446a82c10e32 0xafc16181e30e22 0x141448185950aee)))) (q (q (q (w 0x129a0f1c2f30912 0x1c3438e825d1126 0x13140ee82b309ce 0x159428288150b2a) (w 0x78c387856f0e46 0x16b4022871083c7 0x126c160850503c6 0x15dc48140459206)) (q (w 0x116022871911aa 0x15e40f1c27b0b3d 0x1536294859c894f 0x17ce2bc84a70b25) (w 0x11a2022c0450912 0xff41a34607870a 0x184e32f84d48c17 0xf42027c04f0a89))) (q (q (w 0x1ec1e84635872e 0x1984353463787de 0x116436b463d896e 0xde428646418f32) (w 0x114c22c86de8c8b 0x1b9c22a87d68c9b 0x544501464d8c9a 0x1ac40b887188ca3)) (q (w 0x15ec1a3465f9062 0x198618687548af7 0x6a25ec2170979 0xc2c330401b8092) (w 0xed632f83b48093 0x68232fc4931321 0xfa41b041a1801a 0xece24b83b28d03))))))) (q (q (q (q (w 0x249a09cc48f0271 0x1244384468d8922 0x1a6e24c88448d2b 0x27a234fc493105d) (w 0x5444d746a1892e 0x69624b81a48d53 0x11320a3c491028d 0x123c0fa444d826e)) (q (w 0xe462d4839083eb 0x372355c4990d65 0x52a06dc0db000a 0x62406d40dd891e) (w 0x171c035414b82ee 0x1408f406b8002 0xfec25641778006 0x1ace25b84d68b8f))) (q (q (w 0x72235ac39708e5 0x7fa015c02b09c2 0x72628d80550426 0x7d2270c0550b61) (w 0x7d61e8834906fe 0x7ea0b3c1670de5 0x7ee28f851d00aa 0x1bb6041807f0c01)) (q (w 0x1c005800d0cd5 0xd7e1af84ec8e13 0x13a385c3850a2d 0x14d42d0404f8a6a) (w 0x2c00681a28e4f 0x340ce4731800e 0x17fe2ed85fe8eaf 0x165201ac0830069)))) (q (q (q (w 0x1a0c2a9475f86f2 0x1d961a787148ec7 0x167a3b3c25d0519 0x1c3364769922a) (w 0x67a405c00d0016 0x1ce2407c00d000e 0x1ce6006800b000e 0x16662c885990a85)) (q (w 0x168240cc5050b29 0x15dc413c3470a66 0x20ae2ca85030b26 0x1a7c417c0f50ded) (w 0x13e449e48318282 0x210e18689ac906f 0xbee41582fb05fe 0x21163d883850f7d))) (q (w 0x1662417c105105d 0x20ac17d82490a0a 0xae429a88428493 0x210a17dc249057e) (w 0xae612482bf0572 0x9242a1858d140d 0xbec15c82ff0486 0x487)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1425502),(13,111611974123661),(14,104575551798932480008347677),(15,62871485144761566481203340),(17,74962367014719950362837190),(18,114363102478471),(21,128106460790951),(22,9150404751430072582169),(26,1040445326933483655),(34,1121528809910419486),(36,1581110),(37,1094503917571096746),(38,936862535503929483),(39,1085464278830661662),(41,8080619762471717273746),(46,61661120465599488792330378),(53,193138594659002634868287946758),(57,123615100291544634567647238),(60,1950091627960025114),(62,96718788228419618550841369),(64,1342130966025822218),(67,16712007861),(68,232749654376493142173167067150),(69,136905372737745),(78,13208413748962376736809),(79,136904701190297),(81,846849518089057878094476066888),(83,846764701413171340),(84,132504909906065),(91,819754099772031030),(94,1121528812326559913),(103,111830102944381927290249266),(107,93702598165047054264844328),(108,1058470171944501387),(109,100066162573463),(110,1540294300586934342),(124,1044962120431968431),(134,1085497266528444559),(136,12215115830),(156,1540294300586934294),(163,4722884453457749278799),(164,932356186829086859),(165,869294794446397585),(166,12654903332112488210463),(179,7084252339176946802713),(185,124807925784691),(187,837756402579759239),(189,14698496147),(191,725165861937872960),(206,91819019944070),(207,94018043199622),(208,98968060395688),(209,124804368777350),(210,1288059732145463310),(211,14905419600110310195234),(212,99515601338502),(216,194621209362531),(220,1324087979945549830),(221,1324114368224616454),(224,16376045725),(227,8523413684433464967302),(228,130305752514731),(229,100059853537310),(232,1044962122311000233),(233,891425031574011810672575840326),(237,936862535235526815),(239,1121523315976560841),(241,16376078517),(249,2332724719933924086383570313297926),(250,515045625596326953935000191002),(253,8707921672960638042284),(254,1053944579064430763),(255,1053944578930204810),(259,123708950970513),(272,1450157),(281,30225064172449968842620944),(289,16712081601),(294,132505111339181),(295,7084382987553988771984),(296,8855301946026721869968),(298,16616688732438838669006218255830958086),(299,10551947455322220896270),(306,837769598330101906),(310,136905641001160),(311,127008761233447),(324,12322848430735546228806),(325,11437499272096421175334),(329,9150670557827942441133),(330,8265082710607321956496),(338,8966135548799832473746),(343,130306356682952),(352,1835103),(355,1116998273120780461),(365,96718788228419618215272465),(366,8670987639222433071242),(367,1121528814205984976),(369,13651113095329265180727),(375,129207314391179),(377,16711639221),(379,127008761258150),(384,1878064824006098994),(388,9187577530932499062936),(392,1085481323139809415),(394,1094495119666118810),(396,120410818969754),(406,1121528813870399654),(411,136904768413877),(414,8634058074443668545626),(415,13651113095330943262770),(426,851282596369686674),(427,12027736546106405347334),(431,1040455772562309254),(432,1121528814205796553),(433,8486439136441965019275),(440,15200693613226860347424),(443,1121528813870252208),(451,247615513981987629636415406086),(454,12175256455500821782538),(456,299616552193190518950048956448),(458,133605830860978),(462,1121529913650462902),(464,8929278094398979686604),(470,129207784546474),(473,1540279456575709215),(474,1008911880251637793),(477,133055605539018),(501,7600896314770914394139),(509,123709286916241),(516,1085497268139172013),(518,1080966175754780699),(523,12470512453668838203410),(535,1085466478122352670),(550,554660008826812758685718421535),(555,28411823044005510519185422),(561,8929034874177625145458),(571,837768498281513018),(580,810742502202261534),(591,864790096045736000),(592,1094503917571063974),(593,1035933472713662528),(595,16711622837),(600,1094503917638443174),(604,194620672491619),(605,1117025214175502509),(606,130307833077937),(608,15705358563),(609,16242229475),(610,16242262243),(616,129207784300717),(620,132506721845329),(624,8486434613047034208390),(625,132506923630768),(634,100949253964441708053258310),(635,1621361843598065704),(645,9150670557827942711496),(652,927841585709244470),(659,200118431744044),(668,8486321992267675230262),(677,931039717589282765552942252104),(678,134156593750204),(684,1085496717980590253),(693,12986944725439260139551),(694,1675405039931916340),(696,1121529913046376658),(701,134703866249397),(702,136355684122836),(704,111830102944390724457275474),(723,28992077918),(727,14351864145614343323654),(728,1035941727305842822),(729,14499438098204019736582),(730,14315123789751604543522),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,3449143),(735,3481959),(736,3514655),(737,3547451),(738,27717009502),(739,123709286514833),(741,3383583),(745,9150593972441799458873),(746,8892141388778314014750),(747,14499591230488700059682),(748,262473513392650549699564290058),(749,14794739135668052885538),(750,14499591248083033849922),(751,136355684163789),(752,120406859243667),(753,3186983),(755,16175161525),(757,4722803383716721328160),(759,136905305669845),(760,3383607),(761,2039989),(762,3547447),(763,3383611),(764,3416379),(766,1121528814205984944),(767,11695686131284848214050),(768,711649014735487006),(771,104576031423286146071388186),(772,3547457),(773,1085484072456257681),(774,2028448957264014187361744988487686),(775,3187015),(776,14647165200672710262850),(777,1508763056686776390),(778,14942313105852063088706),(779,15052993570294320398402),(780,3285353),(782,1035908187906162790),(786,3481935),(787,3514703),(792,247616118703174372530829410332),(794,1058466322915647630),(795,1013423729169260689),(796,3449175),(797,3514711),(798,38689869460746878073749542),(799,2842911),(800,1116994972370542650),(801,3514715),(802,1117024664621293736),(806,136354475475033),(808,86441664338046867269173273),(809,3514721),(810,134156190711981),(812,131951194357894),(815,12765561280205473407007),(816,12953501750),(817,2941275),(821,1116972981198831736),(822,1053922586415644778),(823,13355924648406880313355),(825,3416427),(826,3481963),(828,132506923376816),(830,1288059732145463322),(831,1933493),(832,1121528814205788361),(833,3416435),(834,3449203),(836,133056679338189),(838,104576031414278396255133725),(840,38689205292378633242099729),(842,12322906983029065515087),(843,576509135513116703),(844,110025605509579661912916011),(845,10551893412126692425745),(846,247615513981974117185715519494),(847,10551947470165694996494),(848,1540294299177181203),(849,27918336094),(850,28186771550),(851,28455207006),(852,1288079523287638041),(853,38688983904428153849298975),(857,13208386729564038815782),(858,129207314800794),(886,7637740263321761865758),(900,1116991675178483832),(901,13355924648408021327914),(915,16174776493),(916,4722848424660730249295),(918,819735405792378934),(920,124806650757288),(922,864771402066083904),(924,927840490828922958),(927,1008886590141939808),(929,4722789856972772933664),(931,96718788228419618752167965),(933,70730646931628794983317704),(935,136905574195409),(937,133605360902291),(939,6641602578041531351174),(943,136903225057464),(945,1878064824006230066),(946,927828391569711134),(947,11437499272096421175318),(948,1999021),(1017,196819561537571),(1018,113813011112078),(1019,2629919),(1020,11843233051280771596310),(1021,4722789856972772868128),(1022,10551947470165694996502),(1023,5801383230797183359292692140400662),(1024,3449209),(1025,3088705),(1026,11843386222602074521656),(1027,8264979067335235330075),(1028,1094503917638443206),(1029,1053941280395296874),(1030,2596448045819348736853068325781536),(1031,810742502403670154),(1032,316941969755170267668999782422),(1033,4722911482202540408888),(1034,136905372819625),(1035,4722803383716452892704),(1036,136905372401833),(1037,4722911475605470642232),(1038,129207314825423),(1039,9150666051479267770566),(1040,116562259992721),(1041,3547423),(1042,28723642462),(1043,132505379864764),(1044,1080949676838461499),(1046,6490910862178492698276088439570464),(1047,981870484633411611),(1048,708167594684214036332414230542),(1049,11437526296992653131814),(1050,9150670554527931408584),(1051,75264524642109965081100456),(1052,837771247731761298),(1053,2629947),(1054,132506923630800),(1055,132506923581642),(1056,136905574195401),(1058,8265123242997524987979),(1059,1008911880251514910),(1060,1008911879848861720),(1061,2842939),(1062,2580767),(1063,1008911882130563130),(1064,1008926176184377434),(1066,123709286916303),(1067,13825720415),(1070,2810143),(1071,28413003703170326669246486),(1072,1292563883072307222),(1073,1117015865104736310),(1074,2892119),(1075,14315123807345938333762),(1076,16712097976),(1078,136905506963634),(1079,1094504467595583658),(1080,12987084341976316379168),(1081,3416411),(1083,1116998271308406814),(1084,123709353738368),(1085,136905372737720),(1086,16712098024),(1087,2744607),(1088,24181431293125797785845777),(1090,136354475802753),(1092,1085494517078286505),(1094,16309387477),(1097,8929278060856559296542),(1098,8634085096041432768608),(1099,8265123215508995563547),(1101,9150670557827942449320),(1102,4722789838828884639758),(1104,38689205292379185615208470),(1107,1040445877024571527),(1108,132506252378321),(1109,2028404384168011861222355525255174),(1110,9150639008432972570679),(1111,936862532081139847),(1112,1116976274834137143),(1114,132505379938511),(1115,1058466322848465038),(1116,72846488503903778604712080),(1117,96718788480624496352821280),(1118,132506923581610),(1119,1933429),(1120,792320315233406496654588575776),(1121,16376537323),(1122,7084261359569871495198),(1123,111838994743435552883564642),(1124,1540213),(1125,11585073225236054728730),(1126,134706416476306),(1129,1085497268072218825),(1130,16175079636),(1133,16175079631),(1134,16711852220),(1135,9150449786876590481433),(1136,12885426206),(1137,3449191),(1138,7084401006900703273116),(1139,8634112159971199967296),(1141,16710967353),(1142,7084382990303103352984),(1144,1914089222441615402),(1146,13825851487),(1147,1933373),(1148,1085496717980950733),(1149,4722789854223926706202),(1151,136904768495769),(1152,133605361361050),(1153,16712106153),(1154,86745150360733360006561824),(1155,129207784661197),(1156,4722803383716721393696),(1157,132506990485703),(1158,2028466290842674116885172300431366),(1159,127007620407462),(1160,1099011915513651410),(1161,1292566082363932698),(1163,1053962723422486732),(1165,1080987619922919581),(1166,7505387856700126030729720984199195),(1167,1630361895557636173),(1169,15101141191),(1170,132506990485680),(1173,86441664356061815668711446),(1174,15839223981),(1178,28413003703182971120115738),(1179,871548476862227118711013711904),(1181,38689094625413994817773590),(1183,15772237997),(1186,1013422079767593088),(1187,4722789838828884672534),(1188,1103511116020621519),(1189,15101075609),(1190,1121530463809020113),(1191,1612416766616289350),(1192,4722789853673566847002),(1195,4722789852024635015190),(1196,113813010128967),(1200,1035942277397692616),(1202,136904768413865),(1205,15772115117),(1206,259998239548003133278107533346),(1207,11584848044704326213661),(1210,136904701657257),(1212,1044962122311254216),(1213,1040455772629418119),(1214,136905574195431),(1216,16712098028),(1219,14698102859),(1220,1396146674501828639),(1221,15101231311),(1222,132506252378272),(1226,8707921672962785788108),(1228,10551947467966671740957),(1229,1085497817022742734),(1231,4722789856972504432672),(1232,134156526633164),(1233,133605831123122),(1234,232756606401022273084432007182),(1236,8634058125577939419334),(1237,12507189738243388162054),(1238,98967724851368),(1241,1878060425422848074),(1243,14698102867),(1244,14697521179),(1246,8892389113699881304268),(1249,2068998919981883390543564107759622),(1250,1121528264315732168),(1251,14698561563),(1252,14698496027),(1253,136905037021384),(1255,14697521227),(1257,3039579),(1258,10551947470167238508575),(1259,1630433372470599754),(1264,13466573562360965169186),(1265,133055605498061),(1270,1121529914053001416),(1271,1666395641519816795),(1272,1085494518957547718),(1274,1121528814004502732),(1276,1089991520575693005),(1277,4722888963654916227154),(1278,15772000413),(1279,1085496718383653076),(1282,130306826453197),(1283,134156593365165),(1284,9187573055922657452232),(1287,134704336044232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa124c5a90bd5 0xae6005800d000e 0x1ba215fc5a9102d 0x1bc217dc0fb020a) (w 0x31c36a459981ee 0x1c30e482b81aa 0x118a30ec00b001a 0xfc42a34463801a)) (q (w 0x126624c89a49087 0x1942429c0d5051d 0x56c192485981ea 0x9c40d3485b853a) (w 0x2212435c4cd039e 0x103c17148758af2 0xd3c1c287e085c7 0x1fba3f0c3c7078a))) (q (q (w 0xa7c4cf48838b56 0xaec1618738910f 0x223e1a783c69117 0x6ea448c45d126d) (w 0x70c4bd4899839a 0x20162b28804913f 0x144a451c077114d 0xe5c0bd48a58cea)) (q (w 0x22ce1cb8024914f 0x1c6038839907a1 0x1642467c1010b5d 0xaec2c9459189f2) (w 0x1e603c85a691a3 0x123624681630e85 0x165246bc14f095d 0x268c21048d989f2)))) (q (q (q (w 0x3442d748e98ac6 0x23ce27e84e291df 0x240a47ec181095d 0x10b42b649158ade) (w 0x15b62f185b4885b 0x12ca40cc2c31031 0x9e42cf491987fe 0x1594461427984ea)) (q (w 0x249e2f383069243 0x13da494c56f0b3d 0xdae26b84db06d6 0x16d427bc0fd119d) (w 0x23be06588ee919f 0x155a497c5771169 0xe72216c553085a 0x2cc1324931897e))) (q (q (w 0x24de2b9859e9267 0x151a49cc5290a89 0x12fc1af493d87da 0x151c29b89f49283) (w 0xfdc30545378a8a 0x155a29bc5370c17 0x23e44e54943896e 0x234e1fe88d292a7)) (q (w 0x149a4aac9e10a4d 0xff42a343a98752 0x19cc28b495b89f6 0x12ba4aec4b70d46) (w 0xa7c377495f8316 0x259e03281a492c7 0x42e00085c90215 0x172605b85050f01))))) (q (q (q (q (w 0x25a619883350891 0xa6c4b8c2310651 0x354430867c92e7 0xbc62ff82f090c3) (w 0xa642da45ff84d6 0x19c034810a92ef 0xe762ad839c8217 0x156e10d82150bf9)) (q (w 0x22724bdc37b006d 0x92c2a3497f80ca 0x1b524c1c3f10a0a 0x1b62016c8b1005a) (w 0x1b42458c8b111be 0x203a46fc82b0192 0x15e4468480f8016 0x266423e890491a3))) (q (q (w 0x190c21e8466920b 0x26161a480dc887b 0x2424412843d128d 0x136627784d8887b) (w 0x263e38080f70f8d 0x185a4c8c5af0ced 0x10f223fc48108fe 0x13242c2443d820a)) (q (w 0xa7c3a14481899a 0x1dda2c2c7250e1a 0xe94234474381aa 0x11ec35185eb10e6) (w 0x4c602c8130874b 0x4c24c9c1050edd 0xc0c0974131860a 0x13f42a349978172)))) (q (q (q (w 0x267605c80ea9333 0xcce19883330931 0x141e12585071085 0x1aba4cfc25d11f5) (w 0x119a4d2c16d02e2 0x162a0f9c46903e6 0x162e2d6829f08a6 0x16da26dc34f09b5)) (q (w 0x258c38249a7807a 0x1dd414f87bc92c7 0x2dc14f8708935f 0x1c00686589363) (w 0x103c2ab49b58016 0x16410e49bb84ba 0x43e087866c843b 0x150a084c1090b6d))) (q (q (w 0x41c08449bf93ae 0x270616187308213 0x183223ac40708e9 0x55c379440b8816) (w 0x274623e86f2939b 0x11aa346c47d0d19 0x203a4ebc1030716 0x79e0f3820f841e)) (q (w 0x1a363c9868d0de1 0x23a24ecc2ff0e4d 0x55c48249db8342 0x58c0ae86d8920b) (w 0x58c0b786d093bb 0x2786181849e93bf 0x276e006873113b5 0x60e0c18241065d)))))) (q (q (q (q (q (w 0x21b216ec39705b9 0x14a40fd49e58342 0x4e442e87fc83f7 0x60e17e818293cf) (w 0x1d5e00580070ead 0x1e2a32ac2ff0ca9 0x1bda4f4c6f101ee 0x148a4f5c92b0ffa)) (q (w 0x115437149f3833e 0x21604286ec88ab 0x237a376c19510d5 0x1254447486b8506) (w 0x13d624884f4892b 0x2242249c49313ad 0x125c22b448b8916 0x223e0be84ae88af))) (q (q (w 0x2412448c4971269 0x132c4aa4487890e 0x20362d4880c8997 0x1232247c48f0fc1) (w 0x66412a448d8b5a 0x122e2d4848a84ab 0x2682303c4910c0d 0x16ac44347e18ae6)) (q (w 0x14de1228536910f 0x7ca46fc3050e4d 0xf7424a41f38922 0x2416109880e8923) (w 0x12523b2c7650e39 0x54438049358c4a 0x3ec3e149558e42 0x114c3c649d78dfa)))) (q (q (q (w 0x25564aa86e293eb 0x27de3f784530fa5 0x1f2a500c9f50f31 0x277c3884a0388fa) (w 0x27343884a0b93ba 0x4ae0be812a939b 0x4a4e8c9d10f39 0x58c3744a0d862e)) (q (w 0x27364e68a1182da 0x284e3cd81630e29 0x28563d081630e39 0x180639a81630c01) (w 0x269e0d38015134d 0x2432099c2770265 0xc5c3b6427780d2 0x6640cd85568edb))) (q (q (w 0x13602a804c8333 0x25c202ac40f1285 0x84439349438552 0x7ee0fd8971917a) (w 0x285e0d1819f1179 0x2302149c52d0525 0x1e6a296c5c50c06 0xc6c00944a38946)) (q (w 0x286613d83069183 0x2be05780b10ac5 0x1aea058c163093d 0x5ae4d286f302d6) (w 0x1c2205c4130815 0xc1c2cf407187e2 0x48c2cf49a58ed2 0x1b6e0ad86da9437))))) (q (q (q (q (w 0x1c8250ec4ab0581 0x10d40744497892e 0x28741f68496943f 0x245a24bc8570582) (w 0x157a42bc3450832 0x23b62c9890311da 0x2512510c175095d 0xc6c47a49458636)) (q (w 0x16944a248f5892e 0x23d41f383e1092e 0x1dc2160ca1d0582 0xb042c244979162) (w 0x57c0aa86ae8b0b 0x22c650987b08b4b 0x23d63e881630f45 0x1af24a2c1630f39))) (q (q (w 0x1af63d8879b02e2 0x1c7a4a2c9450e2d 0x55437b48f591ea 0xb044844a138e2e) (w 0x230616088c09213 0xb0442d80c50ff1 0xb0418680128ff3 0x287631f860690b7)) (q (w 0x1efa506c2c11419 0x14144b24945928a 0x1b6036866c9447 0x1ef2009c2c10025) (w 0x1e72512c79b0b56 0x1e92513c7cb0b56 0x55438c48839106 0x28a64e6879f0df2)))) (q (q (q (w 0x16d24adc23f12b5 0x1bc3004a2b854e 0x28b62d687a480df 0x502414c8290f49) (w 0x11da50ec2c1143a 0x4a122c2450496 0xc4c3ae4a2f8626 0x1ba40b486b09463)) (q (w 0x1f5c0b187248d63 0x1de40b1870c9467 0x28de29485a0946b 0x15024f2c73113c9) (w 0x16943584a398a0a 0x1ac60d9822a8b4b 0x50c147822d00be 0x182441185f50652))) (q (q (w 0xb0409f4a3b8582 0x50e1608142827f 0x12a2220c2c10881 0xb0425244a98582) (w 0x5061608140894b 0x11a20a2c2c10289 0xb0423344698582 0x1196160846488cf)) (q (w 0x1122223c2c1088d 0xb0422244498582 0x11ae160846a888b 0xf12221c2c10885) (w 0xb041e343c58582 0xf0e16083c2878f 0x22721e4c2c10791 0xb04495489d8582))))))) (q (q (q (q (q (q (w 0x255e16089569257 0x204a2e2c2c10b89 0xb042d348138582 0x1a9616086a48b4f) (w 0x2092351c2c10d45 0xb0435348258582 0x254616089508d4f 0xa224a3c2c1128d)) (q (w 0xb0405142898582 0x205e16088168147 0x18f200ec2c10039 0xb044fd463d8582) (w 0xe46160839093f7 0x17aa406c2c11019 0xb0432845eb8582 0x20c616088308ca3))) (q (q (w 0x216247dc2c111f5 0xb0444348598582 0xafe16082be910f 0x1fea124c2c10491) (w 0xb044ae47fb8582 0x10f6160843c92bb 0x1e21d2c2c10749 0xb044bf40798582)) (q (w 0x226160808892ff 0x27aa4cfc2c1133d 0xb0440d49eb8582 0x25a616089689037) (w 0x24ea42fc2c110bd 0xb04296493b8582 0x14b632188248583 0x12aa51ec5770e9d)))) (q (q (q (w 0xc343b5408b8116 0x111a520c7a7147f 0x21ac3864a438c76 0x21044f6486b9056) (w 0x8dc00948418ade 0xd3c30983c893db 0x291642e84488c27 0x115e38e84570ef9)) (q (w 0x291e1f9853b1329 0x166609f87fd0b31 0x1c8a524c0650285 0xc6c3b54a4b8636) (w 0x9f41624a4d8e46 0xb6c3fb8140858b 0x140c50742db81ea 0x21c2507c5950b26))) (q (q (w 0xf1a527c3d908f6 0x3d40a043c790fe 0x294611f86ca90ff 0x294e2e5864f0951) (w 0x295621580a50c19 0xdda52bc57712f9 0x293210bc2df042e 0x169a52cca4102c6)) (q (w 0x29760a28a5b9046 0x223c38181551499 0x28fc3d38a590faa 0x1b2c0af8a4c8e07) (w 0x1c0e51f87a70e06 0x1c0c372815b1495 0x1b963b58a3f0f4e 0x11aa381c1590db1))))) (q (q (q (q (w 0x4a4e9c55713a6 0xfdc4e54a3f8476 0x97443043fd87fa 0xf0e1eb83c29497) (w 0x1c92526c40f08d5 0x18fc2354a59808a 0xe1449f87e68c7f 0x149a52fc46b06fe)) (q (w 0x208c0a045279322 0xf1c52446298c52 0x16b415c43c780ca 0x236c4424991893e) (w 0x163c43a899094c3 0x1a042818a638a6a 0x299651687d28d03 0xc242cf4a679316))) (q (q (w 0x29ae29a859a94d3 0x29b63d385ab0fe1 0x1382530ca611105 0x7f40ff800300fe) (w 0x1f3c2d687a083fb 0x29be2558a6489c3 0x29c63e885ad0f45 0x29841f483e31395)) (q (w 0xf8c1a38577129a 0x1d2a1f1ca6107d2 0xddc2a385330a06 0x26423a5c9390a8a) (w 0x1672539c24d04f6 0x16363a5853d0b1a 0x150253ac8750b1d 0x2f4539858d14c6)))) (q (q (q (w 0x163646d8a6107c6 0x298e3bc85ad0ee1 0x15e42558a3f1321 0x29de29a853d0b2e) (w 0x168433f824d1321 0x150428284ab14f3 0xf8c3a5858d14ee 0x23040c843e394c2)) (q (w 0x1d2e1f18a6e8b1b 0x29842bb817514d1 0xf9c1f08347095e 0x29a61f18a650e96) (w 0x240c46885311369 0x1e52537c9a10b36 0x15dc5374a7784ba 0x29845068a690322))) (q (q (w 0xf9c1f08347095e 0x29a61f18a650e96 0x6042bb830911b9 0x27f44e2430994ca) (w 0x164c18482ad136a 0x29842bb8a691206 0xf9c1f08347095e 0xab61f18a650e96)) (q (w 0x1f82184c84d0cf9 0x101c20787ed1222 0x167c13d89b487c7 0x236c4da474b927e) (w 0x164c3b4827b1322 0x1f862bb859f1206 0x140c34080bd0b29 0x21041dd838f068e)))))) (q (q (q (q (q (w 0x299c3f088db116a 0xaec2cb46818fc2 0x16b43d347e190ea 0x1a0415647d58faa) (w 0x16ac3d142ad94c2 0x2f453946818fd6 0x16ac36c484d910a 0x217422246e78dce)) (q (w 0x1c142d586f290bb 0x167c426859294c3 0x29e429a899110ea 0x12ac4428a651306) (w 0xfbc532484d855a 0x4a156c2ad07e2 0xab44264983847e 0x1e6c2d687b0855b))) (q (q (w 0x9844e9484d855a 0x7bc2934415882a 0x41c20a452783e2 0x10562d686f2820f) (w 0x20e24e9c56f0741 0x9cc05989910566 0x9ce442886d0aba 0x125a159c08b14d9)) (q (w 0x16ac3d04497805a 0xab43dc48398fca 0x29a6460872094cf 0xf12536c185095d) (w 0x18e43128445070e 0x173c2e883510696 0x29be0328143078e 0x119a539c95f0d75)))) (q (q (q (w 0x184407f8649090a 0x18941e28381121a 0x28343b8438190e6 0x27c52f89b488cf) (w 0xd441a587e3070e 0x21cc31283c5069e 0x95c44085cd0ba2 0x1b24380898f00ca)) (q (w 0x257c0c088d10e42 0x1f6c3a4888302ea 0x12bc0a784ab07ae 0xe021c3c7c714ca) (w 0x17342e8843b089e 0x1940908a4914de 0x28b43908191018e 0xf5c3ed87ab0e92))) (q (q (w 0x2994257814f0956 0xd441c386e30f8e 0xd2e46086c90696 0xdfc1c2874b0fcd) (w 0x240c2e6887308d6 0x15dc1f186a90b26 0xfec3908701131e 0xd2c0bc8a6d07ea)) (q (w 0x12ac441834f0fc6 0x1b8c3e38a65095e 0x2914354434b870e 0x15dc2f783e3018e) (w 0xfd41fd87210e02 0x12ac441817914da 0xf1a0bcca65095e 0x5e43648a69018e))))) (q (q (q (q (w 0x53c25583d70696 0x1b8c3e38a65095e 0xf1c5344179870e 0x167c17a89b48697) (w 0x1e021c0c88305e6 0xad4390840d1496 0x53c532888302ea 0x25ac2c68795052e)) (q (w 0xeec1d883a113fa 0x26d43b4856f0fda 0x12bc44182ad094e 0x299425583fb02f2) (w 0x1d7c4fc840282eb 0xab40ba8869056b 0x12ac1fd81791106 0xb0c15a417594ca))) (q (q (w 0x15bc53284ab055a 0xd2a15ac8831206 0x13ac06487e3069e 0x1d7c4b281dd0f02) (w 0xec41a3837306f2 0x15bc15a86e30776 0xfec36481751206 0x53c25583d71106)) (q (w 0x5d60bc8a65095e 0x164c48183811431 0x246c2bb859f0ed2 0x299444182ad02ea) (w 0x5e620485a082eb 0x9ce442827310d1 0x26f41d88a3914f1 0xad644282ad0a3a)))) (q (q (q (w 0xb0e26a866308d5 0x1aea1a5c3ff0955 0xf121c0c6cd0b56 0x11c41bf80f30c52) (w 0x25e441c438788de 0x3cc440834f078f 0x13141ff8381055a 0x166c29d88c30832)) (q (w 0xf5c1fc83870866 0x22a44608877029e 0xf8e0ba8885095e 0x1a0c46384b7078d) (w 0xdfc1e286210ce6 0x1a0429d83e308e6 0x230c2cd82b3098a 0xab41c384330832))) (q (q (w 0xf5c0a788c110ee 0x5d445484af07f2 0x6045304387910a 0x50c12b80c70dce) (w 0xaca12bc14f110a 0x22342b284b513de 0x1a0429488c3137a 0x1a0c31283c5070a)) (q (w 0x289c12b85cd0ba2 0xf5c1f988a9070e 0x12bc4608877055a 0x22142558175110a) (w 0x1941a5838084af 0x5d4442887704ae 0x4f422442579182 0x188c439863908d6)))))))) (q (q (q (q (q (q (q (w 0xe141a786950c42 0x5d404582568567 0x1b042d686ba8697 0x103c25b82c28703) (w 0x213c13981050faa 0x26441c2857705e6 0x29c4260834f068e 0x140c28285350a66)) (q (w 0x151449c84e109de 0x95c0ba83770a8e 0x1f52161c8c1108e 0xacc203840f0aba) (w 0x230c2708a710982 0xf5c305857714ae 0x4c1c0823f0586 0xd2c423885100ca))) (q (q (w 0xace12b88c102ea 0x283a161ca3d0c15 0xd1c4c8843303c6 0x140c28285351336) (w 0x2a415685470a8a 0x4c0328381047e 0x95c159808b108e 0xe0416181751182)) (q (w 0x95c045884700ca 0x19e20f1c1751182 0xcdc1d089910442 0xd041a185031082) (w 0x5d412b8a23055a 0x264429a81788443 0x5d412b8a23066e 0x25f42b788cc82f3)))) (q (q (q (w 0xdfc270817b08de 0x174431283c5092a 0xf5c5068a63034a 0x211c0f1825702ea) (w 0x14cc4e942b39182 0x295c27c82df107a 0x273c1e442c392fa 0x174431c86250892)) (q (w 0xd2e0d280d50b9e 0x11c41bf80f30931 0x14a44a9438188de 0x208c0798140870f) (w 0x13541bf866508e6 0xe1c53884b70c26 0xe0450487d50986 0x298c110817909de))) (q (q (w 0xb0c270834f0696 0x95c0ba82ad0566 0x5e6460884703c6 0x2124505815b0f3d) (w 0x21d40e04221908e 0x237c11088191322 0x23040ba81791452 0x95c0ba808b04ae)) (q (w 0x230c312848e82f3 0x6941eb85770ba2 0x1f0c3be84ab11aa 0x288c0bc81e309c2) (w 0x5d446081ab008a 0x60437742b384ae 0x21ac53180f7095e 0x50c0d281410e86))))) (q (q (q (q (w 0x114511817903c6 0x95c0ba88c10356 0x21441c28a708587 0xf241eb84ab107a) (w 0xb0c2e88625092a 0x14140bc81e3069e 0x1312161c25702ea 0x141443e8975102a)) (q (w 0xd2c16182b28697 0x882159c17504ae 0x95c46081751032 0xacc0a784af0566) (w 0xb0e46f89908567 0x88446f88d11321 0x23040ba88d71452 0x26ca110c2b304ae))) (q (q (w 0x1f5429285cd096e 0x24a42d183850d3e 0xbcc1818a71109e 0xe064c888750bce) (w 0x95c0ba8a750585 0x237c0ba42c38566 0xb0c27c84e10702 0xacc0f1825702ea)) (q (w 0x214446088470442 0x1fcc29342c382f2 0x41c2888517123e 0x12dc33988e306a6) (w 0x173c1998a1d0932 0x20c408287d50b9a 0x1304427838504e6 0x21d42f382f314e2)))) (q (q (q (w 0x211c11081e3035e 0xb0c0bc88511182 0x5d427c84e109de 0x12dc309410784ae) (w 0x130c15a8a71070a 0x264429a89810faa 0x13bc27c84e1020e 0xacc0f1825702ea)) (q (w 0x225a083c17910a2 0x6be42880f7082a 0x21f43ea8a4d10a1 0x17344398257020e) (w 0x5e416181af0282 0x2304423822103c6 0xe1449f8a70835f 0x5e442881af06fe))) (q (q (w 0xa5c12e808882f3 0x165c4248a63109e 0x21d43f0833705e6 0x21f43ea81791322) (w 0xacc0f18257020e 0x41e46088470442 0x5e62cd857711a9 0x6be082863f0d3d)) (q (w 0x5d412b808b020d 0x41e1eb83c48117 0xab451281791099 0x15dc4a6808b14ce) (w 0xab451284ab11aa 0x22e0458a67109a 0x14d42fe82370eb9 0x25f42bc834b0e72)))))) (q (q (q (q (q (w 0x14cc0ef834682eb 0x22d410b82df0e62 0x295c1a5857902ea 0x17141b8417592fa) (w 0x8fc007817102f3 0x127c46d82b9135a 0x15e4006800b000e 0x8b429a8297017a)) (q (w 0x151c2a085950b1e 0xb3428940bd8116 0x208c33983250282 0x11dc007815f0c06) (w 0x2142e285a70d46 0x8ac189805f00f6 0x26b4003800b001a 0x118c2c984b7052e))) (q (q (w 0xd1c0ce886d0aee 0x684405849f0c3a 0x1cc4006800b000e 0x14cc294853d120a) (w 0x140c04585250a6a 0xae2042c0bd0a0a 0x57c02241df895e 0xa141a4832903b6)) (q (w 0x1a1426b84d50aa6 0x1714352860311c6 0x164c2b283170b92 0x12dc24f84ef0116) (w 0x26b40d0886d08c6 0x1cc445e80070cda 0x1414005800d101e 0x53c0b881de8343)))) (q (q (q (w 0x3c0d0829702f2 0x127c30e89ad047e 0x22c006800b000e 0x151411680bd0a0a) (w 0x2142a289ed010a 0x103c224400d8be6 0x6a420d8438801f 0x5d4006408584fe)) (q (w 0xc942e28602801b 0x1e343a386f8817b 0x1e2a0b8c08b0f3e 0x1d3a0d0c9eb0b32) (w 0x2652006c00d125e 0x1e220d4c51d0762 0xc5c3ae41db9462 0x1a1435241df801a))) (q (q (w 0x10fc4ab41e38aa6 0x164c277829709aa 0x88635288e30b1e 0x88212bc99b0b35) (w 0x9742a985570aca 0x1dd435286850f6a 0x22c006817503be 0x76e00687bb03b6)) (q (w 0x2cc50382f504c9 0x15742af88d11116 0x77c434856f11da 0x12dc0ed40b3801a) (w 0x143c26080b30f76 0x2ce0ba800d0f6a 0x3405988c30f6d 0x8b435e87fa83b7))))) (q (q (q (q (w 0x28e427189ff0c16 0xb9410887390a0a 0x76c2bc85770b42 0x14a4045879b117a) (w 0x76e00680b30f6e 0x14a40ed89810985 0x5d400680b30f6e 0x5d60ad87f88167)) (q (w 0x76e4bc837309c9 0x11120efc9af0f35 0x1122110c459018e 0x55437a42738c76) (w 0xab618086a284ff 0xace0cb819b0a2d 0x11ac0a283c10891 0xb0e1f88544856b))) (q (q (w 0xb3603a802f012d 0x262179c8f10d4d 0x1652180c05b07ee 0x1a9a162c58f058a) (w 0x15dc42a43338cea 0x167a1a9c4ab0b3e 0x75c4b643718af2 0xf06142836a8703)) (q (w 0xbca1e3c6271049 0xe1423542f3870a 0x1dd43bf840f07c7 0x20b43ce43f38eee) (w 0xfc30643f58116 0x7432f80a10852 0x50400a8643074a 0x3d44a388250b82)))) (q (q (q (w 0x762f5890906da 0xf400a81ef1155 0x17044a3814105aa 0xdb635185f9104a) (w 0xfde22584510c2d 0xd3c1fcca431049 0x8bc1188a2a87f7 0x1102204c327064a)) (q (w 0x5543a344158d3a 0x10ee04586a28873 0x145a21fca130f39 0xa7c3c343338666) (w 0x10fc1fa444f8f32 0x1b940d243f58f16 0x1e52231c7830e46 0x1e7a247c7c7020a))) (q (q (w 0x14d444d449993ba 0x9744a844a78356 0x84c28d81fe89c3 0x105a109c22b009a) (w 0x139622384490852 0x2622282c0d51139 0x13dc12a85b50532 0x118c33e806700d2)) (q (w 0x1b943a687dd0f5a 0x118e3c188c10e46 0x84a28bc2e7034d 0xb0c1e883d30056) (w 0xc5c11f807b1086 0x1fb4009802b87e2 0xba446781408427 0x208c06882990536))))))) (q (q (q (q (q (q (w 0x169c44e81790ff6 0x1fc228dc31f0116 0x14ee14b829f11b2 0x230439186e50a09) (w 0x16d2282c31f0116 0x4f447782d305ce 0x255c27b89768a7b 0x170c12a853d128e)) (q (w 0x95618f808b0b4e 0x95411782e90ff5 0x22c2e2860312e6 0x8be0308063063e) (w 0x141229ec53b0651 0x1d343ee87ad045e 0x1e0c46087230dca 0x1b2c3cb8013062e))) (q (q (w 0x7e429142138426 0x2014461422f8736 0x17f419287f10737 0x28dc26182e50a76) (w 0x14a427188bd09de 0x22c3728223044e 0x88e18b8783063e 0x3cc271869b14a1)) (q (w 0x10cc2c3847109de 0x1c8c37288c30aca 0x200430185cb1182 0x27543e442278c0a) (w 0x14ec52b87f1044e 0x22c46087230dca 0x130c18b8783063e 0x89e30185cb117a)))) (q (q (q (w 0xd1c1d882df0af9 0x130c2948521044e 0x13ec07c4227917a 0x3e6294890b0cf2) (w 0x1b94271822d0a79 0x22ea16fc31f0116 0x13e411587f1045a 0x3e411382df09be)) (q (w 0x22c37288bd0986 0x3e618b8783063e 0x17f426183870351 0x89e49c86790a52) (w 0x1fc414f839b0649 0x13bc51b82e5044e 0x1b9407c821f09c6 0x1e0c3dd831f0116))) (q (q (w 0x4c3f68223062e 0x208c23187ba81f3 0xc7c04585a70bea 0x3cc4c387c88447) (w 0x82c16a82f30a2a 0x169c2e182090406 0x214a113c6a30ce6 0x89c11181cd03aa)) (q (w 0x1fa43dd88c10e46 0xc7c04585a70bea 0x1a412a42238f06 0x146c174829b00ce) (w 0x171430183270652 0x88c113c31f0116 0x230439187bb0f06 0x1eb43ee874d0dca))))) (q (q (q (q (w 0x84c07c876b062e 0x230a07cca410f2e 0x362109c8b51292 0x17b404040d9872e) (w 0x88e062893a8103 0x6f603a81bd0455 0x22614e815b0111 0x12620f1c4b703c5)) (q (w 0x282c36f871902b6 0xbce44a87ce85bf 0x1a9431c89b70889 0xe1e2dc83f6864f) (w 0x1f12007c34f001d 0xcfc37f439b867e 0x115622a87d2867f 0x1c7444987630875))) (q (q (w 0x296c34f44638e46 0x7de0fb80128933 0x111a26fca0d0edd 0xec41e945058192) (w 0x8f4009451b87aa 0x14ee03d83d2847b 0x1c5229ec4070881 0x78c3d3455f8db6)) (q (w 0x78e04587a30f42 0x12922c6c1c305ed 0x1dc18844a588a6 0x15cc20c856080ef) (w 0x91c15e832e8623 0x1c440a986ba8b2f 0x15722d1c5a50de6 0x90c059455d8ade)))) (q (q (q (w 0x90e42d808a8167 0x6f20c4c1890b2d 0x62c10341bd8472 0x165e2d589428adf) (w 0x17621b1c36312c1 0x55416d45a5832e 0xe06264838085b7 0x2952042c2810109)) (q (w 0xcd42054281866a 0x13260cb85268817 0x291a160c5ab0581 0xadc003452787da) (w 0x231438645ab857a 0x172644480128b5b 0xabe3fa82af07a1 0x6a42a281e70a81))) (q (q (w 0x1dda0f3c3ad0a56 0x1e62062c6dd018a 0x1e22295c6d70556 0x150638a87af020a) (w 0x1e321f1c10507c5 0x1efc3bc86df0446 0x27a40a042238e32 0xf742f545cb9062)) (q (w 0x28cc3d445d982c2 0x16b62d687248bdb 0x1fba227c44f0edd 0x17be3c087a5053e) (w 0x26f200ec47d0039 0x86c4c041e783ce 0x294c0a0421b9252 0x18360c980ee88fb)))))) (q (q (q (q (q (w 0x1102309c5750381 0x24142914617869e 0xfb402645238a3a 0x11ac42582d6809b) (w 0x1c7230ec40f04ba 0x4a310c77d01aa 0x5a436044d189a2 0x5a60b586f90f3e)) (q (w 0x11041d985190c41 0x5ae2208765088a 0xb4402082030b49 0x8e4244404185a6) (w 0xc5c3c042d3846a 0x14b629686068a33 0x1e2c07b82fb0de1 0xbac3cd40f7905e))) (q (q (w 0x1a6c35b42fb8dea 0x209406a85c10eea 0x57c35b45a5928e 0x57c35f46078ee2) (w 0x264c3bb46238f3a 0x18fe11d88f28c53 0x192639081550e01 0x1f1c3f380550fc5)) (q (w 0x1c9422c86d08cc7 0x157e2af879a8ccb 0x21c42b5845108fd 0x7640e784d68cdb) (w 0x245413d89e483b3 0x2ba26bc92910d2 0x59437c40af897e 0x1e4c25b87908ceb)))) (q (q (q (w 0x14e629c877e8d03 0x1c6234ac453102d 0x174234ec77910c2 0x29241ee8065126a) (w 0x1aa651787868ba3 0x28a21e4c6270791 0x135a35ec14f095e 0x7ac4bd44d78436)) (q (w 0x1b240af87208d7f 0x181c38646cb8f4a 0x1aec47e87028c0f 0x57c47e86ac8db7) (w 0x12b2356c6db02b6 0x1ad43ce43e787ce 0x35409f87fd01e6 0x41423544ad8f0e))) (q (q (w 0x27bc3ee46db881e 0x1b9626684c70f82 0x1c7a311c6230e2d 0x15638e871700aa) (w 0xdf2373c021115d 0x942018c35b0062 0x7ac28641ad835a 0xfc437341eb86f6)) (q (w 0x168c1038a2884a3 0x23043924207829e 0x1d5c398832c86b7 0x9941aa8132865b) (w 0x66c38587448267 0x14b43d84355832e 0x18c27b437b8fa2 0x233a031c143027e))))) (q (q (q (q (w 0xc4c07c407d80fa 0xb7606c82dc81f3 0x11aa1bec2f50e4d 0x190c07f89470142) (w 0x15c1d140a1904a 0x3e607c876a8a5b 0x1412147c2a3051d 0x33415a445988b2)) (q (w 0x13e40ed42b58822 0xdbc1c04411842e 0xe061728a3686df 0x251c05e82cb12ad) (w 0x20d2045c31f0116 0xc5c3ac431f8682 0x3ec37943418616 0x1c0e1bf891c8a0b))) (q (q (w 0x1c56238840708e6 0x13d2391c3ed0351 0x10cc4d043c7878e 0x128625080f889eb) (w 0x1ce623c847b10cd 0x1b4c36f831b13bd 0x146c02d801e8da7 0x26e4156401f87ca)) (q (w 0x1dd202dc25d09c2 0x1ef2156c6b700ca 0x12a21f2c6cd00ca 0xfb41e845a98b52) (w 0x158e2b180f88d9b 0x1c1236fc85701f1 0x1fea3a5c35b01ea 0x1e543d288290c92)))) (q (q (q (w 0x7a4078474d8486 0x1e6a0f5c1eb0a1a 0x1b4c36c427f84fe 0x8e405882d28a1b) (w 0x3fc15a40b1846a 0x97414c8040846b 0x21bc07c404183aa 0x98e13180f88473)) (q (w 0x3e215ac57501f1 0x12fc07c42d38ac2 0x13162a484c4897f 0x12a2194c2430651) (w 0x15cc07c44a98486 0x15ce12185888ac3 0x3e22bac2430b0d 0x107407c44198832))) (q (q (w 0x108e2a48422883b 0x3e2212c5490849 0x90c438441f883e 0xc9612183248b0f) (w 0x23322c4c2431139 0x152426146d38a92 0x1d3e12188a08987 0x3e23acc2431211)) (q (w 0x90c348475d9202 0x1d8e12189568d23 0x20423b5c98101f1 0x223407c47838486) (w 0x1a5e12186968f2f 0x3e22bec5490af9 0x90c35547a79012 0x171612185c48d57))))))))) (q (q (q (q (q (q (q (q (w 0x152a3d5c2431025 0x90c2d3454b8486 0x1a9612186a48b4f 0x2092351c2430d45) (w 0x90c35347ad8486 0x1eee4d180f88d4f 0x21e23e4c243128d 0x15241d047d58486)) (q (w 0xeee2a483ba8743 0x51a344c5490d11 0x15242ef41478486 0x8e01180f88bbf) (w 0x205a3a9c75301f1 0xc5407c47dd8486 0x18f6121863c862b 0x3e23f0c24313f5))) (q (q (w 0x90c2f547e990da 0xe561ca80f88bd7 0x23ea152c2a501f1 0x90c3fd47ed8486) (w 0x1fce47480f88fe3 0x3e23fcc93101f1 0x90c4ae404b8096 0x161612185848ff7)) (q (w 0x121a21ec2430879 0x90c24044878486 0xe9612183a48903 0x25fa03cc24300f1) (w 0x90c4cf47fd8486 0x202648880f8900b 0x24ea408c2431035 0x90c0ba48138486)))) (q (q (q (w 0x20561218a3a82eb 0x293a1cec39d01f1 0x276c07c48178486 0x5e612181789037) (w 0x3e22aec55d01f1 0x90c21c482590fa 0xb6e12182da8873 0xdb2270c24309c1)) (q (w 0x90c3a3436d8486 0x12c625880f88e8f 0xfea204c2430811 0x90c19943fb8486) (w 0x76121801c8667 0x1292394c2430e51 0x90c19344a58486 0x20b61218a5c864f))) (q (q (w 0x78a1fcc24307f1 0x15244f141e38a92 0x118e2a48462905f 0x3e2188c31101f1) (w 0x90c23e45718ae2 0x86e10d80f888fb 0x3e22d2c2430b49 0x90c05e46138c26)) (q (w 0x12661218498817b 0x88a336c2430cd9 0x24dc07c42238486 0x2be05780f89063) (w 0x17621bdc24306f5 0x152437245d98486 0x135e26b80f88a93 0x28203ec24300f9))))) (q (q (q (q (w 0x90c34a40a18486 0x3e64a080f88d2b 0x16a1e3c243078d 0x20a43ca405b8486) (w 0x1b9650187d68487 0x15ea414c4b70e15 0x15ee2d0859f0a66 0x20d635384b71149)) (q (w 0x20e63df84530f95 0x21063b8825d03c5 0x1c7a423c25d0ec5 0x512424c6ff02ae) (w 0x19843b8484b80d2 0x213631c86a48cc3 0xfc52641398272 0x198651a8660909f))) (q (q (w 0x1bbc0b281510395 0x4444af866082a3 0x5940a886d482cb 0x5bc536877882a3) (w 0x59436a830f0ee2 0x12bc3bc415182a2 0x1b540a8870d02ba 0x181a0a8c14f02ca)) (q (w 0x12608881510092 0x12ca0a8c0bb0b8d 0x544074408d811a 0xab4435858882a3) (w 0x604386804911b6 0x12bc3c08a6d0222 0x59625d80128223 0x3cc33e88c1009d)))) (q (q (q (w 0xbfc46f816908e6 0x22a445a860b052a 0x168410a8925049a 0x169c41185350f2e) (w 0xa561dc80b28397 0x1acc05e82850aa5 0x1e443c387930d02 0xa16352868511c6)) (q (w 0x20142aa80f308e9 0x5a4142447584ba 0x93429b83b108ea 0x1a94342856511be) (w 0x140c4e584ef13b2 0x84426188bd11aa 0x14d42d082e50ab6 0x1da42bb81cb06fa))) (q (q (w 0x14d42d082150a86 0x5b4257878c82d3 0x1bc422780bd029e 0xc6c514416d8f0e) (w 0x232a126c14f095e 0x13c23880f30612 0x15f4219824d0636 0xc1417289d90ed2)) (q (w 0x5a439382150a6a 0xa0c0b680130396 0xc1417a82e513b2 0x1af2027c1690e4e) (w 0x1c9c18282ff1182 0x17f411b883682d3 0x242c4f8416d8356 0x27d4243870e849b)))))) (q (q (q (q (q (w 0xa16378878b0f1a 0x1c3a076c6bf01d9 0x10b217ac8530516 0x16ec34586710782) (w 0xbfe14c829b0bb6 0xc2617f88f70179 0x14d4100878f0e5e 0x1a9434288e302d2)) (q (w 0x28bc340437d945e 0x130c4b8857f06fa 0x1e1a1bec9d90d52 0x24b422782e5017a) (w 0x1e421d8c5350e4e 0xa0c1d8837d145e 0x20121bec9d902d2 0x275c37e87a105d6))) (q (q (w 0x22f419e82fe8763 0x3ec0cb81ed0f82 0x1d1c46582d1053e 0x130c0b4820105d6) (w 0x169c2e1860904ba 0xec4352868511c6 0x13c46f89d906fa 0x16742b28840867b)) (q (w 0x20140f682e5117a 0xcf43ce80fb09c2 0x13c4ec85350506 0x1bfa07dc37d0986) (w 0x25c419f433d896e 0xcfe29a859d0aca 0x22f414f833d05fd 0xcfc1728211017a)))) (q (q (q (w 0x3ec37586f30df6 0x1a9447186850762 0x804261837d04ba 0x13c4ec88df02d2) (w 0x258c11685fc81f7 0x5c2100c0bd0fe2 0x14143ce41718ba6 0x1da42b28575053e)) (q (w 0x232c2a184ef0e96 0x1c9c172855b042a 0x170c07d88df0a6a 0x13c35288010b4e) (w 0x28dc262421193b2 0x5b629a816d0ab6 0x181440088bf0ae9 0x1e642278787064a))) (q (q (w 0xc9219ec54309de 0xcf219fc5751006 0x1c9c17282150422 0x14d40b489d9125a) (w 0x3ee14180fb02da 0x8020b6c29f067d 0x17ac4e8816d0dca 0x237c0b4804f0506)) (q (w 0xf5c2a184ef13b2 0x59629a81650a8a 0x5943eb816d0f3d 0x5a429a854309de) (w 0x27b407d821b13b2 0x5942b28a6a82cb 0x854454854482cb 0x59429a87970b42))))) (q (q (q (q (w 0x3ee29a88f701f6 0x1dbc3bb84990e19 0x16ac01780f082cb 0x8064c183b482d3) (w 0x1e7a0b7c16f0ce9 0x59e286816f02ce 0xf520b7c85d0285 0x20e041822b0392)) (q (w 0x14a43cb824d068d 0x1daa0e4c4bf11f2 0x8fc3aa42118a52 0xf5c1ee89390d6e) (w 0x1e0410888630fba 0x249a10ac0490936 0x16840e48211094e 0x1dc416d822d0a52))) (q (q (w 0x257c0c686b7055a 0x4dc43583b9095e 0x1e043b781110dde 0x28a10ac2150ef2) (w 0x114448640a3881e 0x93634286a48437 0x23644be827d0659 0xb6e11d823704fb)) (q (w 0xc9219ec34b0589 0x180439f4325853e 0x114c4268444867f 0x10641a3437d8e4a) (w 0x1b9c28d84c5121e 0xec601084ed116e 0x1032139c2730f59 0x60409f80130626)))) (q (q (q (w 0x1eb42e083ed029e 0x36c05f86e7095e 0xf0650680ad01be 0xf0437383ed0e41) (w 0xf0650680ad01be 0x108c1a182950809 0x8428d83c10dce 0x283405680df0052)) (q (w 0x6f418981fc88eb 0x4c2c785090356 0x1b4c1a1847507e2 0x8437388b70846) (w 0x283405680df0052 0x38402e840c837b 0x1f24189875f01c6 0xc06d80bf0e42))) (q (q (w 0xde447f8013076a 0x10641a38821116a 0x146c1e080db037a 0xa41ea846d0dce) (w 0x283405680df0042 0x18ec4fb844480bb 0x22d420380bf0f5a 0x2b406f86e70832)) (q (w 0x1761e0805d141a 0x12f400983130105 0x9c02e86d30b36 0x8401486e7116e) (w 0xec450680ad01be 0x2b406f8029004e 0x28bc2cc4027941a 0x2fc257814f0302))))))) (q (q (q (q (q (q (w 0x1c842d387c71046 0x17650680db004e 0x37c02e84050dcd 0x10841a28343141a) (w 0x1ea202ec0ad004e 0xe8c1ea40838ffe 0x230c01080290006 0xd1450680df00ba)) (q (w 0x2b401384210866 0x1c6426b837c80bb 0x53422240e1817e 0x1f7c1c340e388a6) (w 0x11ec08180ff0ea2 0x25a4232846b08a6 0x1eb431d8643088a 0xdfc0708011017e))) (q (q (w 0x15bc010802907aa 0x283406f80db00ba 0x9c21284d7080e 0x19540b4414d815a) (w 0x38c3ce414b8296 0x1f4a071c7cb0f7e 0x135c0a580e3029a 0x3842198435017e)) (q (w 0xc21083450746 0xf5c010802907aa 0x1742b782510dce 0x37c013842501b6) (w 0x9e2038a0d015a 0x9a014c29f0115 0x219422140279182 0x9e4132405d8952)))) (q (q (q (w 0x326064828e81b7 0x10a405289ab082d 0x1a41a783fb04e6 0x2962c487c90076) (w 0x35421c87f71255 0x13ac38e40e182aa 0x6cc1a484d309de 0xa8c06484591022)) (q (w 0x18ec2d385f50da2 0x3262bf86650f5a 0x5b2071c3810649 0x28dc27782e51242) (w 0x1d6a0a5c5290a86 0x16fc353414d8636 0x1c4c06a827282ab 0x53619a8331029a))) (q (q (w 0x1d6c0a683170ee5 0xe742938022829b 0x12fc1a187bb0956 0x70c00940238f4e) (w 0x10742b8416d8942 0xf4c42a85270c8a 0x6760f0819d073e 0x2415280230841)) (q (w 0x8a402583ad033a 0x1e9c2508313044a 0x28340b684bf038e 0x5b649183468047) (w 0x67601184bf075a 0x6f61cf83cb0955 0xb641e5891b060d 0x9e425584af0656))))) (q (q (q (q (w 0x22f429885610b3e 0x8e4025819d0f76 0x26920cec023097e 0xd1c536818f0ac2) (w 0x12bc13c83730806 0x7e43ea418f8956 0x1584404841d033e 0x63c1ae8359068e)) (q (w 0x14bc294819d05c2 0x1eec0b6418f8046 0x8c25f852f031e 0x12ac42a81a88047) (w 0x8e25f80230f2e 0x40e03381030281 0x161a0b6c60b0a89 0x5ec08f418f87b2))) (q (q (w 0x244c09f411f88e6 0xd2434b413f820a 0x3fc00c89c2833b 0x1f2413984510076) (w 0x53420781390b12 0x6a6182821c833f 0x6540cd84db0e81 0x70e22985a88337)) (q (w 0xf6c08188ef0e71 0x1eb43ee87590b82 0xda41e341c7829a 0x7860a6849d0e72) (w 0x1e020f3c5e703cd 0x90c05e41f9941a 0x90c0ba41fd8f4a 0x5d6390830d0f4a)))) (q (q (q (w 0x80c0ea89a710fd 0x7f43a685c104b2 0x1eb43e487ed00f2 0x1e5439087db0e92) (w 0x1e9432482430e02 0x257c364421d829a 0x25540ab81530fa6 0x1fb20a9c7010e42)) (q (w 0x1e543e481fd050e 0x4c18b87810486 0x1c8408d80f310b6 0x44e08b811302a6) (w 0xcba08bc41f08e2 0xefc3ee411b847a 0x6dc2db41fd87f2 0x3544c482910dda))) (q (q (w 0x103410e4225829a 0x8a627487e2843b 0x1b2c0b0894b0fa5 0x5bc4c584548473) (w 0x8a20acc6e302b2 0xf4c25b81b306f2 0x16f41a485570522 0x1a8c35282730d06)) (q (w 0xc6c390840701aa 0x44c35a84c50fce 0xe3c1a38519022e 0xc4c3ca416f8836) (w 0xc5c3c0822984ba 0x11cc08b805f02de 0x5bc239423d8226 0x8a408b416f8226)))))) (q (q (q (q (q (w 0x5620b7c51902de 0x106c20385890472 0x5bc03d86c9047a 0x1c8418b878101aa) (w 0x44c23880130636 0x5be25b87e682b3 0x11ca046c08d02a1 0x4b410c808d0036)) (q (w 0x6e05a8181025e 0x12bc4b7818d0f49 0x54c49585cd0bf2 0x6a046c7210e02) (w 0x1e54089808d0bc2 0x194044401b945e 0x61c0c287a50d92 0x1e0412e87b9095e))) (q (q (w 0x10340ba80128113 0x35400d86e30112 0x564506878104ba 0x1c8408b8a2f0f2a) (w 0xd3c14485ea8037 0x17a41fb81bb07b2 0x1a40fe85b70b72 0x189c3e485890202)) (q (w 0x1e92044c14d0f5a 0x2240b1808d90b6 0x1d8c2de8291039e 0x1f6c3a4809b0d4a) (w 0x56400d87d30f72 0x45c517879504ba 0x23040fc872101aa 0x26e34182e28037)))) (q (q (q (w 0x44e1c286990e15 0x18bc081806107bd 0x11e439c861111de 0x5340004117829a) (w 0x4b60a685b68003 0x18c2097c14d0b71 0x53430a4151829a 0x5660a6886682a7)) (q (w 0x16ba0bac14d0bb9 0x5342d94187829a 0x1ce0a68072831b 0x13da0fcc14d11dd) (w 0x53423f4219829a 0x42e0a6810a8453 0x1322084c14d0211 0x5341b64239829a))) (q (q (w 0x9460a68254847b 0xfda113c14d044d 0x53400e4255829a 0x1ae0a6806a803b) (w 0x1f2132c14d0cd9 0x534031407d829a 0x9e60a6873880c7 0xaa052c14d0149)) (q (w 0x4dc07b402b8626 0x760ab801c81ef 0x5361da86ad0b45 0x1dc20abc0f500f1) (w 0x217a147c787100a 0xa8e306882b0c9a 0x11bc20c86d31341 0x24366885507c2))))) (q (q (q (q (w 0xb661cc807f07a2 0x1daa170c3b90019 0xb844e283b7105e 0xe6403f83d10fea) (w 0xdc15142e3861a 0x1c8418381ab058e 0xabc410867f0b42 0xde06f83d10fea)) (q (w 0xde01b834509e9 0x174151c85f0e31 0x9ec075886b0c9a 0x10cc21a859f134a) (w 0xdc03888b50326 0x5241a4846f080e 0xe6403f83d107ae 0x2406f811d01e6))) (q (q (w 0x46418682070006 0x283417182d9022a 0x19343a782a2806f 0x18dc04780eb10d6) (w 0x269421a827b035a 0x14fc2c7846f0b3e 0x5cc157822b1292 0x364290804b09ba)) (q (w 0xd241868207006e 0x16c41e883d70292 0x144079839900fe 0x46406f811d022a) (w 0x11cc50680030012 0x27ca001c0130732 0xc0d18003114e 0x112c0a8403782f6)))) (q (q (q (w 0x17ac2b5828908a2 0x171432786a70c4a 0x1760c381588097 0xa02038c1550d65) (w 0xa3203fc3670756 0x23e14f85730a9e 0x42a06cc1fd0b11 0x456007834f0d42)) (q (w 0x1b8a08cc3890cdd 0x58c0ad87d3111e 0x1e9439086490d96 0x1fb414387c8823b) (w 0x123c52587948293 0x18403383de82ab 0x9e40ba81870c5a 0xda0b9c47908f6))) (q (q (w 0xa920bac8b3072e 0x1d40374193897e 0x1e1c0b1870e80df 0x68e506804880eb) (w 0x25416680570c01 0x1bc4e68a0b029e 0xed4305849b076a 0x112c48640578936)) (q (w 0x103c11a86ab08a2 0x18ec2e0834f028e 0x1eb2037c7ad0c86 0x1e020a3c34f0792) (w 0x20ec19241ad94ee 0xc0c2bd41fd9196 0xf141d385ea840f 0x9ee3d6862707b2)))))))) (q (q (q (q (q (q (q (w 0x7ca140c24b1331 0x1e1a0f9c14100d2 0x7ca143c79d020a 0x45e3e48141022e) (w 0x7e40e3845b02b1 0x7ce3d685c10206 0x17041ec83db022d 0x8ca08bc7ad0c86)) (q (w 0x20cc17382e9039a 0xd1a146c325110e 0x8fc02b42a38176 0xabe50a87ce80af) (w 0x4a03ac0750f19 0x79401c405780ae 0x211a01cc093012a 0xa3a049c8050646))) (q (q (w 0xac00940958682 0x2c6058801283cb 0xa3e24d88c111e9 0x37a166c0b501e1) (w 0xb34077802100da 0x91c019830b0122 0xbf417c880b057a 0x3c2010c14f051e)) (q (w 0xaf401980210252 0x53c17c82fd1016 0xadc08d4021851e 0x6240a780591016) (w 0x37a02cc28f0042 0xc2c0b480eb021e 0x202c05c812b0306 0x840c4814f0306)))) (q (q (q (w 0x4d2036c059051e 0x2e60108059029e 0x39404c860b0fcd 0x202c12080b90176) (w 0x6240a7806d056e 0x29c02c828f0042 0x860a7802100b2 0x57402cc30f0e3d)) (q (w 0x8614780210dc2 0x84363816100b1 0xc3c1474021851e 0x202010c0211092) (w 0x205c0f94059825a 0x1b62e2864f1026 0x2042040c06900e5 0xc9204cc7dd09b2))) (q (q (w 0x1594304859f05ca 0x29e254880d0cae 0x2e600b80190c79 0xa4205dc3390719) (w 0x12d44a740e584ba 0x46e25f81e6821f 0x16f431c808f0889 0x7c40c3408f9002)) (q (w 0x1ecc39b807e8253 0x6406c87590fba 0x11143e485890076 0xfe400cc7ad0c76) (w 0x1ec400c844680ff 0x663d683fb0c76 0x643da80d90f9d 0x28c30782788033))))) (q (q (q (q (w 0x1f7431d80dd06ce 0xfe2051c7ad0eb2 0x61a00cc0190eca 0x10c0a340dd8926) (w 0x185c20580670282 0x18e4312828907b6 0x1d643ee80d31046 0xfec2d386a50d4e)) (q (w 0x4b42f44043869e 0x4d600b812b8376 0x57612e840f0f15 0x1020b0c8070f7d) (w 0x5a63b380418642 0x63403381011059 0xa4415081bb0bca 0x169c2fa825d0ece))) (q (q (w 0x62615d899c8307 0x61c0d382e90811 0x165c0a180d3025a 0x40432b86091046) (w 0xf7434885a901fa 0x1cac3bd82ad0d6e 0x179c244418d8eea 0x39606a80e48377)) (q (w 0x9063be89670d89 0x91e35b82ad0921 0x17440da86c30111 0x90412380d501ca) (w 0x189c2fa88e30336 0x169c35280fd0b82 0x89a120c5a50f5a 0x1e343bc80d502d2)))) (q (q (q (w 0x1e7c39e87cd0f62 0x169c2fa86a30bf2 0x91e06a89e682d3 0x95406680d3025d) (w 0x28e051819f074a 0x35439580430ee9 0x372144c0d50ef6 0x10f413c80cd01a6)) (q (w 0x1c943f58751081e 0x114c50088390106 0xa2400c408388a2 0x1a0c0d6866281bb) (w 0xa243f142798d46 0x213c24c40198032 0x1de43b786290146 0x1a0c0cc87ad0c86))) (q (q (w 0x582051c40f0d46 0x28c06a867d033e 0x170434185490332 0x28e20787ad0d46) (w 0xfca003c00706bd 0x74377419f8cfa 0x1dec39587790ede 0x3dc3e480d50e86)) (q (w 0xad4181854c803b 0x218c0c687848513 0x1dd20c6c7710ede 0x35a10ac0d5042a) (w 0x12043ef40d78ada 0x17ac1de8468851f 0x4dc514801c8543 0x1a402e42b7941a)))))) (q (q (q (q (q (w 0x7cc04c858908b6 0x1e640bc848b045a 0x205c3c7872f089e 0xa1c08280ff0c52) (w 0x1704081865302c2 0x19fc39840ff8f5a 0x14a40f3863f11be 0x1dbc24581f2857b)) (q (w 0x194c40b878f0f32 0x7e40f041f38f5a 0x1f7c3c287eb038e 0x7863d685c10206) (w 0x19dc26381130fb1 0x3fc15e819e8227 0x170421d88730772 0xb3615b83170f5a))) (q (q (w 0x1ddc14f8743108d 0xb343c5879d0f96 0xaf447a42cd862e 0x251403a840f07c6) (w 0x21cc15b83b9059a 0xaf600981370876 0x61a0f9c1f30f19 0x1dfc0ac83850142)) (q (w 0x1eb42e081030ef6 0x1b40fc8112859b 0x78423c848b059a 0xd5432988170542) (w 0x50403487c90206 0x209a081c7ad0b82 0x256c089c2e51062 0x1f5c3bc86c1064a)))) (q (q (q (w 0x1a6c0f981030f3e 0x21cc18b80ff0f92 0x169c30487ad0b82 0x46c21d867306aa) (w 0x3fe00983b9057a 0x92c00989bf03a1 0x23d440d838509fa 0xee408d861311be)) (q (w 0x4dc21d8673029a 0x3fe15e82b701fe 0x1ddc14f87430115 0x1e743e5878b141a) (w 0x3fc09b89450237 0x38c18b876e81ff 0x1ff453686b883c3 0x3542cc42a181aa))) (q (q (w 0x170418b876f0542 0xa8607f80130f5a 0x53215bc0d50f09 0xb360a782bd9232) (w 0xb942cf856111a9 0x257c016843885b3 0x1dc4171c2ad0dde 0x4c18b89d50222)) (q (w 0x170430482a10932 0x3fc1dc87ad0b4e 0xa8607f8137059a 0x3161fa88fd0189) (w 0x10fc0ad88fd0db9 0x22a166c79d026e 0xc5c3bb829f018a 0xb342d386090026))))) (q (q (q (q (w 0xa843c5879d0f96 0x35a062c13701fe 0x2b406f40ff839a 0x2b607880eb005e) (w 0x1e6c3de80e30ee9 0x37c46d80a281bf 0x169c30480c5099e 0x7c412840df941a)) (q (w 0xa2c06882e9039a 0x12640fe888709c2 0x1edc3ba81df1026 0x1cdc3c485410f7a) (w 0x17d409b879b0f66 0x133c05140eb8b4e 0x283406f80eb11b6 0x26141e740df818a))) (q (q (w 0x173c1bf83d70c72 0x41434f81af08fa 0xa7c34e40f1881e 0x6be431845304ba) (w 0x145a0fac1f507a5 0x4b4204859705d2 0x18430482a1830e 0xfc40e186b70cae)) (q (w 0x3c402f81f507ae 0x1dec39580cd01a6 0x6bc12389e70ef2 0x3c62078105026e) (w 0x77c0d7c0d50115 0x1e243cd8a0d0eea 0x184c23b41f5818a 0xf5c05342cd91be)))) (q (q (q (w 0x24f42a3878d1402 0x1e6416684fd0476 0x236c14240a78ede 0xc743b7844f014e) (w 0x4dc3c38799141a 0xe52053c1f501be 0x227c40d8a1704c6 0x12fc31f8559045e)) (q (w 0xf4c299810c845f 0x8ec4cc410d9352 0x2834255801c84c7 0x81c46f881a850b) (w 0x4341ac8263050a 0x283409b831d045e 0x14f2086c0df03ea 0x354169863b10c6))) (q (q (w 0x4fc00481330bf6 0x7fc028804705aa 0xd241e6822b03da 0xb9425e81bf1112) (w 0x237c418859b1036 0x22d42b0801d040e 0x41408683ed07d2 0x4dc18e822f014e)) (q (w 0x2606f81f5141a 0x46a00ec0d51025 0x23f413f40098012 0x79409b855f1162) (w 0x2409b814d018a 0x1b422e81c68013 0x1e042f78154808f 0x24a028ca0d0012))))))) (q (q (q (q (q (q (w 0x584506804901aa 0x1440b1813700ea 0x1ae44af86d680db 0x188c44786dc814f) (w 0x29c0828092818b 0x24e06a815b02be 0x1e2c3e5829f108d 0x283402480d50126)) (q (w 0x26a028c05100da 0x275443085cd0b06 0xd043b8825d048e 0x1b63c382870f3a) (w 0x4e2049c0510681 0x354257879f08a6 0x1b40a780930092 0x146028879d0f52))) (q (q (w 0x1e02023c0471025 0x1f1c506881301aa 0x1dc2036c0090f2a 0x1e1c3ce8341003a) (w 0x24e0628944803b 0x1fcc0d9800501f1 0x1d8c2fa825310a6 0x8c25f85d30b4e)) (q (w 0x1b402480d500a2 0x12140d8891e800b 0x4bc215865b0c96 0x212c1f18067025a) (w 0x23d41bd8235105a 0x22c403a81610e7a 0x12406a86bd0242 0x190c31d85a71046)))) (q (q (q (w 0x4dc21d86730f5a 0x144267816311ae 0x1b40b18a0d000a 0x56c09b86bd0126) (w 0xa8c0f5400580da 0x24e25f84b105ee 0x14400480230fa5 0x158a011c06d02c6)) (q (w 0xe2c2038333096a 0x190c035849303e2 0x96c42980170f5a 0x169c3b185f504a6) (w 0x1cf42e988f5105a 0x4dc03a894502c2 0x12406a815f02c6 0xd6429680388137))) (q (q (w 0x228c1e9856f003e 0x1ab41f7863700f6 0x26c09b86bd029e 0x141dc8a0d0046) (w 0x16009805100da 0x1600280090f49 0xd1c461843308e1 0x26c2004c5df0cf2)) (q (w 0x18fc11b81790bce 0x14a445c822d141a 0x11da00fc0130bbe 0x13c2f3824511e6) (w 0x7c50680050ede 0x4c31f87088047 0xe4201cc785009e 0xf5c277877910c6))))) (q (q (q (q (w 0x4c11f893909c6 0x11c4079803903fa 0x16842b2843305ca 0x234c1a388c30bce) (w 0x262201cc5df0a52 0x13e19486030be2 0x8a028c5f50b4d 0x14506801f0072)) (q (w 0x20ca011c795003f 0x155c34385f51132 0x4b432e85e90972 0x101c32c801100e6) (w 0x3f4206847105de 0x143c09b80f30202 0x13c430801b0e92 0x140d687810bde))) (q (q (w 0x7c50684cf0fde 0x114c06c401b8046 0x8e0e48004803f 0x7c3f740398036) (w 0x1401c8a0d042a 0xe43e9401f8036 0x8c3dc401f803e 0x5d200dc01b003e)) (q (w 0xd401b401f8426 0xe61cb80130047 0x4a027c0d5011d 0xe400d4035806a) (w 0x14a42be401b800a 0x114c06a807e80db 0x1ea41a0807b8ee2 0x224203fc01b0f3e)))) (q (q (q (w 0x11cc079878312b2 0x28343b8845301aa 0xe5c00d879f0f52 0x3b200dc00500fe) (w 0x5dc2a182c70156 0x23940c8830700a6 0x10dc1ff84710246 0x179c2d084ab0866)) (q (w 0x12bc294806d1186 0x283409b80050036 0x1fe32082c080a7 0xa2047c25f0215) (w 0x26e3c0802981aa 0x283402987ef0f2a 0x1064057819280a7 0xde40ed40a78eba))) (q (q (w 0x12fc48383470956 0x14c50680a7814e 0x286a029c01b000a 0x262c239811f1292) (w 0x2ae0018397095e 0xe6002803900a5 0x162407e80690305 0xd043b880d50f92)) (q (w 0x1ea43c38733099e 0xd02029c0390f36 0x6c02980a70072 0xd439a401b800a) (w 0x6c1cb800302f6 0x211a00dc0050072 0x12401ac5d301aa 0x58c03a8a0d0073)))))) (q (q (q (w 0x29e00d8053826e 0xeec013802f143d 0xbe1cb881d006e 0x12fc0e289070125) (w 0xc742c6881e806f 0x64c20382730692 0x1cfc0e48037042a 0x53c00282ef0ea6)) (q (w 0x58c09b8a2905be 0x24e05384bf0036 0x24c1cb802305b9 0x8e00280a7097e) (w 0x24e0a781370579 0x8e00d88d70045 0x60a053c8d70035 0x1a5c1d983510826))) (q (q (w 0x18ec1a0804901aa 0x1ccc267879b0f5a 0x1ea43cf84530f0e 0x14017801b0046) (w 0x6c1da82df029e 0x140e4802f826e 0x101c42683b2815f 0x2bc01b80490326)) (w 0x1417787530c02 0x4dc16f86bd029e 0x1ea400d879f08a6 0x6e053802f0046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(1,14698537099),(2,9150625511933514039327),(3,69823804938906642385535142),(4,74962293205216857603391603),(5,98967590600843),(6,1121528812259508302),(7,12618090917005437296662),(9,174),(12,326709292092749578782299840785132304990239),(13,9150643533478849101855),(14,8043645209524696252447),(15,132506923524303),(16,128649974784033),(18,114363102478471),(19,14161666199),(20,4464404832252774842399),(21,132505044115601),(22,1116992773347090489),(24,8560226112736668622983),(26,5030592236878368589813841454882847),(28,5030592236878368589813841454702623),(32,6368961373795884011951493940174897),(33,2332732150294759442166792338014239),(34,1121528809910419486),(35,20106601917395091343323788918999220255),(36,12214255649),(37,16617317563896391125990304558516264988),(38,1085491219147350155),(39,127243907144467898371072031),(40,311),(41,614085966415834492645188837407),(42,916146359718113004726369271838),(43,596751179088254241167310069793),(44,32038157726939636452900870),(45,8080196385067437056042),(46,247613398103517339262421909510),(49,963203790936997240536834424849),(53,23575307942155871548686342),(54,1117025214511349875),(55,2332732150294759455677591220117510),(56,517972787999858726),(57,15089702383366206349318),(58,8265006138415519318049),(59,1085481323139833991),(60,32989308600346),(61,510089331340078007174622871583),(62,3568255355512842314900971159197495528282857478),(63,614074480144515866307225649184),(64,123615579906890551015989263),(65,258934065163822349791323257000407028844237311410118688),(66,8080633274921410183302),(67,16712007861),(68,136129065260280725194123635321606821298194),(69,19647221536770239666315286),(70,1966144),(71,156544844201038249854373295587863847723023),(73,1085491218139586591),(74,7084387457061372788762),(76,72844274430684240670031904),(77,72542264336691873758576671),(78,13208413748962376736809),(79,136904701190297),(80,409868250168680467),(81,37222805907839945487623500226755821599),(82,282281462117691515710375976982),(84,132504909906065),(85,8670983144970063921310),(86,522466313881468254591810437265),(88,58035080966592741019230241),(89,16712081486),(91,819754099772031030),(92,517972787932028935),(93,12175256455500754657290),(94,35738154893344),(100,711652312128872478),(103,111830102944381927290249266),(107,51509653890049997393332488773183012898),(109,102266796662930),(110,313097000129772400314103021027011087040543),(112,2398342472750273388573),(113,96722957958226299228446752),(114,11437499272096353927199),(117,2765610945138876804894737416507941126517555231),(120,2765620474042091845641556645097078673354522655),(123,981886983817388059),(125,16174653495),(127,421967084667289578646179748032664289206306),(129,4036905872940675771270538977370574569487982618),(131,1504317179809054734),(132,14942272559708702466054),(135,1612416774937829446),(136,123707273224246),(137,132504573853757),(138,465525387689567027416577501579270093455375),(139,156546506101198065766588267816342144671770),(140,13355924648407215857675),(142,131954281529377),(148,117571983826490480880926726),(149,30829084315358019092299782),(150,1823976541990764550),(151,1841990940500246534),(152,779210707002671249),(154,30829084315358019092340746),(160,1288047087694594062),(161,1288047087694561294),(162,1288046537603203086),(163,56630151036942),(164,18136064266755552825303066),(165,72846451394196110498521120),(168,30226576990133590396829724),(169,1824012830304206920),(171,270248416054075421),(172,1747451636638908488),(174,8043618148895544500275),(176,8265123232001669980187),(178,65893320177534707198853134),(179,1008911880117485601),(180,37222562533781193536744851707485487135),(181,103371644007166290231492690),(182,1085497266796888209),(183,1080992561147732067),(184,6490985159134950370192605347315744),(185,136129065544313700200468421752725126111238),(186,129207314809039),(188,35737886392352),(189,14698496147),(191,725165861937872960),(195,1751918947952836614),(196,9187293788211378331798),(198,2765597331850074005087883149504185337957842975),(199,12986944727638216384544),(204,203417369329699),(205,196828017057827),(206,109407312994335),(207,57494912166266088324436146938387357722),(208,86446239720617418101612566),(209,442401),(210,1288059732145463310),(211,14905419600110310195234),(212,8707655931444491165841),(214,1080966177365057587),(215,2398342472750273396767),(220,1324087979945549830),(221,8892389084009711517726),(222,8302016730051875758218),(224,16376045725),(225,1585333595798110240),(229,1085487918330298423),(232,1044962122311000233),(233,891425031574011810672575840326),(236,1612345298024603689),(237,1044962122311278798),(239,9150512907648506642489),(240,6490967831298724968306965362458656),(241,70730646814484620961644594),(242,16174932113),(243,1085496717980942542),(249,337597330142431757359596737468186002448407),(251,15772000427),(252,14351814606019314769930),(253,1085496717980680366),(255,1053944578930204810),(256,8892339555409530699809),(259,132504574402717),(263,98967926169768),(264,136905372819570),(266,581898014753648958112138518551),(267,1121528813870252205),(268,14351832620417824284678),(269,16617317566374991472163176655391703046),(270,72542633564358457529622546),(272,1540297598517370905),(273,554663030920027897868583698464),(274,51509958133621389988142747642973274122),(275,2028436574538595664740951072702495),(276,15052993577442286829597),(281,30225064172449968842620944),(282,104584702257691367454269459),(284,32947176530036429013794822),(286,145657469609199642671983077534381105168402),(288,38219483505848383462664362382116257823),(289,1080969476168712253),(292,544988887400448032),(294,371),(295,7084382987553988771984),(296,1115125743146102711470055765401584230054576134),(298,1837523630058840140),(299,1099010814928109774),(305,1085494517749375145),(306,8276094658304262959723742994096157),(310,136905641001160),(311,127008761233447),(313,5503500310),(315,16617195854583186365523331486006263823),(316,72544183289052020098908275),(317,436892599731879950),(318,1121528813869957288),(320,1085494517749325969),(323,8043645209524696244251),(324,1085496714960543858),(325,11437499272096421175334),(326,435612939698057068420125249652737798570000),(327,206724829847640),(329,9150670557278186627245),(330,16712081615),(336,435581536260639390488881671462789463490566),(338,8338874179505261527154),(342,7600878292668978028559),(343,8486511185786645037089),(345,199018785882147),(346,16443154546),(347,1116992771199328279),(348,1008905284121591904),(351,544988887132012576),(352,544983937785987104),(353,1085497266461343889),(354,9187523489386238115992),(364,132506251575357),(365,1121528813869998255),(367,1008911880251703329),(368,136905372590272),(369,435602640290722812754871406975961805348879),(376,247606446115881701997610811420),(377,8634112177563386011744),(378,93698613920561147794612262),(381,7600923335263932358715),(383,4126125166018348733987820322666955129999425570),(384,72845344589573134576918664),(388,33801217517914162091037380192450267466701266501664),(392,120410818887794),(394,986400482003206258),(396,120410818969754),(399,1117025214175772877),(402,11806461178467179749408),(403,120406858727446),(406,9187564043223227007144),(409,58830449360938),(411,136904768413877),(414,75264524646616314158694552),(415,67706930159792552986853409),(416,1499200),(421,136905372786857),(425,136904298848444),(427,12027736546106405347334),(429,16643981342),(432,1121528814205796553),(433,1035942277397676171),(437,108816532174561988472799270),(439,31738066265495212992593954),(440,16711647413),(443,1121528813870252208),(448,16175161405),(461,916146359274931756155043266610),(464,8634062631376522936435),(466,436899196801646618),(468,200118431735852),(470,129207784546474),(473,1540279456575709215),(474,1008911880251637793),(481,1504317179809054790),(483,481935193277063238),(498,9150512881256066441231),(499,123708951306400),(501,7600896314770914394139),(510,1121528814205804689),(516,7870367244415686452791706793541649),(517,284756435243629658348332335110),(520,9187564043226314293421),(522,56826525286097205055880275287808753670),(524,120410819158130),(527,120410684416114),(534,112443752355270242096021554),(535,1085466478122352670),(540,11806208973589243486237),(541,3408064),(544,188022394601542),(548,188021991850006),(550,554660008826812758685718421535),(551,9150449853955188408377),(555,569507430025697917324937658382),(561,579425458704447166655320440862),(563,12885426230),(580,810742502202261534),(581,12987052816778052313120),(582,436884902009831455),(583,1080983769818849307),(586,1504258905759932430),(587,1116998272919207993),(588,409860003831472142),(591,864790096045736000),(593,1035941176878358592),(594,1585333595798208544),(598,5801351041031837422464199469301791),(605,1117025214175502509),(607,129208120270962),(608,15705358563),(609,15436898419),(610,15705333875),(613,4021732510230617849890),(616,15772434605),(619,2039922),(623,12482723894),(624,517946396431958042),(625,132506923630768),(626,103375628089504462335557650),(643,1085481323140030609),(645,9150670557827942711496),(657,1058470170803470504),(661,9150422813657874776121),(668,8634112154473641828406),(669,936862535235526801),(676,203424281813093),(677,113652309244507546731610184),(678,134156593750204),(686,136904365981810),(688,16443416690),(695,123708950913169),(701,132504574460085),(704,111830102944390724457275474),(706,74960116142554318387806238),(708,17594266599438),(709,13872496536165609381943),(712,1121530463808970936),(715,11806461178465904492561),(722,7600878292667501633562),(723,432),(726,9150449851754554531870),(730,14315123789751604543522),(733,15089887040847405711394),(734,3449143),(736,3514655),(737,3547451),(738,413),(740,132506654916777),(741,86446239720617418101612558),(745,9150593972441799458873),(746,8892141388778314014750),(747,14499591230488700059682),(748,436899746691670033),(749,14794739135668052885538),(751,136355616759923),(753,3186983),(758,9150593972440189042721),(759,1117024661869609017),(760,3383607),(761,2039989),(762,3547447),(763,3383611),(766,1121528814205984944),(767,247606446115877198397983440924),(772,3547457),(773,132505379938449),(777,12147990642),(779,1540287703315791951),(780,3285353),(782,34759974954640815620964378),(784,1035927980457377815),(787,3514703),(788,8043618185727237677083),(794,1058466322915647630),(797,3514711),(798,517972787932479526),(799,1085496718316134569),(801,3514715),(808,10551785325185745502233),(815,12765561280205473407007),(821,1116972981198831736),(825,3416427),(828,132506923376816),(830,1288059732145463322),(831,1933493),(832,8634112156672665083962),(834,3449203),(836,129207314784371),(838,7018293135022669957784852675117087),(842,66526963695648),(843,48383209693215),(845,10551893412126692425745),(848,1540294299177181203),(849,416),(850,420),(856,792729753094307879),(858,129207314800794),(862,105563720744993),(877,12765664862996902928415),(879,1053962723623813234),(897,7505387883296789250697935456788507),(906,7505387888133931411227947395670043),(913,72846488553454371031695569),(915,16174776493),(916,481941791085035599),(918,819735405792378934),(920,124806650757288),(927,1008886590141939808),(929,981884780364947479),(937,120407060537458),(939,98967590600871),(945,30790016974870),(947,11437499272096421175318),(948,1999021),(950,16644497528),(981,66528238829624),(982,428),(996,17594266632214),(1006,53332220182560),(1008,63779392733266),(1012,136904365719666),(1014,32989308665882),(1016,35738154827808),(1020,1121525515335155826),(1021,517972787932512298),(1022,355801964828868625),(1026,517946946456313882),(1031,98967590625448),(1032,66527433523256),(1033,409860003831472150),(1034,8782716688776668839248514517295126),(1036,136905372278937),(1040,116562259992721),(1041,3547423),(1042,16712007794),(1044,109412029908202684592807978),(1049,11437526296992653131814),(1050,517973337956999210),(1051,75264524642109965081100456),(1054,132506923630800),(1055,132506923581642),(1057,1085495067438088337),(1058,8265123242997524987979),(1059,517946396499173398),(1062,343),(1068,10551803352778528759833),(1069,193),(1073,1117015865104736310),(1077,100066162573335),(1085,136905372737720),(1087,10551803340134145040398),(1091,544971292731113504),(1092,1085494517078286505),(1103,1040455772629491847),(1110,9150639008432972570679),(1112,8265069192108837552161),(1114,132505379938511),(1118,132506923581610),(1120,159),(1121,16376537323),(1124,1540213),(1125,11585073225236054728730),(1128,16711590041),(1130,16175079636),(1131,1843233),(1132,136905372786872),(1133,16175079631),(1134,16711852220),(1135,16174653597),(1136,12885426206),(1137,3449191),(1139,8634112159971199967296),(1141,16710967353),(1146,8634085138376321482785),(1148,1085496717980950733),(1150,15100780697),(1153,16712106153),(1159,127007620407462),(1163,1053962723422486732),(1173,10551803340134145040406),(1177,950361788171845811),(1180,132506923434160),(1183,15772237997),(1186,8265123235304366096417),(1197,1085494517279613073),(1199,15100747921),(1201,9150404801458388541468),(1207,11584848044704326213661),(1210,136904701657257),(1217,16174686353),(1219,14698102859),(1220,1396146674501828639),(1222,132506252378272),(1227,815239504021635225),(1228,1085494517749383337),(1232,134156526633164),(1240,74960116241692341310070841),(1244,14697521179),(1245,13651108582384392953911),(1248,9187500967539676381337),(1251,14698561563),(1252,14698496027),(1253,136905037021384),(1264,7084400999203316408384),(1278,15772000413),(1280,1117015865373171770),(1282,130306826453197),(1286,183),(1288,711654509541597217),(1295,7859263322892843270280),(1296,15100797081),(1300,1008911880251736097),(1303,187),(1307,16175161532),(1311,16174686377),(1318,1558308699096301594),(1323,136905372786901),(1324,1085462078800461854),(1332,1966110),(1334,15100780689),(1337,1013415479542808592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e14382825d12dd 0xefc43f40238f32 0x11040ef844f12c6 0x101c34a84530582) (w 0x5c401185df122e 0x17042e28603000a 0x169c2e187ad0c76 0x2b2017c01b141a)) (q (w 0x8b44cc840102fa 0x1fc414b802d1362 0x81c2cf82e5017a 0xe841a184350866) (w 0xbc2ef88df122e 0x6c0028137141a 0xba417380fe805f 0x6b444383250516))) (q (q (w 0x1d243ed87810bde 0x1a942de85c50c06 0xbc50687ef0f2a 0xe403a402f899e) (w 0x14c0174037826e 0x101c22983b2805f 0x18ec00285df122e 0x1ea41a087710f5a)) (q (w 0x19c0fc40398036 0x5440ac887f1256 0x1e7c01c87a4814f 0x7bc168402f805e) (w 0xa6c12882e90073 0x6944c48101002e 0x16f42e180e50cfa 0x1a942d3825d0b82)))) (q (q (q (w 0x1fac50687850f5a 0x6c3ef87510f32 0x8242b4836e815b 0x221c19287ab1022) (w 0x28043b7844f0fba 0x2be267872f0f1a 0x19a410383650a95 0x175c37789b10aca)) (q (w 0xba417587270b3e 0xaa4395828f05ca 0x227c04240c5854e 0x13ec4d883470af6) (w 0x8b42a285470a6a 0x133c13180c50fe2 0x17143498003098a 0xf5c00982c10bbe))) (q (q (w 0x1a94229804f0d2a 0x21401a8778810b 0x169c3048a0d015e 0xbc00d8005015a) (w 0x11441ab8448806b 0x11c4193861b080e 0x69400b80f300e6 0x1e1406a80e50cfa)) (q (w 0x18ec2e087510fae 0x21635285bd0f5a 0x1a94229804f0f01 0x2b612e8988809f) (w 0x21402787790ba6 0x1a942de8a0d0f2a 0xee400284cf006a 0xed2017c053005e))))) (q (q (q (q (w 0x9bc072403583ca 0x17d41a08771033a 0x1ea43cf85a708a6 0x6c262802f0f0e) (w 0xbac0a48438805f 0x13e2e2860301ea 0x4c4ad80a90629 0x19f40d280f307ca)) (q (w 0x1eb411385c1045a 0x1d443ef802f000a 0x1e143cc81370bda 0x2163f787bd141a) (w 0x1e12057c35d1111 0xd5c27240c5809e 0xc9c30d863308a2 0x4407980fd00e6))) (q (q (w 0x1d4c33580d50cfa 0x1c143d685c10c76 0x2141dc8003018a 0x1e643eb8a0d0f0a) (w 0x133c09b87510bda 0x46002802f08be 0xd1a042c0d10285 0x63411f895b0152)) (q (w 0x1b7c160829f054e 0x4400d8a0d08a6 0x2a60098005005e 0x3163bc85d3035d) (w 0x2a650680a90f1a 0x2834008809b0f2a 0xa43bc409b8152 0x98c15c40a98f1a)))) (q (q (q (w 0x237c309831d0c16 0x58c1da8a290622 0x4dc06a876304a6 0x58c2e987d30092) (w 0xbc0028a0d0136 0x1f2407983268137 0x280422782c081b3 0x3b6506801101bf)) (q (w 0x167c29a82b51361 0x86420440f98b42 0x98c07c82e5047a 0x1dfc35b82a9054e) (w 0x33406983d70e56 0x1a5401482c1051e 0x180c349845301b2 0xc74076802b0b8a))) (q (q (w 0x26c00881370036 0x3b6002802f141a 0x184c39f80af0571 0xc7407086f90ea6) (w 0xc01781370396 0x1de43c680050136 0x1e0450680ed0ba6 0x114c06c40af941a)) (q (w 0x4405780e181aa 0x4450680a9000a 0xed401587608023 0x58c3e98163026e) (w 0xd04008c09b0022 0x162404087c88057 0x1b7c3a980568103 0xac03d83b51452)))))) (q (q (q (q (q (w 0x1400d802f026e 0x1e9400887a90f3e 0x3843d4402f8022 0x4401587710f3e) (w 0x7943d2402b800a 0xac09b83b5005e 0x3d44b140118022 0xffc05e85a5089e)) (q (w 0x10cc2cf84ab05ca 0x142ef89170742 0xae0088a0d0036 0x21fc4af804f0559) (w 0x1704227802d12c6 0x283400887ad017a 0x1cbc0478788805f 0x211c3b185890f92))) (q (q (w 0x15e24b80d50242 0x117c015811111fa 0xae5068011000a 0xae0158243005d) (w 0xac088818100ad 0x44002845f095e 0xb8c43f402b941a 0x1b7c46a402f8dde)) (q (w 0x1401580110036 0x13c4b181ae8057 0x17042e28603005e 0x17bc0d7402f8f5a) (w 0x443ca802f0222 0xeca015c02b141a 0x245c2038989019e 0x1e1c002825d0bbe)))) (q (q (q (w 0x1eb431d87710f52 0x6c35286850b7a 0x62c35d402f941a 0x3d442c869b0db2) (w 0x3543fe86ba80af 0x263402b86f3030a 0x44002802f0dbe 0x17043b8879b0f0e)) (q (w 0x6c0158a0d0f5a 0x236c002c02b0f4a 0xbe3ca802b8022 0x22c01688fd12c5) (w 0xbc3c080d5009e 0xae0088a0d0056 0x1401588db0f49 0x1600888d70022))) (q (q (w 0x1e2c3c4868d0f19 0x1efc4228a4c8023 0x1dd431481028057 0x137c50687770ef2) (w 0x1eb421d86430ce6 0xbe00284c303ce 0x15e261831703f5 0x1e203dc2eb02ad)) (q (w 0x10cc172847101e6 0x137c03688c30b42 0x130c29488bd03da 0x8f2036c02f000a) (w 0x123441a82a9059e 0x167c2cd82e50a4a 0x154413082590aca 0x14e448b84070aae))))) (q (q (q (q (w 0x1dec3c2872b0efe 0x137c506877d0ef2 0x177c03686a50d0a 0x180a017c005005e) (w 0x1e64036c0e30b8a 0x159402d408f805e 0x79c0f6808f1186 0xbc00284c3117a)) (q (w 0x1bdc37d804680b7 0x138402782fb032e 0x440b880231196 0x1714301828301ee) (w 0x169c2e187ad0c86 0x1d8c10185fe8023 0x221c1928829013a 0x113c3c8868103e6))) (q (q (w 0x1cbc3c487990f26 0x180c141878b0f1e 0x19cc35288e30b8a 0x4409080050876) (w 0x190c08281028023 0x9ec05340478f5a 0x122c2b380650bb2 0x1f2c3e1839b051a)) (q (w 0xa0c023873b0f82 0x17042e2864f0c06 0x1a9434285bd0f5a 0x3ac3d7404784ba) (w 0x1f5c34d828c811f 0x11c0b0873d0f9a 0xa0c008825d011e 0x1eb42e085c50c06)))) (q (q (q (w 0x10ec33986a50b7a 0x8a40c74011800a 0xbb40d385bb02a6 0x15a41358552808f) (w 0x82422d804705e2 0xc9424582c1013a 0x113c3c88681110e 0x1cbc3c487990f1a)) (q (w 0x193c30182830f1e 0x1a9434288e30b8a 0x22b425b87e4808f 0x167c17280bd064a) (w 0x101c2ab85550aca 0x1a142e28603122e 0x177c023825d0d4a 0x14017805b0022))) (q (q (w 0xbe10f814a8023 0x22f43cc80570ede 0x11e00284c303f6 0xe5c3c280f10eed) (w 0x15e02b84c3107e 0x22f40f681050c39 0x16e261883f06fe 0x15c02d802f0f95)) (q (w 0x22f441f8397008e 0x4400284c303f6 0x1e6450680de805f 0x14440508238808f) (w 0x204c24c80150666 0xf5c04187dc80af 0x19cc02b837f07a2 0xe9402f85c10c86))))))) (q (q (q (q (q (q (w 0x12643d684b70876 0x1f2c3f287eb020a 0x16e00281370fbe 0x144432f83af00ad) (w 0x6e42f181588107 0x18f426a859709e2 0x22d41a486c1084e 0xe0c1e883d507e2)) (q (w 0x238c339808306fe 0x190c304805f002a 0x126440986a50876 0x1f5c3e787ad0b4e) (w 0xbcc3df87d10f9a 0x135423085808107 0xf5c1a48249057e 0x15c1bf83d107aa))) (q (q (w 0xe9447186850ce6 0x59402f86a50876 0x1ddc314877f0a72 0x20c02d8a0d0efa) (w 0xbc0088005026e 0xa402d4057808e 0x11c02b802f0022 0x9442cb806a80b7)) (q (w 0x32c0f781f10c06 0x204c27085c50172 0x1f343eb87cf0932 0x1efc0b087d10e7a) (w 0xee4002805700b6 0x15e023802f0022 0x187c1a480bb03a5 0x61c00083d50cce)))) (q (q (q (w 0x34c066805f007e 0xdfc4e487c90282 0x1d443ef845f0772 0x1a9447187ad0b82) (w 0x149418487848003 0xccc288876d03de 0x238c34286730002 0x1fac25b86a50876)) (q (w 0x143ef87510fca 0x16e506877e8003 0x110419d87fb06ad 0x186c203848303de) (w 0x1cc23886470b6a 0x117c07980f50432 0x16d4094851480d7 0x1ac11e82e90996))) (q (q (w 0xa9c15480d3019a 0xeac14782c101b2 0xacc34a8453094a 0x1714349864f0772) (w 0x16e02d87ad0c76 0x940bd8a0d0e59 0x16c1bf869507ae 0xa7c4c440258006)) (q (w 0x16f4339802504ba 0x15c00086a50876 0x96008802f008e 0x1c5202dc4070e05) (w 0x1ac4009406b81e6 0x221c14581ff045a 0x28343bc85d301f6 0x19cc035814100be))))) (q (q (q (q (w 0x10ec2e085bd0d0a 0xbcc3e887ad0d4a 0x15c0018001004a 0x14008802f008e) (w 0x8643e085b48003 0x4f40a34011820a 0x11cc203837f04e6 0x961a780f308e2)) (q (w 0x17bc0d689890f01 0x4a017c6a50b7a 0x283401740578a76 0x8642da40018002) (w 0xf9408387bc805f 0x1c1453688db0956 0xdfc3d6807b0c4e 0x14a445e851d03da))) (q (q (w 0xea4199406b8986 0x1a3c21682c90a26 0xb9c17485bb0cf6 0x144a041c6a50d0a) (w 0x1c2047c1ef0416 0x20c0eb8071839a 0x26e25b80bd02f2 0x283401188fd0059)) (q (w 0x10ec2e186730136 0x403587eb0b4e 0x143f287510fbe 0xfc09640238f32) (w 0x1f240a08333002a 0x10b413082cb0592 0xba42dd81a70d1e 0x1a143d685c105ce)))) (q (q (q (w 0x8c3f7402d8d4a 0x171430181e08047 0x24e40048722807f 0x1fc403c822d01e6) (w 0xb9445e81ed0a52 0x130c0fd803f146e 0x50201fc001000a 0x30403e812d00c2)) (q (w 0x16d411980630186 0xfc0114063834e 0x3cc18c88d4807f 0x23f4032869b0b96) (w 0x1ac46d878880d7 0x1eb42e0895f0d72 0xfac02681fe80fb 0x194411987fd102a))) (q (q (w 0xc5c3b7809d01aa 0x169c09b86f105da 0x1a9447187ad0b82 0x82436b872f0f1e) (w 0x1d8a026c52b02f2 0x27406a82f104d6 0x13409083170ede 0x1e3c35288e30976)) (q (w 0x82434087910e5e 0xb9403e852b02f2 0x2834227404d8026 0x4011804d017a) (w 0x1b52026c005007e 0x236c37a407d862e 0x23f44af86af00d6 0x1eb42e0807d00d7)))))) (q (q (q (q (q (w 0x414f82ab0026 0x1c203ec2eb05ca 0x1bec367806309e6 0x1c637f86fd0dd6) (w 0x1c404ec3170221 0x17042e28603015a 0x5e435285bd0f5a 0x4c3d685c100d6)) (q (w 0xbac17382e900fa 0xfc011800105ca 0x258a01fc04d000a 0x1dec0d3406b862e) (w 0x54130812d062e 0x25bc0cb8203007a 0x1ac03d892b10fe 0x169c2e187ad0b82))) (q (q (w 0x180c19287f10026 0x2f415482a70b8a 0x4c04e800080d7 0x13401f832500d6) (w 0xfe01185c50c06 0xaac371404d8f2a 0x1c647e824280d7 0x8c4031406b80d6)) (q (w 0x1f6c3718a6d0d92 0x171430182430e92 0xba417387ad0b82 0x18e038806b02f2) (w 0x1c044b782610439 0x1ae2d385c3026e 0xc940358a0d0221 0x8c000804d00c6)))) (q (q (q (w 0x62e28603007e 0x24379823b13c1 0x1e4079828701ea 0xa4c0f68a3705ca) (w 0x1e1c26181fb117a 0xa1a011c0050002 0x11c201fc0f308e6 0x3cc143803f00b6)) (q (w 0xb2446481e2807f 0xb943d187a1106a 0x13429285a0809b 0x8c002878705ca) (w 0xfc3c3404d8002 0x10ec33986a50d0a 0x1e8c0268095007f 0x4002802311ce))) (q (q (w 0xc5c06a87708047 0x8c3d2404d8026 0x1a6c53940018002 0x11e24d80468047) (w 0x1e6447e852b00fd 0x16e07b80470f1a 0x20ca031ca0d0c51 0xb2c0688011036a)) (q (w 0xc94045820905ce 0x41439d8887053e 0x1a942de85c50c06 0x4143e587c300c6) (w 0x2352008c00500b6 0x11c3c684710832 0xf4a023c7950002 0x17c1a487bd116a))))) (q (q (q (q (w 0x3540d280a504e6 0x117c00983170f0a 0x1eb42e087e50ea2 0x11c420384190fde) (w 0x4f422b405b81e6 0xa7c192808b0596 0x171430181370efa 0xd3420483de80c7)) (q (w 0x16d430b844105d2 0x1cac10c84070c56 0x34c15382a908e2 0xb0414783ab01aa) (w 0x114c34a84a5064e 0x180c0798a0d00c6 0x18ec2e286930c9e 0x6bc37740638f5a))) (q (q (w 0x2354062406b92c6 0x11c420c8013062e 0x3cc000800500c6 0x44079804700b6) (w 0x17ba031c0050002 0x10c43d58013062e 0x101c220836702a2 0x129414783ab08e2)) (q (w 0x3d422f84530d2a 0x18ec2e286930c9e 0x3cc023805b0f5a 0x18c00280010022) (w 0x314014811080c7 0x3d40318a0d00d6 0x44079804700b6 0x292008c0050002)))) (q (q (q (w 0xd1a014c147027a 0x19f43b7404787ce 0x1eb42e08013062e 0x3543e4405b8022) (w 0x44506878500c7 0x1c61ba850a80d7 0x218c1d2848b0829 0x257c1a780670ef2)) (q (w 0x18843bd872b0eea 0x1d0c435867d0b4a 0x18ec2e2864f026e 0x1eb42e08141002a) (w 0x1e60028a0d0f92 0x20f2030c0610541 0x5ca038c52900e2 0x12940e1836306ca))) (q (q (w 0x1de4038831f0746 0xfc42b783d107a6 0x1dec39580610d6e 0x1d0c435867d019a) (w 0x50402f801500f2 0x1f24301864f0b82 0x4dc50685c50f5a 0x19f43c04071800a)) (q (w 0x16c035807100f3 0x28343d685c10022 0x79c087883c80b7 0x1c606a876e80d7) (w 0x19c245842b00b9 0x129409b81df02d6 0x44c28380f880bb 0x18d43bf823d05ca)))))))) (q (q (q (q (q (q (q (w 0xeac15382a900ba 0x1a5425282c107ae 0x1adc4af877910c6 0x3343bd872b00c2) (w 0x18ec327886b0cfa 0x17040a0801500be 0x1c415b81370f5a 0x443e485c50c06)) (q (w 0x14000805b141a 0x28343d685c100f2 0x261c01440118022 0x16e2b088c28053) (w 0x7202ec23f0585 0x3cc014401d8022 0x362014c45f0e66 0x743d48453009a))) (q (q (w 0xa4011404d8022 0x1e6c05280c70db2 0x170422f87a10e66 0x5fc02340238f5a) (w 0x88423986d9071e 0x271c37984070832 0xa63cf80f301ea 0x8c014867d08cd)) (q (w 0x170431d804d0f3e 0x1e1c3d4801d0f5a 0x600280010022 0x446b801180a6) (w 0x17c1c28146803b 0x238c03580970fa2 0x8e3d8834f0d4a 0x1ca42b088c311e9)))) (q (q (q (w 0xcc01183d70c16 0x237c30982b90496 0xb7c4a286bd029e 0x58c09b87b1076a) (w 0xabc01a81630fa6 0x1400e87d3026e 0x446b800102c6 0xd1c018833e803b)) (q (w 0x287c05a81e91042 0xc01380e901de 0xae4458838f0066 0x265c098802508e6) (w 0x28a416f814f08e2 0xabc0798137076a 0xd1a011c13702c6 0x107c20c833f00ee))) (q (q (w 0x28da001c003076a 0x24448b8471024e 0x514224805f080e 0x53c180863b0b82) (w 0x11cc09280e6804b 0xf5c1bf82b1089a 0x35424a81470092 0x92c01280bf0276)) (q (w 0x4430982b90066 0x1eb4313814f11be 0x8c1da8a2905be 0x58c3d8834f003a) (w 0x409b8005055e 0x4600081630fa6 0x5d426080030549 0x1d4c50683f1063e))))) (q (q (q (q (w 0xdc3e983b51452 0x58c09b8011141a 0xe0028001003a 0xe00188d70001) (w 0x1e7c22986970345 0xc00284a30f52 0xfc402b40118002 0xed434b83490f4a)) (q (w 0x1ea43cf8453026e 0x40088a0d0ee2 0x24c3d240118006 0x600080030022) (w 0x138c11683810fe1 0x93a001c00109f2 0x10441bb88d905b6 0xc26284f903b6))) (q (q (w 0xcdc41b40118002 0xddc140832d047e 0x182a00ec4f9042e 0x1314008801d14ae) (w 0x2092001c0010006 0x4001801189f2 0x1d243ed8116803b 0x1e043e3848f0f72)) (q (w 0x5a2011c013062e 0x8c0b0802b141a 0x8e00e87ad0c86 0x8d436d82770931) (w 0x18ec2e087770e56 0x19f2012c7ad0c86 0x17043ca8025091e 0x1f74228844b0f5a)))) (q (q (q (w 0x9e05187ae804b 0x152401380250fa5 0x8c50686a50d0a 0x21200ec01d099e) (w 0x7426b402380d2 0x18ec007401d8002 0x34c03740258f5a 0x1cbc3c88789004a)) (q (w 0x79a012c78b0f1e 0x86c3ba40278986 0x6422580cd0332 0x152420780d5149a) (w 0x204c24c8105002a 0x1a1401387950f8e 0x4dc3d686a50c86 0x426b8a0d003a))) (q (q (w 0x1704082819e8033 0x9e01287ad0c86 0xe6c2ab84130449 0x97425b8119011e) (w 0x1ebc3bb87c5044e 0x9c3e1873b0f82 0x1a9434285bd004a 0x283400e843b0ce6)) (q (w 0x6600084d70032 0x20640c480fb0571 0x1be436087d302fa 0x126402780bf00ca) (w 0x1efc3bc82231026 0x283400c878d0f62 0x10a00cc001026e 0x1cc3ed801d84aa)))))) (q (q (q (q (q (w 0x9ec2c4814101a6 0x12a012c7ad0b82 0x87400e812107b2 0xd3c35081370fb6) (w 0x19c09787ad0c76 0xd3c350802500d2 0x2da00ec7ad0c76 0xb1415d85fd0a6a)) (q (w 0x13e41a588d905b6 0x14a41fe8938804b 0x102c1ec8264804f 0x9cc0338115025e) (w 0x19f401184510d42 0x3741a780d5034a 0x1cbc3c887890ede 0x171432781370f1e))) (q (q (w 0x8e3d6863b0b82 0xd3c04d88eb09a9 0x1df43bd877f0a72 0x1a94471819b0afe) (w 0x224263842c8053 0x3f40e782990d1e 0x19f407289890102 0x1eb42e0825d01aa)) (q (w 0xae35286850b7a 0x90411f80270052 0x1a94471857f0336 0x19cc01180b30026) (w 0x450680030876 0x6540e781348007 0x1e54072808b01fa 0x3540d2867d0076)))) (q (q (q (w 0x1a942e085bd0f02 0xc50684cf0f5a 0x2684502859a804f 0x154c2ab8565080e) (w 0x1dd4395801c8053 0xac3dc401d8efa 0x8c00e80e5032a 0x15fc01386a50b7a)) (q (w 0x283400c845f0002 0x426b80038006 0x1fa420f80da803b 0x29410a84c10aba) (w 0x117c3be87750e56 0x73c0ca812a8047 0x9743b380fd0522 0x1f42013c03b002e))) (q (q (w 0x81402c40218042 0x13840658197007a 0x1e2200ac015100a 0x21343c8878b001e) (w 0x1fa4499855c801f 0xc60e880128057 0x4a019c63f0025 0x1740094025804a)) (q (w 0x13fc13685928027 0x1e3988006806b 0xde25a89bb097d 0xee42d80010e41) (w 0x6d41748109034d 0xb4416b8267036e 0x17c42fb842f0516 0xed407186030296))))) (q (q (q (q (w 0x1c1c00f80130e2e 0x97429487110e36 0x38c10080088027 0x1714270860301e6) (w 0x147c0f6801303ce 0x1c74392870f0986 0x216c00085ad0e22 0x2601d85290506)) (q (w 0xed414485d502d9 0x14a438887191422 0x171430180e300b6 0x1c44392803b0012) (w 0x26460885b0002 0x4388806d0e41 0x230400488d710b6 0x216c000835a8013))) (q (q (w 0x540a040098012 0x5642d84ac8027 0x1e5412e89890e41 0x123a00fc5a70bea) (w 0x1c8433e80f30d6a 0x5a201ec5a71046 0xa0c390885b0006 0xf601e808d0a1e)) (q (w 0x216c08e800909ae 0x5438840439182 0x131c2a9401590b6 0x230400a4047899a) (w 0x7a00ac5a71046 0x3540d0401f9182 0x28840c080ab0e1e 0x208c00f829d0dae)))) (q (q (q (w 0x10c00a84af0b4e 0x1fc417283528093 0x974023801f0082 0x1a9434285a70b86) (w 0x2428780150092 0x26e414340158086 0x208c06a867d04e6 0x128c470885b0b4e)) (q (w 0x9ca00fc01510b6 0x35433e800f1372 0x1e241a785a71046 0x2304387400f8f22) (w 0x3e00a800f0093 0xba00ac1af0e41 0x39433e8017032a 0x23f43684017834a))) (q (q (w 0xba417580170dd2 0xa7414c80410fe2 0x170c2fa8823002a 0x1a1412e80470b4e) (w 0x230400a829b0d4a 0x10c287801f001e 0x2426b804311ae 0x16d410c8012801f)) (q (w 0x22c10482e701a2 0x169c411848d02f2 0x9743528685008e 0x2414a800e8027) (w 0xb942bc854c802b 0x19e41688a3f041e 0x14a445e89cb03da 0xf0c1b0401791f2))))))) (q (q (q (q (q (q (w 0x14a441f89cb06fe 0x5c0f3401f91f2 0xd3c00f81e6802f 0x5400787910f12) (w 0x243d686270986 0x7c12e8016803f 0x5400485a70b86 0x3a00ac00f0986)) (q (w 0x2600480150422 0x216c004801b14d1 0x7340ca80d6801f 0x5e414582e905ce) (w 0x11c2d385f5017a 0x5612e86a50d0a 0x6c07d80330375 0x2304007885b0012))) (q (q (w 0x5e01a8594801f 0x3ec01980870659 0x24007803d09f2 0x58c244401b9182) (w 0x134416f88d1093e 0x3c42d88c112ea 0x270200fc01b0012 0x2344344801713fa)) (q (w 0x14c40fb81a8802f 0x2344058809f0e62 0x23041da82df1452 0x6c004800f10b6) (w 0x23440e08166805f 0x5743f040338af2 0xd635286850aa6 0xae200fc02f003d)))) (q (q (q (w 0x3c4ba803309a2 0x7c42d801b0012 0xb7c00b8a28805f 0x6c004800f1182) (w 0xda00bc02f10b6 0xbc00b87bf049a 0x5e004801f0f1a 0x1d5c2918397000d)) (q (w 0x1e26889750be6 0x1d5c29181bd09d9 0x2e4ba85f30016 0xeb433f8975101d) (w 0x1344003800b0a5e 0x15dc4878346800f 0x165448184ab03ba 0x1c39886890a02))) (q (q (w 0x3c00480170be6 0x6cc02882f48017 0x16544878a21052e 0xd1c27f84ab058a) (w 0x1da449f85770726 0x5c42d800b0356 0x2e1418009001e 0xd200dc5f30e61)) (q (w 0x12d4481801f8aca 0x3c0058017000e 0x3c003801b0012 0x1da200dc0170012) (w 0x2c00d84b5003e 0x240078017000e 0x2e4608074800f 0x236404f82bb0659))))) (q (q (q (q (w 0x2e42d800a802f 0xa0c00487f9001d 0xfc0314007800e 0x1c42d87a311ce) (w 0xa40b787e28013 0x97400386a50d0a 0xc941ad400f8f2a 0x9e200dc5c50c06)) (q (w 0x3e0038283001e 0x3540d280270cf9 0x23042d6401f81ca 0x54141885b000a) (w 0x7c3904005899e 0x133c2d385f51046 0x3e460800f0f2a 0x2304007885b0239))) (q (q (w 0x216c0008048801f 0xac13a8370803f 0x447040278fd2 0x230401d402990b6) (w 0xac00784d68057 0x8b42298098801f 0x95a015c00f110e 0x1544c184ef1086)) (q (w 0x101c01583b50b16 0x1c742b284b70aae 0x16b438f871908c6 0x1a142e286930506) (w 0x1c94003800f0d4a 0x974014885b0002 0x13bc273402b803e 0x1a4c38c84c50b16)))) (q (q (q (w 0x17d441981b30b8a 0x439280070b4e 0xa4015825d10b6 0x118a015c8c1003e) (w 0x6c00282e51192 0xa442d8001000e 0xac46b801f04ba 0x114c16040059182)) (q (w 0xa0c38c85ad0e4a 0x2304014885b0002 0xabc1a485c88037 0x1b7c4a28729078e) (w 0x13bc2a383d70c16 0x184c45884891022 0xed4229898303ca 0x1c642d687251452))) (q (q (w 0xa0c00d88c10042 0x216c00080fb000e 0x161200dc005001e 0xa442d800105b2) (w 0x3c141801b000a 0x23f406440059182 0x446087250d7a 0x1600d800510b6)) (q (w 0x3c38782e10039 0x1e3442d8787000a 0x2304022401b9182 0x1407d8009003b) (w 0x4c3e84009801e 0x540ca81b50136 0x19cc2d385f50516 0x1a1412e80470d46)))))) (q (q (q (q (q (w 0x89c00640138d4a 0x1d143e880410006 0x11c2d385c310b6 0x4c352868504ba) (w 0x15fc00d80fb14b2 0x36003800f000a 0xb400ac03905fd 0x238c2d385c3096e)) (q (w 0x1a94342825d008e 0xb84001401f8536 0x3ec52c885b0f9e 0x2400780050afe) (w 0x1a2c30c836a8053 0x12dc00f842d032a 0xa6414d800d0052 0x3ec0038a590026))) (q (q (w 0x1a9434288e30afe 0x6c12e8005001e 0x20c00a400d8012 0x238c2d385c3096e) (w 0x97402386a30ce6 0x4e14d86a50d0a 0x130401388c10019 0x3600280070506)) (q (w 0x15e414582970b21 0x25d4273832d0366 0x4427c80fb098a 0x169c2fa8007001a) (w 0x36002800f0036 0x1c262803104f9 0x3c00284f901f6 0x2352008c4f9104a)))) (q (q (q (w 0x2405e82e511ba 0x26002800d001e 0x7bc41a820d05a1 0x10b40ec868b0bb6) (w 0x78c3d088e704e2 0x169c2e187330f46 0x1a94342804711c6 0x3443d800e802b)) (q (w 0x9c0028009052e 0x1400382830982 0x13e400b833c8013 0x3ec141885b0012) (w 0x2c004c005001e 0x9744c4801c8017 0x3ec2d385f50016 0xaba006c00f000a))) (q (q (w 0xb4446081970026 0x97400680150646 0x216c2d385c30016 0x1c01080050afe) (w 0x9c00488d70012 0x1400382830982 0x1600780050022 0x1e0028a0d0e19)) (q (w 0x1e02004c85b0002 0x68a005ca0d000a 0xa54000400d800a 0x14005885b0e1a) (w 0x119a000ca0d1182 0x8a007c00510b6 0x283400c87790006 0x3c000800510b6))))) (q (q (w 0x9a434d82328007 0x1fb4411820303aa 0x169c03d80bd0fe2 0x1dd437780f505d6) (w 0x143b7872b0ef6 0xc00440018002 0x1408880008007 0x1c506800f0006)) (q (w 0x216c50680248003 0x4004800b000a 0x51788c1001a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h43 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,Z2059,Z3613⟩,⟨Z344,(R u82 Z1332 82),Z2344,Z3833⟩,⟨Z632,(R u126 Z1542 126),Z2682,(R Z3957 u56 56)⟩,⟨Z816,Z1854,Z3085,(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1160 95),(R (R Z2112 u97 97) u107 107),Z3682⟩,⟨(R u1 Z421 1),Z1403,Z2450,Z3881⟩,⟨Z671,Z1617,(R (R Z2750 u119 119) u125 125),(R Z3977 u56 56)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4073⟩⟩,⟨⟨(R u1 Z211 1),Z1222,(R (R u43 Z2191 43) u59 59),Z3737⟩,⟨Z513,Z1439,(R (R Z2537 u97 97) u114 114),Z3909⟩,⟨(R Z748 u31 31),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨Z952,Z1971,Z3337,Z4125⟩⟩,⟨⟨Z302,Z1254,Z2281,Z3789⟩,⟨Z594,(R u95 Z1484 95),Z2630,Z3935⟩,⟨Z786,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),(R Z4025 u23 23)⟩,⟨(R u82 Z1000 82),Z2039,Z3496,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),(R u43 Z2065 43),Z3619⟩,⟨Z380,Z1349,(R u63 (R u43 Z2388 43) 63),Z3842⟩,⟨Z638,(R u127 (R u95 Z1583 95) 127),(R Z2696 u114 114),Z3962⟩,⟨Z820,Z1868,(R Z3094 u59 59),Z4053⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1172 95),(R u34 Z2119 34),Z3688⟩,⟨(R u65 Z441 65),Z1412,Z2460,Z3885⟩,⟨Z714,(R Z1631 u31 31),(R u126 Z2781 126),(R Z3982 u23 23)⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R u63 Z3270 63),Z4077⟩⟩,⟨⟨(R u65 Z227 65),Z1226,(R (R u43 Z2196 43) u59 59),Z3745⟩,⟨(R u43 Z522 43),Z1452,(R u34 (R u18 Z2557 18) 34),(R Z3914 u56 56)⟩,⟨(R u95 Z758 95),Z1746,Z2912,(R Z4009 u56 56)⟩,⟨Z967,(R Z1984 u55 55),Z3445,Z4130⟩⟩,⟨⟨Z318,(R u18 Z1290 18),(R Z2300 u61 61),Z3794⟩,⟨(R Z613 u108 108),Z1502,(R Z2643 u119 119),Z3940⟩,⟨Z791,(R u34 Z1801 34),Z2969,(R (R Z4030 u23 23) u56 56)⟩,⟨(R u82 Z1011 82),Z2043,Z3505,Z4159⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R u43 Z2077 43),Z3635⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3854⟩,⟨Z648,(R u127 (R u95 Z1592 95) 127),(R (R Z2721 u55 55) u61 61),Z3966⟩,⟨Z824,Z1881,(R (R Z3119 u123 123) u128 128),Z4059⟩⟩,⟨⟨Z176,Z1199,(R u34 Z2134 34),Z3703⟩,⟨(R u65 Z450 65),Z1428,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3897⟩,⟨(R Z721 u110 110),(R u34 (R u1 Z1663 1) 34),(R u126 Z2788 126),Z3986⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1932 98),Z3318,Z4105⟩⟩,⟨⟨(R u65 Z237 65),Z1234,(R u43 Z2228 43),Z3760⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),Z2597,Z3919⟩,⟨Z778,(R u43 Z1764 43),(R (R Z2933 u59 59) u61 61),Z4013⟩,⟨(R u18 Z973 18),(R (R Z2008 u111 111) u119 119),Z3464,Z4136⟩⟩,⟨⟨Z330,(R u18 Z1303 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3800⟩,⟨(R Z617 u108 108),(R Z1525 u62 62),Z2655,Z3945⟩,⟨Z797,Z1824,Z2994,Z4035⟩,⟨Z1043,Z2047,Z3572,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),Z2096,Z3642⟩,⟨Z405,Z1395,(R u63 Z2402 63),Z3866⟩,⟨Z659,(R u127 (R u95 Z1598 95) 127),Z2732,Z3972⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R u126 Z3221 126),Z4063⟩⟩,⟨⟨(R Z191 u66 66),Z1214,(R (R Z2166 u108 108) u110 110),Z3719⟩,⟨Z497,Z1433,Z2511,Z3902⟩,⟨Z725,(R u34 Z1719 34),(R Z2802 u114 114),Z3994⟩,⟨(R Z938 u23 23),Z1958,Z3327,(R Z4110 u56 56)⟩⟩,⟨⟨Z287,Z1242,(R u43 Z2233 43),Z3765⟩,⟨Z543,(R u95 Z1474 95),(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨Z782,Z1778,Z2946,(R Z4019 u23 23)⟩,⟨(R u18 Z985 18),Z2013,Z3489,Z4143⟩⟩,⟨⟨Z335,(R u82 Z1323 82),Z2330,Z3813⟩,⟨Z625,Z1538,Z2678,Z3952⟩,⟨Z812,(R u98 Z1837 98),(R u126 Z3004 126),Z4041⟩,⟨Z1065,Z2054,Z3591,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),Z2060,Z3614⟩,⟨Z345,Z1341,(R Z2354 u62 62),Z3835⟩,⟨Z633,(R u126 Z1545 126),Z2690,Z3958⟩,⟨Z817,Z1860,Z3087,Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1163 95),(R (R Z2114 u97 97) u107 107),Z3683⟩,⟨(R u1 Z423 1),Z1404,Z2456,Z3882⟩,⟨Z700,Z1618,(R (R Z2752 u119 119) u125 125),Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4074⟩⟩,⟨⟨(R u1 Z212 1),Z1223,(R u43 Z2192 43),Z3739⟩,⟨Z517,Z1440,(R (R Z2538 u97 97) u114 114),Z3910⟩,⟨(R Z749 u31 31),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4006⟩,⟨Z962,(R Z1979 u55 55),Z3339,Z4127⟩⟩,⟨⟨Z305,Z1271,Z2283,Z3791⟩,⟨Z597,(R u95 Z1487 95),Z2636,(R Z3936 u56 56)⟩,⟨Z787,(R (R Z1796 u97 97) u107 107),(R (R Z2964 u123 123) u125 125),(R Z4026 u23 23)⟩,⟨(R u82 Z1007 82),Z2040,Z3498,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),(R u43 Z2067 43),Z3620⟩,⟨Z383,(R (R Z1363 u31 31) u59 59),(R u63 Z2390 63),Z3847⟩,⟨Z643,(R u127 (R u95 Z1586 95) 127),(R Z2697 u114 114),(R Z3963 u23 23)⟩,⟨Z821,Z1872,(R Z3096 u59 59),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R Z1178 u119 119),(R u34 Z2122 34),Z3689⟩,⟨(R u65 Z443 65),Z1413,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3886⟩,⟨Z718,(R u95 Z1635 95),Z2782,Z3983⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R u63 Z3271 63),(R Z4095 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z1227,(R u43 Z2224 43),Z3749⟩,⟨Z524,Z1453,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R u95 Z764 95),(R u43 Z1751 43),Z2920,(R Z4010 u56 56)⟩,⟨Z970,Z1985,Z3460,Z4131⟩⟩,⟨⟨(R Z323 u23 23),(R u18 Z1293 18),(R Z2302 u61 61),Z3795⟩,⟨(R Z614 u108 108),Z1503,(R (R Z2645 u119 119) u123 123),Z3941⟩,⟨Z792,(R u34 Z1802 34),(R Z2990 u62 62),(R Z4031 u23 23)⟩,⟨(R u82 Z1012 82),Z2044,Z3521,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1109 82),(R u43 Z2080 43),Z3637⟩,⟨Z401,(R u95 Z1372 95),(R u63 Z2398 63),Z3858⟩,⟨Z651,(R u127 (R u95 Z1594 95) 127),(R (R Z2722 u55 55) u61 61),Z3967⟩,⟨Z827,Z1886,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4060⟩⟩,⟨⟨Z184,(R (R Z1205 u23 23) u56 56),(R u98 Z2151 98),Z3706⟩,⟨(R u65 Z452 65),Z1429,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3899⟩,⟨(R Z722 u110 110),(R u34 (R u1 Z1666 1) 34),(R u126 Z2793 126),Z3987⟩,⟨Z917,(R u98 Z1937 98),Z3319,Z4106⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R u43 Z2229 43),Z3762⟩,⟨(R u43 Z530 43),(R (R Z1470 u31 31) u61 61),Z2604,(R Z3922 u23 23)⟩,⟨Z779,Z1765,(R (R Z2934 u59 59) u61 61),Z4014⟩,⟨(R u18 Z974 18),(R (R Z2009 u111 111) u119 119),Z3465,(R Z4137 u56 56)⟩⟩,⟨⟨Z331,(R u82 Z1316 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3803⟩,⟨Z618,(R u126 Z1533 126),Z2656,Z3946⟩,⟨Z807,(R u98 Z1826 98),(R u126 Z2997 126),Z4036⟩,⟨(R Z1044 u23 23),Z2051,Z3575,(R Z1044 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),Z2097,Z3651⟩,⟨Z406,Z1399,Z2435,Z3868⟩,⟨Z663,(R u127 (R u95 Z1599 95) 127),Z2736,Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4067⟩⟩,⟨⟨(R u1 Z205 1),Z1215,(R u43 Z2172 43),Z3722⟩,⟨Z498,Z1436,Z2512,Z3903⟩,⟨Z729,(R u34 Z1720 34),Z2897,Z3997⟩,⟨(R Z940 u23 23),Z1959,Z3328,Z4111⟩⟩,⟨⟨Z288,Z1247,Z2235,Z3773⟩,⟨(R Z561 u107 107),(R u95 Z1475 95),(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨Z783,Z1779,Z2958,(R Z4020 u23 23)⟩,⟨(R u82 Z997 82),Z2016,Z3491,(R Z4145 u56 56)⟩⟩,⟨⟨Z336,(R u82 Z1325 82),Z2331,Z3817⟩,⟨Z628,(R u126 Z1539 126),Z2679,Z3953⟩,⟨Z813,(R u98 Z1841 98),(R u126 Z3010 126),Z4042⟩,⟨Z1070,Z2055,Z3595,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1081 18),Z2063,Z3616⟩,⟨Z346,Z1343,(R Z2355 u62 62),Z3837⟩,⟨Z634,(R u126 Z1546 126),Z2691,Z3959⟩,⟨Z818,Z1866,(R Z3092 u59 59),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1166 95),(R (R Z2116 u97 97) u107 107),Z3684⟩,⟨(R u1 Z424 1),Z1406,Z2458,Z3883⟩,⟨Z702,(R Z1629 u31 31),Z2753,Z3979⟩,⟨(R u18 Z891 18),(R u34 Z1906 34),(R u63 Z3235 63),(R Z4075 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R (R u43 Z2193 43) u59 59),Z3741⟩,⟨Z518,Z1441,(R (R Z2539 u97 97) u114 114),Z3912⟩,⟨(R Z750 u31 31),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨Z963,(R Z1982 u55 55),Z3341,Z4128⟩⟩,⟨⟨Z309,Z1282,(R Z2297 u61 61),Z3792⟩,⟨Z605,Z1500,(R (R Z2641 u119 119) u123 123),Z3937⟩,⟨Z789,Z1799,Z2965,(R Z4028 u23 23)⟩,⟨(R u82 Z1008 82),Z2041,Z3500,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1094 18),Z2070,Z3632⟩,⟨Z392,(R (R Z1364 u31 31) u59 59),(R u63 Z2392 63),Z3848⟩,⟨Z645,(R u127 (R u95 Z1588 95) 127),(R Z2699 u114 114),Z3964⟩,⟨Z822,Z1874,Z3112,Z4056⟩⟩,⟨⟨Z139,Z1182,(R u34 Z2125 34),Z3690⟩,⟨(R u65 Z447 65),Z1424,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3895⟩,⟨(R Z719 u110 110),Z1644,Z2783,Z3984⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R u63 Z3274 63),Z4097⟩⟩,⟨⟨(R u65 Z232 65),Z1228,(R u43 Z2226 43),Z3756⟩,⟨(R u43 Z525 43),Z1455,(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨(R Z772 u111 111),(R u43 Z1754 43),Z2921,Z4011⟩,⟨(R u18 Z971 18),Z1991,Z3462,Z4133⟩⟩,⟨⟨Z328,(R u18 Z1297 18),Z2320,Z3797⟩,⟨(R Z615 u108 108),Z1512,(R (R Z2646 u119 119) u123 123),(R Z3943 u23 23)⟩,⟨Z793,(R u34 Z1810 34),(R Z2991 u62 62),(R Z4032 u23 23)⟩,⟨Z1023,Z2045,Z3524,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),Z2083,Z3639⟩,⟨Z403,(R Z1391 u123 123),(R u63 (R u43 Z2399 43) 63),Z3860⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),(R (R Z2724 u55 55) u61 61),Z3969⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4061 u56 56)⟩⟩,⟨⟨Z185,Z1211,(R u98 Z2152 98),Z3716⟩,⟨Z486,Z1430,Z2488,(R Z3900 u23 23)⟩,⟨(R Z723 u110 110),(R u34 (R u1 Z1668 1) 34),(R u126 Z2794 126),Z3988⟩,⟨Z926,(R u98 Z1938 98),Z3321,Z4108⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R u43 Z2230 43),Z3763⟩,⟨(R u43 Z531 43),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z780,(R u43 Z1766 43),(R (R Z2935 u59 59) u61 61),(R Z4017 u23 23)⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3467,Z4138⟩⟩,⟨⟨Z332,(R u82 Z1319 82),(R (R Z2327 u110 110) u125 125),Z3806⟩,⟨Z621,(R u126 Z1535 126),(R Z2670 u56 56),Z3949⟩,⟨Z810,(R u98 Z1828 98),(R u126 Z2998 126),Z4038⟩,⟨(R Z1046 u23 23),Z2052,Z3579,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1126,Z2100,Z3654⟩,⟨(R u1 Z417 1),Z1400,Z2446,Z3875⟩,⟨Z664,(R u95 Z1600 95),(R (R Z2747 u119 119) u125 125),Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4069⟩⟩,⟨⟨(R u1 Z206 1),Z1216,(R u43 Z2174 43),Z3724⟩,⟨(R Z510 u66 66),Z1437,Z2513,Z3906⟩,⟨Z735,(R u34 Z1723 34),Z2898,Z3999⟩,⟨Z949,Z1962,Z3333,Z4112⟩⟩,⟨⟨(R Z296 u66 66),Z1248,Z2240,Z3774⟩,⟨(R Z563 u107 107),(R u95 Z1476 95),Z2623,Z3930⟩,⟨Z784,Z1791,(R (R Z2959 u123 123) u125 125),(R Z4022 u23 23)⟩,⟨(R u82 Z998 82),Z2020,Z3493,Z4147⟩⟩,⟨⟨Z341,(R u82 Z1329 82),Z2333,Z3823⟩,⟨Z630,Z1540,Z2680,Z3955⟩,⟨Z814,(R Z1850 u108 108),(R Z3015 u114 114),Z4044⟩,⟨Z1071,Z2056,Z3596,Z1071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1083 18),Z2064,Z3618⟩,⟨Z348,Z1344,(R u63 Z2385 63),Z3841⟩,⟨Z637,Z1547,Z2692,Z3961⟩,⟨Z819,Z1867,(R Z3093 u59 59),Z4050⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1169 95),Z2117,Z3686⟩,⟨(R u65 Z437 65),Z1407,Z2459,Z3884⟩,⟨Z705,(R Z1630 u31 31),(R (R Z2779 u56 56) u62 62),(R Z3981 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4076⟩⟩,⟨⟨(R u65 Z226 65),Z1225,(R (R u43 Z2195 43) u59 59),Z3742⟩,⟨(R u43 Z519 43),Z1442,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R u95 Z753 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨Z964,(R Z1983 u55 55),Z3385,(R Z4129 u56 56)⟩⟩,⟨⟨Z315,Z1288,(R Z2299 u61 61),Z3793⟩,⟨Z612,Z1501,(R (R Z2642 u119 119) u123 123),Z3938⟩,⟨Z790,(R u34 Z1800 34),Z2968,(R Z4029 u23 23)⟩,⟨(R u82 Z1009 82),Z2042,Z3503,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1103 82),(R u43 Z2076 43),Z3633⟩,⟨Z399,(R (R Z1366 u31 31) u59 59),(R u63 (R u43 Z2394 43) 63),Z3849⟩,⟨Z646,(R u127 (R u95 Z1589 95) 127),Z2700,Z3965⟩,⟨Z823,Z1880,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4057⟩⟩,⟨⟨Z172,Z1196,(R u34 Z2128 34),Z3691⟩,⟨(R u65 Z449 65),Z1427,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3896⟩,⟨(R Z720 u110 110),(R Z1658 u128 128),(R u126 Z2787 126),Z3985⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3317,Z4104⟩⟩,⟨⟨(R u65 Z233 65),Z1229,(R u43 Z2227 43),Z3758⟩,⟨(R u43 Z528 43),Z1464,Z2594,Z3918⟩,⟨Z777,(R u43 Z1763 43),Z2922,Z4012⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3463,Z4135⟩⟩,⟨⟨Z329,(R u18 Z1299 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3799⟩,⟨(R Z616 u108 108),Z1514,Z2647,Z3944⟩,⟨Z796,(R u34 Z1811 34),(R u126 Z2992 126),Z4034⟩,⟨Z1032,Z2046,Z3546,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2089,Z3641⟩,⟨Z404,Z1394,(R u63 (R u43 Z2401 43) 63),Z3861⟩,⟨Z657,(R u127 (R u95 Z1597 95) 127),(R (R Z2726 u55 55) u61 61),Z3971⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z3123 u108 108) u128 128),Z4062⟩⟩,⟨⟨(R Z190 u66 66),Z1212,(R u98 Z2163 98),Z3718⟩,⟨Z492,Z1432,Z2499,Z3901⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),Z2795,Z3993⟩,⟨Z937,(R u98 Z1943 98),Z3325,Z4109⟩⟩,⟨⟨Z275,Z1239,(R u43 Z2231 43),Z3764⟩,⟨(R u43 Z532 43),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3924⟩,⟨Z781,Z1769,(R (R Z2938 u59 59) u61 61),(R Z4018 u23 23)⟩,⟨(R u18 Z983 18),Z2011,Z3488,Z4139⟩⟩,⟨⟨Z333,(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z622,(R u126 Z1536 126),(R Z2673 u56 56),Z3951⟩,⟨Z811,(R u98 Z1829 98),(R u126 Z3003 126),Z4040⟩,⟨Z1053,Z2053,Z3589,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u95 Z1157 95),Z2109,Z3665⟩,⟨(R u1 Z420 1),Z1401,Z2448,Z3880⟩,⟨Z665,Z1606,(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z207 1),Z1218,(R u43 Z2185 43),Z3735⟩,⟨Z512,Z1438,Z2525,Z3908⟩,⟨(R Z747 u31 31),(R u34 (R Z1729 u2 2) 34),Z2901,Z4000⟩,⟨Z950,Z1965,Z3335,Z4124⟩⟩,⟨⟨Z300,Z1251,Z2276,Z3787⟩,⟨(R Z564 u107 107),Z1478,Z2624,Z3931⟩,⟨Z785,(R (R Z1794 u97 97) u107 107),(R (R Z2960 u123 123) u125 125),(R Z4024 u23 23)⟩,⟨(R u82 Z999 82),(R Z2034 u56 56),Z3495,Z4149⟩⟩,⟨⟨Z342,(R u82 Z1331 82),Z2342,Z3830⟩,⟨Z631,(R u126 Z1541 126),Z2681,Z3956⟩,⟨Z815,Z1852,Z3071,Z4045⟩,⟨Z1074,Z2057,Z3602,Z1074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
