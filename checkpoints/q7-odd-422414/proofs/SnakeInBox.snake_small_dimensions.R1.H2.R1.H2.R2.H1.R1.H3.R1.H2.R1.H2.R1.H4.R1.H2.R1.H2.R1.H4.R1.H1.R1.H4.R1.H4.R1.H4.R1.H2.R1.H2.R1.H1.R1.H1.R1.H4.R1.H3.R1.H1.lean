import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 2007253) (lf 3359007)) (node (lf 113810124955783) (lf 1396146674501828646) (lf 133606435250403) (lf 3539279)) (node (lf 10330573028832560971784) (lf 139100906021037) (lf 1062978719843958954) (lf 3375485)) (node (lf 352291) (lf 99740291233316286277107722) (lf 139104933028083) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 133054732320846) (lf 13355786375) (lf 13355786375)) (lf 20267188238) (lf 118211594469526) (lf 3309867)) (node (lf 12013707411) (lf 3825655849) (lf 1612345848116297798) (lf 3473755)) (node (lf 50031738707987) (lf 680003) (lf 139104396091627) (lf 100065222246416)) (node (lf 1876141) (lf 15906480331) (lf 13872528070709319761976) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 92484965266054652776169490) (lf 14698569931) (lf 3522871)) (node (lf 47830433718291) (lf 136901614182553) (lf 57731273269289) (lf 3211625)) (node (lf 1286173) (lf 118211393167559) (lf 16175169712) (lf 10200834072)) (node (lf 819747502366670982) (lf 113813011087502) (lf 139104664527037) (lf 16107044899))) (node (node (node (lf 17043571204107) (lf 128658296356966) (lf 17043571204107) (lf 17043571204107)) (lf 4094107701) (lf 1679517) (lf 3547567)) (node (lf 118207768879239) (lf 12550758555) (lf 8855486620552901755048) (lf 3391859)) (node (lf 1302679) (lf 7047028807) (lf 134156727894226) (lf 86871887822876)) (node (lf 15637881001) (lf 120410953392339) (lf 3260675) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 11068532865973856059404) (lf 52232775720983) (lf 3490079)) (node (lf 1140957193) (lf 12416639155) (lf 1876069) (lf 3277139)) (node (lf 1269787) (lf 1135011022027194524) (lf 1941613) (lf 3539325)) (node (lf 1400995) (lf 129207314784459) (lf 139104664576181) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 14362124374) (lf 11208417415) (lf 11208417415)) (lf 97318323159184) (lf 66526426865689) (lf 3440943)) (node (lf 14161207443) (lf 66524279136281) (lf 128108608643271) (lf 3514795)) (node (lf 120407060603027) (lf 1679561) (lf 139104127639725) (lf 117657408552976)) (node (lf 3691323431) (lf 5302214727) (lf 16712106168) (lf 13825064995))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 1794261) (lf 3391803)) (node (lf 47830433718279) (lf 1116994424494424216) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 1286299) (lf 118210990497927) (lf 64329148555347) (lf 10201096216)) (node (lf 7046766631) (lf 1513252360850833424) (lf 1056863) (lf 16643981347))) (node (node (node (lf 2080514063) (lf 138553901154406) (lf 2080514063) (lf 2080514063)) (lf 12416622771) (lf 1135026967093543068) (lf 3293509)) (node (lf 118208171532423) (lf 4094124077) (lf 59930564976683) (lf 3539315)) (node (lf 10671595673) (lf 15638012103) (lf 133605831098546) (lf 102265050841116)) (node (lf 7181017131) (lf 133605361377491) (lf 3350935) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 16912449603) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 12617996333166656897046) (lf 3227941)) (node (lf 792713258540826760) (lf 12416639127) (lf 958565) (lf 3408215)) (node (lf 50029859676187) (lf 12483739806) (lf 68726792478797) (lf 3441023)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 136905641074869) (lf 10604027934))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 52232909905947) (lf 3162419)) (node (lf 7748434236364146507923) (lf 8120639529) (lf 127558852591782) (lf 3342691)) (node (lf 120407194820755) (lf 1876173) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 6912663591) (lf 52232104501263) (lf 2072701) (lf 14630469667))) (node (node (node (lf 13624270987) (lf 16107044965) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 16980336853) (lf 3277117)) (node (lf 47832446984211) (lf 33539064422427) (lf 132506789404873) (lf 3342701)) (node (lf 52228882915343) (lf 127007486173319) (lf 1666395641519816786) (lf 10201374744)) (node (lf 11879653543) (lf 63228026200147) (lf 1056893) (lf 102266795671606))) (node (node (node (lf 5301723147) (lf 138554169589866) (lf 5301723147) (lf 5301723147)) (lf 12685090997) (lf 6376054863) (lf 3342663)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 1630362445917274154) (lf 3252619)) (node (lf 1302673) (lf 1663051) (lf 66528306159669) (lf 10469810204)) (node (lf 7181000715) (lf 981902380739747986) (lf 3547567) (lf 119859250413626)))) (node (node (node (node (lf 4764917767) (lf 15369617486) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 14430126278) (lf 3162407)) (node (lf 5570224147) (lf 828762948696850582) (lf 2007269) (lf 3178841)) (node (lf 50029859659795) (lf 21475885116) (lf 68727060930605) (lf 83572547584016)) (node (lf 1417385) (lf 630859) (lf 2039929) (lf 131951999451166))) (node (node (node (lf 900812294652502150) (lf 14630559834) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284424723) (lf 1558297154224275482) (lf 3359031)) (node (lf 46731190542357) (lf 136901614297269) (lf 62129454243913) (lf 3457383)) (node (lf 120409073868939) (lf 56630687948871) (lf 1657395039200706664) (lf 136349106503696)) (node (lf 100616656707719) (lf 113813011087502) (lf 1711438235534524476) (lf 15435874339))) (node (node (node (lf 24740957921293) (lf 16643981413) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 16980336797) (lf 3440961)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 136905372803273) (lf 3457393)) (node (lf 10551960965571011592206) (lf 1035945575462789254) (lf 134706483716307) (lf 131951596797976)) (node (lf 12416589993) (lf 63228026183699) (lf 3162371) (lf 119858981978166))) (node (node (node (lf 5301854223) (lf 136355683172466) (lf 5301854223) (lf 5301854223)) (lf 31339772796967) (lf 63229100089443) (lf 3408207)) (node (lf 48929945346069) (lf 8389107757) (lf 130307900137643) (lf 3449251)) (node (lf 1253521) (lf 50033081278475) (lf 68727597867093) (lf 131951865233436)) (node (lf 129205167022219) (lf 7852466261) (lf 3424537) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 1745045) (lf 3408159)) (node (lf 711647915559436422) (lf 1396146674501828630) (lf 1053968771944571042) (lf 3244369)) (node (lf 12416393367) (lf 139100906021021) (lf 129758144315562) (lf 3391869)) (node (lf 417827) (lf 120410416455883) (lf 136905641320661) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 136353267253326) (lf 10134610055) (lf 10134610055)) (lf 166029074677774) (lf 48934106603545) (lf 3391789)) (node (lf 14161191059) (lf 3825655833) (lf 1612345848116297766) (lf 3490139)) (node (lf 50031738707979) (lf 811075) (lf 132507057873101) (lf 102264245534736)) (node (lf 1876149) (lf 1941709) (lf 136905641238713) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 92487031301390908245950482) (lf 14698569883) (lf 3211577)) (node (lf 30238650343447) (lf 833265998702641304) (lf 66528037642313) (lf 3309929)) (node (lf 1279055281468424212) (lf 127007486189767) (lf 16175136944) (lf 10939990040)) (node (lf 1035920284480454790) (lf 7583948817) (lf 16980549821) (lf 16107462768))) (node (node (node (lf 1140973579) (lf 131956831289446) (lf 1140973579) (lf 1140973579)) (lf 7852204085) (lf 2072733) (lf 3178821)) (node (lf 118209782161559) (lf 846779546229620890) (lf 9150634525732254580904) (lf 3424627)) (node (lf 1302671) (lf 860233) (lf 134156727894194) (lf 10469269532)) (node (lf 15637749897) (lf 133605092925651) (lf 3285391) (lf 131953610063926)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 52232641470487) (lf 3522847)) (node (lf 1224988445433233416) (lf 101717107957927) (lf 827491) (lf 3342675)) (node (lf 17044376608787) (lf 1532087) (lf 68727060930667) (lf 3359103)) (node (lf 1466531) (lf 129207314800843) (lf 134706483601589) (lf 113260301500446))) (node (node (node (lf 13355901063) (lf 15369683030) (lf 13355901063) (lf 13355901063)) (lf 131953275011240) (lf 66526426767385) (lf 3457327)) (node (lf 12013756563) (lf 3825639449) (lf 127558852821190) (lf 3162467)) (node (lf 102814874558603) (lf 1745097) (lf 139104396091597) (lf 119856431841296)) (node (lf 6912548903) (lf 5302181903) (lf 136905574121656) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 15436914790) (lf 13624254603) (lf 13624254603)) (lf 133602810945683) (lf 1794253) (lf 3440955)) (node (lf 47832447000599) (lf 1531963) (lf 108807751456828358694338600) (lf 3457387)) (node (lf 1548445) (lf 127007083520135) (lf 64329148555315) (lf 113259898847256)) (node (lf 7046897705) (lf 1513271052548505616) (lf 25636634718) (lf 16644333688))) (node (node (node (lf 43432789811215) (lf 131957099724906) (lf 43432789811215) (lf 43432789811215)) (lf 12685058227) (lf 6376087639) (lf 3342661)) (node (lf 118209782210711) (lf 4094124061) (lf 58830516477995) (lf 3277173)) (node (lf 1302685) (lf 13490512009) (lf 2007157) (lf 113260167282716)) (node (lf 58827831877675) (lf 120410953375891) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 12617969311018801217558) (lf 3260709)) (node (lf 1204243) (lf 12282388647) (lf 1876195) (lf 3424599)) (node (lf 50029725442067) (lf 21475328056) (lf 68726792478765) (lf 3473791)) (node (lf 1384611) (lf 981897982156300426) (lf 9150688575524852891828) (lf 15369224222))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 32439284441139) (lf 52232909840411) (lf 3277107)) (node (lf 1220629) (lf 8120639513) (lf 127008761233574) (lf 3359079)) (node (lf 102815008776331) (lf 1876181) (lf 9298226494919463764140) (lf 128652524994576)) (node (lf 6912532487) (lf 12322848423038629232654) (lf 68727329366077) (lf 14631067738))) (node (node (node (lf 11476885643) (lf 16108003440) (lf 11476885643) (lf 11476885643)) (lf 6863008549520194945170) (lf 14698586269) (lf 3350935)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 132506789404841) (lf 3285391)) (node (lf 1288081172555055126) (lf 127008023044231) (lf 1666395641519816754) (lf 15369175064)) (node (lf 12416524455) (lf 63228026216531) (lf 8658034801) (lf 12214362166))) (node (node (node (lf 2080497671) (lf 133057014022256) (lf 2080497671) (lf 2080497671)) (lf 16443187381) (lf 6376054815) (lf 3244363)) (node (lf 7896026205551422750854) (lf 4094074909) (lf 1630361895557480490) (lf 3375481)) (node (lf 10537345169) (lf 50033081294923) (lf 68727329415253) (lf 15369207836)) (node (lf 90068884532266470469812234) (lf 1089988771796639890) (lf 3383707) (lf 12483076154)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 2886000655) (lf 118211594469526) (lf 3424553)) (node (lf 3422773267) (lf 1515577) (lf 1892455) (lf 3359067)) (node (lf 32437673615371) (lf 21475885112) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 1482921) (lf 7315497035) (lf 66528306077785) (lf 133051511095326))) (node (node (node (lf 1138699) (lf 15369715802) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 1558297154224209946) (lf 3424567)) (node (lf 86321931657363) (lf 136901614297257) (lf 62129454243881) (lf 3506535)) (node (lf 8043492070650799079562) (lf 47834057990151) (lf 132507057856689) (lf 138548129792016)) (node (lf 127005875314855) (lf 113813011087502) (lf 1711438235534458940) (lf 15436374118))) (node (node (node (lf 95117487743115) (lf 16644874360) (lf 95117487743115) (lf 95117487743115)) (lf 3825639475) (lf 2072789) (lf 3473729)) (node (lf 118207768879251) (lf 12685107379) (lf 136905372803241) (lf 3482023)) (node (lf 10671579279) (lf 1646665) (lf 134706483716275) (lf 133051108442136)) (node (lf 11879653513) (lf 102157552558725185994768402) (lf 3187075) (lf 12214640694))) (node (node (node (lf 113809185431691) (lf 138554706460786) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796951) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 10330428896601853558792) (lf 8389107741) (lf 129207851638955) (lf 3539321)) (node (lf 86871888822416) (lf 58829979607051) (lf 68727597867061) (lf 133051376877596)) (node (lf 837764100167843978) (lf 12544308436063486623764) (lf 3244315) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 1761367) (lf 3440927)) (node (lf 1187857) (lf 1396146674501730326) (lf 1089997568963535010) (lf 3342673)) (node (lf 12416393353) (lf 139100905906333) (lf 1062978719843958954) (lf 3416479)) (node (lf 811043) (lf 129206509478091) (lf 136905641320629) (lf 100066161770526))) (node (node (node (lf 11208351879) (lf 138552290541646) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 48934106505241) (lf 3359023)) (node (lf 10403111059) (lf 8120639543) (lf 1612345848116068390) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 630857) (lf 132507057873069) (lf 9664225296)) (node (lf 1026919682631073954) (lf 15906480269) (lf 16712106216) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 14698504347) (lf 3309881)) (node (lf 47830836387863) (lf 1116994424628740248) (lf 66528037642281) (lf 3342697)) (node (lf 1279055281468424204) (lf 113812943986823) (lf 132506990739632) (lf 100065759117336)) (node (lf 1384489) (lf 7583932433) (lf 16980484285) (lf 16241279011))) (node (node (node (lf 17043571204103) (lf 133056342933606) (lf 17043571204103) (lf 17043571204103)) (lf 7852236853) (lf 16980287645) (lf 3195205)) (node (lf 118208171532435) (lf 1548349) (lf 9150666052578913616040) (lf 3473779)) (node (lf 87421577519247) (lf 7047159881) (lf 134156727763122) (lf 10940022812)) (node (lf 1400875) (lf 118211795902611) (lf 3293443) (lf 133053121708086)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 52232641372183) (lf 3178789)) (node (lf 9731956873) (lf 101717107957911) (lf 860261) (lf 3391829)) (node (lf 17044376608779) (lf 1532063) (lf 62129722712141) (lf 3383707)) (node (lf 1859747) (lf 120410416439435) (lf 139104933028053) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 131953275011216) (lf 12691900403601361141784) (lf 3506479)) (node (lf 14161240211) (lf 8120639541) (lf 127558852821158) (lf 3260771)) (node (lf 120409073885339) (lf 1876169) (lf 139104396091565) (lf 9664503824)) (node (lf 56628540153895) (lf 43435743043599) (lf 16712007864) (lf 14362001443))) (node (node (node (lf 10403045515) (lf 15704342629) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 2072795) (lf 3506491)) (node (lf 30238650327059) (lf 33539064487979) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 1302559) (lf 127008023109831) (lf 64329148424243) (lf 117657945423896)) (node (lf 7046766601) (lf 1728595) (lf 8658067577) (lf 16912449571))) (node (node (node (lf 5301739535) (lf 133056611369066) (lf 5301739535) (lf 5301739535)) (lf 12148170901) (lf 6376087631) (lf 3211591)) (node (lf 118209782145159) (lf 8389107771) (lf 1630362445917470794) (lf 3309941)) (node (lf 10671562897) (lf 15638012041) (lf 68727597867123) (lf 117658213859356)) (node (lf 3959775243) (lf 133605092909203) (lf 3482023) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 12617996332616565440534) (lf 3309861)) (node (lf 1812127763) (lf 12282388631) (lf 1908965) (lf 3490135)) (node (lf 50031738724379) (lf 175930450870328) (lf 59930564993069) (lf 3506559)) (node (lf 1417379) (lf 1053955576194228362) (lf 9298262528114529304756) (lf 126454441230366))) (node (node (node (lf 9740205152083657170950) (lf 136353804124246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225610018867) (lf 50033349713947) (lf 3309875)) (node (lf 15944596496403) (lf 66524279021593) (lf 1908841) (lf 3408231)) (node (lf 120407194820747) (lf 125358554317000) (lf 9298240007367613317292) (lf 131951059927056)) (node (lf 56628540137479) (lf 113813078204559) (lf 1711438235534524524) (lf 1335397))) (node (node (node (lf 13624369291) (lf 16241279077) (lf 13624369291) (lf 13624369291)) (lf 8929043885775664726162) (lf 16980336845) (lf 3375425)) (node (lf 47830836371463) (lf 1414163272303001626) (lf 136904835915977) (lf 3375473)) (node (lf 1288081172555055118) (lf 963883583378350214) (lf 1666395641519685682) (lf 126454038577176)) (node (lf 11342766217) (lf 50033618214931) (lf 1056889) (lf 113261912113206))) (node (node (node (lf 43432789794823) (lf 136355548954736) (lf 43432789794823) (lf 43432789794823)) (lf 16443220149) (lf 6375989279) (lf 3260747)) (node (lf 1253401) (lf 8389107765) (lf 130307900334283) (lf 3408249)) (node (lf 1286297) (lf 58829174317131) (lf 68727329415221) (lf 126454307012636)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3293449) (lf 15369453626)))) (node (node (node (node (lf 9597689991) (lf 128656685744206) (lf 9597689991) (lf 9597689991)) (lf 20267221030) (lf 14430126230) (lf 3162411)) (node (lf 5570256915) (lf 3825655861) (lf 57731273482279) (lf 3391835)) (node (lf 50029859659787) (lf 581699) (lf 110016824868412175078228012) (lf 86871082516496)) (node (lf 1876137) (lf 893005) (lf 13872528070710125199416) (lf 136350046027806))) (node (node (node (lf 2885787659) (lf 126458467762266) (lf 2885787659) (lf 2885787659)) (lf 63225610002451) (lf 1558295504352788506) (lf 3473719)) (node (lf 954862087519248530) (lf 136901614297241) (lf 66527500755017) (lf 3539303)) (node (lf 8043618172539944263826) (lf 98530627489893313900199942) (lf 16175169768) (lf 85772107743256)) (node (lf 127004935774343) (lf 13893189774) (lf 14020102025498824900668) (lf 15704342563))) (node (node (node (lf 918828892453707914) (lf 16912449637) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094074931) (lf 1745053) (lf 3506497)) (node (lf 118208171548823) (lf 12685107371) (lf 132506789159081) (lf 3539313)) (node (lf 1302683) (lf 598087) (lf 134706483585203) (lf 136349643374616)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3195139) (lf 15369420854))) (node (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 31339772698647) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 10330573028832560988180) (lf 95509714816837451367415836) (lf 129758144512202) (lf 3187075)) (node (lf 1335331) (lf 99739700883462732043010058) (lf 112434676543674628493180980) (lf 136349911810076)) (node (lf 1053936882281627786) (lf 1745107) (lf 3391773) (lf 133053390143546))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 52232775721031) (lf 3473695)) (node (lf 1140973581) (lf 1396146124410372118) (lf 1089999767986790562) (lf 3162451)) (node (lf 828746454143238280) (lf 851282596235411612) (lf 129207784521898) (lf 3441021)) (node (lf 1368227) (lf 113813212455051) (lf 139104664576213) (lf 102265185058846))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 66526426882073) (lf 3408175)) (node (lf 12013723795) (lf 66524279136297) (lf 1612345298024710182) (lf 3318163)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 139104127639757) (lf 113259361976336)) (node (lf 1368103) (lf 1695823) (lf 136905574121656) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 133602945179827) (lf 120410617757850) (lf 3359035)) (node (lf 30238247673863) (lf 1116994424628641944) (lf 62129453998121) (lf 3359083)) (node (lf 1279055281468375052) (lf 127008023060679) (lf 1990771) (lf 102264782405656)) (node (lf 3825541159) (lf 7583899665) (lf 139104597409980) (lf 16241680498))) (node (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 93091568025198314593337364) (lf 16980222109) (lf 3227973)) (node (lf 118209782145171) (lf 4094124085) (lf 1925227) (lf 3506547)) (node (lf 10671546511) (lf 7047028745) (lf 1099011914909499570) (lf 100066027552796)) (node (lf 3959791659) (lf 133605361361107) (lf 3326211) (lf 136351656640566)))) (node (node (node (node (lf 89070240874630) (lf 16241279043) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 12617996333166656897094) (lf 3195173)) (node (lf 11879456911) (lf 12416639143) (lf 893029) (lf 3359063)) (node (lf 32437673631771) (lf 1499295) (lf 62129722712109) (lf 3408255)) (node (lf 368681) (lf 129206509461643) (lf 139104933028021) (lf 119857371365406))) (node (node (node (lf 13745036271623) (lf 128657222615126) (lf 13745036271623) (lf 13745036271623)) (lf 131953274978448) (lf 1794139) (lf 3522863)) (node (lf 14161436819) (lf 3825541145) (lf 1044962122311188646) (lf 3309923)) (node (lf 102815008776339) (lf 1745101) (lf 132507057627309) (lf 15369109520)) (node (lf 3691307015) (lf 52232104534031) (lf 136905574121656) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 15705350250) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 1794205) (lf 3522875)) (node (lf 47830836371475) (lf 33539064487963) (lf 136905372803303) (lf 3309933)) (node (lf 17044242358287) (lf 118211393151111) (lf 63228563054643) (lf 119856968712216)) (node (lf 10920940896786378440712) (lf 50033618231379) (lf 8658067569) (lf 16912769148))) (node (node (node (lf 2080497675) (lf 136355146301546) (lf 2080497675) (lf 2080497675)) (lf 16443154611) (lf 6376087583) (lf 3293511)) (node (lf 6715326495144419672198) (lf 68723570860085) (lf 1630362445917470762) (lf 3342709)) (node (lf 1302681) (lf 127556839325832) (lf 66528306159701) (lf 119857237147676)) (node (lf 7181131819) (lf 133605361344659) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 13825253454) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 118211661586583) (lf 3326245)) (node (lf 3422740499) (lf 12282290327) (lf 1941733) (lf 3539287)) (node (lf 32437673615379) (lf 175930450870328) (lf 68727060930637) (lf 3539327)) (node (lf 1482915) (lf 1053962173263995018) (lf 9298276040562678857908) (lf 128653464518686))) (node (node (node (lf 756688309946753158) (lf 138552827412566) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225878454323) (lf 1558297154224275530) (lf 3391797)) (node (lf 29139004497941) (lf 94300641405253634983526424) (lf 66528037642343) (lf 3424615)) (node (lf 120409073868947) (lf 1630279) (lf 1974385) (lf 133050571571216)) (node (lf 88859811120682653817520134) (lf 13893189830) (lf 14020102025498824900668) (lf 1876131))) (node (node (node (lf 13624500363) (lf 16242221170) (lf 13624500363) (lf 13624500363)) (lf 8929061900174174208146) (lf 14698520733) (lf 3408193)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 136904835915945) (lf 3408241)) (node (lf 1288081172555022350) (lf 1035941177416278150) (lf 1666395090623021106) (lf 128653061865496)) (node (lf 15637749927) (lf 63227757748243) (lf 1056881) (lf 117659958689846))) (node (node (node (lf 5301723143) (lf 138554572243056) (lf 5301723143) (lf 5301723143)) (lf 1499191) (lf 1859683) (lf 3342667)) (node (lf 31337759301653) (lf 4094009373) (lf 130307900334251) (lf 3424633)) (node (lf 1286289) (lf 58829979639883) (lf 64329148440629) (lf 128653330300956)) (node (lf 129204227498123) (lf 7852433491) (lf 3457297) (lf 126456320278586)))) (node (node (node (node (lf 11208302727) (lf 131955220676686) (lf 11208302727) (lf 11208302727)) (lf 20267221006) (lf 14430027926) (lf 3244331)) (node (lf 5570453523) (lf 66524279136309) (lf 57731273252903) (lf 3440987)) (node (lf 50031738740763) (lf 614467) (lf 110016824881924623227781164) (lf 9663963152)) (node (lf 1482925) (lf 1679563) (lf 13872528070710125068344) (lf 138549069316126))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 12765570287405265141786) (lf 3506487)) (node (lf 1237015) (lf 136901614280857) (lf 66527500754985) (lf 3178857)) (node (lf 8043618172539944263818) (lf 98531217785703672605851654) (lf 132506990739632) (lf 86871619387416)) (node (lf 127005875298439) (lf 13893157006) (lf 16980549869) (lf 15704809578))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 2072781) (lf 3522881)) (node (lf 100615582834823) (lf 12550824107) (lf 136904835670185) (lf 3359091)) (node (lf 10671546511) (lf 5973286983) (lf 133605898215603) (lf 138548666662936)) (node (lf 12416524425) (lf 102158438020455122562727954) (lf 3227907) (lf 126456051843126))) (node (node (lf 113810124955787) (lf 30239992635415) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 10330573028832560988168) (lf 139100906021045) (lf 129758144512170) (lf 3219847)) (node (lf 319523) (lf 99740291179273090748661770) (lf 112434676557187076642734132) (lf 138548935098396)) (node (lf 1417261) (lf 16443416787) (lf 3522845) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x87a43fc3e90831 0x1c34359488180d2 0x220e38686008d67 0x221e0a988858caa) (w 0x1adc314c6f90c51 0x222e02783bc9113 0x54a446c70d0ca9 0x13c041488f823e)) (q (w 0x197e2f8865e9123 0x17bc32e48938636 0x1bda32ec6090636 0x225632c86f78df2) (w 0xefa44bc31b0b3a 0x120425548998046 0x227638686249137 0x227e2f9870b0b95))) (q (q (w 0x1c2a450c05f0779 0x1c3432348a38e1a 0x19a435386148c8f 0x1ae2452c3270322) (w 0x22a625388a78bda 0x172c451c8a30de5 0x189644686249157 0xeda456c417076d)) (q (w 0x75c27248af869a 0x22ce38686d49163 0xef245ac051077d 0xe141de48b7809a) (w 0x22ee2f8860a9173 0x1b3245ec07d077d 0x147628e86110de2 0x13f2308c1b10439)))) (q (q (q (w 0x227436a46cd8ab2 0x230601283be917f 0x1c5a461c7150b95 0x182e30585cb0be2) (w 0x231631586db0c0d 0xefa463c2eb0ef1 0x107a464c05f066e 0x47c0aa40e181c2)) (q (w 0x23360f7821e9197 0x94400748cf8f0e 0x1bf431848d18316 0x644121860d0c63) (w 0x2356152828091a7 0x165a46bc2ed0629 0x131429c48d984e6 0x2376462815491b7))) (q (q (w 0x171a46fc26904a5 0x1952470c20d041e 0xc5c16988e38c8e 0x239e290853c91cb) (w 0x55a474c5810ac9 0x1692475c319110a 0x1ebc00748ed89b2 0x23c62f9870091df)) (q (w 0x19fa33ec6db0cf9 0x17ac31d467f8d52 0x180647886008bd7 0x23ce38187050cad) (w 0x11ac3c748f58632 0x23e6386869a91ef 0x1922326c5ef0c99 0x23f630188fb8e0a))))) (q (q (q (q (w 0x3a326c64d0d45 0x23e438047b38f66 0x211c235883691ff 0x240e3e7800e9203) (w 0x172a3d3c7a7001d 0x116c19a47118e22 0x11c4413490588be 0x17b4315490788da)) (q (w 0x242e32d82211213 0x125c24c83070b8d 0x1c02486c1a10346 0x2409e490f913a) (w 0x11cc41b413d827e 0x11cc409413f8f3e 0x11c43c649118f16 0x20ea488c91108ea))) (q (q (w 0x3a489c82b08d6 0x245619a87b78f6e 0x167a31cc70d0c71 0x18e432a4917912a) (w 0x18fa48dc2851233 0x18fe30482850bde 0x1814349c6f90d25 0x1a3e386868e923b)) (q (w 0x17ac302491f8de6 0x1e8e3d1800e9243 0x172c31586db0e25 0x18ba491c2210c57) (w 0xa9441a462f8be2 0x115419a49258fae 0x24a63828702924f 0x183a495c5ef0c11)))) (q (q (q (w 0x183e0c886430dfe 0x182411085ef0c59 0x9142f186328bdf 0x1ebc0d245e38c26) (w 0x12642e346439056 0x1f3c0d247af892e 0x17a430b47cf90be 0x16042d445e98322)) (q (w 0x24b61f5841c8c2f 0x158a28ec51d0321 0x120427f492f8b02 0x24ce48583189263) (w 0x1a4449ac7050d39 0x1e7249cc439126f 0x1364482493b8baa 0x21da49fc5ad127b))) (q (q (w 0xefa4a0c869099e 0xd041df4943869a 0x251e2ea8834928b 0x181a4a4c5810b49) (w 0x133c416494b8cfa 0x18a431d494d9062 0xedc02880828c53 0x11cc415463b877e)) (q (w 0x1be433d494f8f26 0x23de47b878c8cf7 0x23dc239846f104d 0x25461e9883c91ef) (w 0x254e17682eb0efd 0x172c18c888d0e15 0x1dd24aac2fb0e17 0x1ff24abc7f705d6)))))) (q (q (q (q (q (w 0x21c24acc77b05d6 0x21124adc77705f6 0x208a4aec79d08de 0x20d24afc79d08ea) (w 0x55a4b0c79d08e6 0x183c15b49638cba 0x1eae3d5800e8c1f 0x1e6c4b2c4790f2d)) (q (w 0x25a613680bc92cf 0x25ae24984990ac1 0x25b611088c502ad 0x70a4b7c3e50839) (w 0x75c2a141c3830e 0x43c3ba497183a2 0x1c524b9c7f70f2a 0x182630487158d52))) (q (q (w 0x169a4bac60b02ad 0x1b624bbc4950932 0x1c3436349798bda 0x25f61a883be92f7) (w 0x25fe17881ef05ad 0xb16163819b0589 0xb1e2e4890b0635 0x1b8a45fc8bf0a71)) (q (w 0x192e32586e38df2 0x1b1e29c88b30d8d 0xefa386c70d0dbd 0x76411448b3869e) (w 0x260e47983169303 0x6c441e49858b72 0x6c416349878fb2 0x26264bd8700858f)))) (q (q (q (w 0x23c436f498b89da 0x23c624b85328dbf 0x1bd24c6c02b077d 0x1bd62ce85b51252) (w 0x18344c7c6fd0bb1 0x7c44c8c1910002 0x12d42ce499383d2 0x265e2b6879c932b)) (q (w 0x88a370c7050dc1 0x142429e499983de 0x2676152886e9337 0xc624cbc9970f3d) (w 0xbb44cfc21f0c4a 0x176400049a18b92 0xe341de45d98bb6 0x1b5e49486d68bb7))) (q (q (w 0x189a4d1c56b0b6d 0x192632486278e0a 0x269615182a50eb9 0xc5c471c8e305ad) (w 0x26a62e482ed134f 0xa124d5c1ef0ffd 0x17c432749ad8362 0x193e28485ba8be3)) (q (w 0x12124d7c1b1094d 0x1c02242c18d0926 0x17b431e49b18c8e 0x14c02a85069367) (w 0x26de1c583bc936b 0x26e602780510a0d 0x16824ddc2a50635 0x148427f49bd896e))))) (q (q (q (q (w 0x1b642f6865a937f 0x155a36cc31b0bdb 0x114449349c18476 0x270e1a083b6924f) (w 0x271618b89190505 0x1b2a20dc0db0835 0x26cc35c49c78db6 0x26ce25382810d73)) (q (w 0x1b224e4c23b05a9 0xd0c1df49cb8e0a 0x273e2f882d2939b 0x12ba4e8c4d10a79) (w 0x189c36444af834e 0x198c37e86868c4f 0x1b262b688248d0f 0x4c648081311205))) (q (q (w 0xc6a4e9c38b088d 0x109c2d049d58b92 0x26f62e489bc93af 0x107a4ecc50b0b75) (w 0xff419a49db8682 0x277e4ed841d13bb 0x1ada4f0c3e9088d 0x22fc11049e38df2)) (q (w 0x27962258334917f 0x14f42a081dd09c5 0x16b4139859493cf 0x11244f249e98b4a) (w 0x27ae0b183bc93cb 0x8b24f6c4270b3d 0xb0a116c22f0332 0x1ae4142422f83b2)))) (q (q (q (w 0x15ac2d249ef894a 0xb0a4f9c4b513e3 0x78427049f584d2 0x16ea4fbc5a50b52) (w 0x16ea4c5c5c91316 0x7bc285821f121e 0x242410f490f8b92 0x1d0e3a1800e93f3)) (q (w 0x27ee40c846d1075 0x17ce2f987010b75 0x198a314c6290509 0x198e1938001131e) (w 0x2e405a8033005e 0x2642019c0fd01fe 0x21124c7c2330472 0x3a4fec82308da))) (q (q (w 0x11b43ea41938326 0x11b43a749ff8fb2 0x11dc2b14a018e96 0x1cac1e188409407) (w 0x20542358812940b 0x11c440c4a07920e 0xf140194a099056 0x1ca423887269417)) (q (w 0x20c4238881e941b 0x1fbc23587f0941f 0x20b4235883c9423 0x1d34235874e9427) (w 0x20c42358840942b 0x120e2498482942f 0x158250cc3e90839 0x28761f38a1b8802))))))) (q (q (q (q (q (q (w 0x16a250fc38b076d 0xc6a510c5a503c2 0x1c8248cc2831232 0x178c0c84a2380d2) (w 0x28961cf84468bc7 0x289e23980c502a5 0x180a514c24d0ad1 0x228c2cf4a2b8e0a)) (q (w 0x1c3a451c56d0b96 0x172c21b8a2d926a 0xc415a80fe945f 0xdcc1bc8662856b) (w 0x28ce24085609463 0x28d6141892102ad 0x28de2e882fb062d 0x245e2ea8917062d))) (q (q (w 0x1a6a299c3a30a65 0x13b22f9c4370be6 0xdac01c4a398a16 0x150a51dc1df0042) (w 0x28ac34e4a3d899e 0x47c21d888f0d3b 0xf541e786629457 0x198e159831a87ab)) (q (w 0x28fe1bb81110875 0x150c29e82130a65 0x1a8c35488c28a67 0x1b2c36d86a09483) (w 0xddc365c4f3086e 0x291608781529487 0x22da523c34d0841 0x18240aa48b780aa)))) (q (q (q (w 0x1b9a304c0790b96 0x292635185510d52 0x292e1c2852709f9 0x1592526c24d0ac5) (w 0xeea527c56b0462 0x134c25643bb80be 0x1a52529c1bb14a3 0x223a38ac5cb0e2a)) (q (w 0x1c3c2e54a558c16 0x1c0c382870e94af 0x16d4387c5cb0e07 0x19ae335832694b3) (w 0x69429a81bd14a1 0x296e14a841c94a3 0x1a5252ec8f30b75 0x1c0c2dd46958d52))) (q (q (w 0x7e446847038b96 0x1c4e38985ca94bf 0xb64530c5f10e2d 0x197c51b4a638b96) (w 0x1906330864094cb 0x299e2e582830e2e 0x29a620c802b0839 0x29ae1de8027076d)) (q (w 0x16a2536c2bd0b51 0xbc416a4a6f84d2 0x29a41ab841894e3 0xedc535835894e7) (w 0x29de06b815294eb 0x128253cc3a30669 0x74c2d64a7b896e 0x158a53ec4d7095a))))) (q (q (q (q (w 0x6ec2564a7f8512 0x91c2b14a8189ae 0x199c1934a838b0a 0x1b5e36b85b48ccf) (w 0x12ac256802d06a9 0x2a1e1a884b2950b 0x22c625588b10965 0x1692544c3e314f1)) (q (w 0x23042594a8b899e 0x222c2814a8d86a2 0x2a4608f82d8951f 0x2a4e19a838514e9) (w 0xc9a54ac11f0875 0x9bc2cb46698cd2 0x133254bc5610ad2 0x2a6625084a70392))) (q (q (w 0x1502537ca6f0ac9 0x1a1c1934a9b8416 0x1a8e35486a28d0f 0x172a354c139088d) (w 0x2a6c2814a6194c2 0x1a6e446869a9537 0xe4a446ca6105a9 0x298627f84fd00ae)) (q (w 0x1ada547c38f151d 0x28b421c467b8cf6 0xd3420c46b78b96 0x2a76267853c945b) (w 0x55254fc2b3122d 0xa8c18d4aa180d6 0x28605089689547 0x95a241c18d0905)))) (q (q (q (w 0x61c0e042578316 0x164e24c85928383 0x121a2cac4990b29 0x62c12a4487831a) (w 0x7ee0c481fa84ab 0x94a0fec18903f9 0x126446c42538316 0x165e24c859691b3)) (q (w 0x1382298c4970a61 0x125427244e1892a 0x14d624b853489cb 0x237a271c49509c5) (w 0x123426448df8316 0x15f6248857c8993 0xdfa1c0c31f0701 0xc7c1be437f863e))) (q (q (w 0x7ce0c081f286fb 0x1332265c48d0995 0x12442bf44cd891a 0x9160c182448aff) (w 0x902121c1830485 0x123c28f42418306 0x146e247851a8a3f 0xf6a1efc32107bd)) (q (w 0xc841ee43db8642 0x6de0bf81b687bb 0xcf219fc31d067d 0x61423e433d863a) (w 0x11ee0c2847a88fb 0x223a23fc18508fd 0x4c409f488f88de 0x234e0c188d28263)))))) (q (q (q (q (q (w 0x28c24b4c1811325 0xc841ea4993863e 0x24fe4bb893e87ab 0x2942518c5d112a9) (w 0x17940004a51800e 0x179e2f380008bcb 0x22eec5dd0001 0x178400045df8bbe)) (q (w 0x178630681908003 0x642306c6130321 0x186c0e741918c2a 0x8263118208839f) (w 0xc9a133c63704cd 0x1a341fd43278cca 0x172e38b85ca87f7 0x8222fec7050bf9))) (q (q (w 0x1c1413342098e0a 0xfee38283fa84cf 0x73a2fcc6f90bf1 0x1b6c2fb41cf8df2) (w 0x17fe33085fe8bef 0x1862309c6fd0d55 0x1bf430e46158dfa 0x177637f85dc8c33)) (q (w 0x177a193c6ff064d 0x1bc433345df8de2 0x187636986ac8c37 0x2311c6d30ce9) (w 0x1b4c30640018da6 0x17d635385f48c1b 0x179231bc6a70cdd 0x1a9c33445e58d4e)))) (q (q (q (w 0x179e32985e68cc3 0x3a0c3c187001d 0x6340074197832e 0x5f60be800e831b) (w 0x3a0c4c189001d 0x654007418b8316 0x194e3da800e832b 0x3a332c783001d)) (q (w 0x1f1c00746678f76 0x19be3e1800e8cd3 0x3a33ac765001d 0x1efc007468d8f96) (w 0x1e00381a4801f 0x692005c00b0349 0xc8c23e400d801a 0x11ee191847a834b))) (q (q (w 0x69223ec32308fd 0x122c23d41a58916 0x11f6245847c88f7 0x235a23fc493090d) (w 0x11cc53b44878ba2 0x1aae2378a2a8d4f 0x94a356c49714a1 0x138c2a146d3837e)) (q (w 0x138e47882130332 0x45453846db93ce 0x1be614688de8de3 0x62a37ec9790a71) (w 0xc5a37fc00b000e 0x1c5e159870585d6 0x1d961f880af0ac5 0x279a3c1c3a30a81))))) (q (q (q (q (w 0x12fc45247b58a56 0x227c32a44bd897a 0x1efe2f286348f77 0x1f0e2cf891f0821) (w 0xbac3e3c10f05a9 0x247e1c18a748f97 0x1a9a515c6410505 0xff450d4a518222)) (q (w 0x158c1ff85689437 0xecc4a5815494e3 0x2a96028839694ef 0x23c2553c3bf076e) (w 0x23c629e85430426 0xef2554c2f90bd1 0x18042dd4aab86e2 0x2ab63dd831a8c03))) (q (q (w 0x2602557ca5d0631 0x165c2b24ab18426 0x2ad62f386b09567 0x1682305c60b02a5) (w 0x14f425a831b112a 0x2ae61e68564956f 0x2aee25a81a70961 0x280a55ec111144d)) (q (w 0x142c3814a038462 0x2afe26785328e07 0x264a560c9290b71 0x197c18b4ac387b2) (w 0x10e449b8410958b 0x2b1e1e98427018a 0x2b262da88f3146d 0x17ca3e1c0cb0f85)))) (q (q (q (w 0x1aea2f9c50b06ee 0xce425084370d46 0x1eec18b4acb86ee 0x2b3e33e83b2959b) (w 0xc568c359077d 0x2b561cb8ad380a2 0x16e4378854d0871 0x2b5e44283168de3)) (q (w 0xbec56cc8f50b71 0x14d256ec56d15b7 0x2b862838adf841e 0xaa43e14ae389fa) (w 0x2b962f386c48f87 0xbac5664ae78992 0x2bae062860a95d3 0x229628c85171149))) (q (q (w 0x14f254fc2fb153d 0xa442d44ab19562 0x2bbe1c58ae295db 0x1bc2578c3cd0839) (w 0xce425046f1822a 0x2bd6088843895e7 0x1082524ca49086d 0xe7c27e4af7804e)) (q (w 0xf7634383dc95f3 0x1072343c377145d 0x119c19a4afb81ba 0xf3421b446588ca) (w 0x2bf62f486d088cf 0x106257fc50b0b69 0xfd2580c337079a 0x2c0e20f84190152)))))))) (q (q (q (q (q (q (q (w 0x13442554b05868e 0x1072584c347160f 0xd1c2554b0b82c2 0x2c262408b08961b) (w 0x1072587c3690a79 0x120454b4b1187c6 0x2c5624084fc9627 0x2c5e2c383e30ac1)) (q (w 0x90258cc5890ac5 0xe2427e4b1b84f6 0xcdc20f4b1d8a46 0x2c862f486c4963f) (w 0x2bfa591c3470831 0xda42564b258ada 0x9d42cb4b278966 0x2c541cf8a6084eb))) (q (q (w 0xd2419a4b298902 0x2cae58784188693 0x2caa596c2310505 0x9242b14b2b8a42) (w 0x15642e34b2f8b12 0xbb43854b3194c2 0x119e1b884669667 0x2cd61c9800907e1)) (q (w 0x2c1259bc339081d 0x13444784b058656 0x2fc5784b398652 0x2cf61e685549677) (w 0x239c53084d10909 0x114c19a4b3f8a42 0xe8c56f445788ae 0x27c256fc4fd0a0e)))) (q (q (q (w 0xb40e04b4189aa 0x16a25a1c4ad0956 0xa3c5a14b458536 0x2d1e2568a7d0b5a) (w 0x10525a4c5230a79 0x13f25a5c3d7019e 0x136419a4b4d8a46 0x2d4626a84aa969f)) (q (w 0x27a2586c4d51619 0x133c5458b538802 0xcac26c89e896ab 0x2d664ee8a7296af) (w 0xcd25adc5950b51 0xbb418c4b5d8a4e 0x163c15c85a696bf 0x2d8e0ec854296c3))) (q (q (w 0x16945b2c4b50949 0x2da615c85a896cf 0x16b25b5c2bb0b59 0x148426d853f03b2) (w 0x2dbe25a88e696db 0x16525b8c20b0451 0x13fa5b9c4e10336 0xdc42824b7588ee)) (q (w 0x2dde58289048a0b 0x2cda561c3d11585 0x2da238ac71507a6 0x29f45a14b378b0a) (w 0x2de61f7856896d3 0x54a5a3c481168d 0x9242b24b7b8186 0x14b42e34b7d8b0a))))) (q (q (q (q (w 0x1d963b2856096ff 0x1bc25c0c385076d 0xd3425546f185e2 0x2e161c283349707) (w 0x16a25c3c20f03f5 0x226420f45918b22 0x27da5c4c34f1133 0x2da25c5c32b0b1a)) (q (w 0x2b7a5c6c5ad057a 0x840834b8f8716 0x2c0a015c3590056 0x141a5c8c32b0682) (w 0x2e561c78b939116 0x2d325cbc343076d 0x15b42dc4b4d870a 0x2e6e193866c9733))) (q (q (w 0x2e7625f81ad0945 0x12825cfc0d702ad 0x17c1df4ba1866e 0x2e9657884389747) (w 0xef25d3c369076d 0x39c20e4ba9871e 0x160c2b04bab87da 0x111a5d7c3e3175b)) (q (w 0x14f25d8c3ef026e 0x13644784bb38742 0x10725dbc335176b 0x133c5a34bb987da) (w 0x22bc55283be9777 0x12a44784aa5869a 0x2efe1a08aa6977b 0xe842714bc18652)))) (q (q (q (w 0x2ece5d988f089c7 0xf02271c4e313cd 0x14842a04bc386e2 0x27761cf89dc978b) (w 0x158a120c6330481 0x12d44784bc78462 0x2a1e0df8a869793 0x2f2e0df83510961)) (q (w 0xd3420f80a91459 0x135c16085ac979b 0x2d461a18b50979f 0x7025e8c9710959) (w 0xaf41884bd383a2 0x2f5e197853097ab 0x103a5ecc345077d 0x15b448b440f87a6))) (q (q (w 0xd041f6841897b7 0x10dc49b841497bb 0x193632682d6926f 0xd041db84410831) (w 0x2f861a0841897bf 0x16fc2d24be387d2 0x241426c853d17cb 0x2fa62c785a897cf)) (q (w 0x169a5f5c4010669 0x45421c4bed8b1e 0x165c0cf853497df 0xa4054818697e3) (w 0x2fd61a7841e97e7 0x2fde2f0861903e5 0x1f545fcc3c30e41 0x2ff61f7844697f7)))))) (q (q (q (q (q (w 0xacc3f34bff8716 0x300e24085069803 0x1fa2602c7bb090d 0xbc42dd4c0785f6) (w 0x130c26288a49813 0x302e1bb87d88987 0x303615682f5062d 0x47608c811d0bc9)) (q (w 0x303e230845d0669 0x1f74006800b0f45 0x117c60387668f47 0x224c3844c0788c2) (w 0x2f4e0128bd29127 0x1e8a055c0ab0ac9 0xf4c49c47a3800e 0x1f743d1440f881e))) (q (q (w 0x2c542408ae08f47 0x9242c285629273 0x444237815495c3 0x304e1a183349823) (w 0xbc44bf89b113b1 0x22f61a788bc9363 0x154a5a9cb530b49 0x2dcc4fb4c158476)) (q (w 0x15ac2d54b7393d2 0x10645f9841e8b57 0x26b632089ac982f 0x1ae614286b9094d) (w 0xb1a60cc5c90df9 0x238c18c4c1b8546 0x172415189c491c7 0x30761518918938b)))) (q (q (q (w 0x62a48dc91b0635 0x9bc1294c1f814e 0x15a2610c5690ac2 0x9bc2b44c2387d2) (w 0x2642612c3e90ac2 0x94c2b44c278402 0x3072612c3e9184a 0xa8c48d4c1d8b92)) (q (w 0x12cc0eb81c09853 0x2ad423e4c2b8956 0x7b400880970476 0xa1414084a703de) (w 0x18e4359821d0442 0x172418d8655113a 0x192416b4ab58362 0x30b617583188c93))) (q (q (w 0x13ca55ac2a31569 0x2044be4c2f88ee 0x141c5c384fc9863 0x189e31384f0970f) (w 0xcd2619c34d0965 0xd346154c35868e 0x30e61c58506986f 0x30ee0d981ab1321)) (q (w 0x155261ec4790aa1 0x18642f04c3f8476 0xc745cd833c9883 0x155637085549737) (w 0xa02621c62f0439 0x2e0c4254c458476 0x872623c493092a 0x122c4c84c498c4a))))) (q (q (q (q (w 0xbb43d34c4b8646 0x125c29e8852989b 0xda420f4c4f892a 0x195431c828098a3) (w 0x3156036822098a7 0x16a451082710585 0x9401384b284e3 0x315e0f789a0804b)) (q (w 0xefa62cc0b70201 0x12b262dc8f106d2 0xbbc1694c5d899e 0x32c61442ef8466) (w 0x5bc50a8c5f8b92 0x188c1be4c6191ee 0x13cc34480630a22 0x25a41ef899f09de))) (q (q (w 0xcdc23b883f0826 0x210c25884ad0902 0x2f6c2bd8579096a 0x20e4213859f0b42) (w 0x25ec347846b100e 0xc6c32c86f70caa 0x15ac2d440638b92 0x285a1efc5c90b72)) (q (w 0x188e25a84cf0a72 0xbec03183df1089 0x24a4065846b120e 0x1724151831b0cae) (w 0xf7e2e4862280c7 0xf342a685651085 0x12d425883370826 0x109c2cf85a10ad6)))) (q (q (q (w 0x104e118846b0b92 0x16b42a6c4d51209 0x11ac4898413108a 0x195434780cb183a) (w 0xa8c18d86590dee 0x23dc2e4816f142a 0x24c61887b28827 0x2854209884700c6)) (q (w 0x5c40b7876f0e56 0x6bc0d48a1302d6 0x23dc63081a70362 0x1f62031c46b140e) (w 0x23dc0318413861e 0x15b4423406388d6 0xd0c48246239086 0x1a3e2408a1a8d13))) (q (q (w 0xd0c4218397066a 0xef41df823b073e 0x284c18681631422 0x318406581b10506) (w 0x5bc50a8a071226 0x11ac18d86550c72 0x23dc031829b0b92 0x18e47b846b0826)) (q (w 0x150a209c0cb0825 0xc3c16249079562 0x642508c8f702de 0x132c0ff836718b2) (w 0xae415d86c50016 0x3243ec85e70bca 0x20e450580cb0182 0xec23588070f62))))))) (q (q (q (q (q (q (w 0x19aa060c5990536 0x3241b3c5e7078a 0x40407f80b9016a 0x20e406081cd098e) (w 0xec23588070f62 0x19c1b340c18536 0x72407d8221016a 0xf1419340c9839a)) (q (w 0x102406484cb0d82 0x16640608423084a 0x20e4489849b1422 0x18c01d88070f62) (w 0x5bc50a816b0ede 0x19642fc8655113a 0x1cac2e4829b0636 0x30647b846b02e2))) (q (q (w 0x7a402c850f0411 0x5c07d405985ee 0x21c04485e70442 0x99c0a381430136) (w 0x22742f480b705e6 0x17e432b85fd0caa 0x21e2e4831b0cb2 0x108c1fd840b1415)) (q (w 0x15ac043866b0172 0x1ec441c83c50b4a 0x5bc50a803b100e 0x20fc02c86590bf2) (w 0x281c031807f1752 0x1cac2e4831b0cae 0x23dc0b5876f02e2 0x116c3b2405988d6)))) (q (q (q (w 0x16442240878b02 0x284c25b84bb0972 0x285c235829b0182 0x16647b8171120e) (w 0x22620684070065 0x2ea405cc479107d 0x281c47b807f0942 0x142c48289008183)) (q (w 0xef41a1838f107e 0x23dc03f8913077e 0x275c42240c9940e 0x210c2858901010e) (w 0x2ea4060883f0906 0xf1404480c91426 0x241c50b80590a72 0xec40387b11072))) (q (q (w 0x1dbc503806300fe 0x1acc0b78a1502d6 0x19642fc86f70caa 0xa6c18d865b12f2) (w 0x11ac0b8872b0b92 0x21c421405991ee 0x142c04489010182 0xda456940878a1a)) (q (w 0x1fc24d83bd077e 0x16450388f700c6 0x3062e489d68113 0x133c1ef80c9142d) (w 0x284c06088450193 0x25e402c84b50112 0xc6c32c865b0dee 0x285403185c90536))))) (q (q (q (q (w 0x16647b846b02de 0x20e42e480870a71 0xec23588070f62 0x22626c8ad0810f) (w 0x20fc2418087142e 0x21140648a131752 0x1bdc2fc89790182 0x195432c865b0d66)) (q (w 0x1fc00185c90636 0x5ac3b78a0700c6 0x5c4395816f142a 0x21e25a88f708d6) (w 0x2a064c36906b1 0x16fc2e1858f0432 0x12c19a846909be 0x10041dc838700ae))) (q (q (w 0x23dc03f89130b52 0x8b400180c9140e 0x281c03f80030112 0x12e47b816b02e2) (w 0xe1c19a84010b51 0x211402584d5077a 0x1fc48980870566 0x5bc50a8a0700c6)) (q (w 0x12e02c88f708d6 0x16602580590b59 0xc9405a802f15cd 0xcc07e80ff1416) (w 0x20e424d8413056a 0xec23588070f62 0x7a46254033884e 0xbc4cd84f109da)))) (q (q (q (w 0x3f407f80b7016a 0x285c1de83710826 0x2ea425b84bf107e 0xec3d880331426) (w 0x1dbc503806300fe 0x25ec213804b02d6 0x1bdc06085f90caa 0x1cac2e4831b0cb2)) (q (w 0x16442282b302e2 0x23dc0b78a1508d6 0xc6c44a89bc805f 0xce2e482b3084e) (w 0xee08980b50285 0x14f2025c4790aa5 0xc042e3405989b2 0x9a424a86ff0a52))) (q (q (w 0x16a451085a511be 0x16042b18561015e 0x13fc1d0850680c7 0x2261e18722810f) (w 0x1e438e40b58fda 0x1a439340b780da 0x25d207dc0b70f16 0x1e44ba40fd8186)) (q (w 0x40606b841081ff 0x1fb43c5810f0ed5 0x1e6408787788227 0x149427f41478ff6) (w 0xc1aa8c2a8393 0x2a340c541cd8726 0x2ebc1f381cd071e 0x21c0e489f7066a)))))) (q (q (q (q (q (w 0x1bfc46f81f50a0e 0x125451085a904d2 0x158c2b080af0b4a 0x82606b8a34839b) (w 0x8662b084410ec9 0x8b62e885d710ed 0x86462881030585 0x7d428381cd0656)) (q (w 0x16a413486ff11be 0x2bc2d284951442 0x172a0e6c5630ac2 0x99e1768219939e) (w 0x1fd400580070f4d 0x2c33242b5801a 0x1e4c0068793000e 0xbec4c189d8864b))) (q (q (w 0xd9e1e1871c864f 0xf7e2b18a7111b1 0x12ca1fdcb2706a9 0x120425644078902) (w 0x102e1fe83f08813 0x13fa206c4010b25 0x2d43fd44138a52 0x108e290853e816b)) (q (w 0x10962f486b10349 0xe562238a250729 0x1a82263ca210585 0x14fe21b8337159e) (w 0x20821f2c3e50669 0x15b439b45f98d92 0x16042e3466b8e76 0x1b2623c87de8d83)))) (q (q (q (w 0xde61bc837307a9 0x2ae21eac3a30a61 0xf0c43545318ad6 0xf0c3bc49018e66) (w 0xcac23449078e36 0x142c3cb49138652 0xf561ea85c69307 0x266e20e8a6901dd)) (q (w 0xc924decc530629 0x173c56c49cf841e 0x282e25b853893af 0xc92508c4dd17a1) (w 0x1212509c225044e 0x25c58d455b8ab6 0xbfc2e34a1784b6 0x7642d74a358b1e))) (q (q (w 0x136c29e85430b7e 0x2ac626d8b62951b 0x169255ccb630b59 0x1e4c4824acf8b1e) (w 0x14842e34ad189b2 0xc945688ace95cf 0x18bc34b4acf951a 0x2c6e1bb843a95a3)) (q (w 0xd5a33dc67b0941 0xd5e1fa8b03000a 0x158c5e8c2890b51 0x7325edc4f5039a) (w 0xb5a53fc48114fe 0x2274323821f007e 0x7bc2774c5383de 0x158c24089f698b3))))) (q (q (q (q (w 0x1e7c17689d698c3 0x1e4c630856b0b02 0x275e3cc830b0f0e 0x6ec1298009170d) (w 0x161452f832518c3 0x318e24085610ad2 0x2c52632ca7d0649 0x12b2633c3850746)) (q (w 0x297c19284d318c2 0x2c542838939041e 0x286c19a4c618902 0x1e4c1a18c6718d3) (w 0x15c0fd4c678902 0xda420e835498d7 0x29c63581991686 0x120400280af049e))) (q (q (w 0x13e45944c6d98ce 0xe246344c6f98ce 0x19941a58c6f18e3 0x15c240879318da) (w 0x12043c98c7098db 0x31b4468834b1652 0x31b602b84f918ce 0x31be1aa800507e1)) (q (w 0x31c61a983ed0cc9 0x31ce19a838918dd 0xd2c53083ef0cc9 0x29c46388c730652) (w 0x13e402b8c6d0ad2 0x31b663384810f26 0x2cd41f783910cc9 0x15842df8a96966b)))) (q (q (q (w 0xd1c1a58b3518eb 0x13fc63387930656 0x31a42408c6d010e 0x12043c98c6d010e) (w 0x15842c58c6098db 0xcbc53883e3162e 0xd5453c8c618902 0x2c5463387930006)) (q (w 0x2d7454b4c7798da 0x1e4c1a98c7118c2 0x2d766368b150902 0xcd46378527152d) (w 0x31dc5ae868f0902 0x31b458a8c670f26 0x162c2c386ac8d1f 0x1ab619783e70ac2))) (q (q (w 0x13940ee809106cd 0xcd458e83a50f32 0xd5401280210d5a 0x319c3c58793150a) (w 0x31b42838b15041e 0x2d72356c68f0902 0x1a3c35689e100a6 0x1a3e2408c6d0a0e)) (q (w 0x1c741e185430f31 0x173438946ad8122 0x91c2b185890f3e 0x1ab40e883251686) (w 0x26e4024821d1212 0x2c54107879d0f16 0xda4636850703ca 0xd1c633891106d6))))))))) (q (q (q (q (q (q (q (q (w 0x12043478b27034e 0x31861f78c7496bb 0x1cfc637c4270f85 0xf345f980a3020e) (w 0x1e145c382510ad2 0xc942e981d30376 0x83c29085890f32 0x15ac2408507162a)) (q (w 0x31de1858b8698eb 0x1cfc21387c30f0a 0xf345f980a3020e 0x1e7c54b88d90b9a) (w 0x31843b2856b18ea 0x1e344888b5d0cca 0xd1c1a5836b164e 0x31b458a868f0656))) (q (q (w 0x319c24087930f3a 0x141c1078c648d1f 0xca41a58b35162a 0x16142c18c670902) (w 0x135c4e7434b8d1e 0x31cc5428087162a 0x1e4c638834b066a 0x16142c18c670902)) (q (w 0xb4631434b8d1e 0x83c19284d7095a 0x1f0e3478481162a 0x2d0c016824f0cc9) (w 0xe7c3e149cf895a 0x160c3c98335010e 0x1f0e240868f0b0a 0x31942408199139d)))) (q (q (q (w 0xd2c2b487c309aa 0xd2e34784810b0a 0x1f0e2b182470399 0x2f4412949cf8902) (w 0x12042b08563015e 0x2a1412681cc950b 0x12041a58563139e 0x2384498434b8d1e)) (q (w 0x91c54083250a52 0x12042c080630ac6 0x13fc5ed8506939f 0x1204347834b03ee) (w 0x2c9c14585ac950b 0x2a142c1833509aa 0x2a0419281f7010e 0x1a3c1a58793048e))) (q (q (w 0x13545b44a818902 0x94c52f8087066a 0x12043c985830b0a 0x1a3c1a580090006) (w 0x120454081cd1502 0x7543564a5f8d1e 0x83c024832503a2 0xd1c59a40498f16)) (q (w 0x1e4c2838087066a 0x15a41a5800318ce 0x7562408a5f14e2 0x2c544dc8c670091) (w 0xc9426b84ad00ae 0x16141a581d503ee 0x12043478a5f0ac6 0x148c26883348093))))) (q (q (q (q (w 0x1394194893883ab 0x16141a5c58903aa 0xc94123856314e2 0x15c0fb8b151856) (w 0x12cc0eb87930006 0x7de024889b0902 0x7ea347cae103f5 0xd2a356c5630492)) (q (w 0xc9434786ad0b16 0x75c3c9820f09f2 0x12444d84810966 0x18c42f0434b83ee) (w 0x18c618581fa8b17 0xa942ce8c430df5 0x69c44d84b50df7 0x1e7c2e6856b03ca))) (q (q (w 0x162431887850f3a 0x7dc0cf868f0d5a 0x1a3e24080490966 0x135426789d71855) (w 0x15741f88597000a 0x12444d868f07fe 0x1b4c33246ad8902 0x1ab24ebc0af0da7)) (q (w 0x135419a8389182e 0x275c2b18a710b2e 0xd2c58a81f70f26 0x1a3c19285b103ea) (w 0x226c24084b303ae 0x93c61546ad8092 0x1b4e25986d3000a 0xdc43cc85d3145d)))) (q (q (q (w 0x1e741e6834b162a 0x1e7c2c083ed11ee 0xfbc3c785630d5a 0x7d40fb86d30ad2) (w 0x12cc0eb868f064a 0x275e024889b0902 0x19940df86fb0f09 0x15043cc89d70ba6)) (q (w 0x1ab43cf85810f3a 0x1b4c2b185690ad6 0x1a3c192820b03ea 0x12d40f281f70696) (w 0x120425981d7034e 0x18f20fbc0491136 0x1cfc15482810dfa 0x69c6158029020e))) (q (q (w 0x9b43c285d30966 0x158c118824704d2 0x1394192836d0b12 0x1484294879d0f32) (w 0x12cc0eb84b5139e 0x13fc28480491136 0x22fa134c48103ee 0x26e41c7809101f6)) (q (w 0x69c44d84b50da6 0x142428380490966 0x9b624081f709fe 0x7cc14f82a71881) (w 0x87411082810082 0x14e436e862f0c82 0x9b4165824d0f0a 0xdb42cb85630462)))))) (q (q (q (q (q (w 0x1e043ce84e50656 0x69c25a84e70f22 0x12444d84b303ae 0x1e7c3cc85cf0a12) (w 0x85c10981ff033e 0x13fc13480870a6a 0x31a2134c48103ee 0x226c3c9826909aa)) (q (w 0x12040fb80870092 0x9a450d81d484d3 0x13fc024889b0f26 0xcd2024c48103ee) (w 0xa5c20f41f789aa 0x11e4454871284d3 0xa5e1e9893684db 0x9bc2ae80af04ad))) (q (q (w 0x10641b48a72853f 0xd2e071878c854f 0x316a024c0490f35 0xe5c1de45898652) (w 0x136c2a1468f8652 0x1b4e1b485ac8d5b 0xc3c3c346fb8832 0x79428146fd8616)) (q (w 0x22fe03c87d49153 0x2d7a017c405005d 0x11bc54a49378ba2 0x1bfe00686fe9373) (w 0x27624e7c5cd1731 0x11cc08049d78b9e 0x27662368a3e8203 0x2a82517c46f15e9)))) (q (q (q (w 0x11bc4654a3f88ea 0x297e1968b569197 0x3032540c4731695 0x11cc5cf4a858b9a) (w 0x2a860c28c4a952b 0x282a0eac49703a9 0x25ac54b4a0b8ba6 0x2b1e2358ac6952f)) (q (w 0x2e2a1eec32107b9 0x11b438a43338666 0x26c62e789b08e2b 0x290a451c5cd1145) (w 0xca448f4a4388da 0x2b762e68adc923f 0x22924c2c5d11309 0x123426148a5891e))) (q (q (w 0x2bd60bf8c3a8987 0xc9a25ec48d0979 0x11cc57543278bae 0x2b2e2388aca95d7) (w 0x198a55bc5d5156d 0x174c5924b358baa 0x2a8e2eb8aa2964b 0x2cfa343c46d0d0d)) (q (w 0x11ac2074b3f8652 0x2cce2e88b32881f 0xa5a133c5d104cd 0xbac385429788d6) (w 0x154222839688d7 0xad63fa82b480ab 0x111653885970ac5 0x1e1a57bc02315ed))))) (q (q (q (q (w 0x4243c384750c12 0x2bac3f783410fda 0x1e1c0bc87470212 0xbec4c2460982e2) (w 0x20025a5c80115d7 0x18242e88b57889a 0x4f60b88177027a 0x1292304c4790945)) (q (w 0x1ac423e4b5d8672 0x2e2e24b8a6096bf 0x13925ccc4930662 0x206a5cfc4ad164e) (w 0x1ce25edc7310786 0x21f2606c8230786 0x13f261dc869096e 0x7ea625c4ff18d6))) (q (q (w 0x24c458a80570416 0x2c8659084ca98b7 0x14e2040c08117b1 0x21c29a46d78dae) (w 0x12dc43c4c6189fe 0x12dc4374c6390ca 0x343464c6590c2 0x319e42d80070016)) (q (w 0x20da1fdc3fb0965 0x29aa634c8330ada 0x14b42a04c6b8716 0xe61b6803898db) (w 0x1cfa1d2c3a500b9 0xf4c2a8434b8696 0x31ce2068b7e98e3 0x2b1a214c4291735)))) (q (q (q (w 0x15b442f4ac78222 0x19825cdc85b10ae 0xf0c4124c75878e 0x2c006818c98f3) (w 0x61a63dc493000e 0xffc2ca4c7d801a 0x21dc2b6887298ff 0x194630686509903)) (q (w 0x2dca641c56d0fcd 0x2e9c2704c858802 0x321e25b859c974f 0x29a2644c3e90ac1) (w 0xe443544c8b87d2 0x13602686648d53 0x164a206c40d0b8d 0x164e1ea840d17ae))) (q (q (w 0x1325ebc3450771 0xdc4223404d8046 0x173438789ce991b 0x10e429885b88e1f) (w 0x230c44f86a30e02 0x323e26985428a63 0xa0a648c3390f15 0xaec63d4c938476)) (q (w 0x28440e04c958572 0xd56615835507f6 0x14e029805713c1 0x28b21fdc30f0e89) (w 0x325e1a683b70882 0xd0c64cc163077d 0x11cc0b1873e9937 0xbec5574c9d8e9a))))))) (q (q (q (q (q (q (w 0x16243ac8aaf8a16 0x17241c58757193a 0x112419a844f0e7a 0x11343af844b0ea6) (w 0x1d642858756993b 0x16ec284853d0a06 0xc640f286571252 0xda402f82fb133e)) (q (w 0x172464e83b7077a 0x112419a844f0e7a 0x11343af844b0ea6 0x327e22083b6993b) (w 0x112419a8bdf1939 0x30f264ec44b0ea6 0xe7c4ef4ca18ad6 0x1d4c0b18161077a))) (q (q (w 0x1d3c237873f142a 0x172448d4a15993a 0xefc0af841e9237 0x141c3ab4c9d8682) (w 0x11040f281ef090a 0x1b44d0834707d2 0x58438c841f083a 0x1cfc186874702e2)) (q (w 0x112c224833508ea 0x1d2c238874d0ea6 0x2854500844d0ebe 0x285647989ce9343) (w 0xc52651c90b0629 0x622312c21f0c4a 0x1eaa652c00d000e 0x2064006800b000e)))) (q (q (q (w 0x206c0d887d4994f 0x222644482209953 0x232c655c10f0edd 0x189c4664cad82aa) (w 0x133c5a1462783de 0x125424b853c995f 0x32ce2c085a69963 0x872655c11f1955)) (q (w 0x18f44848cb583de 0x32de0d8823b0502 0x32e606b80c30e99 0x1d824f7c1b113dd) (w 0x1e2a65dc115023e 0x1da265ec46d08de 0x3143f74cbf8222 0x1f5a660c7470f0e))) (q (q (w 0x330e65c8745018a 0x33160d880c30ea9 0x232a663c93513b1 0x199a664c21f118a) (w 0x212c005800d000e 0x17be2f78c109997 0x172a664c0691991 0x6c44334c439886)) (q (w 0xda443f4ccd8fce 0x62c1c682a6999f 0x21fc2b284a9014e 0xcd42008a1b1916) (w 0x289450c89e1199e 0x11d453b4cd187d2 0x334e2e7871294ef 0x309a66ac0d70509))))) (q (q (q (q (w 0x335e110821d0082 0x282a66cc10f16f5 0x312418a46d98db2 0x128c2b58a0299b7) (w 0x17ac4f1859d11aa 0x7d42094a038dee 0x337615183168827 0x64266fc239050d)) (q (w 0x98e24881c704c6 0x30fa670c06912c5 0x12542d24c3f87a6 0x174452e4ce38932) (w 0x17446024a5d890e 0x175c2ea8874980b 0x339e2858c5899cb 0x1592674c2a51559))) (q (q (w 0x29c20e424d849a 0x1936326843a99d7 0x33b608f806902a9 0x24da677c5d10b75) (w 0x7bc6644cf18cbe 0x33ce034878c9993 0x2aa228dc6cf0a35 0x225418a46cf85ea)) (q (w 0x88402081f2912b 0x15ec2124aa9843a 0x4c0db44258ada 0x178430a821d043e) (w 0xc0417f8642836f 0x20cc6348c148c2b 0x1f603e897c99eb 0x13ba555c05f1555)))) (q (q (q (w 0x7445a14cf7938e 0x33ee1c68bf299f3 0x176267ec6410501 0x133c2d34cff8236) (w 0x3406087876c8b4f 0x340e2858cf719a5 0x121a682cb0f077d 0xe142814d078cbe)) (q (w 0x23da685c5231a13 0x2612686c9110716 0xfc2687c5b118d2 0x1762688c56914e2) (w 0x134c2114d1381a6 0x26562b589948847 0x28fc68ac69d13b1 0x34665ec83349a2f))) (q (q (w 0x2cf21fbc3f70afd 0x113447b457f8ad6 0x346e26c8542967b 0x347614d86171249) (w 0x24c40e685091345 0xe2c5c98b869347 0x129c1b084cc9727 0x13542d644cd8946)) (q (w 0x30ac50d8c129a3f 0x343a690c481169a 0x343e41b8835124a 0x1784357847d1739) (w 0x79c00885d90bca 0x1acc10e828503da 0x8cc11c889d0c72 0x26f465186550476)))))) (q (q (q (q (q (w 0x6c417685d1090e 0x343c6188d209a47 0x11046104c319056 0xd540018005170e) (w 0x7b42f343558902 0xb4c0d780950d62 0x311464989c908f6 0x20144198cf50476)) (q (w 0xd545034cf58f5a 0x33d44168c051862 0x195431c86470e1a 0x1eb41888d23090e) (w 0x249427388051052 0x1f5c41b82ed106a 0x66c22243558fde 0xb4c0d38231173e))) (q (q (w 0x12d45a14c31843a 0x318428481990a72 0x20c461881e51262 0x25e467a848106aa) (w 0x227431c86470e1a 0x348c32a865b105a 0x20a440284e7090e 0xbb42e887d70f5a)) (q (w 0x249441a87ef106e 0x30c6624848686ab 0x20bc0f788370362 0x144c0d28c5899eb) (w 0x17642f285e10d5e 0xb4c177823b0472 0x6a4323897b18a6 0x121c6188655035e)))) (q (q (q (w 0x33d4687c1ef05da 0x20144928355105e 0x20dc3eb87ad1052 0xec419e43558fde) (w 0x128c25384c10763 0x1784357867108fa 0x442ec85e50bce 0x8e431c86b3050a)) (q (w 0x7b40f3823b0466 0x30c44de8ca30caa 0xbb42e88c05090e 0x5bc3a642338362) (w 0x20141198c058546 0x139c41b87ad1052 0x11dc2b58c148467 0x2d1c5b485a51066))) (q (q (w 0x190a60ac7d7099e 0x12b40ff858509ae 0x17942408191039a 0x6a411d82391066) (w 0xb5c01f81a7035e 0x189461882d305de 0x1f5c3d68829100a 0x195432382ed0ba2)) (q (w 0x12044d142ef890e 0x11ec2ba855289af 0x179c2f286b10322 0x324c0d781a9012a) (w 0x20cc4e4823b188a 0x7940f681e709ae 0x191c386892905de 0x121c32a86570c72))))) (q (q (q (q (w 0x1f5c3d68829100a 0x20b427382ed0ba2 0x20dc3eb8233180a 0xbbe6028c308467) (w 0xbbc0d88c051a1d 0xd54119882f03de 0x1eb441488050622 0x8ce3f788370fae)) (q (w 0xbbe111814f050d 0x344a1aac11719fd 0x6a44c744d7819a 0x268e0f381ed035e) (w 0x2e7210cc1ef0431 0x8e44c785e716be 0x30c60d88c5496bf 0x31562908c5b0a81))) (q (q (w 0x316e2408cb5105d 0xfde2a983f70aad 0x17a430986ef08f6 0x120403146138bc2) (w 0x158c4ca84ac996b 0x4411049958902 0x12d429c883099eb 0x24c425689bf0a12)) (q (w 0x15c42a94cff8902 0x15c6357819108f6 0x1792687c011131d 0x872689c07300de) (w 0x2bc1294d2183ce 0x14e41b184ca9a47 0x33d414244cb840a 0x227431c86b316be)))) (q (q (q (w 0x336c32a81ed03ce 0x1eb44148805062a 0x336a5afc1b10baa 0x17545af8cf583de) (w 0x17544de823b0362 0x118c3b64b5f8362 0x2d7e5af8d2585d6 0xa1441884c51a1d)) (q (w 0x18e437b89bf0b3a 0x7940f681e70ad6 0x336c2b186550cb2 0x201424083151946) (w 0x8c42ea87ad1052 0x2412262c23b1066 0x20ba687c54309a2 0x20b42ea84c519ea))) (q (q (w 0x8cc41a892516be 0x2652262c7ef0fae 0xdf244ac5d5112a 0x13cc28a8433075e) (w 0x1abc33b81a518b2 0xb5c4c785e50bce 0x191c4bd8c53113e 0x8ec18a86250caa)) (q (w 0x225441781a58472 0x69c0d781a91346 0x8c411d8833098a 0x17543d68829100a) (w 0x20d44928b5f105a 0xebe3f787d70466 0x17942b88cff1065 0x2540f281ed03ce)))))))) (q (q (q (q (q (q (q (w 0x25e414182d505a6 0x196c31c86470e1a 0x201441783150caa 0x2d7c41687ad1052) (w 0x26f40d481af034e 0x7bc47242d58baa 0x24942ea83af05aa 0x1fbc3eb8233106a)) (q (w 0xebe661878c85ab 0x8cc3f78d2505a9 0x10ce65a882e85ab 0x6bc0d4882d034a) (w 0x20a44028cdb0362 0xec20d2c7d70f5a 0x128c25384c10ce2 0x31c416898f0bce))) (q (q (w 0x268c651828518b6 0x11dc0d281ed03ce 0x20141188239125e 0x22743eb87ad1052) (w 0x195444f86b30c72 0x10cc41641a5862a 0xb4c11cc1b103de 0x191c3eb81a5137a)) (q (w 0x128a0d2c3150caa 0x316c416848316de 0x2a2c41643b188ee 0x8c449783b10362) (w 0xa021d8c8310b02 0x1acc1d882d30472 0x195444e86390c8e 0x1d340d285d70626)))) (q (q (q (w 0x1fbc6928d1d02de 0xb5418882330fae 0x15dc21883da834b 0x1a2c23d85530aae) (w 0x17942f386130d5e 0x2540f781ed03ce 0x227c64989c905a6 0x6a431c86470e1a)) (q (w 0x26f432a81b1035e 0x1db20f3c23b062a 0x20ba11cc2eb02d6 0x6c40f7882d182a) (w 0x191c3868c4505a6 0x20c418986550c72 0x20a440281e70bae 0x8ec2cc85b10f5a))) (q (q (w 0x20cc60282390fae 0x1f5c3f78311034a 0x1e320d2c2d50466 0x84c28141e7861e) (w 0x14bc5a742338416 0xb4a11cc5410a86 0x89432142d583de 0x77447343b1844e)) (q (w 0x10c61238b1887b7 0xfe42be44338902 0x147a23dc59d0b42 0xe6c28f44c195fa) (w 0x1db408781e6898b 0x2a720f3c1a50fde 0x163c1ea45158a5a 0x14be4e884648a3f))))) (q (q (q (q (w 0x11e452b89cb09e5 0x17a436284cc8ae3 0x20dc59987ee8aef 0x24dc2f68a0a8afb) (w 0x189618788f68bdb 0x24da345c1790e99 0x1a9244ac2ed142a 0x113c0f348e599e2)) (q (w 0x25ee4f985b683cf 0xb5c0f2864f0a05 0x195432b86471252 0x343447b81e7126e) (w 0xbb42e8857d061e 0x79e0d287ef106e 0x191c16b81511199 0x7bc1768655113a))) (q (q (w 0x24dc3c68837105e 0x79c2be830f106e 0xc620a8c1a50fde 0x1eec2ea81e79a4a) (w 0x1fbc41a85d502a2 0x193e1278b788afb 0x204c1de83711371 0x1e34465805f00f2)) (q (w 0x220c0d287ef061e 0x544226882711f2 0xa6c69283128f77 0x79c2eb8831127e) (w 0x1eec32a81510fde 0x2cfc48241e78afa 0x79c31281a48afb 0x13c20a8c151089a)))) (q (q (q (w 0xc3c48841e79556 0x7bc32488cc89e3 0x1dec2b6877e8c93 0x1eee15287668ef7) (w 0x4923dfc7bf0489 0x1052092c5df0bf6 0x1efa2fdc31d0642 0xee23dfc1830136)) (q (w 0xa8418d498f866e 0xbf632882fc932b 0x16a2328c06911d5 0xbec3b549a38ab2) (w 0x27ce19c89ae937b 0x2b0250ac2270d59 0x157c0e64aab8ad6 0x137c2d6455d8aba))) (q (q (w 0x2bf602f8a949583 0x4725a7c3d3145d 0x22fc3c24b5f80e6 0x26946008744917f) (w 0x2de63d8812496df 0x101466180cb0e7d 0x30160fa81c89803 0x31460ac07902ad)) (q (w 0x316e0058ca498a7 0x324e2c782bf0b51 0x3422651c5810ec9 0x2e1427e4ca58a4e) (w 0x248e0d88922970b 0x32d611282270dfd 0x1c8266dc06d133d 0x108a678c739054a)))))) (q (q (q (q (q (w 0xbec43b4423844e 0x4444204cf58ef2 0x26042d64cff8ef2 0x347668a8c109a13) (w 0x202a692c2f3062d 0x349e19088070d0e 0x22260d888890949 0x2232694c885146d)) (q (w 0x4543b54d2b8462 0xb4410f4d2d902a 0x1e141528acc85a3 0x133c2d64d2f8f3a) (w 0x209c06b87d89a63 0x34d64958c109a67 0x4ea19fc35f067d 0x1bfa09dc003000a))) (q (q (w 0xbec43e4d3784de 0x26ac4374d398efa 0x33a62ea8ce89357 0xf2a69dc5d70e15) (w 0x23aa1e5c61b0d06 0x8ec446461b817e 0x1a6e34d84368d07 0x10e2475c477094d)) (q (w 0x16a2561c43b1586 0x2d7269ec2bf0b0a 0x142c40f4b5d8362 0x1eec3be4d3f903a) (w 0x1f5415288228f77 0x1c00686749a83 0x343374d438016 0x31b26a2c00b000e)))) (q (q (q (w 0x48c2f242118422 0x149c5c241218242 0x7bc5484b85866a 0x31b61058c5a9523) (w 0x6c43044d4783ba 0x1bfc0068d109a93 0x1e5c67687329a97 0x33b43934d4d8ff2)) (q (w 0x321c4374d4f8f16 0x1ffa6a8c86110d6 0x321e3fb87fb190e 0x21aa6a9c6ff1a21) (w 0x1e7a6aac7fb03de 0x1e1a6abc8011196 0x1cea6acc7ed00f2 0x34043f74d5b8786))) (q (q (w 0x35366a6883e9a03 0x354e0068c7b1aa5 0x3400580070f65 0x35164298d44801b) (w 0x326aec1130c15 0xae45f4400d9076 0x300c1078b149abf 0x1d2c0898a269ac3)) (q (w 0x358e03c8c108227 0x20926b2c77f104a 0x34fc2dd4d679a7e 0xe2c5c34d69904a) (w 0x35b637f892e9ad7 0x312a6aec0ff1ab9 0x100446c4d6f8a42 0x165e200859691b3))))) (q (q (q (q (w 0x211a6abcd57108d 0xefa6b8c801023e 0x16c0484d7380f6 0x1cac08f872280b7) (w 0x35d60ab815300d2 0x35de3f68d4f1029 0x21c26bcc34d083d 0x22ba6bdc80103de)) (q (w 0x22c45168b0519f6 0x2e7c24d834d188e 0x311e0fc85069163 0x1e005800718f9) (w 0x1fc212bc26f04ad 0x70a63ec7690222 0x223c3b74cfb805a 0x6242834d7d948a))) (q (q (w 0x237646e821e9aff 0x21026a1c7731a85 0x1b44114d8193ae 0xe7c02a4d838e72) (w 0xe60f1803880ab 0x1321d2c2170749 0x1254668404d82ca 0x98e0bf826282cb)) (q (w 0xc6a600c2771801 0x12345904cd18bae 0x31ce0cf8c729643 0x822212c1850849) (w 0x11c4629420988e6 0x2de64038b7898a7 0x1b62260c48f0981 0x63c26546d98bae)))) (q (q (q (w 0x8e60d08238831f 0x13207fc47501fd 0x11b458d404d814a 0x109624884248997) (w 0x33b252ec2ed14b9 0x17544dd4b1b88de 0x8e6112823899db 0x316a561c46d1585)) (q (w 0x68c4934d85841e 0x324664887949b0f 0x1dfa6c4c0690c91 0x1a46084d8b822a) (w 0x1cec423877f1b1b 0x17ec4024d8f8f3e 0x364608a89b08bf7 0x364e3ba81151079))) (q (q (w 0x21d2000c0010481 0xf0c3984241981a 0x36561e18732981b 0x142c69f85db001d) (w 0x31d26cbca0b0786 0x75c4584c75878a 0x22c65c18c331af2 0x1e3a3e3c2f10f8d)) (q (w 0x1e1c3cb87611b22 0x2c8e59183349707 0x1fc43b48d8d0e45 0x181c48488cc9b1b) (w 0x233e46787969b23 0x1e2a5edcbdb10c5 0x32ac3c741138226 0x6246304d999976))))))) (q (q (q (q (q (q (w 0x3676073892c9b37 0x165c14c819b0385 0x10042b2459791b2 0x367e03d8ba891b3) (w 0x2052624cc490631 0x120a6d0c7ed14aa 0x93c1f7856913a6 0x2fc305834a9b47)) (q (w 0x36961f185648697 0x1df2275c4eb0941 0x6142ab4da788b2 0x15c4454da98306) (w 0x36ae158831a9117 0x31ca3dac7b50669 0x36b66b789bf041a 0x65c0c589bf0889))) (q (q (w 0x279a6d7c18d0312 0xedc19483310742 0xacc4f64db1954e 0x36ce4b881c293db) (w 0xeda6dac36b020d 0x287c23f4db7961e 0x24a44bd8c189b73 0x142c18c86570cb6)) (q (w 0x1e644bdc5c905f6 0x20ba6ddc7610f2e 0x11cc3b6883112f6 0x11cc4174dbb9b76) (w 0x26c43b64dbd8f2e 0x11cc68087ef1062 0x339c28586c68fdf 0x11d440a46c78b92)))) (q (q (q (w 0xc3c4d8ccbd0f1e 0x21f4019875e997b 0x247c2248d1899cf 0x24444be8911129e) (w 0x113c3b04d01861e 0x233c44e8655185a 0xc3c2e48d0100be 0x31ac0a884730dfa)) (q (w 0x2612467c30f1222 0xc2c4674d018536 0x36fe1c18a6a919f 0x233c6e0c0ed17e9) (w 0x1e4c23a88189b87 0x107c1f083489b8b 0x11d440d434994d2 0x112c1a44a698f2a))) (q (q (w 0x233c0768dc31b8a 0x1e6423a881e919f 0x233e18788ce9b87 0x371e39f84750e95) (w 0x1bdc25084290b41 0xf1c32a86590d66 0x172425b89d5078a 0x233c31243c58566)) (q (w 0x20f42378794878f 0x211c237879e8853 0x233c5fa89b09b93 0x20ea1e3c3c701da) (w 0x206a467c79308de 0xf1a6e5c83d08da 0x11b440f43c7861e 0x11b43954dcd9082))))) (q (q (q (q (w 0x17e423686229b9f 0x188e4a9890e8bf3 0x1da2487c95305a9 0x188c09f4b4b9696) (w 0xef4226844f00be 0x1bf43cc8665071a 0x36f4185815108e6 0xc3c241864f078e)) (q (w 0x1345ff462389e2 0x5446b58473031a 0x1e52026c3c70616 0x11cc37e87990bda) (w 0x3242d2815112c2 0x11341e3813f143e 0x140c2ac850900fe 0xc2c5ca804f088e))) (q (q (w 0xe2c4db804d116e 0x254c680404d8c46 0x20c064813d0b5a 0x4c42b58597143e) (w 0x1134227830f1526 0xfbc22484470aca 0x35ac249818d049e 0xe2c1e389b70616)) (q (w 0x1bf2098c04d0c46 0xa64239829b14ba 0x4fc0cc81c302a2 0x157c22685090a6a) (w 0x2e5402784470a06 0x4c403f88b70616 0x26dc1c5891f009a 0x3022026c623078e)))) (q (q (q (w 0x13c2027c93711e6 0xa542b4404d809a 0xfa420e83e90263 0x199423a87aa827b) (w 0x11342d68a968a6b 0x5961f48165143a 0x17b63cf84751049 0x188e5a589531309)) (q (w 0x140c2b286fb17e1 0x112419a82950522 0x6341c88053089a 0x120c2258bab083a) (w 0x1341f4896b027a 0x11bc3d9404d878e 0x11bc3cc40538cca 0x32ac6c4413d9082))) (q (q (w 0x11bc41f87f10e56 0x1ece2c38da48f57 0xd04479c8b5076d 0x1d3c237873e9527) (w 0x105c45a88ac9697 0x39c02989b1116b 0x13431280eb078e 0x303c0bd41318262)) (q (w 0x22b420c83411b3e 0x26c40988483071e 0x233c1e380e700a6 0x13431280eb01c6) (w 0x1e1c65d86488263 0x19263d5878f0f2e 0x254c3d5c46f0fe1 0x17c03d86491706)))))) (q (q (q (q (q (w 0xe1c60783bd0616 0x2eac02983e3066a 0x24146e483c7027a 0x189409889db119e) (w 0x14c5ca841d009a 0x13431281311756 0x2a2420e4649878e 0x120c1c7888b0a06)) (q (w 0xf1c5d580530c92 0x189409888cf13b6 0xc1c1ea4131809a 0x4c2183c9050342) (w 0x1360268cbd061e 0x4c647784730cc9 0xf5641684730f29 0x1e62312c50b0db1))) (q (q (w 0x1892324c83108e6 0x2cf409f48ad8566 0x1b1e4b084b70d8e 0x23be09f844f1b75) (w 0x1bf44b386c7167a 0x134185815108e6 0x36f432483d511ee 0x1b1c59e8b8e8d8f)) (q (w 0x244447b804d090a 0x111c22483f28d8f 0x276c1f2841c87e7 0x39c4ed890487cb) (w 0x11344d888cf00a6 0x30f24b3c6c7078e 0x1acc3868a7b1602 0x3132544c4790e02)))) (q (q (q (w 0x15b454485b70616 0x19bc481850b0b92 0x19d25c1c3c7001e 0x2e0c346844f12f6) (w 0x199c337800f1206 0x1b1c02683c70cd2 0x19a63638d9d12ce 0x1e5a33ac8ad0851)) (q (w 0x2682346c83f08de 0x20c33a88ad82f2 0xe7c6e4813d077a 0x39c1f289670d1a) (w 0x26c446783c700a6 0x257233ac6c70cd2 0xf94197867516e6 0x233c02980e713b6))) (q (q (w 0xf1c4b386691362 0x35fa334c6c7009a 0xf1c6ce85350716 0x19a4363804d090a) (w 0xf941c28c768ceb 0x26c4467805301ce 0x12141e386690cea 0xcd21f2c6c7009a)) (q (w 0x19d636386699386 0x216c4b3ca891649 0x215c427885f1736 0x13433a884b10a6) (w 0x338c33446758d8e 0xf941c6844d0cea 0x19a636384490896 0x2e6c42d8a890b69))))) (q (q (q (q (w 0x217c28588570b92 0x25ee23a88208ceb 0x2a263cb84751039 0x259a4bdc97b0f35) (w 0x32842d449678ada 0x370c60c82910dca 0x29a4544804d12f6 0x16d436f8c3c9707)) (q (w 0xf345c146df8b92 0x2d4c25a82a718a2 0x112422583350a16 0x25ec4b3895f1b8a) (w 0x11342f68a89009a 0x19a43638a691b86 0x188e15986228cd3 0x2b7a36bc5c90dad))) (q (q (w 0x12143348391089a 0x2412334c3e5009a 0x19a44d88b91119e 0x1e6a5c1c04d0d8e) (w 0x37225f8c84308de 0x1b1c4ae8b8312ce 0x1345f8813d0852 0x32125c1c6690d1a)) (q (w 0x233c5c189f7120a 0x19a436389b11722 0x19a44d88b95009a 0x136026848507ca) (w 0x1d2a1f2c0330e95 0x11c4411466988e2 0x208a5c1c8350d8f 0xf96238881b07ca)))) (q (q (q (w 0x1acc25b8b1f0949 0xc3c0264b1f8caa 0x1bf40278760809b 0x4fc185815108e6) (w 0x2c3c226844f0a12 0x4c41c683b714ea 0x23dc02683c70b92 0x188c4568082809f)) (q (w 0x1e6c6b589970b12 0x165a456c44f090a 0xfbc6d18565014a 0xf1c4b088ad049e) (w 0x11cc09f804f0012 0x112419a830b02a2 0x23dc026891f167a 0x284c684404f929e))) (q (q (w 0x346c5db84d90a4a 0x13c02c8a5f166e 0x247c4a78449066a 0x5442398b3d11ee) (w 0x2eca027c04d0616 0xcd2271c4e3092a 0x23c424a859797be 0x22b6226844b0892)) (q (w 0xcd448a84931729 0x270c2248d9d0896 0x1341e388ad0716 0x23c424a86da915b) (w 0x22b6456804e8db7 0x14e20c88b500a5 0x24144ed834101ce 0x22d61e388cf009e)))))))))) (q (q (q (q (q (w 0x1eae18587ab0df9 0xd044f383a30db5 0x2bb420e46db9b62 0x267a48ac3fd0802) (w 0x2edc1cf83bd00be 0x1a340f786db122a 0x1eac17688cf0b92 0x13c45688b51b92)) (q (w 0xe3c6d74a13809a 0x270c5c880e715db 0xacc5a54b3d93b6 0x197c20e831701c6) (w 0x16ec19a870907fa 0x2cf44f385090a46 0xbb446785c912ba 0xf1c45a8dc90f56))) (q (q (w 0x284c026804f115a 0x2cf60bb863a8f57 0x22425a5c3411226 0xef45efc541011e) (w 0x2ffe1cf83a31a16 0x1eac48a8b4b066a 0x22b446788b51426 0x13e027804d078e)) (q (w 0x1ec005822500b5 0x1eae658890480b7 0x2a7a027c30f009d 0x208c3a5876b0ada) (w 0x5442388821104a 0x22b6488816f02d6 0x22b40a884270d8d 0x13c602784f08d8f)))) (q (q (q (w 0x5bc0a886c70cd1 0x188c4af46699222 0x371c2b286fb0ad6 0x107407182950522) (w 0x26c4278830b07d2 0xa62148c04f0bda 0x14944c08db50142 0x3144587854311e2)) (q (w 0x26840718179083e 0x257c2b68db30c46 0x134148897b14be 0x3714224844b066a) (w 0x17b422783c709e2 0xc2c02789b1089a 0x211c2368824809b 0x136187804c809f))) (q (q (w 0x1bf2050c90b19a1 0x142c18587ef0c4e 0x36f41b8805f0c92 0xd0c50f83b7077e) (w 0x1124227813f066a 0x253c47b844d0896 0xeda148c04d1222 0xcd459c83431a1a)) (q (w 0xa44226844b0892 0x13448888f7129e 0x13c603f8ba88523 0x275432b89291ad1) (w 0x1d2c3b582b305f6 0x20942e4816f02d6 0xc3c148462788e2 0x305c0c68c328523))))) (q (q (q (q (w 0x144363c34d179a 0x22bc1a687ef877e 0xf1e148804d078e 0x22b63f684750f0d) (w 0x371c2b6830b0c45 0x107c43f80e312f6 0x113c2f68335068e 0x257c226844b0892)) (q (w 0xf1c148804d1b8a 0x21fc5a940e3861e 0x112419a834709aa 0x38c671844d0896) (w 0x1caa026c291009a 0x373c39340e38786 0xf1c0268cbc8523 0x1dac236876e809b))) (q (q (w 0x1e1423a87d4878f 0x12d42574475809a 0x192e32589c8916b 0xa0a485c2a508e9) (w 0x6c448d4915817e 0x11cc3eb491b854a 0x1e6a509c04d0f0a 0x4fc634856d08e6)) (q (w 0xe845e98540953f 0x22bc6198943154a 0x1e1423787d89697 0x2e24363446f809a) (w 0x11ba5d4c8af071e 0x2d2c4584bcd854a 0xa945094b4b88fe 0x1b6632486d917a7)))) (q (w 0x1b1a1d7cc01075d 0xe1e4578aa5070e 0x135428586df14d1 0x16b46e183cd0ad6) (w 0x257c52f86fb0b52 0xa6c2f6897b1216 0xd8f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073959),(5,1026919682631073931),(6,981883686357368922),(7,1053922586415644778),(18,127008760782983),(21,69521130735134064464044180),(23,14630510679),(25,4464621029226829242393),(28,128103306305670),(29,10478160494420411228179),(36,1058472916629209118),(37,13651113095330943262770),(38,1499231),(39,1135026966690234463),(41,4422097670382173653300720228679775),(42,15705137307),(44,136905372827849),(45,596756015345034113181725843592),(49,9335174031210683580598),(62,127007485730951),(64,113812943659143),(67,129207784546474),(68,837748703112060986),(80,62126165377038),(85,1099011913835307155),(90,1080977172750008378),(91,86871082917903),(92,8634058074443668545626),(96,113643491624267574021652505),(100,1049465171377447046),(112,118210788794503),(113,981863891188006991),(125,113260302041103),(126,4722789851473268383758),(127,70374046031894),(128,12617969311018801094687),(137,708163969013848120577982390350),(142,122407096840658888262115334),(144,122407096840672632358789126),(146,1825580289944514897476308764278790),(152,7895918112562423578719),(157,981871590655615111),(158,1080983767940464735),(159,1135024764445753439),(163,8855274911783164182555),(168,14362820694),(178,8966135553749580972186),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,911232676960712175905661231149),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,117660227911766),(219,6125540270295956658545212006924322),(224,100066833784966),(225,126455112851590),(228,1085496717980573866),(230,9187577560622870315190),(231,15532626915213766344712),(234,8892398125847945208020),(243,13356375013869389955087),(249,10994736881380184383498),(251,9187528014429429596364),(253,102266125508746),(254,128654404575370),(260,3209985700644520189966),(264,139104395698349),(268,4722848419710847377458),(278,16913399937),(279,833265998702715032),(281,129206173704365),(284,1121528812594897041),(288,1117024662808821880),(289,11289920813158069854226),(290,11289920815357093109778),(294,1099011913835569335),(297,837769598330101906),(298,1089971177462849682),(299,1103514962096447634),(305,1819518574713471015),(307,563001634427650090),(308,118210789040295),(310,38689869460746878073749542),(312,1121530460318908568),(314,1135043461982617789),(328,981897978128883728),(331,4243161012353010024470),(335,134704335896755),(339,1049465171444646094),(346,837768498281513018),(354,136351858475160),(355,463922992180027406),(360,1360120626530181134),(362,1414189110893436978),(375,767614100285683726121861111835),(382,2515266397298923014271456770277404),(387,626471413208890019135649906844),(402,810742502202261534),(403,563012083009388573),(409,1139547611030405333),(414,12027664488512367419398),(415,12027736552154121953286),(420,8412701704141141098631),(421,453133812519817181160886452248),(426,117570471193471488694116358),(427,599232500292500700848365093064),(435,711647913545687070),(444,2028466291749516073564784185065478),(446,12175256455500821782538),(447,12175328513094859710474),(448,12175328519691929477130),(451,8634116677871190270086),(458,8634062630277010899082),(466,130302598029450),(471,7896026205551489114135),(472,8892294512816187121750),(477,113813011087375),(482,164715443024510485059145055278119161831430),(483,981897978934190108),(485,33853612676368513775452176),(490,1035945572643422303),(493,1139543212647915689),(494,282280555275775397087943393298),(495,9298276039463032791218),(498,74961887246206008931639383),(505,8929210537655118545042),(507,921139219441970303187357696050),(509,87421375397912),(515,1094503917571063974),(516,1094503917638443174),(517,119861130453138),(518,9335169527061367193780),(519,4243161012903638253594),(521,1139539913509134509),(525,968389381894381715),(529,9335137998015349203089),(530,37783396502000237560561704),(532,1035947771666677855),(536,1139544311555612853),(537,9335147005214604058805),(546,9298276039463032750258),(555,125359024046237),(562,139103523373213),(563,1558361483170791515),(565,70375052894237),(567,119857371406390),(570,113260301639734),(573,7627107077052457967525339045756980),(574,194621209395299),(575,16242262243),(577,15705358563),(578,16242229475),(579,175930249535544),(599,1044962122311188519),(606,2454431560583041301546289728946210),(608,307042983687456028022492430370),(609,2535600816102142132265419658395682),(610,13429788193594314154028),(611,9187577528733475963032),(612,13282160193960348811304),(613,1558304301049831450),(614,891425031574052344718489354278),(619,117570471175457090184601610),(624,1080992019110232232),(625,76171477306278366437531848),(626,1117024664621220008),(629,108202808927172076109348907),(632,129206509101195),(642,1062978719843696715),(650,1139547611097522349),(653,14905473674646081077292),(654,2515288693821595256373964144181282),(655,76473745650166568704188588),(663,9335137998565105500317),(664,601692661014597149105469227034),(665,1135039612953886948),(666,7600770207383070752863),(671,60147527923586310206996494),(678,1139547610560651492),(682,1878064824006098994),(685,134705611301043),(686,9187573052623585460403),(696,38689869460746878073782314),(699,487304290122605574901487157182466651111458),(702,76473487400253688838308046),(703,1666466566462398514),(708,9298244509316563935374),(709,11326751249810657181730),(712,136903493353653),(713,626472622208523650349258932396),(714,1135041812513849524),(715,8412701704141678436556),(723,1121530463808970936),(725,136904768422005),(741,28992077918),(748,14351864145614343323654),(749,120410415939723),(750,14499438098204019736582),(751,14647012050793696149510),(752,14315123789751604543522),(753,2312442300355490579888528234397714),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3449143),(758,1135020366399242335),(759,409848458892255246),(760,3547451),(761,2596457948433337590067419230625852),(762,3318025),(763,3481873),(764,76171255841751290015031391),(765,1540348726613663766),(766,3416349),(767,3547421),(768,1292603470189002812),(772,13208386729564038815782),(773,576512431430516758),(774,14794739135668052885538),(775,2434136757675242939008448914014232),(776,166033168457770),(777,4125806661722910743014263376384913609589063714),(778,9335016375533689962582),(779,139104933011640),(780,3186987),(781,5571493222693661302798),(782,3285347),(785,76169189527147327427346457),(786,4612231016111888195640),(787,623994323983012591738244816983),(788,1364621477110136854),(789,20335034462),(791,3547439),(792,100616858067082),(795,3318087),(796,3383607),(797,932353985121222790),(799,1292563883072208918),(800,3547447),(801,963869287847886934),(803,3383611),(804,1080981568917209183),(805,13688002049638943612954),(806,28413114401664562478006298),(807,1094498968963309715),(808,4722789854222047428625),(809,80273610948709),(814,19261292600),(815,3547457),(816,14942313105852063088706),(817,175930451370009),(818,711649014735487006),(819,1035908187906162790),(820,76171477310770969337872479),(821,9298248963432396005392),(823,1080944184179867760),(826,5111781311528168159257930807173215),(829,1508763056686776390),(830,3481935),(831,3514703),(833,38689869402176441069002778),(835,576519582283087951),(836,1139537714620260551),(837,117657475661848),(838,1053962170176192607),(839,8634058125027780444298),(841,3449175),(842,3514711),(845,1445707163540013130),(846,2842911),(849,3514715),(851,1288077325875011610),(852,1058466323049701515),(853,409868251980619798),(854,136905372336297),(857,3383655),(859,576512435457507354),(860,31133455732197912253612054),(864,1139547611231781052),(867,5111766448086598839042838677413945),(868,8486321992267675230262),(869,32342381659918175750930474),(870,9039999100585275711690),(871,15089999657227509891106),(873,136902688170168),(875,4612208498113818460255),(876,72543445094976566997082207),(877,5111781311226121239412234388168911),(879,309520072913351477514585497682),(880,3416435),(881,3449203),(888,63145348290971402350547985950191345693),(890,38690238458685894813351992),(891,3449209),(892,837771247530205330),(893,1121514518809747640),(894,12281397278),(895,1026919683100868776),(897,4722929494952654913596),(898,1441222253462618141),(901,8590704700),(902,3383667),(903,563016481593081916),(904,28186771550),(905,28455207006),(906,38689869442725882091987023),(907,11806492734450829598745),(929,684627416971264024),(946,9003105606939157643476),(957,9298248970029465772060),(961,16174915760),(977,819754099772031030),(979,837749804301860922),(981,16980517064),(983,16980418748),(985,1139544310817661106),(986,76473708761179824573808840),(987,125903880405126),(989,1116992773615460380),(991,282270278373146871828672757766),(993,9187577560622870315189),(995,11585118260681968443421),(997,1414162721943052317),(999,1135006073687965820),(1015,8523364149786775699590),(1087,133605361377478),(1088,166029074620433),(1089,3383583),(1090,2629919),(1091,1445707159513022486),(1092,468430990793433102),(1093,13892935819),(1094,4722789854223926706202),(1095,1288079525166702614),(1096,770202407363797126),(1097,25569525816),(1098,68727597850683),(1099,576527280542384184),(1100,118211393142919),(1101,1094503917638443206),(1102,3383599),(1103,27717009502),(1104,13893189647),(1105,4612231017210527285304),(1106,2535581007851665260734022372622370),(1107,3481959),(1108,129758144315435),(1109,25301090398),(1110,927843788423684154),(1111,127008023109834),(1112,74962330121229603585056975),(1113,118211392684167),(1114,1040455772024938535),(1115,13892804747),(1116,129206509478030),(1117,3547423),(1118,118211392708743),(1119,927841589400092687),(1120,113812742398087),(1121,28723642462),(1122,2482463),(1123,1080949679992578107),(1124,13892116495),(1125,1288079525166702606),(1126,166033436925966),(1127,125908712407135),(1128,1094477525801844870),(1129,282280554095039643588122443794),(1130,1396182408629731366),(1131,1441222257891827768),(1132,133604958683314),(1133,13577380165530571079721),(1134,423361456797597710),(1135,837771247731761298),(1136,139104596893867),(1137,576493741612023834),(1138,23287799867),(1139,139104396075240),(1140,1139547611231568050),(1141,1612413468081176614),(1142,136905574195401),(1143,623997044287593787319559372895),(1144,1135039612953886924),(1145,13893157003),(1146,25569525820),(1147,119861130018911),(1148,3383643),(1149,3416379),(1150,2580767),(1151,3121499),(1152,1080992563093913679),(1153,1134987379708313724),(1154,16980410568),(1155,1080949682140209180),(1156,3481903),(1157,927828392777867321),(1158,139103590367388),(1159,11585690271164783878194),(1160,117661569892447),(1161,138553096478876),(1162,1396198901371297842),(1163,544999332492312632),(1164,576491542320398358),(1165,544992186136453142),(1166,2810143),(1167,1035948325181448397),(1168,2547999),(1169,576517383460937742),(1170,1117010367546572857),(1171,139103523528904),(1172,3416445),(1173,3514655),(1174,120410952876179),(1175,1139547611231699122),(1176,1094504467595583658),(1177,70372771020814),(1178,3416411),(1179,21475860539),(1180,76171292834334579537576138),(1181,136350046101534),(1182,1139547611097538788),(1183,139104932995256),(1184,9298280537558256320614),(1185,127008023109774),(1186,118211393167502),(1187,136353804197974),(1188,139104933011688),(1189,2744607),(1190,9187528005075795230806),(1191,125908443971679),(1192,8486484121853924925523),(1193,138548934582331),(1194,70377133555741),(1195,1035930179346415677),(1196,1089973374874959933),(1197,1135035759427665981),(1198,1117012564959494239),(1199,1117005967889727583),(1200,1117010365936238687),(1201,4722789852023024173070),(1202,8633787858466026315806),(1203,64984375035303529942966375),(1204,264949393987766173110248816646),(1205,16309330130),(1206,423359257774309390),(1207,118211795402899),(1208,16174620839),(1209,8486340030308973068315),(1210,576512431430483982),(1211,16711983288),(1212,3481969),(1213,1089984370125455455),(1214,127007485706375),(1215,11585118287070851473434),(1216,101716705247376),(1217,8633787863964255625246),(1218,68727261855800),(1219,1035947773277192231),(1220,3121515),(1221,37782916841616125547069500),(1222,113809588076679),(1223,113813010628679),(1224,2028404384168011861222355525255174),(1225,2028466290842674116885172300431366),(1226,175930450829353),(1227,9298275992726473170974),(1228,1360145915297710094),(1229,7933045807683017572498),(1230,1117021357562339383),(1231,70372771053582),(1232,10201325592),(1233,1121529913113469112),(1234,136349642858551),(1235,4722636731286638903322),(1236,4612113892831339560986),(1237,1117021362931564587),(1238,1950115267258802198),(1239,1612345298024710199),(1240,119860593147999),(1241,31133455732197912253710374),(1242,129207784136843),(1243,129207314800782),(1244,1558295503815794719),(1245,175930451370039),(1246,927827293534535741),(1247,1139543212648317098),(1248,13651108582383788974135),(1249,118211393175753),(1250,3505151620222382448662),(1251,3481963),(1252,11585073225236054728730),(1253,3416427),(1254,127007486189710),(1255,1711436585998639164),(1256,132506990731465),(1257,1058466323049865370),(1258,21475614776),(1259,1711436585461702716),(1260,12765628834200219279389),(1261,118211393167510),(1262,125358487199944),(1263,1026938926433665174),(1264,1094495120404332698),(1265,3449191),(1266,15302615240),(1267,9150670557827942875336),(1268,9298280542513307353300),(1269,13893189791),(1270,13872528070710125060121),(1271,3837386676579871416342),(1272,16712007797),(1273,13208332681419566997559),(1274,833265998635532440),(1275,9187577558973267345608),(1276,28521611278),(1277,125908712800351),(1278,1117012568180719711),(1279,981897980679020598),(1280,981897978665754648),(1281,8539496120686536751460354921783334),(1282,1080983767000760399),(1283,119861130412127),(1284,125908444364895),(1285,1657391190910009447),(1286,963883579619401744),(1287,1080981572138434655),(1288,1085494518957547689),(1289,117658348150838),(1290,136905372278929),(1291,1378133375638200343),(1292,133605361377430),(1293,16309305557),(1294,133605831172309),(1295,129207314800838),(1296,16712106153),(1297,819734300642762767),(1298,120410617782426),(1299,1288077324264357913),(1300,1094498968359362743),(1301,1950089428668399638),(1302,127008023134415),(1303,1558295504352436253),(1304,8389378077),(1305,1099011915513651410),(1306,1139547610761617589),(1307,175930249510941),(1308,13356005721448725102666),(1309,109413823348873),(1310,136905372786864),(1311,1288072926217846801),(1312,23287824478),(1313,3948044634570608992298),(1314,10551960980964509982742),(1315,1040449725517127830),(1316,35063091961365645899743306),(1317,1139539913509298381),(1318,1099011914909311159),(1319,133604756594739),(1320,10551947485560401289245),(1321,1085494518957400233),(1322,4722789871266356781078),(1323,27918336094),(1324,576529479565672542),(1325,118211594346675),(1326,68726724976696),(1327,1135044011537342665),(1328,8707921672962785788108),(1329,4722789853673566847002),(1330,238052656480285),(1331,4722789852024635015190),(1332,1035941174596911199),(1333,13893189767),(1334,136905573720217),(1335,1121530463943016629),(1336,133605831123122),(1337,1035946125889749192),(1338,1035945575932575944),(1339,2914918868503522131982),(1340,130307430449352),(1341,13208413754460270772294),(1342,136904701657257),(1343,9187577560622870356153),(1344,12618090908207934595091),(1345,1121529913046130869),(1346,175930250043445),(1347,1040455772629557383),(1348,1053955573106425951),(1349,136905574195431),(1350,139104932995241),(1351,129758144356491),(1352,11585037213481465954335),(1353,118211393167499),(1354,1288077325875011598),(1355,9298276039463033012434),(1356,7302553858654636807934968194465862),(1357,1085497268340605101),(1358,136905372827879),(1359,76171255823710503226482783),(1360,29922832695026112912244742),(1361,175929444196377),(1362,8634116677871190270156),(1363,1053962173465329862),(1364,11143175551487534530598),(1365,1878135743378858044),(1366,8590704696),(1367,576529479364337693),(1368,136905372410025),(1369,76171477315273469722001586),(1370,255044362663845624406146826265),(1371,1085497260689260600),(1372,136905372795049),(1373,127006881423399),(1374,10551947485558790660121),(1375,9298280541963685781732),(1376,136902688047273),(1377,7017998479299016757760075512365062),(1378,238052857839672),(1379,36574249204354882658869273),(1380,4722929496601989152797),(1381,264950604278852041168223092815),(1382,70375052902456),(1383,9335174030106943537182),(1384,2810159),(1385,8486466158039729242251),(1386,579425459663930110101102878920),(1387,157788509012024),(1388,70377133735996),(1389,70377133735965),(1390,68727597850653),(1391,1135039063265132746),(1392,1121529913046163637),(1393,9298240006267967471818),(1394,13318846477486608433158),(1395,1139544862318485692),(1396,576512433309810717),(1397,68727261823005),(1398,614091710621479308325842731142),(1399,76171182131347190535807180),(1400,14429634643),(1401,13208337187768711700559),(1402,255045873673483131460744527882),(1403,118211594018951),(1404,129758144512205),(1405,118211594150041),(1406,1288108114348269599),(1407,14020102025498824941675),(1408,14429085767),(1409,1089990971021230278),(1410,1089998118048161993),(1411,1085494518957547718),(1412,8966203116541158547657),(1413,14430126239),(1414,1121523315976626377),(1415,132506990485703),(1416,133605092925590),(1417,623996742166823858302160109778),(1418,1094504467595583690),(1419,1139544311555875029),(1420,1139544311555596466),(1421,1288079525166702609),(1422,1085496717980950733),(1423,97024229799632158520565798),(1424,297137347494716228791800496162),(1425,8523422700980582105292),(1426,14020088512500852465771),(1427,127008761258150),(1428,8966180598543021719758),(1429,9335137998014275797193),(1430,1396214294534086678),(1431,1139544311555645621),(1432,5132051339918259620950751416254652),(1433,8389378107),(1434,21475827737),(1435,136905506611381),(1436,1135039612953878729),(1437,14429085719),(1438,932353985121329286),(1439,76473487400253688167121097),(1440,136904701452405),(1441,1044962122311057576),(1442,16712106041),(1443,1121529913650512103),(1444,132506923630797),(1445,614091408131751979286225608886),(1446,1085496717980852429),(1447,12765664862997775114269),(1448,1121523315976560841),(1449,1135044011537268964),(1450,9298280542513911357668),(1451,120409006506042),(1452,8486529212832760299720),(1453,9298280542511964815540),(1454,13208337187767973437495),(1455,122407096840658888262115343),(1456,1139547610493149365),(1457,132506721919145),(1458,1612416766616059942),(1459,13208990287230585585702),(1460,1121523866068074678),(1461,136904768413865),(1462,1139547611097555113),(1463,136351656902713),(1464,97318256050320),(1465,623997044361407791260415721672),(1466,129758144053347),(1467,9335142499415752392919),(1468,539769060099315557196938428422),(1469,10551960978765486702617),(1470,1121529911972421813),(1471,1139544862318100653),(1472,129206509478086),(1473,1117010369157464159),(1474,76473229087284912872612040),(1475,1058470170803519626),(1476,14430101639),(1477,8671001163217602461900),(1478,1121523866068074649),(1479,9298240006267967594703),(1480,1089990971021189321),(1481,1058470171944542394),(1482,129207784562827),(1483,127007486197961),(1484,129207985979598),(1485,1135043461781430389),(1486,13208413748962376736809),(1487,9150666051479267508390),(1488,1612398074985767010),(1489,13893156879),(1490,12766115255396575436826),(1491,8855486620551492485288),(1492,129208120172751),(1493,133605092679827),(1494,1121529913046376658),(1495,1121529913046393045),(1496,1094495119531794579),(1497,1135039612953886923),(1498,9298280541963685560521),(1499,76171514199766513722491084),(1500,133605092409491),(1501,1121529914053189863),(1502,76171219020334487643455687),(1503,8634058129426230116553),(1504,1053962174002225353),(1505,113812742193227),(1506,139104396075184),(1507,134156727894067),(1508,1135039612953657449),(1509,1044962121035997319),(1510,981871588306313273),(1511,136904701190297),(1512,136905573720243),(1513,963857189796831289),(1514,1121498574213071001),(1515,932356187030143111),(1516,113812943519879),(1517,1080990368231719014),(1518,1094492920844198035),(1519,8892393587058911862918),(1520,118211594543305),(1521,1094495120404373705),(1522,139104932962536),(1523,139104932995300),(1524,139104932528309),(1525,134705476894920),(1526,1139547610493157557),(1527,12765570287405265018909),(1528,1089990967195222111),(1529,116009685147786),(1530,118211392749703),(1531,2150183023526277184971203076702218),(1532,819734304602578998),(1533,927841588461051958),(1534,1094495119531524243),(1535,8892389103253648031878),(1536,711652309847171095),(1537,1094503917571096746),(1538,1085496717980688557),(1539,112712156160054),(1541,8043600130098720235574),(1542,1035907086716551247),(1543,15302459549),(1544,1288079523287638030),(1545,8523422699330979070151),(1546,1288081175776321558),(1547,118210788909194),(1549,463922992112672782),(1550,427872204525608982),(1551,98416425255046),(1552,8966135548799832473746),(1553,1094498968963571890),(1554,73450582456316567458594962),(1555,16616688737389691836617105506075492358),(1556,576490991423528982),(1557,1040455772025569414),(1558,175930450862109),(1559,1630427866859126826),(1560,1360143717616771089),(1561,1040455773166624934),(1562,8523422700980582056135),(1563,8523413693780991590534),(1564,1058470171944542378),(1565,9298276032309361516649),(1566,13651113095330943262802),(1567,111829918476942290041921591),(1568,11031603344631304355874),(1569,70375052754982),(1570,11437499272096421175334),(1571,1058470170803527819),(1572,70372771053606),(1573,1062978719843827884),(1575,1876080),(1576,128107534688406),(1577,1288077327485624345),(1578,9335147008513407770810),(1579,563008783669223438),(1580,1630362445917470779),(1581,1026919682631098536),(1582,1121528813870399654),(1583,427889797047304217),(1584,9298240006267967209642),(1585,9150675058121249792105),(1586,9150639029324163661929),(1587,1116991675178483832),(1588,9298249001915302977622),(1589,129207314800775),(1590,1026919682966642856),(1591,316949224343168704206558650393),(1592,13651113095330339184727),(1593,9335169527061702738093),(1594,14942371661443848749073),(1596,1135020364117450769),(1597,124806650757288),(1598,8043618171433854951451),(1599,1135041812513841332),(1600,9298249016208954138736),(1601,9150404784419448447030),(1603,7626800101776549144912080545464376),(1604,1099011914909573335),(1605,133605361377415),(1606,120410617364555),(1607,132506654736553),(1608,8486430102296889712670),(1609,139104932503705),(1610,1121521114201645228),(1611,127008291610831),(1612,13893157023),(1613,127007486189727),(1614,118211393167519),(1615,120410684907718),(1617,76473745663672971553325268),(1618,1139539912234213546),(1619,927840490828922958),(1620,1035941176207327271),(1621,981870484633411611),(1622,86446239585475346231975950),(1623,9187564043226314096808),(1624,1974501),(1625,1139547611231748280),(1626,8892357563211104788625),(1627,4243233078742134226999),(1628,963853886832238615),(1629,711654509138894875),(1631,6862891406993494630427),(1632,7896044219949998620695),(1633,963870386016215063),(1634,8486186851288941322263),(1635,15385066492666975608861),(1636,481935191867383825),(1637,1035926881885814886),(1638,1117019163639873575),(1639,1094502817254269129),(1640,21475762232),(1641,233104854622302),(1642,11437373169657520111647),(1643,50180385245267462592221979176201240582),(1644,86441664356074460052430873),(1645,576504187039596561),(1646,1441222253529718809),(1647,11437247068317056942099),(1648,4722789852023024173073),(1649,2040037),(1650,16644964481),(1651,623996738809016472448807985239),(1652,8120942647),(1653,118211594313875),(1654,21475827767),(1655,208915598770236),(1656,1116992772810154000),(1657,963857187447382031),(1658,1135039057962598461),(1659,1914089222441812010),(1660,8560329705972183736487),(1661,126457193234599),(1662,1950089428668399654),(1663,8855419025868774957083),(1665,4612194984015730294826),(1666,1085497266461548686),(1667,238052656504888),(1668,1121523862443753616),(1669,1085496716705767594),(1671,1139543212379898032),(1672,8966135553199758000274),(1673,14942159955973921456143),(1674,10588913033502492188701),(1675,32342123337914160500654097),(1676,8412670174545702928519),(1677,136905372541104),(1678,3948013102772724670478),(1679,136904701452472),(1680,166030215585830),(1681,950361788171845811),(1682,1441222253261266973),(1683,1053962168162705475),(1684,157788307652637),(1685,6604510890821396422682),(1686,8043708243427744768027),(1687,74960116142588955286011934),(1688,136905372786872),(1689,8043744286519219970071),(1690,1932094270001618958),(1691,1103507265045233832),(1692,1135043456009175101),(1693,7584071740),(1694,136905506594969),(1695,8855491110951476633678),(1696,1117005969499996217),(1697,810742502202245148),(1698,1080962878159519856),(1699,1049464069583937707),(1700,13208386729564038815799),(1701,601707776203323071159241900200),(1702,708172432675303145588157923422),(1703,708163967980767367966510137403),(1704,7626800101776696917023053826572344),(1705,73450656238788712510881960),(1706,1080992565912535083),(1707,86447494243346119557873678),(1708,927843788423381007),(1709,1134986279256989775),(1710,510087517066062512724203790358),(1711,139104932520117),(1712,1094503917571096749),(1713,1288079526508879901),(1714,86447494189286429073039391),(1715,9298240005716868702286),(1718,626472924476817994559859818664),(1719,9335137998015013798060),(1720,9298140900131283918875),(1721,113812742217867),(1722,86446239720610825192595478),(1723,708167596529302829302429761614),(1724,127008023109782),(1725,1135035761441079339),(1726,86446239585475346231975958),(1728,114856808282398597606752316),(1729,1117005966950203407),(1730,1067478468093370536),(1731,139102919393461),(1733,9297861642867312123931),(1734,86446239720617425618026527),(1735,86447494243330726261031036),(1736,157787099717646),(1737,8486484144393913065499),(1738,1053921485226065999),(1739,4103663826486239844900899282267421817680224273),(1740,981871590654828571),(1741,623994324019996159026714984582),(1743,129206508986507),(1744,539804123670901261113053405206),(1747,1139547059864403996),(1748,203417369329699),(1749,175930451370025),(1750,76473708765689471985008826),(1751,74962367019223544285446278),(1752,74962293200719308108980422),(1755,1085497266461556937),(1756,1089995919091949766),(1758,1053959971152937055),(1759,120410416455815),(1760,118211393020039),(1761,1080977170870698079),(1762,125907907100767),(1764,1135026963469008991),(1765,1035947774887903327),(1766,1080983771161690207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc14288b50b39 0x2fc38487070c82 0xd1c6e1841f164a 0x2a2423a85c91672) (w 0x23c2383c5ed0ada 0x22d6225844d054e 0x1c343798bc90b39 0x370c45a83cd187a)) (q (w 0x15b422585c912ce 0x2a24534844d0bda 0x112419a844d0e0e 0x242383c44b1b8a) (w 0xb0c0cf805d0456 0x113c225804d02f6 0x40c07780030046 0xfac36f856b0b52))) (q (q (w 0x137c2858a69079a 0x13541538c5106da 0x257c52f89e91b86 0x17b44bd804d0e0e) (w 0xcd454486c708fe 0x11342258dc50892 0x13542428ade80bb 0x297c37d85ad0882)) (q (w 0xcd4226890b12be 0x1746e284490896 0x7c0e0422b8536 0x1344258836f12e2) (w 0xa1455d859c8383 0x1ba438686410de6 0x70456f84770aa2 0x107c1e68441017e)))) (q (q (q (w 0x1342e483470832 0x224c2da46c7889a 0x106458786df8a12 0x1b7c27e46e98b92) (w 0x15b42e486e90882 0x112419a844d0bda 0x27ba36fc44b1b8a 0x107420c80bf066e)) (q (w 0x113456f84410dd3 0x1b7c6e184b708ea 0x11d43638a69090a 0x3714224844b066a) (w 0x17b42b6822b00ba 0x2b7a115c97b089a 0x135415384850882 0x8ac4af8a5f13d2))) (q (q (w 0x11242258335089a 0x165a02ec05d1b8a 0x8ae224844b1962 0x338c42786751095) (w 0x1214577859710a6 0x112c226822b192e 0x266a02ec05d0892 0x2a5c05386fb0206)) (q (w 0x113420e804d1846 0x25ac224844b066a 0x242c52e422b87d2 0x16b4354895f115a) (w 0x2944cd85350206 0x2c3c28484f513c2 0x322c2f6841d009a 0x8ac241844d199e))))) (q (q (q (q (w 0x112c19a887f068e 0x1741f4896b0892 0xa0c527859c814b 0x1af435986410de6) (w 0x172448584b714f6 0x6c435c453588ea 0x14d44af86fb0536 0x8ac23b80a51b86)) (q (w 0xcdc23a841d017e 0xcd443f834714d2 0xfa44b584490896 0x2f8c19a40a580ba) (w 0x294115c3e912d6 0x176224844b00ba 0x113c3b684730ec1 0x2f4c57540a580ba))) (q (q (w 0x113454f80a5027e 0x1745e9447380ba 0x287c52f88ee88eb 0x258422689e906d2) (w 0x1124225833508e6 0x11ce02e8911129e 0x120c1b48c9f152d 0x112c2268b3911e2)) (q (w 0xb1c1ea45358892 0x287c4db834300be 0xcd44888a130a6a 0x11cc224844b129e) (w 0x165e02e896108ea 0x2a5c23b82fb1315 0xd0c1db83710882 0x112c4a783351222)))) (q (q (q (w 0x142c23980a50892 0x17409f85970c92 0x1b641ea45ed889a 0x142c2f6867580ba) (w 0x2584226813f1b7a 0x17b602e85970c92 0x4c41f780ab088d 0x19d428485031116)) (q (w 0x1acc379859d0ad6 0xcdc1ea8a7b096e 0x287c535893908ee 0x19242f6838b15de) (w 0x112c22685c90b2e 0x258423a84731222 0x77c16140ab80ba 0x16b42d28273020a))) (q (q (w 0x1341a184d506de 0xa6c2b58ac88263 0x4fc2e485ad0b4a 0x17405580a5089a) (w 0x15842b586d687ab 0x4c424183b70882 0xf541b484b508e6 0x24445db86490a16)) (q (w 0x2ac226813f1b7a 0x1124225894f066a 0x15ac57543d580ba 0xda42d685a50536) (w 0x29405583d5143e 0x24444a7813f066a 0x1134225844900ba 0x22bc1cf8aa480bb)))))) (q (q (q (q (q (w 0x26c447b80a58db6 0x10a2055c05d119e 0x2ac09e88b112ce 0x2fc44ae868d08fe) (w 0x26c45c889051b92 0x4fe02e88cf11ee 0xe7c1d188af13cd 0x16d44d6870887ab)) (q (w 0x10a44f380bf0a12 0xff45d4841d179a 0x23dc2e483d5066a 0x24146e4856d08de) (w 0x1744d8895d119e 0x24141cf8ade88e7 0x27ba23ac05d119e 0xcdc02e846f179a))) (q (q (w 0xff420e8419017e 0x121425b8475066a 0x25744678ba90852 0x2e4409f8473027a) (w 0x1745f888f71362 0x11ce1a08904827f 0x2ac482845f177d 0x17446789b111ee)) (q (w 0x2f34312868c8157 0x172437a447580ba 0x241423a8dc88b2f 0x2e241c38429119e) (w 0x2ac09e88f71362 0x23dc5e0805d12ba 0x26ca055c05d1362 0x11dc19b82310362)))) (q (q (q (w 0x100450d84190aca 0x233c1ea833507c6 0x10a44ae8bcd08de 0x26c409f80ab1752) (w 0x2b7a23ac05d11ee 0x286c54b85ed93ba 0x1af432f8cd08c4b 0x2f3423781b10946)) (q (w 0x11dc02e813d096e 0x2ea421484750c4a 0x2ac47b813f12ba 0x17446789051362) (w 0x276c5c480528157 0x4fc055834117ba 0x14e02e89b111ee 0x1b8402582790441))) (q (q (w 0x1af435a805f0c5e 0xcdc1cf84a1077a 0x15ac2008b03066a 0x26c4237829b0b52) (w 0x2d4c25a8bf108f2 0x233c48288f700a6 0x17c110404b80ba 0x2fc20e89dd077a)) (q (w 0x1af43178641050a 0x233c4d881b10946 0x12c02e88f708de 0x1a342148bf108f2) (w 0x233c4828b53096a 0x26c40298b89070e 0x2222025c05d11ee 0xedc1de833700be))))) (q (q (q (q (w 0x12d4214846f073e 0xe1c46789050a66 0x17447b89b11712 0x11bc0d882208157) (w 0x16d4384862f00ba 0x27dc02f850b0ad6 0xe7c05583bd027a 0x120c0258a1b066a)) (q (w 0x17245c483870852 0x372447b80531362 0x17434688cf120a 0x2ae1d184fc8097) (w 0x4f62008335073e 0xe8c1de8bdf0a01 0xff4374413f873e 0x16a414d813f066a))) (q (q (w 0x10a45c4846f027a 0x26c40258ba9090a 0x23dc0298b53096a 0x4fe02e88cf120a) (w 0xcdc14d82311365 0x10642d4856508ee 0xcd41f184011436 0x11bc46781b117fe)) (q (w 0x14c5d484291712 0x4fc02e88f71362 0x2fc614413f8096 0x5e420e81b11342) (w 0x140c27e88910ab2 0x2dcc1cf83a3077a 0x4fc4fb8401066a 0x12c5d48b890852)))) (q (q (q (w 0x233c4d885c9120a 0x14c02e88f708de 0x40c30b89128097 0x2e24077413f82ea) (w 0x2e445ee89db027e 0x14c4d8804d0096 0x1f42025c05d11ee 0x1343f487e118ae)) (q (w 0x14a02ec05f00a7 0x1343ea872100da 0x1f8a029c04b02e2 0xbec48b442997f6) (w 0x11be42f8b9b0ee6 0x142c23ac46d107d 0x200a280cdcd1a7e 0x2072312c5c91a4e))) (q (q (w 0x5bc5b7447588ea 0x19d6025804d0c93 0x2612346c23511a9 0x1dcc64482fb1736) (w 0xcd4249849910be 0x19d42258449089e 0x12045e346b5889a 0x69c2048dca8d73)) (q (w 0x11f427281cf173a 0x229435781c50062 0x130c2d0842b18ea 0xa942e488030f52) (w 0x123c37b804d13fe 0x151c2808dcd0a16 0xf0c4fe857b0af2 0x13a421e44c39b9a))))))) (q (q (q (q (q (q (w 0xec69689a907ba 0x124440a881d0fda 0x17f432a88f9130a 0x28dc32b89290b76) (w 0xee1e382fb0b92 0x64401881a9039d 0x11b43d8883f0a26 0x1344ff86610076)) (q (w 0x261424886590c4a 0x28dc32b89290b76 0xc341e382fb0b92 0x15b40b88291080a) (w 0x11d4288857b0af2 0x28dc32b89290b76 0x5bc4d0842b0b92 0xbec4c2859b0096))) (q (q (w 0x24140278c0f078e 0x1344ff82a513f6 0x140455b86b513fa 0x195c49485bb0a12) (w 0x303c1e382fb146e 0x1344ff82a50b92 0x27ec482804f13fa 0x279c26140318d6a)) (q (w 0x24a42dd85091652 0x195432b86590d66 0x28dc4c289a10522 0x12c2e4816f02e2) (w 0x27f402689ff054a 0x13c60783c705f6 0xc435a89fb120a 0xc42fc89848063)))) (q (q (q (w 0x13c60783c705f6 0x27ec4fe82a5120a 0xc602686b513fe 0x1ae201dc6270095) (w 0x245c4e283e50ad6 0x1d2c17d80cb084e 0x12c0b5816f0ed6 0x20920e7c2a508e2)) (q (w 0x279450343dd88e2 0x2182018c0311412 0x6c44318775064e 0x142c67a43e591aa) (w 0x17242dc8d510b6a 0x12c0b78b6f02d6 0xc9c3f1442b809a 0x8c41f287e10ece))) (q (q (w 0x1bdc215856b0ac6 0x195c32c86391252 0x22bc241831b0caa 0x1724198839f014a) (w 0x5bc5b7816b0062 0x286a1f2c04d0096 0x2a94215c4690906 0xc4025816b07ca)) (q (w 0x246c05f8b1e87cb 0x275445788690362 0x10f602687e9054a 0x27741cf8a2d0855) (w 0x21dc42f8c0f087a 0xc41f2885f014a 0x1264186830687cb 0x28da183c7ab0346))))) (q (q (q (q (w 0x12c026816f16de 0x275c384865f0857 0x21d43be843d85f6 0x21f443780a5181e) (w 0xf9601883e510b6 0xf9423183071209 0xc9c62743078096 0xf96427885f0ee6)) (q (w 0x15b4640832710d9 0x12dc2cb44c38ef6 0x33d43bb87750a16 0x130e261898505f6) (w 0xf1435981b50945 0x275461d84790caa 0x21c439d887710d2 0x130c43d885d0fd2))) (q (q (w 0xe9c05289a11162 0x5c40b5847f080a 0x134025816f16de 0x279a052c3070062) (w 0x24a42dd85091696 0x10ac193865710ea 0x5bc3be89a505f6 0xc402585c902d6)) (q (w 0x21f402687e7060e 0xf92052c0a510de 0x12c0b5816f134a 0x296052804d0fba) (w 0x31c6144327920a 0x1d4c39783c5036a 0x12c2e4816f02e2 0x11e402687dd0912)))) (q (q (q (w 0x2a943d5884b10a6 0xcc442d884f10ae 0xe9c18380a5064e 0x2ee2052c031080a) (w 0xc1e02580c781ca 0x62c0cb89050889 0x2e24183818d0f6e 0xc9e025803109e2)) (q (w 0x1c6a1e2cb0b0095 0xf96335873b15d6 0xf5419a83fd0789 0x17b41e243d58062) (w 0xf544828ba9090a 0xf5601880a5064e 0x13fc44e81e50c21 0x1f7442589d50caa))) (q (q (w 0x2ea424283d5092e 0x12c026816f16de 0xc605283270062 0xc2052c1951b35) (w 0xc340d240318d6a 0x134018802f032b 0x2f1c23743278096 0x32c21382fb138a)) (q (w 0x216c3ee885f0ee6 0x279424984991056 0x2dbc4d08327089a 0x12c026816b02de) (w 0xc3402540318062 0xd1c0b0841e864f 0x2ad43f643d58096 0xcdc03688030f52)))))) (q (q (q (q (q (w 0xc340b0841f058e 0xa44503804d13fe 0x210a148c04b02e2 0x372a215c82108da) (w 0x28041ea846d8522 0x281c33a804b02de 0x34b416b446f8062 0x122617581ef19b6)) (q (w 0xc40258c9d08dd 0xbc025804d032a 0x33d464085b888df 0x365c63c44c390ee) (w 0x196c49489790986 0x130e2e4831b0cae 0x12c274c16118a1 0xf941f584c28a23))) (q (q (w 0x9040b2841d0692 0x5740b0816317b6 0x5c40b5832d0652 0x134025816f16de) (w 0xcb428885330906 0x12c0b782c5089a 0xc423783d5009a 0x21944ab89ce82bb)) (q (w 0x25620b2c86710d2 0x172431185bb0ada 0x12c0b789a102d6 0x209403682c68483) (w 0x1341f282410fd2 0x906025817102d6 0x90443e8a5d0ffd 0xc6c32b892902ca)))) (q (q (q (w 0x110424284fd0a12 0xc340b0841d1432 0x2dbc0b5844d0b92 0xf54026804b02de) (w 0x576237815d0062 0x206a052c18d0149 0xec065891b1672 0xc340d2805308e2)) (q (w 0x2e0c018804b009a 0x12c0b789a102ba 0x2adc2848a5c8077 0x11c421388250fda) (w 0x12c026830d034a 0xdbc0ed803680a7 0x14c5c141658a86 0x26840ae804d16de))) (q (q (w 0x2092029c04b02de 0x69423887d5039e 0x1340298a0f061a 0xec0ae804b1706) (w 0x14e1ee88368077 0x12c01d830d0cd1 0x11c43b5403b82ba 0x113401d415d8eda)) (q (w 0x11c4410403b88de 0x57c4ed41cf9066 0xec1a0804b077e 0x14d4237415f8062) (w 0x64a120c0310076 0x1494223822907de 0xda4587854302b6 0xe2c50f89b709e2))))) (q (q (q (q (w 0xec040846f02e2 0x20612080310096 0xec0188c9b0095 0x58c22083bc8483) (w 0x1134195804b152e 0x307406581a4858b 0xb1e026823111a2 0xc412084830589)) (q (w 0x1dd2162c46f0076 0xbec67a876d0066 0x632019c04b02d6 0x13c4535815b17fa) (w 0x12c1c589b715de 0x11bc01d80310652 0x11bc2268081058a 0x21a467388768103))) (q (q (w 0xb1617d89d682b7 0xc402581630b11 0xc6237844d0076 0x320437b8c630181) (w 0x261432c856d18d2 0x2dbc2e48033062e 0xce026804b02de 0x20da060c163136d)) (q (w 0x12c0b7803302b6 0x21bc21e88748067 0xc4019887d0efa 0x11344d082410182) (w 0x5ac0af803b08de 0xc6040804b02de 0x14245458b290a01 0x195c49485bb08da)))) (q (q (q (w 0x26142b585c9062e 0x27fc0b78a010546 0x5ac1e382fb009a 0xce018804f0096) (w 0x317c4c28b411951 0xbec23887d50546 0x28640ae8053034a 0x11244d08ce3066a)) (q (w 0x5bc0b5804d0896 0xc40258161061a 0x30d443f40338066 0x1f5c23887d48077) (w 0x237c2b34081809a 0x56e2c183e30b52 0x1fc02e8c1b0ccd 0x11a41cf83bd00be))) (q (q (w 0x26840b5804d02b6 0x120c183804b02de 0xc40198b89070e 0x5845a689de80bb) (w 0x17427880a5031a 0x338c0258b89064e 0x17601883070066 0x33d44948aff0eed)) (q (w 0xc6c4c2865705f6 0x56e025816b0b92 0x12c026805d0329 0x112c115405d805e) (w 0x56c3f4415f8892 0x16b4163856b0536 0x11041b485690ac2 0xef41df8483071a)))))))) (q (q (q (q (q (q (q (w 0x2edc0b18d190262 0x112c060804d13ca 0x12c0b789a10892 0x1740af803119c6) (w 0x27d42b140338066 0x25da02ec5a91442 0x56e0d1819d0586 0x169450385111209)) (q (w 0x12c0b7815b089a 0xcc0188581009a 0x120c27a83b682bf 0x171c482813106d2) (w 0x56c2d2827100ba 0x1604026804b02de 0xce0af80330062 0x12841fe83371605))) (q (q (w 0x2d546e58a7308f2 0x13c21584750a02 0x27ec5038b53096a 0x312c254841e8263) (w 0xa4418681611b96 0x1344ff82a3140e 0x4c4025816f1342 0x16ec1618509033e)) (q (w 0x1acc49485a91442 0x261432a86570ad6 0x244c5a982fb146e 0xf1c4fd85c9009e) (w 0x1344ff82a302d6 0x13e025816f1342 0x13c4828b0508d9 0x27ec4ff8a070546)))) (q (q (q (w 0x12c0b789a1009a 0x2d4c27489e4809f 0x5bc027844d02b6 0x317a098c04d0096) (w 0x206c40988a5035a 0xf0c2dd88030f52 0x15cc2ba86571252 0x13544c28317141e)) (q (w 0xbec151835b14be 0x14c04081cf13ca 0x2d4c098815d141a 0x5ac02685c902b6) (w 0x12c0b789a102e2 0xcc018804f089a 0xf144ee89ea809f 0x5bc0ad804f1722))) (q (q (w 0xcc018804d0096 0xbc025804d032a 0x14e0d88c48805f 0x2d4c4f283691931) (w 0x12c0b7815b0066 0x13c017844d009a 0x32c45db402f8062 0x1fec16288008063)) (q (w 0x1ab2019c7690ff2 0x32bc26784ad03a2 0x4bc099866e8097 0x13e4298334809b) (w 0x21da040c52114c1 0x211a097c5d30b9a 0x4c643888250996 0x20fa099cd8b108d))))) (q (q (q (q (w 0x24d409884391b02 0x34ba0adc02f1252 0x8c20f415d805e 0x173c43a415f804e) (w 0xd9c3cc41cf8b9a 0x25d4035872a8457 0x1e5a120c02f14aa 0xa463c7878b0d0e)) (q (w 0x90601782411b41 0xb1e017811f0871 0xb1a183c1771ab5 0xa42193c88f0d3a) (w 0x2fc2e883cd0482 0x303c1b48c510832 0xd260bb8cb10a66 0xd9e05f83cd064d))) (q (q (w 0x31443cf88470832 0x14cc1a48c0f06d2 0x5dc04443499962 0x218403c89228113) (w 0xe1e01787970fc2 0x56e05f8af102b5 0xbc1bb8cbb0c99 0x454178864c878b)) (q (w 0x23fc4ec43c7805e 0xce3fc87690066 0x29cc1e68a4117dd 0xbc695853087ab) (w 0xe8c50d846887bb 0xf721f2cb290902 0x1dac69682f10ba2 0x10ae412881502d6)))) (q (q (q (w 0xf344e58c2f1841 0xddc0f7868714ae 0xf7221ec02f0596 0xc3c21e8777022a) (w 0xf1c66d871a887b 0xf1e176837703de 0x299221ec2ed0879 0x11b63ec85cb054a)) (q (w 0x10f43b78845061e 0x23945f7443d805e 0xf1e01783c70eee 0x1cac0f782ed19b5) (w 0x29cc1e683c7107e 0x10f46718abf02e2 0x1744489842b018e 0xddc4a9864c878f))) (q (q (w 0x21c442381331af6 0xbc165842b078e 0x136c5b843c782d6 0x2d244f385030a82) (w 0x5c419883a3073e 0xf9453983fd08d2 0xf1c0b5842b9226 0x10f60178b32878f)) (q (w 0x32ec1ee446f904a 0xf121eec5d105da 0xf1c1ee43c583de 0x25fc47e8cac87bb) (w 0x1dbc0178cab00f2 0x11bc1ee878f107e 0x254c1e243dd878e 0x11bc1ee884710e2)))))) (q (q (q (q (q (w 0xae418843c5878e 0x156410585a918f6 0x13f4281854109b6 0xe8c1cf8b4913ce) (w 0x29cc1fe84690662 0xb2c48983c507ca 0x1a744dc43c5878e 0xb2c1a443dd9196)) (q (w 0x337406188868693 0x221449b446f805e 0x209440a81771a9e 0x124c5c54471805e) (w 0x66c5b58ab288eb 0x14941888229052a 0x10641538b0f0a86 0x24d416383cd083a))) (q (q (w 0x1cec08f8a3f0c06 0x11c421e88470f3e 0x5dc22e8b090596 0xf1c1a48475181e) (w 0x2a2a14ac3c508c2 0xf3434342c78b0a 0xf161bb864c8693 0xf1e412834914e5)) (q (w 0x88a238c69d0995 0x130e01781b10c56 0x1e0a27ac3a313cd 0x4c2280c39f0466) (w 0x136c5b541319482 0x14c64b58b228a23 0x121a29ac02f0be5 0x119c49c4567854a)))) (q (q (q (w 0x1692233c02f1626 0x11742308ce303ee 0x16a414d88d683ef 0x12aa2bac5b90ad6) (w 0x12ae26a83470ab2 0x15a42bcc0a70df1 0x27da2cbc41d0df6 0x12a42b0459b99c6)) (q (w 0x260c3cc45a18b4a 0x16862d084188b77 0x175c1f281330261 0xbc14a843d10ee) (w 0x24d423388708263 0xbc42f8a570d0e 0x119c25581f688cf 0x11846078531079a))) (q (q (w 0x209442f813108ba 0x10f443b85d7108e 0xf543bf4131852a 0x21dc2eb88471226) (w 0xbc21e8131052a 0x21dc18388248263 0x4c621e82950262 0x28e2097c12f10f9)) (q (w 0x7bc4d3429586ee 0x1d2c40e82eb0566 0xc1e4118d2d0ed6 0x32c420f83471209) (w 0x2fbc3bb43d582c2 0x3082255c02f0d0e 0x1726063841d01d6 0xbc52b89350955))))) (q (q (q (q (w 0x20fc244872a8957 0x295c25588fb0ede 0x120c2e483cd0913 0xb2c183817107aa) (w 0x5bc017813108c6 0xf34017848887ab 0x12ac50244898a62 0x122424185c9079a)) (q (w 0x5bc1658171060e 0x118c22d845f07aa 0x9a40e043078262 0x13441a383d58962) (w 0x2fc49a8ba48913 0x34b43c5824114ae 0x90601782cb102a 0x1dac3a582b315d1))) (q (q (w 0x35f22e9c02f1046 0xf343cb841d017e 0x24d465d84ab0996 0xbc461892b14ae) (w 0x1d3c38b876e8957 0x172c32f84ab108a 0x28fa2e9c5d3005e 0x24ac3c7872b1956)) (q (w 0x90401788c30956 0x118c18385d302f2 0x175441142418262 0x45417583c4860f) (w 0x17543be886f1356 0x21121e2c02f0596 0xd9c15344ab8baa 0xf14255436798a2)))) (q (q (q (w 0x118c12083070ba7 0xbc44f42418262 0x67424a8b428bdb 0x29c2b445f38926) (w 0x54a2fcc41d1842 0x239a311c02f0c7e 0x231c18b44e989d2 0x172c32f8b6f19a2)) (q (w 0x13a40b7830f005e 0x117c22d890d066a 0x189609882410596 0x339448684e91209) (w 0x90409882cb0c4a 0xc5c159834a8c4b 0x1d843ce82eb1a5e 0xf3420e80bf14aa))) (q (q (w 0x172c49a865f0872 0xbc65d840514ae 0x13441b3434b8c4a 0x24ec48688e7120a) (w 0xb2c312834b19ca 0x11ea1a5c2410262 0x118c1a543678dde 0xbc235434b8262)) (q (w 0xd2c25584630ede 0x14844f3434b8262 0x158c146805c880b 0x13546288483027e) (w 0x16946718617120a 0x4c41a5805d8b02 0x11ee2c08a7e88d7 0x1a9417585d71589))))))) (q (q (q (q (q (q (w 0xc9c21c87610f32 0x2912312c02f1976 0x1e3c17585d715ae 0x584312876f1082) (w 0x241426c8c51017e 0xa6c2c085a519c6 0x118c1e6802f0c2e 0x185c235847b054e)) (q (w 0x4c41a585810b4a 0xd2e29884828263 0x11ae19583290ac2 0x30aa1a5c34b0bf1) (w 0xd1c593841f0052 0xcd22fcc48108f7 0x148423a8b311656 0x25ac1a4884e88eb))) (q (q (w 0x2dbc18d46259032 0x18ae017870a8c4f 0x18e62e885d510f9 0x1f4447c89d90df9) (w 0xbc51b8ce90caa 0x1da43ff87470566 0x19363f687f91002 0x1e7232dc6390c55)) (q (w 0x208c3be886f13b2 0x301c32a8ce911f2 0xc2c0178b6f0636 0x4c4326865b061a) (w 0x345a326c4690c72 0x1da43c387230222 0x295a32dc7ed0ff2 0x33a469c4669998e)))) (q (q (q (w 0xc2c315866b980e 0x5e432d802f0c72 0x4c4234864d02de 0x10645de8a728c9b) (w 0x193419783fd1436 0xbc566465b9226 0x19ae017866a8ceb 0x21c43cf8d151ac9)) (q (w 0x1dda356c8250efe 0x10e4088876b0d0e 0xbc1488a57126a 0x1ace4de88248d5f) (w 0xbec43886690f3d 0x56c30546b5805e 0x1dda0adc02f14ae 0x33fc088877f0e06))) (q (q (w 0x56e017815d02b6 0x1fec14a89890589 0x1fb43fc88010ed2 0x1eec5338766858b) (w 0xc340ad86b30d6a 0xb14126802f0c72 0x159423b80bf0462 0xff42008a1b083a)) (q (w 0x56e098865b0c9a 0xb165cc84f516b1 0x4c41878ce90fa1 0x2904517464d805e) (w 0x29cc1e6864d0f0e 0x4c43b483e51226 0xff4539464d805e 0x4c432687fe8cb7))))) (q (q (q (q (w 0x189a326c15b0c72 0x1ad601785cb0cbe 0xc5a35cc16f0616 0x19ae31c866b16de) (w 0x5e407d88a9043d 0x172c32f862f0cd6 0xbc1d1839f0c72 0x11a431c86b90616)) (q (w 0x56c1f2865b0c9a 0xc2c236415b9226 0x211c31c802f108a 0x56c3b781310fe2) (w 0x4be0e7812e82b7 0x1dfc43889d90f3d 0xa6c51b41cf904a 0x1c042dc856b0b52))) (q (q (w 0x10dc35288f90cbe 0x1da41bb85d105f6 0x1fc43f687f91002 0xf1c438446d805e) (w 0xf3418686ae878f 0x25543b7464d94e6 0x11b4017864d108e 0x338c55f8a73079a)) (q (w 0x1936489815b0262 0x19ae18685d10d59 0x19ac357c5d1108d 0xf34098846d0c9a) (w 0x244c6718abf14e6 0x28bc3c5446d82b6 0x28bc3cb464d8ed6 0x10dc32683770eee)))) (q (q (q (w 0x30443c5464d805e 0xcc3c3466b8ed6 0xddc48040338fda 0xc6432a88f9086e) (w 0x334235cc02f05f6 0xc3405a469b8d36 0x180433546c782e2 0x18062e88d3f0d66)) (q (w 0xc642d08aab0cad 0x241c35c82fb079a 0x1ab42e880fb0c02 0x1acc088846e8c03) (w 0x1dac3a5878b0faa 0x1ace17d83188cd7 0x16e41e6856b0b41 0x195c47c89290c9a))) (q (q (w 0x168617d86b30caa 0x1d9c39e807901f9 0x19ac01785a10ec2 0x5e418586ad0ba2) (w 0x4c436380330c02 0x2aba019c15b08da 0x1dbc41f88410d5e 0x11b401980fd908e)) (q (w 0xbc2e88a568067 0x21dc2eb83c68b43 0x1b1c32689350b42 0xcc07e8a73079a) (w 0xce23689130262 0x1e543c282fb00a5 0x1e408888dc80a7 0x14e017805301fb)))))) (q (q (q (q (q (w 0x1d9c3ba80790985 0x174433580530ec2 0x1dfc07e879e80a7 0x14e0178053104a) (w 0xbec03c81b11265 0x20f4357878f0fb2 0x14c40a88470ede 0x16a41148c9502f2)) (q (w 0x136c0f285590466 0x2d2428184fd0f06 0x338c53989dd0856 0xf9432d84690746) (w 0x3f60ad89130066 0x8ce39881b10e41 0x166a1e3c5d115b5 0x11a41d180fd0d9a))) (q (q (w 0xf94539865b13ba 0x244c0ad8ce30066 0x3f6675899a8067 0x303a0adc3fd11b1) (w 0xc2c2f943e59672 0x11742308b39066a 0xbc23881548857 0x89411382b488db)) (q (w 0xcc3fa83e4856b 0xf3429f43e58262 0x11c6017841d083e 0xf96019842b07c9) (w 0x10ae3f686870ff1 0x25d405f8c5111e1 0x5dc07d802f0c72 0x1894607816b0522)))) (q (q (q (w 0x2a5c1e6803308c2 0xf9431c84831436 0x338c5da8c0e8a7f 0xcc29f85a188c2) (w 0x12fc102858a8a7f 0x167452c85b9048a 0x158c222856b04b2 0x23541428231012e)) (q (w 0x6c449486f30bd6 0x295c44f8711054a 0x151c422830b0fb2 0x1fc442387b11072) (w 0x168401786af107a 0x4c41f284830a7e 0x236c21243e58066 0x271c38082950b6a))) (q (q (w 0xbe435088f912f2 0x142c1bb8535086e 0x11842984295805e 0xa541e6842588ba) (w 0x1fe440087fb0ffe 0x14d631c849b0fda 0x213c429829510b5 0x208c67487d4852b)) (q (w 0x794171453f805e 0x87c08482e50b17 0x24244958159062a 0x230c03c82a50caa) (w 0x1e5c3f0889f0e26 0xc3429f868710de 0xbc2af83cd0c72 0xd1c20f80bf0616))))) (q (q (q (q (w 0x5662498c0f084a 0xa540ac847b181d 0x18e424d853f08ce 0x56454b83cd08c2) (w 0x4c429a830b08ba 0x303a0acc3e50066 0x14c46718559161a 0x7de22e846103ee)) (q (w 0x56214ac8f513ad 0x1f620acc03303ee 0xbc422830b19d2 0x4c40ac81f70fe2) (w 0x4bc21541598066 0x207c505881a884b 0x117641288231a7e 0x1b5422e8687070d))) (q (q (w 0xc34097830b113e 0x286c54b83cd084a 0x4c41f281590906 0x248c3ec4425805e) (w 0xc343c7830b00f2 0xbc41e812f08bb 0x4c421288150fe2 0x3142097c15907ca)) (q (w 0x16a42d288df051a 0x1c042da856b0ac6 0xf341f6843711f2 0x173c0178c0f0b2e) (w 0x20043fd83770a16 0x120c3fa87ed0ff2 0xa6c48a8c50851b 0x158c2d485a50462)))) (q (q (q (w 0x2964388856b0bd6 0x1744185802f0faa 0x109624188251a7e 0xddc3438b010765) (w 0x2fc60a4467805e 0x1e435284711176 0x11ee0178291086e 0xf342b4817501f9)) (q (w 0xc341c3837708f6 0x338c60784250906 0x5640978131051a 0xc2c116803307ca) (w 0x564098812f051a 0x1172097c03307ca 0x4c43f88815005e 0x210442385cf107a))) (q (q (w 0x4be1f28159025e 0x227c3a386550cc5 0xcc01787ff02ea 0x4c440087ff0b9a) (w 0x18e40ba86b482b3 0x56601981590616 0x3562146c2a51405 0x1f442e8892302d6)) (q (w 0x4c440087f7005e 0x26020fbc03303ee 0x346c2d681770a4a 0x1bea1c3c4d900b2) (w 0x195418d829b1346 0x87c1c9889d15be 0xb8c07d81e503f2 0x11840a5814902ee))))))))) (q (q (q (q (q (q (q (q (w 0x303c1c3816b045a 0xcc09781f719c6 0x107409f80fc8293 0x303c0b581490aba) (w 0xcc097815919c6 0xe1c04487fa8293 0x338c0978c0f0fda 0xc2c09881590066)) (q (w 0x6c43f140338292 0x1754343408990c6 0x1fe43f8805d0ffe 0x117c22d834b079a) (w 0x6b42f48366825f 0x188c17b82f30dee 0x2dec061846f0c0a 0x52601782a50baa))) (q (q (w 0xc420a5c1790169 0x196418d415989d2 0x7de25b81ad851a 0x1fdc0d881590ff6) (w 0x1ffc2ea82a50bf2 0x19745bd41598fa2 0x1d1c0b087870222 0x31443fd85d7027e)) (q (w 0x185c2d2829b09b2 0x1f443f881590b02 0x118c3b487f5120a 0x4c401987ed025e) (w 0xbc556412f805e 0x7e60178ce882b3 0xd2e2f984891209 0x20ec42d85d50c49)))) (q (q (q (w 0xe1e017871086cf 0xf96389867d08cd 0x3052212c2a502b1 0x11b222ec02f0c7e) (w 0x21bc3ce811100f2 0xc3421288450efa 0x18a2212c12f0a7e 0xddc2388221017e)) (q (w 0x17544378ccd1b06 0x11860b78171134a 0x17543be8d1d10dd 0x118449d846780f2) (w 0xd2c29f84250956 0x5843c2434b8066 0x24d41e689d9083a 0x1f842ea8a570d0e))) (q (q (w 0xd2c3ec87e70ece 0x258a1a5c02f0a7e 0xa9403c8425805e 0x2fc672830d0522) (w 0x21ba148c347083e 0xf3414888450d0e 0x117c1b389050a62 0xd2c672853f08b6)) (q (w 0x1e12148c033025e 0x1a9445d830d182a 0x107c1e680bf086e 0xddc48283470a62) (w 0xa443ec87dd0fc2 0xcc22d845f025e 0x2cb2148c02f0a7e 0x10742b48641017e))))) (q (q (q (q (w 0xbc34383cd0b96 0x1d5c0bc8d9486cf 0x21ac08884b70292 0x21343bb879710c2) (w 0x151c15283670f7a 0x19a43ce43678906 0xd9c017877d10de 0x34943df436799ca)) (q (w 0x25d4533865f00ea 0x524017810d0b96 0x1ec441c874f0186 0x52642284b7054a) (w 0x21040a4817901c5 0xd9c3b7878f107a 0x16c40988547061a 0xd2c6728d27025e))) (q (q (w 0x38e01982910a7e 0x10a44ec81710f09 0x1d9c3f08a57126a 0x339429f80e30fb2) (w 0xcd2071c02f0696 0x2c5c22f84970bf2 0x52601984811652 0xc0447384dd18f5)) (q (w 0xb1423a8a6105fe 0xcc22d845f0a42 0x1f5465481ac8523 0x350440f881b096e) (w 0x1cd20d6cce51046 0xa32162c8631862 0x360c110434b896e 0xb1460681b10696)))) (q (q (q (w 0xc6c32a8659113a 0x33940b78171134a 0x24240bc82c486cf 0x304406186070eb2) (w 0xa940d8807908ba 0x21d43bc88630f32 0x1dd46b1879488bb 0x11840d8834a88c3)) (q (w 0x334432a86591106 0x1e42f7434b854a 0xd2c3be879d199a 0xd2e672836708ba) (w 0x210415281b103ed 0x33941a58845107a 0x5240978291035a 0x5c45fc41f781c6))) (q (q (w 0x10a40bc86268697 0x1e460888830caa 0x1d9c3f1834b0f0a 0x6b467281f70fb2) (w 0x38c0a4812f0522 0x6b60d8828c81c7 0x38e019846301c5 0x1ada0fbc02f07c9)) (q (w 0x1ebc202428d805e 0xd2e63d8d6c8523 0x176019805d01c5 0x3bc27b813b05c5) (w 0x4fc13881610d82 0xa9c62883ed0aba 0x160409789050b4a 0x17403184930292)))))) (q (q (q (q (q (w 0xcc231803301c6 0x1ffc2ea842a80bb 0x17541a4846a81c7 0x4be3f687f90ffe) (w 0xf340fb85c91ab1 0x175424480e30906 0x38e3f687f90ffe 0xbc29883cd0d35)) (q (w 0x4fc4558c86827f 0x1d1c159812f0ad6 0x1fe43ff85d506ee 0xbc07187fb0fda) (w 0x4fe0b880b4825f 0x2414071814b025d 0xcc3fa845f08b6 0x172071c1310fe2))) (q (q (w 0x186a071c0e30616 0x1bf46288d5905ca 0xbc47384e908ea 0x5e41598746825f) (w 0x220c32a80b50636 0x1e1c6ac811102aa 0x116c482812f027e 0x1fc43fa803308be)) (q (w 0x38c3b487ff0baa 0x118c017813100ba 0x2d602e830b0066 0x175c3c38d5912c5) (w 0x31443fd80bf01d6 0x185c2d2829b09b2 0xbc3fa8581120a 0xcc05a805d0262)))) (q (q (q (w 0xd5a02ec05d0616 0x2d602e8a730cb6 0x54a071cb05181d 0xbc0ab412f805e) (w 0x4fe01781548263 0x10e20a4c02f0875 0xbc21b414b805e 0x556017841482a7)) (q (w 0x10fa0abc02f0821 0xbc1d941f7805e 0xd26017897484e3 0x28c21abc02f12d9) (w 0xbc4514367805e 0xf960178a448767 0x295a202c02f0b95 0xbc4614411805e))) (q (q (w 0x10ae0178712882b 0x31ba21bc02f1491 0xbc5314439805e 0x10fe017860a8877) (w 0x1b2a22ec02f0de1 0xbc1334461805e 0x11ae0178bee84cf 0x2962136c02f04d9)) (q (w 0xbc6564471805e 0x11ee017870e88eb 0x3362244c02f1119 0xbc6694493805e) (w 0x14c60178d0289d3 0x15c210cc02f0431 0xbc6214535805e 0x157601789228ab3))))) (q (q (q (q (w 0x33822afc02f0ca1 0xbc69d4571805e 0x168601786828b2f 0x23722dac02f1a99) (w 0xbc6bb45c9805e 0x17be0178d7c8b97 0x35722f9c02f1ae9 0xbc2fd45f9805e)) (q (w 0x18060178a548bf7 0x1052017c02f1829 0xe8456a460b9a6a 0xd5a1d0c54114ea) (w 0x22ec097461b8362 0x277c0a480bf0d4a 0x2f9a312c371073e 0x279405a462790ae))) (q (q (w 0x189c2e8887a816b 0x18a615189ee8c4f 0xebc3c2463f8196 0x174441b43af9986) (w 0x1946186817a8c9b 0x1fa232dc5d10f3d 0x17443af465d8ba2 0x19a62e888688cc7)) (q (w 0x1cea335c5d110bd 0x1a0e2e8882500da 0x1a6e3b285851a95 0x16b42c281d91aa5) (w 0x16426c82130b4a 0x9c2356cce31a36 0x209233dc3390cf6 0x149454d46b58ba2)))) (q (q (q (w 0x197415e86628d6f 0x73a35cc0d7018a 0x17446c741cf8ba2 0x1a6c35282391176) (w 0x1abc3358483039e 0x14f42c18a78839f 0x28ac32e469b8b4a 0x1ae411882890d7a)) (q (w 0x16a42b284a10536 0x286c2c183fd08ee 0x2dc40bc80528d8f 0x140c63d81e5166e) (w 0x1e0c0e7850109fa 0x1b1c19a83a3073e 0x193435786b50672 0x19a4313866b181e))) (q (q (w 0x17c10440538cb6 0x8c414483bf0cba 0x16a42b283370536 0x277423485830d8e) (w 0x196c0298a75073e 0x136c25a8c0f0c9a 0x19ac34d84cf0cd2 0x27d42b240538c4e)) (q (w 0x73e2c183fd0b52 0x29d435a83390c51 0x32c0e78335073e 0x5bc18786630cba) (w 0x136c267866900a6 0x19ac313869b096a 0x8bc2a240538c9a 0x8262e88870839f))))))) (q (q (q (q (q (q (w 0x14e31386ad00a5 0x31e06384f11205 0xff435b8a6f18f5 0x11a43128a1b0b06) (w 0x31c32d8bff0222 0x244c34d84db1712 0x1abc02980330282 0x522063c6270cd6)) (q (w 0x24d44f185c909d6 0x196c30186050222 0xcdc02f81631b1e 0x1e0c1db83bd011e) (w 0x21c450d8335073e 0x133c25a80c70906 0x504489869b1282 0x19ac35780530066))) (q (q (w 0x31e2e885370c4e 0x5d426c834102c9 0x10620b2cc0f02ee 0x1dfa117c3b713ba) (w 0x2e240b285d1018e 0x19ac02986270066 0x14e48e81548067 0x76410985d10f9d)) (q (w 0xdba063cd1b00b2 0x31a013c027003a 0x13642d285ad0b0a 0x189c335803313ca) (w 0x31e49e85a48067 0xcc0b2c58119c6 0x24d40a541d98c4e 0x223c65f44eb8c06)))) (q (q (q (w 0xdc40a944f1825e 0x15163c184688a03 0x1e343eb861b1059 0x189e67987288c4b) (w 0x4c2314c06b0261 0x113c071469b80d2 0x9ce13982c281c7 0x4fa356c0591209)) (q (w 0x39c4b746c7910a 0x138662884e08d97 0x872366c10f027d 0x71c61346d7838e) (w 0x87c04a8045002e 0x18bc098813f0442 0x28f236cc2611176 0x2c8236dca9d0426))) (q (q (w 0x1b5c0db46df8396 0xc6c36c8318836f 0x24ac20a46d98cbe 0x1bc60f7843a8dd3) (w 0xa3237ac4771485 0x192c61f46f987a6 0x1bf6567879c8c97 0x7da381c47910dd)) (q (w 0x11e456547078d3a 0x1c2e0bc87348e13 0x1c3655e8a3f0eb2 0xcc2a3866b16a5) (w 0xa5a387c639045a 0xefc3318337018a 0x5c404781790cb6 0x13644f286af0066))))) (q (q (q (q (w 0x8b433586390e1e 0x5ec35c802a8e23 0xcd42018c0f0cb6 0x1abc19b8297073e) (w 0x136453a837113ca 0x19ac5aa864d0e1e 0x8b431c80330a8e 0x32c187865c8057)) (q (w 0xa5c015816f0cc6 0x27941b886af066e 0x151c3358b5514ea 0x193438784d90066) (w 0x722015c22d0c72 0x2d54242822916e2 0x8b401985470cd6 0xc2c3b441c98c72))) (q (q (w 0x2a5423a8c110cba 0x136c38881c88807 0xdc41cf8ad3072e 0xcc2a38b5514ea) (w 0x193438784d913ca 0x726116866b0c72 0x196a201c4030d5d 0x303c02f840302c6)) (q (w 0x18e438784d913ca 0x242201c22d0cd6 0xefc064802b0042 0x7242a083a50806) (w 0xf4c0a986a51176 0x29d4357837115a6 0x1c3c26c8c0f13ca 0xcc2a3866b16aa)))) (q (q (q (w 0x863268639045a 0x196a015c39f0725 0x32c06b866302de 0xe962e888008393) (w 0x19ac5aa84850155 0x18e411680330a8e 0x197453686628157 0x50c4e4815501f2)) (q (w 0x1a7c2ff85f10d26 0x4cc235840f0d4a 0xf4c2e889530efe 0x18e411680330d5e) (w 0x87c568815481f3 0x198c341865d0196 0x196c0b78171061e 0x19a419c85d11aca))) (q (q (w 0x1ad42a3866b16aa 0xcc32683d30042 0x1a5c45d8639045a 0xc2c32e81c902aa) (w 0x3e41d2850703ca 0xac05583350802 0x2d543348339090a 0x8435a85470cd6)) (q (w 0x193435783d31226 0x2ae31c822d0066 0xe9407c856b187d 0xdc434886e1188e) (w 0xf4c0e4829702aa 0x18e411680330d5e 0xe9409e80f88267 0x2ac099865d0616)))))) (q (q (q (q (q (w 0x19a419c84851226 0xcc2a3866b16aa 0x8435a8639045a 0x297c4f240ab8c9a) (w 0xcc2a3866b0156 0x303a055c639045a 0x151c33580ab14be 0x2ae31c822d0066)) (q (w 0x1abc1e987090411 0x14cc25a84d913ca 0x19a401086b50c9a 0xcc2a3866b16aa) (w 0x860558639045a 0x2ae01083fd1615 0x2d45c485d11205 0xcc2a38a5f16aa))) (q (q (w 0x8431c822d0cd6 0x136c36582b900b6 0x2d41178a3b16a6 0x40c055817b16aa) (w 0x10042d483fd083a 0x8452f866b181e 0x8b431c80330a8e 0x16c4f7865c80b7)) (q (w 0x10742d480bf0536 0x12d433483fd0802 0x2d4117833716a6 0x8452f866b16aa) (w 0x8b431c80330a8e 0x23c0cf898080b7 0xb0c0b780828157 0x8a2055c08f0156)))) (q (q (q (w 0x23c2d48595033e 0xaf4187817a81f3 0x23c07c80ab0267 0x151419a839f077a) (w 0x2e2460789e500b6 0x2d4c26d8b55016a 0x151c0108a5f0cd6 0x2ae11686390066)) (q (w 0x10740cf810316b5 0x1fc1fa817b0452 0xef404780ab0012 0x16c19a8545073e) (w 0x27945a980b509b6 0x8452f8c0f16aa 0x18e433580330a8e 0x2bb45534021845a))) (q (q (w 0x2e445ee89c30682 0x2e24226845f120a 0x2412019c0211962 0x338c22681651722) (w 0x19ba019c0330042 0xefc1db80510bae 0x106420f80a91712 0xcc6728ce308e6)) (q (w 0x17543ff40338042 0x156c17183dd00b7 0x4ec4df82110b8e 0x24ec0418b710452) (w 0xdc402f805102c6 0xedc1df8db109ba 0x2c3c4e885410a7a 0x12ac658890508c6))))) (q (q (q (q (w 0x1460108ce5089a 0x1d72055c5d510f1 0x2cc07b80bf020e 0xc4c0a181550536) (w 0x1a7c32f85ff0d26 0xbac08a846b0d4a 0x12ac23185d50efa 0x1134553836b066e)) (q (w 0x32c4010890508be 0x2ce165815119ca 0xf4c2ea876510f1 0x116c16581510166) (w 0x2a9c1a184830956 0x84482845f089a 0xd5a059cce51962 0x1f9c0348ccd01ae))) (q (q (w 0x1ce4186830b1276 0x16c2ea8033106a 0xd0c2df80330166 0x11340288521154e) (w 0x32c4010890508be 0x222c0fe405199ca 0xe5c53a40f78416 0x150c445852b09b2)) (q (w 0x21ca07cca3d0a82 0x1694028413b8bae 0x20c41e98840827b 0x5c57241438bae) (w 0x1a542538a9902aa 0x1b94373837b114e 0x218c23c855108c2 0x2034428884110d6)))) (q (q (q (w 0x50c2eb88310f82 0x252409d813d0ad6 0x3240c4835b0126 0xe5c19b8a6b14ea) (w 0x7942cc888b154e 0x14407b80f908be 0x2a9a00bc0210066 0x5c67180f98d12)) (q (w 0x5e028802108be 0x316c08385a311c1 0x7464980bd09be 0x5ec00280270046) (w 0x841df81630c76 0x5ea013c05119c6 0xc3c161413d97aa 0x6640fa813d02de))) (q (q (w 0x7ec1608650827b 0x16b42c7813d18b6 0x241401383690b4a 0x118c445805119c6) (w 0x5e00b802108b6 0x144013ccb117cd 0xda4482413d8042 0x117c02885ad154e)) (q (w 0x12120e4c1a10042 0x14a427f89051a3e 0x185c00b81a10392 0x351200bc02100a2) (w 0xbac32541c98bae 0x2b044824209822a 0x14400b81c9033a 0x1445f4813d0042)))))))) (q (q (q (q (q (w 0x2e8c11040178042 0x6c4142863d1212 0x169426a836910c6 0xae43ac87e30196) (w 0xa6c028858f057e 0x13c0198831002e 0x842eb845b08be 0x26b434b41c9827a)) (q (w 0x4ec431814302aa 0x252406583370686 0x7843f1875906de 0x351415d82c103be) (w 0x175c418804f0392 0x117c22d80510066 0x5c14d8021027a 0x5241b88ba68393))) (q (q (w 0x33fc5288603126a 0x1f8c161816f0f32 0x135409987791082 0x5c23180510b4a) (w 0x20c40e48199033e 0x117c2eb804f0066 0x78609e802108b6 0x1e6467f84eb14a1)) (q (w 0x21043f182c302de 0x4ec0a181330ef2 0x175c41881e10b02 0x5c0e4819f0332) (w 0x144019802108c6 0x11340104017827a 0x136c55885ae80a3 0x5e02880168267)))) (q (q (q (w 0x319a09ec5d510dd 0x17543ae41c98baa 0x13e2eb804e83c3 0x1fea116c5d50ef9) (w 0x175c3bc422f8bae 0xdae2eb88408577 0x1d621d2c5d70f31 0x175c41843dd8bae)) (q (w 0x2c3c04783be8807 0x2cc02d440f8a82 0x117c55383410b7e 0x32c4482840f0a42) (w 0x2ce010844d002e 0x20fc3f882a3196d 0xa5c3a7883d0fb2 0x7645678b611986))) (q (q (w 0x5c40bc81510166 0xdc41a18341066e 0x23c347800b077a 0x2a9c1b48543044e) (w 0x103c296845f0a42 0x5c6588905089a 0xa5c4a340b38042 0xebc2d284ab0156)) (q (w 0x2cc171830b0492 0x1a3c1b880550016 0x3dc113808f077a 0xcdc1a083690a86) (w 0x14842e285bf154e 0x5e40b8840f0a5a 0x113400b8cb1120a 0x131a005c02108be))))) (q (q (q (w 0x160430b8b7d049a 0x52c1e681430276 0x100c5138603126a 0xf741b58ce50042) (w 0x288426a8ba680ab 0xdc409d85811292 0x8bc19386ab0286 0xcc2018055018a)) (q (w 0x5c41ee83a50222 0x13c15d836b02f2 0x117c231800b19ca 0x5c010844d08b6) (w 0x1d7406587e68017 0x6840e440178baa 0x1f9a019c1a3033a 0x1754433404f8baa))) (q (q (w 0x2ce186805a80ab 0x218a07bc30d045d 0xc2c117419d8bae 0x175c40f41a38fc6) (w 0xbac0d141c98016 0x197c3178313058a 0x11dc0ce84a10d7a 0xa6c65184b509aa)) (w 0x241467286171292 0x214c0b8845b089a 0x8423182bb0bae 0x347))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073959),(5,1695873),(6,981883686357368922),(7,1053922586415644778),(11,9150404799263660498967),(16,2064513),(18,127008760782983),(19,16980582641),(21,119860593516682),(23,157235464626198),(24,9298280541963685626060),(25,16644874369),(28,128103306305670),(29,73450766964291902170104012),(36,1058472916629209118),(37,1121528813870399670),(38,8855279415932480438384),(39,136351656714294),(40,1794177),(41,1292580927314640918),(42,136354877939814),(44,136905372827849),(45,136351925149754),(46,133605294268622),(49,9335174031210683580598),(62,127007485730951),(64,76473450479738995181469900),(67,129207784546474),(68,1080990366620844071),(80,62126165377038),(82,9298240006262598221958),(85,136355683246194),(89,136350113210426),(90,1035953273050874056),(91,86871082917903),(92,8634058074443668545626),(96,129207314800799),(99,1139547611298930916),(100,1049465171377447046),(112,118210788794503),(113,1089998118719250589),(123,131952066699322),(124,76473192207308664249901260),(125,113260302041103),(126,7933045807684426907800),(127,70374046031894),(128,12617969311018801094687),(137,708163969013848120577982390350),(142,122407096840658888262115334),(144,122407096840672632358789126),(146,1825580289944514897476308764278790),(151,157232243359766),(152,157232243326990),(153,136905574195369),(157,133057014145138),(158,136355146375274),(159,157232243359758),(161,8855419057755753701459),(163,8855274911783164182555),(164,190221619118106),(165,190221619183642),(168,14362820694),(169,190221619183690),(170,1540278906820018198),(171,1540279456911474710),(172,1048632),(173,16309199026),(174,9150404802562128052254),(175,14429577351),(178,139104933011697),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,911232676960712175905661231149),(200,14905419600110310195234),(201,92918531571846),(202,117659959287894),(203,99515601338502),(206,131956831428710),(209,73451098942601843037560902),(210,117660227911766),(214,127248408208586823216980023),(219,6125540270296067348021251699720226),(224,1085494517279801526),(225,126455112851590),(228,16107184206),(230,9187577560622870315190),(231,72846488539921029275222168),(234,8892398125847945208020),(236,136905371951218),(240,136349643448344),(243,13356375013869389955087),(249,10994736881380184383498),(251,1558295504352788506),(252,991287),(253,102266125508746),(254,128654404575370),(260,35063091929836598069747741),(264,139104395698349),(268,576519580202524722),(277,1080950781651836958),(278,136349911883804),(279,131953878638650),(281,1035927979517337616),(284,1121528812594897041),(288,74962366987689005676085307),(289,11289920813158069854226),(290,11289920815357093109778),(297,837769598330101906),(298,1089971177462849682),(299,1103514962096447634),(305,1819518574713471015),(307,68723436568618),(308,118210789040295),(310,4722884455657577693222),(312,1504245711217672206),(313,1103483625746530456),(314,1135043461982617789),(326,70374851756058),(328,76473708761182573486997692),(330,576529479364337724),(335,134704335896755),(339,1049465171444646094),(346,8892168412026620747834),(349,131951865372700),(355,1121529914053157045),(360,1360120626530181134),(362,1414189110893436978),(375,767614100285683726121861111835),(382,2515266397298923014271456770277404),(387,136353267327054),(402,810742502202261534),(409,1139547611030405333),(414,12027664488512367419398),(415,12027736552154121953286),(420,70370824732686),(421,76473745663674068514472104),(426,117570471193471488694116358),(427,20892801482766),(435,1024029),(437,131956026122330),(444,2028466291749516073564784185065478),(446,12175256455500821782538),(447,12175328513094859710474),(448,12175328519691929477130),(451,3440768),(458,8634062630277010899082),(464,596757829582484924594896044208),(466,131951999590430),(471,963870386419859479),(472,8892294512816187121750),(473,563016481593032760),(477,113813011087375),(482,74962034594965971379281979),(483,8389558301),(485,33853612676368513775452176),(490,8892375605649576894662),(493,1139543212647915689),(494,131951596937240),(495,9298276039463032791218),(498,1288061931101593622),(505,8929210537655118545042),(507,921139219441970303187357696050),(509,87421375397912),(513,131955757686870),(514,3539072),(515,1094503917571063974),(516,1094503917638443174),(517,119861130453138),(518,9335169527061367193780),(519,1085497266461548689),(520,3408000),(521,1139539913509134509),(522,3506304),(525,968389381894381715),(529,9335137998015349203089),(530,576491540709556238),(532,1080977172481572918),(533,3473536),(536,1139544311555612853),(537,9335147005214604058805),(539,4280162592939940921418),(540,38690090862199362336251929),(541,576493191252230170),(542,1024059),(543,70370824765462),(546,9298276039463032750258),(555,125359024046237),(558,7708172398800220013494626989596701),(562,139103523373213),(563,74962034594965971379281951),(565,1558295504352665629),(566,3948013102772724645902),(567,4722636729085937795097),(568,70377133736044),(570,10552519480646496935950),(573,68727597850684),(574,194621209395299),(575,16242262243),(577,15705358563),(578,16242229475),(579,175930249535544),(580,576493741612089370),(585,10551803352778528759833),(597,136354072633434),(599,1044962122311188519),(606,2454431560583041301546289728946210),(608,307042983687456028022492430370),(609,576517380843585550),(610,13429788193594314154028),(612,13282160193960348811304),(613,1558304301049831450),(614,891425031574052344718489354278),(619,117570471175457090184601610),(624,8855486620552029077654),(625,76171477306278366437531848),(626,1117024664621220008),(628,28455182449),(629,157786026164250),(632,10552375365460568563734),(634,9150670554529273585864),(640,190229135450194),(642,1062978719843696715),(648,136905372393641),(650,1139547611097522349),(653,14905473674646081077292),(654,2515288693821595256373964144181282),(655,76473745650166568704188588),(663,9335137998565105500317),(664,563012083009732650),(665,1135039612953886948),(666,4722884455657577725994),(671,136353267761230),(674,9298244500520806252700),(678,1139547610560651492),(682,1878064824006098994),(684,8590278694),(685,134705611301043),(686,70375656841230),(687,576493739732811793),(691,1441220608355950647),(696,576491540709556241),(698,114859759901063630058651707),(699,487304290122605574901487157182466651111458),(700,102266997989527),(702,76473487400253688838308046),(703,1666466566462398514),(708,9298244509316563935374),(709,846779546229489707),(712,136903493353653),(713,626472622208523650349258932396),(714,1135041812513849524),(715,925756),(717,1121530463741853896),(720,4722884429816101527578),(723,1121530463808970936),(725,136904768422005),(730,86446830160559466014179434),(733,8855491084563197567006),(740,23091824771086),(741,86446239810705911780081742),(745,74962034874203994233364539),(748,14351864145614343323654),(749,120410415939723),(750,14499438098204019736582),(751,14647012050793696149510),(752,14315123789751604543522),(753,2312442300355490579888528234397714),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3449143),(758,3383424),(759,10552519480646496935958),(760,3547451),(761,10552519497144875606038),(762,3318025),(763,3481873),(764,62266542610603334072262678),(765,188030850195478),(766,3416349),(768,576510784042164246),(772,13208386729564038815782),(773,576510782163099662),(774,14794739135668052885538),(775,2434136757675242939008448914014232),(776,166033168457770),(777,4125806661722910743014263376384913609589063714),(778,9335016375533689962582),(779,139104933011640),(780,3186987),(781,463901000269479950),(782,3285347),(785,2066283055127776673814),(786,69521130654046724605263886),(787,963857191340261391),(788,1288072926217814033),(789,1048636),(791,3547439),(792,100616858067082),(795,3318087),(797,932353985121222790),(799,3837386685926659776537),(800,3547447),(801,963869287847886934),(803,3383611),(804,136351656960057),(807,1094498968963309715),(809,80273610948709),(815,3547457),(816,14942313105852063088706),(818,711649014735487006),(819,1035908187906162790),(823,1080944184179867760),(826,8590426168),(829,31435871780660140250316814),(830,3481935),(831,3514703),(835,576519582283087951),(837,117657475661848),(838,11437526324480443850790),(841,3449175),(842,3514711),(845,157232243326993),(846,2842911),(849,3514715),(851,1288077325875011610),(852,1058466323049701515),(854,1139547611097563364),(857,175930451402781),(859,132506923385005),(864,1139547611231781052),(867,176473696845838),(868,8486321992267675230262),(869,118211795673235),(870,1288061931101593614),(871,15089999657227509891106),(873,136902688170168),(875,166030081343529),(876,130870942790162726709878798),(877,136905372786861),(879,297137347494716231541116469282),(880,3416435),(881,3449203),(884,2351232),(888,576519580135342106),(890,8375303744657547714602),(891,3449209),(892,576523980329639962),(893,1121514518809747640),(894,9335137963375833579550),(895,1026919683100868776),(897,9150638968851158327395),(898,1441222253462618141),(899,1292583126337929242),(901,131951663906832),(902,5801363391716515372268497848737818),(906,38689869442725882091987023),(929,684627416971264024),(946,9003105606939157643476),(977,819754099772031030),(979,837749804301860922),(985,1139544310817661106),(986,76473708761179824573808840),(989,1116992773615460380),(991,282270278373146871828672757766),(993,9187577560622870315189),(995,11585118260681968443421),(997,1414162721943052317),(1015,8523364149786775699590),(1087,133605361377478),(1088,166029074620433),(1089,3383583),(1090,2629919),(1095,1288079525166702614),(1098,68727597850683),(1099,576527280542384184),(1100,118211393142919),(1101,1094503917638443206),(1102,3383599),(1104,13893189647),(1107,3481959),(1111,127008023109834),(1113,118211392684167),(1115,13892804747),(1116,129206509478030),(1117,3547423),(1118,118211392708743),(1119,927841589400092687),(1120,113812742398087),(1122,2482463),(1123,1080949679992578107),(1124,13892116495),(1125,1288079525166702606),(1126,166033436925966),(1128,1094477525801844870),(1129,282280554095039643588122443794),(1130,1396182408629731366),(1135,837771247731761298),(1137,576493741612023834),(1139,139104396075240),(1140,1139547611231568050),(1141,1612413468081176614),(1142,136905574195401),(1144,1135039612953886924),(1145,13893157003),(1148,3383643),(1149,3416379),(1150,2580767),(1153,1134987379708313724),(1154,16980410568),(1156,3481903),(1159,11585690271164783878194),(1161,138553096478876),(1164,576491542320398358),(1167,1035948325181448397),(1168,2547999),(1170,1117010367546572857),(1171,139103523528904),(1172,3416445),(1173,3514655),(1174,120410952876179),(1175,1139547611231699122),(1176,1094504467595583658),(1177,70372771020814),(1178,3416411),(1179,21475860539),(1180,76171292834334579537576138),(1181,136350046101534),(1182,1139547611097538788),(1183,139104932995256),(1185,127008023109774),(1186,118211393167502),(1187,136353804197974),(1188,139104933011688),(1189,2744607),(1190,9187528005075795230806),(1192,8486484121853924925523),(1193,138548934582331),(1195,1035930179346415677),(1196,1089973374874959933),(1197,1135035759427665981),(1202,8633787858466026315806),(1204,264949393987766173110248816646),(1208,16174620839),(1209,8486340030308973068315),(1212,3481969),(1214,127007485706375),(1219,1035947773277192231),(1222,113809588076679),(1223,113813010628679),(1224,2028404384168011861222355525255174),(1225,2028466290842674116885172300431366),(1226,175930450829353),(1227,9298275992726473170974),(1228,1360145915297710094),(1229,7933045807683017572498),(1230,1117021357562339383),(1231,70372771053582),(1234,136349642858551),(1237,1117021362931564587),(1239,1612345298024710199),(1242,129207784136843),(1243,129207314800782),(1244,1558295503815794719),(1245,175930451370039),(1247,1139543212648317098),(1248,13651108582383788974135),(1249,118211393175753),(1251,3481963),(1252,11585073225236054728730),(1253,3416427),(1254,127007486189710),(1256,132506990731465),(1257,1058466323049865370),(1260,12765628834200219279389),(1261,118211393167510),(1262,125358487199944),(1263,1026938926433665174),(1265,3449191),(1266,15302615240),(1267,9150670557827942875336),(1270,13872528070710125060121),(1271,3837386676579871416342),(1272,16712007797),(1273,13208332681419566997559),(1276,28521611278),(1285,1657391190910009447),(1288,1085494518957547689),(1290,136905372278929),(1291,1378133375638200343),(1292,133605361377430),(1293,16309305557),(1294,133605831172309),(1295,129207314800838),(1296,16712106153),(1297,819734300642762767),(1298,120410617782426),(1299,1288077324264357913),(1300,1094498968359362743),(1303,1558295504352436253),(1305,1099011915513651410),(1306,1139547610761617589),(1307,175930249510941),(1308,13356005721448725102666),(1310,136905372786864),(1313,3948044634570608992298),(1315,1040449725517127830),(1317,1139539913509298381),(1318,1099011914909311159),(1320,10551947485560401289245),(1321,1085494518957400233),(1325,118211594346675),(1327,1135044011537342665),(1328,8707921672962785788108),(1333,13893189767),(1334,136905573720217),(1336,133605831123122),(1337,1035946125889749192),(1339,2914918868503522131982),(1341,13208413754460270772294),(1342,136904701657257),(1344,12618090908207934595091),(1345,1121529913046130869),(1346,175930250043445),(1347,1040455772629557383),(1349,136905574195431),(1350,139104932995241),(1351,129758144356491),(1352,11585037213481465954335),(1353,118211393167499),(1354,1288077325875011598),(1356,7302553858654636807934968194465862),(1358,136905372827879),(1360,29922832695026112912244742),(1361,175929444196377),(1363,1053962173465329862),(1364,11143175551487534530598),(1372,136905372795049),(1377,7017998479299016757760075512365062),(1379,36574249204354882658869273),(1383,9335174030106943537182),(1387,157788509012024),(1388,70377133735996),(1390,68727597850653),(1391,1135039063265132746),(1392,1121529913046163637),(1393,9298240006267967471818),(1395,1139544862318485692),(1401,13208337187768711700559),(1402,255045873673483131460744527882),(1403,118211594018951),(1404,129758144512205),(1405,118211594150041),(1406,1288108114348269599),(1408,14429085767),(1409,1089990971021230278),(1410,1089998118048161993),(1411,1085494518957547718),(1413,14430126239),(1415,132506990485703),(1416,133605092925590),(1417,623996742166823858302160109778),(1418,1094504467595583690),(1419,1139544311555875029),(1420,1139544311555596466),(1421,1288079525166702609),(1422,1085496717980950733),(1427,127008761258150),(1428,8966180598543021719758),(1431,1139544311555645621),(1434,21475827737),(1435,136905506611381),(1436,1135039612953878729),(1437,14429085719),(1438,932353985121329286),(1439,76473487400253688167121097),(1441,1044962122311057576),(1442,16712106041),(1443,1121529913650512103),(1444,132506923630797),(1446,1085496717980852429),(1447,12765664862997775114269),(1448,1121523315976560841),(1450,9298280542513911357668),(1451,120409006506042),(1454,13208337187767973437495),(1455,122407096840658888262115343),(1456,1139547610493149365),(1457,132506721919145),(1458,1612416766616059942),(1459,13208990287230585585702),(1460,1121523866068074678),(1462,1139547611097555113),(1463,136351656902713),(1466,129758144053347),(1467,9335142499415752392919),(1468,539769060099315557196938428422),(1470,1121529911972421813),(1471,1139544862318100653),(1472,129206509478086),(1474,76473229087284912872612040),(1475,1058470170803519626),(1476,14430101639),(1478,1121523866068074649),(1479,9298240006267967594703),(1480,1089990971021189321),(1481,1058470171944542394),(1482,129207784562827),(1483,127007486197961),(1486,13208413748962376736809),(1487,9150666051479267508390),(1488,1612398074985767010),(1489,13893156879),(1493,133605092679827),(1494,1121529913046376658),(1495,1121529913046393045),(1496,1094495119531794579),(1497,1135039612953886923),(1500,133605092409491),(1501,1121529914053189863),(1505,113812742193227),(1506,139104396075184),(1509,1044962121035997319),(1511,136904701190297),(1512,136905573720243),(1515,932356187030143111),(1516,113812943519879),(1518,1094492920844198035),(1520,118211594543305),(1521,1094495120404373705),(1522,139104932962536),(1523,139104932995300),(1524,139104932528309),(1525,134705476894920),(1526,1139547610493157557),(1529,116009685147786),(1530,118211392749703),(1531,2150183023526277184971203076702218),(1536,711652309847171095),(1537,1094503917571096746),(1538,1085496717980688557),(1541,8043600130098720235574),(1543,15302459549),(1544,1288079523287638030),(1545,8523422699330979070151),(1547,118210788909194),(1551,98416425255046),(1552,8966135548799832473746),(1553,1094498968963571890),(1554,73450582456316567458594962),(1556,576490991423528982),(1557,1040455772025569414),(1558,175930450862109),(1561,1040455773166624934),(1563,8523413693780991590534),(1564,1058470171944542378),(1565,9298276032309361516649),(1568,11031603344631304355874),(1570,11437499272096421175334),(1573,1062978719843827884),(1575,1876080),(1577,1288077327485624345),(1578,9335147008513407770810),(1580,1630362445917470779),(1581,1026919682631098536),(1582,1121528813870399654),(1584,9298240006267967209642),(1586,9150639029324163661929),(1587,1116991675178483832),(1588,9298249001915302977622),(1589,129207314800775),(1590,1026919682966642856),(1592,13651113095330339184727),(1593,9335169527061702738093),(1597,124806650757288),(1598,8043618171433854951451),(1599,1135041812513841332),(1601,9150404784419448447030),(1604,1099011914909573335),(1605,133605361377415),(1606,120410617364555),(1607,132506654736553),(1608,8486430102296889712670),(1618,1139539912234213546),(1619,927840490828922958),(1620,1035941176207327271),(1621,981870484633411611),(1624,1974501),(1625,1139547611231748280),(1626,8892357563211104788625),(1628,963853886832238615),(1629,711654509138894875),(1632,7896044219949998620695),(1633,963870386016215063),(1634,8486186851288941322263),(1636,481935191867383825),(1637,1035926881885814886),(1638,1117019163639873575),(1640,21475762232),(1642,11437373169657520111647),(1643,50180385245267462592221979176201240582),(1646,1441222253529718809),(1647,11437247068317056942099),(1649,2040037),(1650,16644964481),(1653,118211594313875),(1654,21475827767),(1655,208915598770236),(1656,1116992772810154000),(1659,1914089222441812010),(1660,8560329705972183736487),(1661,126457193234599),(1662,1950089428668399654),(1663,8855419025868774957083),(1666,1085497266461548686),(1667,238052656504888),(1668,1121523862443753616),(1669,1085496716705767594),(1671,1139543212379898032),(1672,8966135553199758000274),(1673,14942159955973921456143),(1680,166030215585830),(1681,950361788171845811),(1684,157788307652637),(1688,136905372786872),(1689,8043744286519219970071),(1691,1103507265045233832),(1694,136905506594969),(1696,1117005969499996217),(1697,810742502202245148),(1698,1080962878159519856),(1699,1049464069583937707),(1700,13208386729564038815799),(1705,73450656238788712510881960),(1706,1080992565912535083),(1707,86447494243346119557873678),(1711,139104932520117),(1712,1094503917571096749),(1715,9298240005716868702286),(1719,9335137998015013798060),(1720,9298140900131283918875),(1721,113812742217867),(1724,127008023109782),(1725,1135035761441079339),(1729,1117005966950203407),(1730,1067478468093370536),(1731,139102919393461),(1734,86446239720617425618026527),(1735,86447494243330726261031036),(1736,157787099717646),(1737,8486484144393913065499),(1740,981871590654828571),(1743,129206508986507),(1747,1139547059864403996),(1748,203417369329699),(1749,175930451370025),(1750,76473708765689471985008826),(1751,74962367019223544285446278),(1752,74962293200719308108980422),(1755,1085497266461556937),(1756,1089995919091949766),(1759,120410416455815),(1760,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d4187863f0fc5 0x2982113c19d0bae 0x2c010845f089a 0x89c2d285bf090a) (w 0x100c0b783dd0346 0x10da126c02119ca 0x21ac14bc37708f2 0x89c2d2856b049a)) (q (w 0x100c1b58ce5033a 0x50c2eb816f07ba 0x8422681a30276 0x8bc10487e2844f) (w 0x16942b5830d061e 0x68c09d822709aa 0xaec226836b19ca 0x84482840308c6))) (q (q (w 0xda0d1c5d710a6 0xdbc25881df003e 0xce40ce84d50b5a 0x5c40b781a3066e) (w 0x214c010890519ca 0x2a6200fc4030bae 0x1584361819d08ee 0x198419d85811466)) (q (w 0xf3c1bc83730276 0x52443583cd0286 0x24d44f189d90296 0x33fc38686030c0a) (w 0x1664201801f074a 0x214440687c119ca 0x175c429890506b6 0x118c15d844d06d6)))) (q (q (q (w 0xdcc1e5401f8042 0x180c04289350292 0x2fc081812f02f6 0x20341e683d1083a) (w 0x4ec1b5835b10a2 0x116c58183690b5a 0x7c482800b00ba 0xe9467f8ce510a6)) (q (w 0x8423185d7089a 0x11e4530886a810b 0x52c34f86e30aa2 0x117c1d28cff010a) (w 0x67409d846306d6 0x16fc2b58b05090a 0x17458183690b4a 0x241422d844d0016))) (q (q (w 0x339400f85d710a6 0x79428240858042 0x21ac036821f04e2 0x19f4371855108f2) (w 0x1a94350869f0c5e 0x11ac07b41438e6a 0x118c15d836b0286 0x2c14242819d0276)) (q (w 0x16942df856b066e 0x2c02e8b0306d2 0x7c482845b089a 0x214c042817119ca) (w 0x2c2a07bc0210bae 0x7c04280f7079a 0x2162df81ce803f 0x169207bc30d02a1))))) (q (q (q (q (w 0x251a09dca8b054e 0x168c04241439616 0x216010858f127e 0x3ac57d800b0276) (w 0xf4c0a180f7083a 0x27ba09dc3cd003e 0x12d40278b6f002e 0x840b788e7061e)) (q (w 0x9c42ea8d828287 0x5c141863d0cfa 0x16c514804f16de 0x15a41bb8231078a) (w 0x118c0a18483027a 0x15419c816f02e2 0x1744a3890513a2 0x10bc019801f0042))) (q (q (w 0x4ec0ec80ab0016 0x2ca0a1c01f079a 0x50c2318521078a 0x7c09d81d90042) (w 0x8422684aa8167 0x169418780848277 0x338c0b7890509b2 0x7c059813b0042)) (q (w 0x2ce24b893c810b 0x2f920a1c03f0bb1 0x14f4010801f0166 0x125448240b3803e) (w 0x8400f80b309b2 0x84426e82288167 0x14242e3853d0a82 0x5c400f847909da)))) (q (q (q (w 0x54c35089c70042 0x12ba0cec08506ee 0x5c0aa8285066e 0x251c187804f16de) (w 0x67402a84d1160a 0x1a9434f86410d26 0x4f423f837702a6 0x2140058905167e)) (q (w 0x8400f803302de 0x13e05984ab0a8e 0x121404082970279 0x117c042800b0936) (w 0x12ac010801f0a8e 0x676027856b0166 0x68e2df89d11209 0x2cc019819d00aa))) (q (q (w 0x13e0278021003e 0x2cc027842f0275 0x12ac37a8764809f 0x840d1844d08b6) (w 0x16c0f78033010a 0x7c02780ab061a 0x2864120413b8166 0x16c62a813d0276)) (q (w 0x7c005830d02c2 0x2cc02780ab0042 0x118c22685d28277 0x2cc02d80210166) (w 0xc3c00b405b861a 0x128435d869502aa 0x17423b89470672 0x113422f84b50102)))))) (q (q (q (q (q (w 0x4ec02a805b11ce 0x214005804f0156 0x8400f80b302de 0x13e226857c802f) (w 0x119a02dc1110ef9 0x2414255805d167e 0x24ec005844d08c6 0x8400f8033002e)) (q (w 0x7840ba822c810b 0x2ae0988c11018a 0x12d423b8af300a9 0x13c47380811652) (w 0x278c22f800b0a42 0x113425580ab0c0a 0x7c0198085128e 0xce00b893b0042))) (q (q (w 0xcc09e89d90459 0x12ac0558603126a 0x5c49d844d08c6 0x1e404289470042) (w 0x162019c0171276 0x1bf4482804f8a5a 0x7c01080790f26 0x1560198599002e)) (q (w 0x252453e8b6d08fd 0x2a34019408589b6 0xca055c021003e 0x7c010852d00b2) (w 0x840d089048167 0x239c42740b38166 0x16419a413b892a 0x4ee22f845b0276)))) (q (q (q (w 0x125c2df88ed0669 0x116c22f813b027b 0x4f6295813c8277 0xcc09e845b0041) (w 0x154209ec021003e 0x12d433c86e113e2 0x11e419c867b04e2 0x232a0cec3d306ee)) (q (w 0x1fda0d1c11f0e0e 0x11b20e7cccb146a 0x4ec54e81cf023e 0x2ac0598017159e) (w 0x7c019813d00aa 0x2c0453b41cf8042 0xb2c08f81a302a2 0x4ec0e7819d06ee))) (q (q (w 0x7640598017159e 0x840198055003e 0x350c51a8768833b 0x674236811108c6) (w 0x2cc567813b027a 0x2ac02a80170042 0x31a00bc01f0066 0x5c41d80330b1e)) (q (w 0x156010801f00a2 0x34296883b0d59 0x7c01980ab00aa 0x3602880170042) (w 0xc1c010881917cd 0x2e00681c90016 0x29aa006c069027d 0xf4c0a54017873e))))) (q (q (q (q (w 0x861e98154803f 0xce2f784f10fe1 0x13f402b844d0055 0x30a2015c9bf0a42) (w 0x3140ab40518186 0x1a540aa4055884e 0x2ae2aa841080af 0x32cc608892515ad)) (q (w 0xb940a0800b0612 0x31e1b881488167 0x4ee3c68627027d 0x4f60a8830d0f19) (w 0x24ac0cec00b0829 0x19520e4c12f0347 0x2c18d41cf8bda 0x77e442812e83b3))) (q (q (w 0x78626b82a10bc1 0x65a104c6d90809 0x12a42d24227815a 0x8be0b9874c845b) (w 0x16b2120c29b0b59 0x10aa126c5a504e6 0xbcc0f04273938e 0x165c21f815905ee)) (q (w 0x1d340b9876d0222 0xa5e186862683c3 0xc343c680510d15 0x6c40d2800b052e) (w 0x43426b40518fae 0x1eb43c68625027e 0x178418687d7100a 0x24ac0b9876d05ee)))) (q (q (q (w 0xa8414e862d0e9a 0x28411089330546 0x1eb441481a50016 0x1443eb81b10936) (w 0x64414e80a08577 0x2c499899505ee 0x227432a87ad1052 0x1eb408685e50442)) (q (w 0x24ac09d8095100a 0x34c0d882210c5a 0x126c15d80510c4a 0x1db2050c78d0fae) (w 0x18941d780a102ea 0x69418680510936 0x1db4151822e80a3 0x1f5c1b381590143))) (q (q (w 0x304a09dc00b021b 0x8be1de83bf0706 0x20a40ac82a303c1 0x1e343eb88050f5a) (w 0x8ba0f0c00b032a 0x204c0f0882708a2 0x20ac02f807900de 0x6543c68051105a)) (q (w 0x1092028c13b106e 0x1f5c3a683af0546 0x144104413b8f1a 0x1e3440287ad1052) (w 0x822028c00b032a 0x1e3441480510c4e 0x2c3d68805032a 0x6562eb815880a3))))))) (q (q (q (q (q (q (w 0x147a0f0c111087d 0x249444b4209833e 0x9e426642bb8b32 0xc1e25a8896858b) (w 0xc2629e8835124a 0xc22183c3070a79 0x15ac00586430b1e 0x14441885210b8e)) (q (w 0xc4e0d2864305fe 0x562193c1f90fad 0xc9c41a8d310536 0x2c24280511062) (w 0xc6c17d80a08677 0xc4a050c7d70632 0x2f1447381f503ba 0x14441881a5137e))) (q (q (w 0x31a415d41dd8676 0x1b436c813c8627 0x20a409ec10d0e52 0x77441b88050f5a) (w 0x16ba0eec813080a 0xc6e2c78a350a76 0x69c416894d0959 0x1ca403682210aba)) (q (w 0x20d414d831b0762 0x18bc41881f902b2 0x1524276431b880a 0x361c41383770d0e) (w 0x134441a86430576 0x3524416894d191e 0x150425a85090a5a 0x1f5c0d2831b0a86)))) (q (q (q (w 0xcec41980511062 0x10ac4e388a7105e 0x20da0eec81303ba 0x204c20281dd027a) (w 0x4f640287ad1052 0x8a40cd85950265 0x1f5c0fc810d106a 0x20c42a1853d0426)) (q (w 0x23c4197883700a2 0x4ce27380511062 0x4cc0fc80271069 0x4ce02888310fae) (w 0x2e34313827d0c49 0x1d3430c80f71552 0xbd415182a10bc2 0x18ac0ac810d05f2))) (q (q (w 0xb2c3eb87ad1052 0x239c41b833b034a 0x101431780511062 0x20d207bc133105e) (w 0x3de3eb80f703f2 0x15ac63486150b8d 0x20ac687410d860e 0x2494086853b0626)) (q (w 0x20d426984b5034a 0x14441880f7099e 0x1f5c5d1855c821b 0x10ac45384a5066e) (w 0x6c407b84b5027a 0x2c086882d0fae 0x15ac2e0830681ef 0x249426d8cb2821b))))) (q (q (q (q (w 0x3dc02888310536 0x1b042b583088267 0x20c4180852d16fe 0x69400580f700a2) (w 0x16044928158827b 0xfc20eec00b01ee 0x84e1fe8443015a 0x7f4004844d07e1)) (q (w 0x15941fe821305c6 0x171c29080f7027a 0x14441881a503ba 0x7f6005815883bb) (w 0x77412486430266 0x77609e80f7034a 0x41a114c4db1291 0x209c1f783e7017a))) (q (q (w 0x15c4059813b017e 0xec40ed87290c4e 0x20c42b28b630a86 0xc343c680f700a2) (w 0x4cc181876d05b6 0x4f40d282ff0c86 0x20b2059c1dd0016 0x2cc25a84d3035a)) (q (w 0x19641148835021a 0xbfc3218133062e 0x2c09e81dd05ca 0x3dc02888310fae) (w 0x187431940b3834a 0x128c04b824508fa 0x15ec0d88281050a 0x1bdc2f589e30b3a)))) (q (q (q (w 0x3de1938834817b 0x1f5c05082970ab9 0x69405988370016 0x17b432a8051129a) (w 0x20d2028c0f70016 0x1f5c0fc81590482 0x1012028c00b00a2 0xe7c1db40a199fa)) (q (w 0x440f589908167 0x10fc09f82d70082 0x104447d84151256 0x43632a8b3481ef) (w 0xbac099c00b0c55 0x7408280368277 0x12c41df81d3011a 0x13541a185ad06de))) (q (q (w 0x39c076866e803b 0x2360058410806f 0x1ffa073c27309e5 0x26e43b440ed854a) (w 0x1fea082c7610ede 0x10ea09ec841023e 0x23f43e341a58476 0x74e2e78414835b)) (q (w 0x6c40edc00b0ab1 0x35bc1058bc483bb 0x118c43d41eb937e 0x18ac3fe895905da) (w 0xb9c0c8420b8016 0x90637488ca8453 0xc62122c6e9027d 0xf6c5e242738d8e)))))) (q (q (q (q (q (w 0x28e0518106852f 0x41e15180c30849 0x2fb215dc07904e1 0xa8c14242db857e) (w 0x8619c80208607 0x1dd439882fb0abd 0xfd2184c00b10d2 0xaea189c5a907fe)) (q (w 0x1e5218dc02f1296 0x364409f432780f2 0xd8c36f433b823e 0xae42c285a686c7) (w 0xdae34983868573 0x23020d6c1ad07c9 0x3ea0e1c1c319f6 0x23ca1b7c05f136e))) (q (q (w 0x125c6c24373869a 0xe966b9863a86f3 0x15820dcc1b90385 0x175c18c41c38b02) (w 0xf162eb86b28763 0x14ca1e5c5d51b55 0x32c44f343cf9962 0xf6e19484f487a3)) (q (w 0xe9214ac5cf0529 0x175418343a58006 0xc660058318860f 0xf7609888830caa) (w 0x9ca198c33107b5 0xfc54a427380d2 0xcdc0aa4125824a 0xbfc63d43db877e)))) (q (q (q (w 0xa943c243f58602 0x30dc012894287ff 0x104602f89428807 0x1592213c06d0e69) (w 0x1a7409f443b8af2 0x351c29e414b8296 0x110e04385230a82 0x11863a382b30ffd)) (q (w 0x1e2c40a811f0fd9 0x11d463e813e88cf 0xfb4128856888d7 0x11b61ff879c87db) (w 0x21d2076c0ed0fa1 0x282239c7e3054a 0x2863aa87450362 0x11d63cc8079103d))) (q (q (w 0x2002058c0db0161 0x125e4a9876905f6 0xe3c1f88bf30145 0xde428340a38716) (w 0x745f544a989fa 0x12ae2678b491516 0x12be25485850f85 0x12c639f82b30f39)) (q (w 0x10e2263c00b0ce9 0x15ac56c443987a6 0xd9c3cf44dd8016 0x1e4c6078761120a) (w 0x1f844dd886e89bf 0x13d6152830689e3 0x13f60888cbb0ed1 0x141623187731209))))) (q (q (q (q (w 0x13f665584fd0fe1 0x2882275c4eb025d 0xbac3b5451f8b02 0x14ee0f788e28a67) (w 0x1b621a5c51f0695 0x214440685498016 0x27b43a745558f82 0x15660058827108a)) (q (w 0x15c65c487ef115d 0x17822bcc54714bd 0x15f614e82a11a42 0x16160f680710985) (w 0x13b22cac0d119bd 0x128a2d1c399073a 0x2c9a0e3c1cb038e 0x169e2408347182e))) (q (q (w 0x1fda0e0c3470381 0x1f822e0c7f908f2 0x7bc30845c58d92 0x174600584048b9f) (w 0x4fa2e9c67f04e1 0x2c1b545d58346 0x148457c808086d7 0x1e540b887308103)) (q (w 0x1e522f7c07900da 0x5e40b88755020e 0x175c2f783c30e62 0x14454a8794820f) (w 0x287c02f83410182 0x1f7c083881b136e 0x4fc1858972820f 0x218444181070baf)))) (q (q (q (w 0xbec1e282950caa 0x17fe3ca877510d2 0x150c292808f1a11 0xc426c8059136e) (w 0x218a2ffc5ff10c6 0x26dc4308589052a 0x58c2ff461590d2 0x2794224861500be)) (q (w 0x21a417d884b0896 0x17fe2278775089a 0x1cc40b885d70f29 0x218444183c3020e) (w 0xbec1e282950caa 0x11342f7877510d2 0x27942ff881b089e 0x142402c41079096))) (q (q (w 0xc5c32b89290b7a 0x16b42d2829b0ad6 0xbec083886309b2 0x113c4f288690eea) (w 0x41e005884b089a 0x7da14ac4b51741 0x1a436c4317823e 0x203c3cd87370b7b)) (q (w 0x21a417d87748baf 0x215463888288bdf 0x17fe248848b1072 0x185639a80690f31) (w 0x101230ec0231319 0x99c43b46258b7a 0x4f451387588c4f 0x2f442b2413d8f32)))))))) (q (q (q (q (q (q (q (w 0x36fc19a83e70b06 0x36e45e5849509aa 0x2a9a316ca8706a2 0xd440df8407002e) (w 0x29b40bd40178c5a 0x1f419a8c0f0802 0x5c23f830f1702 0x2f2c54384d5092a)) (q (w 0x6e414c401786a2 0x37e15e80df002e 0x29ac0ba839f08d1 0xa7c12b81c3175a) (w 0xaf42d480df0ab6 0x17ca00bc017000a 0x10fc49584fd02ee 0x289a06fc00b033a))) (q (q (w 0x6e63af879f1ae2 0x29ac1b884630209 0x10f40dc862b05d6 0x2c0ce892b0d46) (w 0x1e1a12bc01702a2 0x5c12b8cc101be 0x125a00bcdc1061e 0x73c2278319089a)) (q (w 0xc2c00b80df8016 0xdb40f184e4802f 0x30ac20b8c20839f 0x1c63d8c5c83c7) (w 0xa7e67c84ac84af 0x15c21b6c94300a1 0x125602e834d869a 0x160c20e843b0b51)))) (q (q (q (w 0x12b619a843b87c6 0x342c1c286b703f5 0x17ce26d8ab88ab7 0x54a116c22d0831) (w 0x91c688462d8d46 0xd244e381e6848f 0xc2c10541e78856 0xabc0ac420b8fca)) (q (w 0x7f4151820a82b3 0x2c2f6420b8eb6 0x175a319c655055f 0x21543e2817902de) (w 0x2c202820b0016 0xd601a808a8417 0x46421f809903ed 0x1472045c4150d46))) (q (q (w 0xb3c48c439d873a 0x1476005843f0cea 0x14ae194852b07a1 0x1c62092c125025d) (w 0x2dbc05045d782ee 0x82c52685630462 0x1d742e6856b0ada 0x189439f40a18906)) (q (w 0x1d443a4874102d6 0xbec39e81770e32 0x2842f687010b72 0x2863af875d0b9a) (w 0x97406984bf19ad 0xa142ce85b9012e 0x1904379870111aa 0x1d0420285ed0c5e))))) (q (q (q (q (w 0x6c42e687510e92 0x1d7c1868b6f0e7e 0x17b63ae830b0e8a 0x25c2f182f90c55) (w 0x2f446a8285097e 0x2dbc20283870c82 0x6c42f6856d0af6 0x1d7c2e687510e82)) (q (w 0x1d1427382cb0eba 0x2863aa80a10616 0x2f65ee8a930e85 0xbb43ae85cd0c55) (w 0x28605087470ebe 0xba25fc1610e7d 0x286405f874b1a52 0x12fc02e844f0e7a))) (q (q (w 0x16b402e829b1432 0x1d4c05a84d914be 0x297a25fc0a10ebe 0x1fc0bd457b817a) (w 0x28dc08881de8b9b 0xa6c05f81610e7e 0xff4200841d0b52 0x20c2ae83fa83bf)) (q (w 0xef402f808f0b9a 0x77c19a8545073e 0x2794607874f0e7a 0x12fc5c4800b0af6) (w 0x1d7c3a987550142 0x28643f8494811f 0x2c0c4f284d107a9 0x28620c83fd0142)))) (q (q (q (w 0x82c5aa8add0eb9 0x303c4f2873d092a 0x1d7c3a980a1068e 0x113424a408f811e) (w 0x1745c480bc8143 0x1d4c0478905089a 0x1cfc00581e0817b 0x1cf43a780bf02c2)) (q (w 0x586047844d08c6 0x80c12f856f0979 0x13b42ab875d0b46 0x271c37185a50942) (w 0x1a8434f856b114e 0xf340a984371486 0x11e41bb8161083a 0xda43a58b3f0eae))) (q (q (w 0x1d045818b91066e 0x24143aa820b0e92 0x23c3a9844d0e9e 0x54e047845b017a) (w 0x2dda0b0c44d011d 0x5840a9808f0ea6 0x4ec39e408f817a 0x1d1c21e875f08c6)) (q (w 0x25220a9c30d017b 0x112401d41618a9a 0x1d6201dc37300ba 0x15d20efc08f0b2e) (w 0x14045eb41e185da 0xf340e9815f0d46 0x276c185841901de 0x1d3c02e834117ba)))))) (q (q (q (q (q (w 0x1d643a9844f181e 0x1d7c05e8153011e 0x1d7c0ef82fb0e7a 0x64408e8ac282bf) (w 0x1e411081ab0366 0x74c20286a30c5e 0x38c5c887550e96 0x1d3c1ad815f0416)) (q (w 0xbd439e844f181e 0x1d7c0ef82fb05f2 0x1d4c3a887490e82 0x1cfc005808f0eb2) (w 0x1a8c561408f82a6 0x182c20a843f0022 0x1d041058b910e96 0x24141ad800b0ea2))) (q (q (w 0x11343a781110ea6 0x118c39e81530e7e 0x226407740e3811e 0xd045ee89db0616) (w 0x241422680e300ba 0x2f40a98753011e 0x2f649a808c811f 0x101c10540e38996)) (q (w 0x18e031820a82a7 0x1f8a0afcc230415 0x3e20e9c7590196 0x30c04740f9889a) (w 0x34da0efc3af011f 0xcdc5e1425f8932 0x162427183bc86e7 0xe7e088862286ef)))) (q (q (q (w 0x153c1eac5690415 0x129a1fdc3cd08ee 0x2314006440586e6 0x10563718612880f) (w 0x82a21bcb290415 0x23c65c443f91d2 0x12865dc820a8933 0x18aa07cc45f01f1)) (q (w 0x12f600587fb118e 0xb1e36d82c704ad 0x91600580790489 0x12fe412843d0fd9) (w 0x21aa18ac00b0629 0x145c23844cb98ca 0x109c40f44e38016 0x13b6498820a884f))) (q (q (w 0x82a1f4c3e90415 0x92c10542498492 0x14062b1820a8497 0x82a28bc5610415) (w 0x120410545458aca 0x1536468820a8903 0x95223fc54708fd 0x160410542558a8e)) (q (w 0x15862c3820a8a9f 0x16722b1c00b0b3d 0xf8c10545658016 0xf9e1f3820a87c7) (w 0x14e21f7c3ef0415 0x2c2db45398016 0x15be00585b88ad3 0x82a2bac5830415))))) (q (q (q (q (w 0x93c105425184a2 0xd260058348849f 0x1212212c00b0849 0x287410544858a8e) (w 0x160600589188af7 0x82a2c1cb130415 0x226c1054587962e 0xe1e00583868b3b)) (q (w 0x82a215c00b0855 0x29c4105459f9436 0x1176005845c8b47 0x2d522dbcbaf0415) (w 0x2eec10545b98a8e 0x17b658a820a8b9b 0x82a305c5471609 0x2d1c105462390fe))) (q (q (w 0x18e63b2820a8c57 0x82a31ecbab0415 0x2ec4105463f966e 0x192e00587148c87) (w 0x2e42326cbe30415 0x2c4cf46518a8e 0x196e612820a8cb3 0x30a20e6c1cd0415)) (q (w 0x24e4105465d8016 0x19a6570820a8cc7 0x9b2335c00b1859 0xf7c105426d8016) (w 0x19d6497820a87bf 0x82a222c4450415 0x322410546799916 0x1a0e2a38c728cf7)))) (q (q (q (w 0x82a343c6c10415 0x151c20646899632 0x164e2a38592881b 0x82a238c00b08e1) (w 0x3084105468b96fa 0x122600584888d1f 0x82a348c00b19b9 0x2cbc10546979432)) (q (w 0x86600582188d3b 0x82a30bc6170415 0x10c410544338866 0x1a7e541820a8863) (w 0x63a350cd110415 0x300c105418f8016 0x14d600585348d4b 0x15720aec00b02b9))) (q (q (w 0x2c07f455d8016 0x1aae00588e281ff 0x157a356c00b1329 0x2c499455f8016) (w 0x1ace6b0820a8d5f 0x17e22d0c00b0b41 0x193c10545f98016 0x1ad63d9820a8c9f)) (q (w 0x180235cc5471b59 0x36bc10546018016 0x11be005846e8d7b 0x130a02ec05d0415) (w 0x2c14644c38016 0x1b0600586f8851b 0x82a363cd530415 0x252410541c38386))))))) (q (q (q (q (q (q (w 0x5960b2820a8d93 0x1c1236cc54718fd 0x2c0d246df8016 0x3de00580f6834b) (w 0x39a204c4090415 0xae410540e78016 0xc4e2a383128573 0x9ca055c00b0155)) (q (w 0x2eb410542738016 0xfce2a383f28dcb 0x1bc21a5c34b0415 0x2c12046e78016) (w 0x147e28f820a8483 0x82a21cc00b0871 0x2c27843ed87da 0x12be257820a89e3))) (q (q (w 0x82a2c2c00b0b09 0x2c0ac4495892a 0x1896005862482b3 0x82a2d3c5a70415) (w 0x2c29d4247848e 0x151e2a385fe8a77 0x82a0f1c1e30415 0x2c44105443b8876)) (q (w 0x16f600585bc8bff 0x22a0f3c00b03cd 0x56c105408b8016 0x286050820a82b7) (w 0x82a01dc03b0415 0x2c0f0416182c2 0x786256820a8017 0x82a163c2c70415)))) (q (q (q (w 0x231c3fd420b9a7a 0x1ba62b68564895b 0x7f2378c2a3098d 0x11e467b46f596de) (w 0x120c34f46f98856 0x259462c42b98572 0x2aa34fc7950f2e 0x17c411b82d504ca)) (q (w 0x12dc30442658ba2 0xd8e1b1853885ab 0x1fe43fb8d490fa1 0x1c1637583f68c13) (w 0x1f8c151823b0b01 0x8ec37347078eb2 0x1c3617684c68e13 0x1c3e05f8d79075d))) (q (q (w 0x18922eac1090ba9 0x1e143e987a10fb6 0x1c460bb816b0e42 0x15a632b89290ad1) (w 0x1a0a389c44f00b9 0xc1434142118422 0x67c180840c8e2b 0x162e2c580e68603)) (q (w 0x13e0d0804f08c9 0x1c5238bcb0f160d 0x15ac27a4715809e 0xc1629683050b8e) (w 0x1ab414e85cf05f9 0x197c317831903b2 0x1f2443788670ba2 0x7fc2d8830510b2))))) (q (q (q (q (w 0x684297804f0282 0x229c21541418a5a 0x14f425a84a305fb 0x11dc0fc8867199a) (w 0x2f1463689bf09da 0x6640cf82770282 0x14b438a804f0342 0x50617584c6809f)) (q (w 0xfda182c76b0fda 0x17a437586c5058a 0xb1614e82a10c1a 0xc0407682e5098d) (w 0x9dc013852d0d06 0x1dd417585a081db 0x2e416243019b26 0x6040f28839137e))) (q (q (w 0x272416982a5022a 0x16c429b82eb0dbe 0x197c11d848503fe 0x1b8c4f185d10be2) (w 0x13c0768301070e 0x11e43bb40b9889a 0xb4e0138682822b 0x26fc15281150589)) (q (w 0xb4c172820d098e 0xc0405c87630ee2 0x3b41c389e30dc6 0x7fc2d88537090a) (w 0x84205cc44d009e 0x101a05cc0b90a2a 0x211466682210222 0x1a413b82a50f76)))) (q (q (q (w 0x5e40b78cf108da 0x24144e881fd134a 0x13c22681a104ee 0x4cc17280b90d0e) (w 0x444122404f8a5a 0x3b632085d08173 0x196c0af80a70d2d 0x4560028c2a814f)) (q (w 0x28f4267847f053d 0x48e09181a48343 0x184a0d2c6e3070d 0x214126420d85d2) (w 0x8461528314810b 0x1be2126c3d30155 0x141442f429f8a16 0xb4e19682ed05d6))) (q (q (w 0x10aa180c20303e5 0x7e442d432d8cfa 0xc2c3ee440799c6 0x165c6274407880e) (w 0xb4e20387f505a6 0x4ec203c1750ec1 0x3c6054802301e2 0x1e341c3869307b5)) (q (w 0x1e1c07880bf079a 0x2a4c26f40f18616 0x3c40548dc10cca 0xf6e0ca87fa81e3) (w 0x3c405f8ba30691 0x15e02b819c81e3 0x15a27ac30b02a1 0x13d41e68505866e)))))) (q (q (q (q (q (w 0x3c60788417017e 0x3c4054861d01e5 0x13d62408c2a81e7 0x220228ac54f0b35) (w 0x5e4041453d9af6 0x2a41df802301de 0x8e079841701e2 0x2a63cc846d0329)) (q (w 0x3cc01184170749 0x102a077c30f0047 0x6c432e40f18882 0x105c0aa805081e7) (w 0x1a541e680bf066e 0x3bc0b383bf033a 0x3be5f080238046 0x303a0b3c0230831))) (q (q (w 0x136c2d6441785a6 0x3b607682848883 0xcd2221c2d30885 0xb4c482433585a6) (w 0x168616989de89b7 0x160a30ec2d3124d 0xb4c2dc458385a6 0x115e16984568b73)) (q (w 0x277232dc2d30dfd 0xb4c297465d85a6 0x19961698c5a8a5f 0x32d233ec2d30f69) (w 0xb4c4f2468385a6 0x1b1e16986c68dd7 0x2d237fc2d318d9 0xb4c11740b585a6)))) (q (q (q (w 0x1c561698b84845f 0xd2a003c2d3000d 0xb4c232434b85a6 0x12ae16984aa88cb) (w 0x58212bc2d304ad 0xb4c01d416185a6 0x78616981e08077 0x3e2163c2d3058d)) (q (w 0x2ecc1de40f985a6 0x1b7c44283e485a7 0x9f40fe472981ae 0x1cde18587d28e5f) (w 0x1d0e40280d70bf5 0xc8c18f81ef01cd 0xc343c4474d8fd6 0x1d3433f82bb0ea3))) (q (q (w 0x200c18f831d033a 0x1e241a687428ea7 0xc343a9819d0d2a 0xc8c4e047538e9a) (w 0xcb415d475b8642 0xc8418f8316865b 0x6960d2875a862f 0xede1db83430dd5)) (q (w 0xcb618f831d0659 0xc8418e80d700ad 0x1d6c1a688048eb7 0x1d6c19688028eb7) (w 0xcd23a8c7510eb7 0x67c22187658b3e 0x1d4424087171896 0x1022221c7531016))))) (q (q (q (q (w 0x111432d84d312e2 0x102629285210902 0x66c5a1859f03a9 0x9dc22185cd0812) (w 0x6943a9880b0902 0x75418687ea83ab 0x129a0eac75b0f12 0xc8c18e81b105fa)) (q (w 0x7560ea82fd9012 0x26ba204c5750669 0x2022191c323063a 0x200c3a18323069a) (w 0xe1c196869313c6 0x2fda221c30d0f12 0x6f40a944d38402 0x5c60b887248b9b))) (q (q (w 0x5c2349c3a700b9 0xaec138878900da 0x202419186bb0cfe 0xc7434980a70902) (w 0x1d344058277063e 0x110c3f581a50886 0x110c0d287ea82e3 0xc7e0b78748834b)) (q (w 0x15c19680cb0f12 0x5c44028321063a 0xc76240840282e3 0x5c4401827705fa) (w 0x110c3a6880b034a 0x17ec065831e85fb 0xbf61b582fd100a 0x2044403864d0c39)))) (q (q (q (w 0x229c35184e9062e 0xc7440483230d76 0x6941b5880b0e86 0x200c17e87890e9a) (w 0x9dc22187eb02e2 0xc5a0b8c1d5101a 0xd1c37540bd817a 0x5c439b41a58c46)) (q (w 0x10f4226881083ab 0x5c43e9830b0fd6 0x144431f8c7a85fb 0x1bfc5e243178d6e) (w 0x12045298433137e 0xc860cf8630863f 0x1f4c18780bd0f11 0x201c0ea87eb02e2))) (q (q (w 0x25f41c940bd85fa 0x9bc16f84a9010e 0x75c28b83d50d1e 0x9400280030b3a) (w 0x960a981bf0902 0x76a0b8c4810b3d 0x169c19a808703ca 0x69c012817107e2)) (q (w 0x54c00180050902 0xe4a0dfc4f5004b 0xa4c1ea41d5877e 0x168a137c1530902) (w 0x6fc0a984810526 0xb7c13483f085bf 0x240df815304de 0x52c37b855884d3))))))))) (q (q (q (q (q (q (q (q (w 0x28c23584fd0c0a 0xc3c14784630092 0xf5402f8445079a 0x93c1c981d5033e) (w 0x61c5c381fb0ad6 0x305c194830b0c72 0x75c24084e5039e 0x54c0df80250b3a)) (q (w 0x19741ea40a384d2 0x120426a84af0526 0xc8422241cf83ae 0x73c0518293063e) (w 0x6fc2ce81530902 0x93c0c340a384d2 0x2cf423441878b46 0x15c431c830f0b7e))) (q (q (w 0x13b435280870726 0x6fc13481870146 0x962408153004a 0x97c2d685290b05) (w 0x2c9c27681bb0516 0x28e2408087066a 0x28c2df8b690b05 0x18e400486a107e2)) (q (w 0xd0c1b483470726 0x21c35284ed066a 0x12042cf80250902 0x16fc02e86388147) (w 0xd0c3b241878b3e 0x942938481030e 0xd0c1c28334830f 0x116c2f681bb886e)))) (q (q (q (w 0x920c3c025030e 0x12042cf85ed0376 0x6ec1d183348377 0x240fd41bf82e2) (w 0x97c5a186a10616 0x198c2a1863903a2 0xca45938369068e 0x13e40c380250902)) (q (w 0x5c405181bb041e 0x15ac5a24025837e 0xc52051c0ab0b02 0x204a0b8c12f110a) (w 0x7620c3c74b144e 0x32a20ddc13f110a 0x120422241bf864e 0x10841f48024839f))) (q (q (w 0x1a5c01241d186a6 0xec423984c683ab 0x15220ebc2af0caa 0x8840bf872f0fb6) (w 0x24242e880ff00f2 0x10a20fdc0bd0856 0x88466681f902f2 0x6545b7842b1212)) (q (w 0x9a60bc8b6e84bf 0x65412f806d19e2 0x1c42ec406d8a7e 0x1e62038c0bd00ee) (w 0x7e443a4077861a 0x1b4137c7e304bf 0xa2e18684ac80db 0x2f40988b5f025d))))) (q (q (q (q (w 0x7dc0a18698851f 0x2f44c9842d04e2 0xa0c490812e8287 0xa41a9815283ef) (w 0x30c03b402983a2 0x81c2f2851a80ef 0x264008839b0086 0x28bc0a4814519de)) (q (w 0x23e42fe8929025e 0x2f432a86571106 0x54e25684c6828b 0x12f20e8c4ad08dd) (w 0x1072094c129026e 0x51c0e84207806e 0x36c3ac8799089e 0x15ba0a3c69701ca))) (q (q (w 0x24a42a281d18ad6 0xf940d686030462 0xb0a0d6c2f101ae 0x16a4510824b02de) (w 0x6b43cc84dd0a8a 0x11343bc887705e2 0x20c43fd83ef089e 0x21da0a3c7e3028e)) (q (w 0x1fec239844d0e1a 0xbb426e41ad84ee 0x21dc1f7824f0a8a 0x1f8c0a381ac8497) (w 0x113412587fa828f 0xb943574147828e 0x13ec04482e308ea 0xc2c4e9830d0902)))) (q (q (q (w 0x51c002854d07aa 0x2409483ef088e 0x92e23b858a835b 0x92c2e1801d04e9) (w 0x120c2a28401066a 0xf540d6886b072a 0x111c1b881470a9a 0x4a40048005144a)) (q (w 0x1b14264414787de 0x11d42aa85d0835b 0xba125c30f0f32 0x207c0b6879901ae) (w 0x5a43358778805f 0xbc2138a950f32 0xabc0ce86551256 0x20c43fd824b0fc6))) (q (q (w 0x5b660f841c805f 0x14d2057c0af19d5 0x274c43588631aaa 0x9d606b83488497) (w 0xefa141c79908ea 0x24ac149c79915fa 0x1bac1a1829285bf 0xc3441887e31256)) (q (w 0x274c23f81148527 0x4a422383b5028e 0x266418587fa822b 0xed408a84b3034e) (w 0x11fc435844700be 0x4a44e9842b1212 0x152c2b74115828e 0x114c43b8497121e)))))) (q (q (q (q (q (w 0x23ec11787fb08a2 0xabc04680e70e02 0x111c1b881151aaa 0x274c185814710d6) (w 0x4a412541158252 0xdc41858115028e 0x15a08ac129088e 0xf3406b83491192)) (q (w 0xfac418830d0f32 0x12f2117c30b0fc6 0x454117c22f089e 0x12b422c8626822b) (w 0x4543f1823b0432 0x274c43581471aaa 0x4563fd8129045e 0x9b419b830d05bd))) (q (q (w 0x20c414988630112 0x45418587e310d6 0x4a411789d3033a 0xb94348424b828e) (w 0x1d6415786550fc6 0x22413683370836 0x141858c3710c6 0x274c435814708fe)) (q (w 0x92c1178129022a 0xa4c0b682e28527 0x218c23c80e703ca 0x111c1b8824b186e) (w 0x21ac23f81150616 0x24002822f13a6 0xa0c08ac1470252 0x20c4186830b0fc6)))) (q (q (q (w 0x107405f80fe82db 0xc343cc816d07d6 0x3fa0b6c115103e 0xbc117c759018a) (w 0x45440f80af1062 0x21aa017c79902da 0x8bc40f40af88f2 0x4563cc81151062)) (q (w 0x5b408a81750979 0xfac0048206822b 0x1bec22b4207822a 0x1de414d82a910ea) (w 0x1d6406184930b02 0x8ec0ce892b0f32 0x2ec25e422f8fc6 0x4a4103822f0162))) (q (q (w 0xbc0a3816d0ff6 0x20c2017c11507d6 0x5bc01740b1925a 0xbe187802e8177) (w 0x2c208ac2a303f9 0xbc38380bf03a6 0x51c0b687fb0176 0x5a41458318805f)) (q (w 0x752058c2af0caa 0x4543f140bb81ca 0x2c60588759061e 0x39633a86890591) (w 0x20c4094c0db0941 0x1e6430a81ba828f 0x5b605e862482d3 0x2c43cc88510f82))))) (q (q (q (q (w 0x8be0bb82078e6a 0x1e641178cff0391 0x81a125c02f0162 0x1e64125849902f2) (w 0x5e430a42078162 0x13ac0a580c50eb2 0x9ca125c3d30f32 0x92c4204283895a)) (q (w 0x8bc017879919fe 0xa34420424b8162 0x2c43cc822f19fe 0xdc20e83cd005e) (w 0x1f8c12588310012 0xc2c1414037840e 0x2c43cc822f19fe 0x1ab42f14207805e))) (q (q (w 0x220c12e82f70caa 0x294439481f702e2 0x1f043f1847301ae 0x5e439a820710a2) (w 0x33fc3bc88410126 0xdc0a3802f0f32 0x21da0a3c22f0162 0x5a20b8c77906ce)) (q (w 0x5c40bc86170536 0x8bc01b8cff028e 0x51e01780b10f32 0x5a63f184990391) (w 0x5a4117830b0979 0xbc3cc8cff028e 0x10720a3c0b1045e 0x2f44b440db81b6)))) (q (q (q (w 0x5c605e85de82d3 0x179a0fbc0bd0bc9 0x2f43304207817a 0x92e05e85d8845f) (w 0x472141c0bd0bb9 0x2f457a411d817a 0xa4e05e8cd68517 0x135a154c0bd1a25)) (q (w 0x2f41aa42c9817a 0xbc605e87be85bf 0x1522090c0bd0241 0x2f407b42fd817a) (w 0xc8605e85bc81ef 0x492000c0bd0001 0x22407640bd817a 0x49615180ed8fc6))) (q (q (w 0x1de3f180770fc6 0x207a191c6550629 0x106432683370636 0xfa422383710dd6) (w 0xc6c08481c88637 0xec03b431b817e 0x3743378a250eb2 0x1e6407580e9009a)) (q (w 0x1a5c01783e90636 0xf1c3bc403b80ba 0x145420b856b10ee 0x276c185826f0b36) (w 0x23aa026c03b069a 0x8c420c83d5066e 0xe1c2f589e3050e 0x8c05f88630112))))))) (q (q (q (q (q (q (w 0xd3418587e3009a 0x53427e403b8076 0x1de0a681de809b 0x1b3206ec14d0bf1) (w 0x1d8c0b640e98346 0x5b2075c71b0ee2 0x77e39187f30f4a 0x1d82074c0eb01d2)) (q (w 0x3a607487870276 0x1e1c18dc43d0f3d 0x4fc1688318864f 0x1744495865f0c5e) (w 0xd0c1d242d1833a 0x17c03d80e88653 0xc3c185844f0bb6 0xcb608786aa81d3))) (q (q (w 0x14e06b80530d4d 0xd4e3cf83c50ec1 0x1f6c1aac16d0e41 0x159c437436b8f42) (w 0xe5643887e10ff2 0xdaa194c3290dd5 0xed6028834901ae 0x1e141e3c55d0f29)) (q (w 0x1fc194807b076a 0x270c07485db00be 0xa1a03dc38d0dd6 0x3dc438407f847a) (w 0x156a074c7cd10ba 0x14e2194c523151e 0xabc0ed86d5093a 0x20040348240871b)))) (q (q (q (w 0x1e7c3f4830b108e 0xf9624b8132876b 0xed439d830b02ee 0x17821dac30f04ee) (w 0x4cc0fe82f90562 0xfc61578655150a 0x1fb43c38c530e8d 0x122413d81c88803)) (q (w 0x10664a1815084f7 0x106e364851f09c1 0x19ba210c24b0bc1 0x31ec254442780fa) (w 0xce42e9819c8853 0x10ce21a8056885b 0x2d0a21bc2a90321 0xa0c33644438902))) (q (q (w 0x111e1a383348507 0x11160c6818b0889 0x114e1f185750a89 0xb8a077c0ef13b5) (w 0x65c222425584aa 0x115e17e85d0888b 0xa360e48b3b0519 0xe060b886730701)) (q (w 0x9b208cc1190391 0x39a009c013002a 0x1bc2022c045008e 0x8c41fd446f85da) (w 0xfee0d889f3050e 0x202239c2e9036d 0x11409f40818902 0xf9e1f386e48913))))) (q (q (q (q (w 0x1fc2204c3850811 0x154c2a8823b07a6 0x1276017866e8927 0x1d9a117c22f04c5) (w 0x98e38887d9169e 0x88e0c0817f0445 0xbc2250c7110ecd 0x1ac2254c25d059e)) (q (w 0x14ba23ec47d040e 0x1e417e44b38a42 0x13262e887a50fe6 0x91226bc46103f9) (w 0x132626484dd823e 0x1d3a272c1770e55 0x139423544e982ea 0x20e43d8807902da))) (q (q (w 0x1326264819d1256 0x17c4a186c102a1 0x136a272c11f0482 0x7f2275c52113a2) (w 0xba415481910562 0x2a4429d823f046e 0x20742e882410be2 0x1ea43f684671046)) (q (w 0x3e4264814d102e 0x33b43ea44ed89d6 0x132425f44f59046 0x13e60bc8746897f) (w 0x1ffc0b680550e46 0x36a4272819d0d2a 0xf4c04686e10a8e 0x12fc02ac34d02a2)))) (q (q (q (w 0x104412044e589da 0xf2c17482288823 0x21c2114c1f70632 0x296c35a43cb887a) (w 0x139402e44ed87c6 0x13f6154863489f7 0x33c28dc25d0486 0x180412086e70a76)) (q (w 0x1ea413b84fb02a2 0x20740a684670fda 0x20626484e50102 0x35c23281c102a1) (w 0x1f546a083050a3a 0x20626487ed0102 0x5b4391810d09f1 0x1ffc3d287f3055e))) (q (q (w 0x19412e82f08383 0xd240e4858100c2 0x2cc5534065898e 0x20418f80f88167) (w 0x534188408189ca 0x12fc040c081060b 0x91c3598428863f 0x91e2408009071e)) (q (w 0xcd41a184d10b39 0x91c35e824f0b46 0x294c5438b4d069a 0x4343a342478902) (w 0x22c28d853a88cb 0x10f408f87cd0dce 0xcec02f83bd06e2 0x91c0e083cb04ee)))))) (q (q (q (q (q (w 0xc142728081063e 0x4340bc874e8103 0x1ec4157816d0e56 0x20604088451072) (w 0x1782086c37f0115 0x53c22b41c18592 0x1fb4123c24501fe 0x3ea18fc7f30f4a)) (q (w 0xec4299833b82ee 0x5342e882410cbe 0x20418f84dd103e 0x134231884686ff) (w 0x1fc41d8824505da 0x20542e8865f1082 0x1c8a176c08106fe 0x5e4230437f82da))) (q (q (w 0x1fec0efc1df032a 0x185225fc08108c3 0x53412084bd02ee 0x15602a82ec8993) (w 0x5d43a782b303f9 0x197c1d882eb0ede 0x137642088450ba2 0x15604084bf00aa)) (q (w 0x139642281f90fb1 0x180402f80d70831 0x332439c44198482 0x13e6175877d02ee) (w 0x195432389ab05ad 0x47c43784f90762 0x132626487fa85af 0x10da0efc08103be)))) (q (q (q (w 0x10de46986e70f7a 0x13e6246848f0a71 0x250c0a880cf086e 0xac4174805f0daa) (w 0xb441578601055a 0x47c16b81950b2e 0x20401284c903be 0x77e176827700aa)) (q (w 0x1fc20dbc1ef036d 0x20604081df09ba 0x1f9a02ac0550049 0x33c07b41df8832) (w 0x1f843b3860105d6 0xac43ed87a10e22 0x3de08f82a5055a 0x106438881410ecd))) (q (q (w 0x77c208815101ee 0x2041768055097e 0x188202ac08109ca 0x914411408183ee) (w 0x50603c82d081ef 0x91202ac0df00a9 0x3c42c140df821e 0x3c6240844915be)) (q (w 0xeda0efc4810af5 0x9ec36f42d78716 0xabc32a810f05d6 0x62c0c6815e84f7) (w 0xede069813085db 0x372208c17f0439 0x24ac0a681310676 0x5e43ae40dd833a))))) (q (q (q (q (w 0x61e0bc81868677 0xcb220ccb390dd5 0x121435c432d85d6 0x1ee40db444980aa) (w 0x76a0dbc8611092 0x118c3be44bf8516 0x26fc0f2832d0993 0x131407344dd890a)) (q (w 0x1bbc1fb82cd09de 0xb9c17485e90da2 0x4cc262c3870dc6 0x14dc3e48859038e) (w 0x278c433886f08f2 0x1ffc43e84dd070e 0x15404689cb03fa 0x1ffc17584c889bb))) (q (q (w 0x10c0fb44e58b2e 0x72409f80e70022 0xfdc11f82cf059a 0xba42f481910dde) (w 0x1b8c0ce892b05ce 0x139443a42cf870e 0x1d5226ec87d09ba 0x1cea272c77502ea)) (q (w 0x217424b816d02ee 0x146e09984fb8f9a 0xe161de83850b41 0x11aa224c4490a35) (w 0x1ae0ba806b089a 0x13400f834102a1 0x113426d80b30fe2 0x5e4391806b0fda)))) (q (q (q (w 0x674351892b02ea 0x5e41bf401f89ae 0x7e224801e80d7 0x1c6a059c5d70e79) (w 0x1a4059846302f2 0x7f417582b305a2 0x4cc00f84dd0167 0x1f2c11f80e8803f)) (q (w 0x1d7c0ba877f021e 0x131c15682b30562 0x20042e885f109f6 0x7e26e8449003e) (w 0xac450582050739 0x7c23040e9855a 0x1d8c3b880e8855b 0x2cc099437f895a))) (q (q (w 0x7f2059c4dd055a 0xabc156c6d501d2 0x21dc3e6885d10d2 0x15426e859709ce) (w 0xe7600f80b310ee 0xd74122853d0791 0x282c34282df0a1a 0x1b5415885e90bc2)) (q (w 0x21742e8862f055e 0x6c43888770f9a 0x7f440082e905ce 0x21c423c8a7b05aa) (w 0x21dc1c389e310d2 0x2cc43b839d0b2e 0x6e00f84dd00aa 0x11ea00fc43d0ffd)))))))) (q (q (q (q (q (q (q (w 0x16c426b8175092e 0x7c44a801b003e 0x15a418a401b8036 0x35c4231804c8167) (w 0xd761df882285bf 0x43c226844f0efd 0x136a087c2df16ae 0x200402e82df93b6)) (q (w 0x33021cec1c9017e 0x1fcc0a6839d00d6 0x43c00d81c90f4a 0xe764a2833480d7) (w 0x19f21e4c0ef09b5 0x120c2c38db10682 0x3de1e480f68893 0x5b4062833b0e71))) (q (q (w 0x216407b81510392 0x3de087887d0f92 0xb9c1748097097d 0x7bc29d86e700de) (w 0x206c40e8817027e 0x6740e482451256 0x24ac0c385ca88c3 0x53402e819d048a)) (q (w 0x1af45498334830f 0xca431e8dc109da 0x5e439844ad8892 0xda41e844bf8eaa) (w 0x17c29088e7077e 0x7bc19680ea89af 0x3ae399871902ea 0x32435086830a85)))) (q (q (q (w 0xef41cb80030012 0x10c40758db10a56 0x3402f84d70906 0x72449580c5027e) (w 0x61c2568151033a 0xe02a801b060a 0x3a2064c0610451 0x334440d88170f52)) (q (w 0x53423a82450762 0x4fc15786d50caa 0x15423084e70346 0x43c03580f70006) (w 0x61e05f82de81d7 0x214409e80c90e15 0xdfa09ec14d0f82 0x65425f82eb08c6))) (q (q (w 0x139c09e800d0b2e 0x4415786d50caa 0x61c0a880cf018a 0x7240ce892b027e) (w 0x10dc2478a0a8347 0xb9c17482b1036e 0x68c09e8597032a 0x440c38151019e)) (q (w 0x1b54495862f027e 0x6742e881c90caa 0x6c02a8277055e 0x43c03580f70006) (w 0x9a451140eb81d6 0x4fc13781f9032a 0xc075819d1256 0xe07b806b021e))))) (q (q (q (q (w 0x1cec075c177092d 0x61e00183b4827b 0x3243af81730e75 0x9ec06680c30efe) (w 0x4432a81870fd2 0x211c12082af0392 0x3dc001885d0f9a 0x19f2001c06b021e)) (q (w 0xa035c56117b2 0x1ac0c540f796ae 0xa62035c3d50a2e 0x240c118802d07be) (w 0x120c438864f0dce 0x209403d89b7077e 0x2fc09f805f00f2 0x11340ce81c91256))) (q (q (w 0x43c00d805501ee 0x1a5c0a8402d8006 0x6c3e880f781ae 0x9ec6d34187817e) (w 0x5e439041a38fce 0x1f6c3d080c90453 0x5441d786a7019e 0x5340c381a30d2e)) (q (w 0xabc32a801b0006 0x24ac09f8011017e 0x43c01681c9033a 0x32407b87e88193) (w 0x6c01681c9017e 0x1a4a001c003021e 0x7c001402d8036 0x1344a28416803f)))) (q (q (q (w 0x2fc4ed84168193 0x134064805f0262 0x1a4c233819d1256 0x17c1c240c9829a) (w 0x72449580bf027e 0x10f406487ed033a 0x6e00d8003005a 0xfc2016c17508c9)) (q (w 0xbe409940c98496 0x134157802c81ef 0x121c15984e8821f 0x7c026810f023e) (w 0x7e00182af0caa 0x33040ba81791b19 0x7240ce892b029a 0xc00d801f087a))) (q (q (w 0x1fec2858a0a8037 0x90c27e813e803f 0x1ffc016804c821f 0xddc00f402d855e) (w 0x4fc02f80e30fda 0x1fdc3f887f9005a 0x24ac15786d50ffe 0x15421e85b1033a)) (q (w 0xc6200dc01b0006 0x113c1f2401f85f6 0xe00d80030b62 0xe0200dc06f0191) (w 0x3541388399008e 0x14846db861c805b 0x276c19a40478716 0xb1a06ac5ff0193)))))) (q (q (q (q (q (w 0x163419a40e38be6 0x18bc11182fc823f 0x1d603a83b6829b 0x45e08d81170515) (w 0x21a208dc3e114e5 0x135419a418784ce 0x1ef429887cc8347 0x1d9a111c181030a)) (q (w 0xd1c30e40df81be 0x107c1f084468487 0x6f40034271883a 0x13445088442837b) (w 0x8c60f83d484f7 0xace2b580aa8533 0xcd213dc48104f5 0xb1e24081df163a))) (q (q (w 0xe7216fc18508f9 0x97408743059172 0x14ec0e4892b012e 0xcf2087c19d0dce) (w 0x35c06980cd0506 0x8f411a816881a7 0x17ac1a4828700e6 0x96c1784283870e)) (q (w 0x6c40398287050a 0x53c2ae42f1807e 0xd040b380c8865b 0xbc409840c9866a) (w 0x59e45d8641025e 0x1fdc3f880210fd9 0x37e06f87d48043 0x8dc132843505b1)))) (q (q (q (w 0xfca11bc5d10be2 0x4d600481350722 0x15a06dc3eb01b5 0x165416f80d907f6) (w 0x6c419c89f30b0a 0x278c2e8864109ce 0x2e5c30e4057870e 0x19d469181c284cb)) (q (w 0x1cf422e874e85b3 0xf3464680e685bf 0xbc61c386e30aae 0x82077c0ef09bd) (w 0xf3a1a3c7470196 0x28a1bfc6eb09b2 0x47c2d440a387a6 0x13221c0c4d5023f))) (q (q (w 0xe1615786550dbe 0x1ffc1c2816f1349 0xe160fc80030f3a 0x1ffc1c2843d10f9) (w 0x1924243439183f2 0x16a42bf82a68733 0x1cc14942a78b5a 0x60406c8292876f)) (q (w 0x6c430882870b2a 0xc42166c2cd07ab 0xccc19a43df84ee 0x10426943338ca2) (w 0x1e943fb855d0c22 0xf543dc861287c3 0x9841f0823b05d2 0x19542cb86ad032a))))) (q (q (q (q (w 0x1744320862f055e 0x2c41eac3870dc6 0x292c19980510a8e 0x139c13b84851726) (w 0xe1c37185b10b32 0xa6c30b40b18722 0x122c2a943eb832a 0x25c04043f18922)) (q (w 0x440c0820103e6 0x311414082850082 0x2060d8855d0c22 0x311417381a90c25) (w 0x1fdc3dc823b05d2 0xf82040c3150102 0xf6c2cb86ad053a 0xabc32a87f30ff6))) (q (q (w 0x1421f0c5d10c5e 0x6541ea829b054e 0x1b8c1f8859904ee 0x5bc3ac42a7870e) (w 0xa9c0448c450546 0xf7c05883e10476 0x19042d884e704ee 0x54a058c3910ba2)) (q (w 0x185c14d8463032a 0x16aa058c3910162 0xf3425280ab096a 0x2fc20f841d066e) (w 0x278c2e88641050e 0xa9e0288153870e 0xa6c43483d50362 0x166413b8195087a)))) (q (q (q (w 0x8ec1c386e307e2 0xfce0b583e487c3 0xf7a058c3df0162 0x15c412443187e6) (w 0x7b4091405790d2 0x1442ca80d90496 0xa1c2be829b02a6 0x21a442381b1188a)) (q (w 0x190431782770f9a 0x1b8c11d83f10ba2 0xa841664123870e 0x4cc0fe861104c2) (w 0x7b62e886410c5e 0x382166c43b0191 0x18b40ce40e1869e 0x1d1a1a7c7f107a6))) (q (q (w 0x19040bc84990606 0x6c40b685d10e46 0x1e943f987f70f0e 0x10d621e81228607) (w 0xe4405880270606 0x1da2181c4851726 0x10ee400843786ce 0x17c4351846f05bd)) (q (w 0xabc2e8819d0e02 0x5ac21d812302de 0x12140138b930606 0x16a2091c3910162) (w 0x15d40ad800511be 0x244c1df846906b2 0xc44060816302d6 0x48c19482cd004e))))))) (q (q (q (q (q (w 0x3061c880b104ee 0x46e2bc811b0669 0x31142ca80710af9 0x1f3443481b1085a) (w 0x8ec1f8843d104a 0x1b8c2e886410c5e 0xcdc3114071870e 0x278c0538477135e)) (q (w 0x2d2053c277070e 0x121401581238af2 0x5e437887468057 0x18a405e872305f6) (w 0x22ec06b80751502 0x1e940ce86950ba2 0x125c3784075885e 0x2f60b7816b0e8e))) (q (q (w 0x1d640080750f0e 0x125c0a185730add 0x364068817506ca 0xd1c1e9864b0196) (w 0xce403a87f10042 0xac400805116ba 0x1e943f987f70fda 0x2c40f5859904ee)) (q (w 0x19fc1578701090a 0x278c0ce86a30d2a 0x861c880c1070e 0xdc41ef8135170d) (w 0x9dc091805100e2 0x8424280b103d6 0x8421a83910182 0x2c41c8848503d6)))) (q (q (q (w 0xae053805c8043 0x1c62d6829b03f9 0x1445ae8075896a 0x1fb41c389e30056) (w 0x9dc1c880c10fee 0x41c02e40a78042 0x10f402b402b8056 0x594053802b00a2)) (q (w 0x2c41c882770042 0x7e43ff40218182 0xa7417484148057 0x10f42cb83870542) (w 0x1f2442c8875032a 0x139c015823b03f2 0x1df202bc0210936 0xe6443e84b30cd6))) (q (q (w 0xabc32a8ced0f3a 0x8402a82770056 0x2ec0f1402b80ae 0x15e240802903aa) (w 0x2d0c0cd8253039d 0xb1c2c184d107de 0x3c2053c48103be 0x77c053858307de)) (q (w 0x1241c28057004a 0xac13b802100aa 0x16341fe822c8057 0x16b202ac60b066a) (w 0x1b8c24940578702 0x2c9c26d40a7870e 0x135426d4007800e 0x1c2c785a50163))))) (q (w 0x2c45a1400794fa 0x29a003c0070332 0x136c26a85a50ad6 0x1c23b805500a2) (w 0x113413b80210056 0x788be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,16644522015),(3,1139539910824190007),(5,1711543796972363835),(6,157232243359761),(7,1053922586415644778),(9,517972787932028935),(11,136903090692231),(13,309521583516890365430195150854),(14,136904701501641),(15,21475860509),(16,129208052826167),(17,14161666199),(18,129208120197234),(19,16980582641),(20,1058472920454586482),(21,136355213951031),(22,3724368742833768260376478351312103170503753742),(23,131956093378672),(24,9298280541963685626060),(25,10552519497145680912406),(26,5517469066296137636783758841577478),(27,131951261278320),(28,128103306305670),(29,1080982120619196528),(34,58830448975883),(35,1139543212648259791),(36,1058472916629209118),(37,1121528813870399670),(38,981886983817388059),(39,139104395567159),(40,14362787926),(41,3210102802481504575514),(43,1139547610426212536),(44,136905372827849),(45,9150287688078612226075),(46,119861197521010),(49,9335174026812032729202),(50,34456525933561299570180113),(53,344406966280489292627176340900462405435506),(54,1117024664419942582),(56,2040040),(58,2039913),(59,819738698756382743),(61,14698537099),(62,127007485730951),(63,11437499269896189689875),(64,33800793904509212887382192755900804072865515634743),(66,76473745654669071705620632),(67,129207784546474),(68,1080990366620844071),(69,50032745373715),(70,416),(71,968357486459609111),(80,139103724822642),(81,75259875432023017860251670),(82,9298240006262598221958),(84,1117024661198323742),(85,63779392602162),(87,8855491060922825105507),(89,563013732343971896),(90,126458267287752),(91,86871082917903),(92,50033080918045),(94,1135009371349532727),(99,190229135450138),(100,118211728761036),(105,193140409412957761349448032266),(106,968387733029568626),(109,120410952900755),(110,113262180163606),(111,7600878299266383527967),(112,118211392774279),(113,136905372786802),(114,76472896852210410891444338),(115,58830449360938),(116,61147003124512628533347503399548428322),(117,138550948536381),(118,8855473083357954768918),(119,118211392815134),(121,56628540022806),(123,1024045),(124,139103926280399),(125,113260302041103),(126,7933045807684426907800),(127,5301854230),(128,12617969311018801094687),(130,104580127014837963555684380),(131,136904634490982),(134,817072465820229513076147380234),(135,34458333727990772433936410),(137,708163969013848120577982390350),(138,450585),(139,255045873415228714428810911771),(140,50029859618835),(141,5111783787106052186673450977951859),(142,14942272545964605792262),(143,1139547608614240440),(144,14942272559708702466054),(146,72544035498868365399891990),(148,118207768846450),(151,157232243359766),(152,157232243326990),(153,60),(157,483357),(158,1135009369000747024),(159,157232243359758),(160,5302083615),(162,436943330585811472800078864689168600219663),(163,16107331696),(164,190221619118106),(165,409872648148041742),(166,238050978553870),(168,14362820694),(169,616559126115843452928707149862),(170,1540278906820018198),(171,1540279456911474710),(172,335897),(174,1116992773749702686),(175,1017933926738837618),(176,139104932913266),(178,139104932995186),(179,130870426294835065087320086),(180,32342455257716895141478406),(182,54977863344145),(184,1787947744971800582),(190,80273610948643),(195,9298194897142962077738),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,111234457600773039487164461),(200,14905419600110310195234),(201,92918531571846),(202,925752),(203,99515601338502),(206,428),(208,9187564044875917082739),(209,1121524415823773900),(210,127008291610738),(214,15053047625036465766440),(219,6125867125758188055376654693204012),(220,708177872841491411419981119575),(221,30788406165518),(222,1040430481513177223),(223,69520835506141546326319119),(224,2028377149487147582856308617043978),(225,1139547610090717298),(227,1612345298024603689),(228,2080587798),(230,9187577556224219463794),(232,208923651973180),(233,8855256894083166822423),(235,136355549462588),(236,2621496),(237,344102),(238,6912663594),(239,1058472920723660914),(240,9187446934790850691186),(243,7637438494102201294870),(245,1139543212648317114),(246,463925743039504439),(249,10994736881380184383498),(251,1823976541990764550),(252,991287),(253,12214460447),(254,56),(259,1841990940500246534),(260,9335174029561348718773),(261,136901345615986),(262,33798608172834084806772845579677294219875745857570),(264,175929981108279),(265,14363025563),(268,58827899101234),(273,138554169499683),(275,950359037580492934),(276,100065826226192),(277,1080950781651836958),(279,289708195437664667596891717671),(281,1035927979517337616),(283,34760565327021164353462314),(284,1121528812594897041),(288,50031738740750),(289,1139537714016346311),(290,5301854234),(291,54980883267615),(292,102816485367922),(293,1751918947952836614),(294,522480784801194034),(295,100617327632498),(296,102816350888050),(298,465521978768795551508016021619),(299,9187564043223227007144),(303,136355548889143),(305,104580126996799920915529759),(306,1139537714016280778),(307,68723436568618),(308,136351656845369),(310,517972787932479526),(311,136355549462640),(312,1040451924875903126),(313,32987429421073),(314,47832447049742),(317,8892389116447519326322),(321,2332742053813523996023376488685590),(325,31133529438102815655477258),(326,118203607146522),(327,14943150779228225789974),(328,76473708761182573486997692),(329,6125535306748698934758688518455302),(330,1612416773058781282),(331,139104396075177),(332,8338860649461973041266),(335,4612203994514123972650),(339,5050775608254090963024653404487718),(340,1823976542863245327),(342,8356659802408406473915825467662370),(343,413),(345,134697892593714),(346,8892168412026620747834),(348,9187564044872695849074),(349,1504245711217672223),(354,33801217365467661710479232388333880489371964375074),(356,14351814606019314769930),(359,168799994745464305431037859481015535550495),(360,3959676942),(361,9298244509318241706126),(362,108203325485551235583762470),(363,129208120205519),(364,76473745587089785239273586),(365,1139547610493132953),(374,8080642258478279213170),(375,767614100285683726121861111835),(376,66194370739048437453832234),(382,1950113616514768910),(384,10994750418568285085706),(386,1058464124160827534),(387,1085497260689489976),(388,76170812840636257952587798),(393,9187460449436949430387),(394,21475328056),(395,75264524660124914688647282),(396,2621500),(397,138549068783646),(398,8671010164368804855922),(399,113262180384799),(400,1950113616514768913),(401,27649343544),(402,810742502202261534),(403,138550948642846),(404,1085496716705767610),(406,463901000269520919),(408,136355616964813),(409,5132066196407472397690141375299699),(410,14228750536),(413,136349173612568),(414,12027664488512367419398),(415,12027736552154121953286),(420,2080555022),(421,1139547607003398258),(422,15503909071),(423,8043618148895813091386),(425,11807051201152098902046),(426,6715263416155823685663),(427,20892801482766),(430,1117001568769474638),(433,7464223873909382567510261274869794),(435,1024029),(437,100065222246431),(438,1040445325591035990),(439,1058466319559688207),(441,113808983547975),(443,76171477306278366437564558),(444,130304208887976),(446,12175256455500821782538),(447,1135044011470176475),(451,420),(454,508966138433789994),(456,16644522039),(458,96723363845204846522581098),(462,968390482010407054),(463,27505128679287941501263894),(464,596757829582484924594896044208),(466,113812742324363),(471,963870386419859479),(472,21475762236),(473,563016481593032760),(474,138553096331388),(475,50180385232885341673543176344058347535),(477,113813011087375),(482,175930249977885),(483,1035914779405041678),(484,16980304079),(485,138554169442363),(487,138554640253160),(488,1117025214578606280),(490,38219077714048012317306156213940707383),(493,131953878057016),(494,32987429388302),(495,12483543095),(496,5111783783779882400824291255345207),(497,118211795902578),(498,16912957596),(499,1121520566727778418),(500,120410953375858),(501,139104931954801),(502,1017931725836279922),(503,120410684416114),(504,203417369485362),(505,16912957599),(506,1139535512979595432),(507,921139219441970303187357696050),(509,886458763679773548575596142614),(511,819742001720664094),(512,86445796998760756637524026),(513,1040455773166624950),(514,108206498447123605403295782),(515,86871686496284),(516,75264672234066509316030578),(517,119861130453138),(518,9335169523759611019379),(519,1085497266461548689),(520,20267221027),(521,1139539913509134509),(523,1638557),(524,1135039612953878747),(525,76473745650164371492618354),(528,247603725516224686323537100806),(529,9335137998015349203089),(530,30788406132750),(531,72544072504965201241653360),(532,1058456975187476648),(533,424),(534,463918595677175822),(536,16912957495),(537,3357699275819103510550),(539,102265051390010),(540,36574286205931623916429337),(542,1024059),(543,1139547609016713330),(544,136905372401833),(546,9298275986130812846194),(548,5132063720829772909830683879923826),(553,1121514519010885746),(555,54977863344142),(565,10552519497145680912398),(566,1116992773749678110),(568,8389558380),(569,50180425894266592825299672786744459298),(570,1080977170870697999),(573,68727597850684),(575,15705333875),(576,129208120270962),(577,15705358563),(578,15436898419),(580,10552019549200142417931),(586,127008224501874),(587,138550948626493),(588,83566574952471),(590,1080984316354281584),(592,12214255644),(596,4206132396422405898246),(597,1121528814138876111),(599,9187537018878160076914),(600,1116979579207491614),(601,1139543212648358045),(606,131953878859888),(607,126450682494992),(608,307042983687456028022492430370),(609,56628540162062),(610,4036603680928788265304912132200573380002644002),(611,491576),(613,9150666053128802877545),(614,891425031574052344718489354278),(621,2072776),(623,13423067166),(624,8855486620552029077654),(625,68727262289997),(626,126450682527768),(629,139104396075239),(632,1441288235905368170),(634,1441288234026319950),(636,24696987749),(640,134155586650226),(642,109407246106646),(648,136905372393641),(650,9335174029561080381554),(655,139104932405362),(661,1139547061341700301),(665,927827290380279867),(666,517972787932512298),(668,202317723697256),(669,58827899101210),(671,136353267761230),(675,1666451723256750181),(678,842271545871089778),(679,139104933027954),(686,6912663566),(687,32987429388305),(689,1693419988130136120),(690,1693419988130267192),(695,208915598835772),(698,136905641074802),(699,487304290122605574901487157182466651111458),(700,1135044011469906035),(701,124259512524914),(704,30790016974870),(708,9298244509316563935374),(712,136903493353653),(713,626472622134709627167352127603),(715,925756),(717,1121530463741853896),(721,124259109585010),(730,86446830160559466014179434),(731,1121520566459342962),(732,1135044011470151795),(733,8855491084563197567006),(736,8634112156672665083962),(738,8634112154473641828406),(740,23091824771086),(742,8671010155020405497970),(743,1360145918250672183),(744,432),(746,10402127886),(752,14315123789751604543522),(756,15089887040847405711394),(757,3449143),(759,1135033560404377661),(760,3547451),(762,3318025),(763,3481873),(767,118211795402866),(772,886435798775119776134854410298),(774,14794739135668052885538),(775,2434136757675242939008448914014232),(776,166033168457770),(777,4125806661722910743014263376384913609589063714),(778,1080950781652107279),(779,139104932528242),(780,3186987),(781,463901000269479950),(782,16980336840),(789,1121525515402666098),(791,3547439),(793,321),(795,3318087),(796,9003029041347177382002),(797,932353985121222790),(798,118209782112370),(799,136901480063090),(800,3547447),(801,986399381619105906),(804,136351656960057),(807,1017933924591100018),(808,981902930159935603),(809,80273610948709),(812,4026875918),(813,98968060395688),(815,3547457),(818,98967590625448),(819,1035908187906162790),(820,1121520564580032626),(821,21475319837),(823,1080944184179867760),(826,1139547610090455154),(828,120410952753266),(829,1099002568590942322),(831,3514703),(835,1139547610761625714),(836,1139534962686836850),(837,1121511768487010418),(838,11437526324480443850790),(842,3514711),(843,120410952876146),(845,157232243326993),(846,1139534963089514610),(847,896339319089276680710371368990),(849,3514715),(851,1288077325875011610),(852,1058466323049701515),(853,32989308600346),(854,21475287081),(855,4026843150),(858,1139528917520367730),(859,132506923385005),(864,63228026216474),(867,8043744285425212391538),(868,139104932921458),(869,118211795673235),(870,1288061931101593614),(871,15089999657227509891106),(873,136902688170168),(875,166030081343529),(876,1135041810433212531),(877,136905372786861),(879,175925820325917),(880,3416435),(881,3449203),(884,13872514559911175979064),(885,1794248),(888,4026982425),(890,16644489368),(892,517973337956999210),(893,1121514518809747640),(894,9335137963375833579550),(897,9150638968851158327395),(898,990463861641951598581708652594),(900,517972784979566618),(903,8523328107242841112599),(904,12215099446),(905,118211325698162),(906,9335110971468507898056),(919,3691307031),(977,819754099772031030),(979,837749804301860922),(989,1116992773615460380),(1089,3383583),(1095,1288079525166702614),(1102,3383599),(1104,13893189647),(1107,3481959),(1113,118211392684167),(1115,13892804747),(1116,129206509478030),(1117,3547423),(1118,118211392708743),(1119,927841589400092687),(1126,166033436925966),(1153,1134987379708313724),(1156,3481903),(1159,11585690271164783878194),(1161,138553096478876),(1167,1035948325181448397),(1172,3416445),(1173,3514655),(1178,3416411),(1179,21475860539),(1183,139104932995256),(1185,127008023109774),(1192,8486484121853924925523),(1195,1035930179346415677),(1197,1135035759427665981),(1202,8633787858466026315806),(1212,3481969),(1219,1035947773277192231),(1223,113813010628679),(1227,9298275992726473170974),(1229,7933045807683017572498),(1230,1117021357562339383),(1234,136349642858551),(1239,1612345298024710199),(1242,129207784136843),(1243,129207314800782),(1247,1139543212648317098),(1251,3481963),(1253,3416427),(1254,127007486189710),(1261,118211393167510),(1265,3449191),(1276,28521611278),(1290,136905372278929),(1291,1378133375638200343),(1297,819734300642762767),(1306,1139547610761617589),(1307,175930249510941),(1308,13356005721448725102666),(1315,1040449725517127830),(1317,1139539913509298381),(1333,13893189767),(1334,136905573720217),(1337,1035946125889749192),(1341,13208413754460270772294),(1342,136904701657257),(1344,12618090908207934595091),(1351,129758144356491),(1353,118211393167499),(1354,1288077325875011598),(1356,7302553858654636807934968194465862),(1358,136905372827879),(1360,29922832695026112912244742),(1361,175929444196377),(1364,11143175551487534530598),(1379,36574249204354882658869273),(1383,9335174030106943537182),(1393,9298240006267967471818),(1395,1139544862318485692),(1403,118211594018951),(1421,1288079525166702609),(1422,1085496717980950733),(1427,127008761258150),(1436,1135039612953878729),(1442,16712106041),(1446,1085496717980852429),(1448,1121523315976560841),(1456,1139547610493149365),(1458,1612416766616059942),(1459,13208990287230585585702),(1463,136351656902713),(1466,129758144053347),(1468,539769060099315557196938428422),(1475,1058470170803519626),(1476,14430101639),(1479,9298240006267967594703),(1481,1058470171944542394),(1482,129207784562827),(1486,13208413748962376736809),(1487,9150666051479267508390),(1489,13893156879),(1497,1135039612953886923),(1505,113812742193227),(1511,136904701190297),(1524,139104932528309),(1530,118211392749703),(1536,711652309847171095),(1538,1085496717980688557),(1541,8043600130098720235574),(1544,1288079523287638030),(1557,1040455772025569414),(1561,1040455773166624934),(1564,1058470171944542378),(1565,9298276032309361516649),(1568,11031603344631304355874),(1584,9298240006267967209642),(1587,1116991675178483832),(1589,129207314800775),(1597,124806650757288),(1601,9150404784419448447030),(1608,8486430102296889712670),(1618,1139539912234213546),(1619,927840490828922958),(1620,1035941176207327271),(1632,7896044219949998620695),(1633,963870386016215063),(1634,8486186851288941322263),(1636,481935191867383825),(1637,1035926881885814886),(1638,1117019163639873575),(1640,21475762232),(1642,11437373169657520111647),(1654,21475827767),(1656,1116992772810154000),(1663,8855419025868774957083),(1666,1085497266461548686),(1667,238052656504888),(1669,1085496716705767594),(1688,136905372786872),(1689,8043744286519219970071),(1696,1117005969499996217),(1698,1080962878159519856),(1700,13208386729564038815799),(1707,86447494243346119557873678),(1711,139104932520117),(1715,9298240005716868702286),(1720,9298140900131283918875),(1725,1135035761441079339),(1731,139102919393461),(1735,86447494243330726261031036),(1740,981871590654828571),(1743,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c356829d0419 0xafc12b4055832a 0xfca053cd31179e 0x12ba003c3df000e) (w 0x18aa058c1cd0812 0x12bc1c4833509aa 0x120401281df14fa 0x1c010802b0177)) (q (w 0x860578862800f 0x5a4306823d0e09 0x87410080130057 0x12ec1d8829d0442) (w 0x1fec1ed81b1096e 0x1fdc2e086090ff2 0x195413b87a50fe6 0x278c2e8862f055e))) (q (q (w 0x2be00383870dc6 0xf540d8829b054d 0x9dc43588610102 0xfc432082af0caa) (w 0xe1c05786e30476 0x166400385d10c5e 0x20600381f910de 0x6bc0908459130d)) (q (w 0x255c356821d0322 0x104417382e90b9e 0x2040f787090432 0x9dc057823b07e2) (w 0x174431782af0caa 0x2062d883870dc6 0xeb402f83b90fd9 0x28e4110833706e2)))) (q (q (q (w 0x1fec40081b1135e 0x18bc3fb85c10ff2 0x272c1c389e30ba2 0x2be0408007011a) (w 0x9dc43583e10729 0x20400382af0caa 0x173c0c340c1815e 0x304065c23b03de)) (q (w 0x17443178081015e 0x2be0c084108103 0x30628582f906c5 0x1fec551816f0e8d) (w 0x3661ef82af0caa 0xabc32a805510d5 0xe1c371823b07e2 0x1562e8862f015e))) (q (q (w 0x92c04e82b30b8d 0xd8c0d7803f0a12 0x334410e88cd0bc2 0xabc36a86550d5a) (w 0x2bc1c386e307e2 0x1c240f785d10c5e 0x86417482e705ca 0x97c01fc1f90476)) (q (w 0xabc32a827709e2 0xbac231877881e3 0x166402a8219007e 0x20424d85b101e2) (w 0xfe06c823b000e 0x6bc090844f108d 0xba4356821d0322 0x864487826705ce))))) (q (q (q (q (w 0x2bc1e581ef0e12 0x36411d83f1007e 0x17c431782af0caa 0x1c1c386e30ba2) (w 0xb641358208807f 0xfc00382770cea 0xbe436a836280ab 0x6542cb82af053a)) (q (w 0x584241408183f2 0x1c1c8803f00aa 0x7a4308403f8862 0x36616281fc80ab) (w 0x16c401f85370b82 0x278c3f987a50b32 0x18bc02a83870dc6 0x1fe43fb83910ba2))) (q (q (w 0x7b402840f1800e 0xfc413b81b102a6 0xa6c1c386e30476 0x48e13b81a08243) (w 0x218427282eb0431 0x8ec0fe82a30242 0x5941c8800701e2 0x212078c391007e)) (q (w 0x9dc07884cf014e 0x2161c8803f009e 0x174445d80610911 0xb2411e858080c3) (w 0x1b1426681b503ee 0xbe436781910bc2 0xabc32a831505ea 0x15da053c38713c6)))) (q (q (q (w 0x48468340f18542 0x184053412190c2 0x125c0bb87230d5a 0x195401f8537062a) (w 0x1fe43f987a5055e 0x16640428801000e 0x13414640618006 0x5d41f2404d8742)) (q (w 0x1fdc03082a30e8e 0x1e1c00380850b82 0xe52030c085017a 0x18406588710242) (w 0x18bc157865504ee 0x18600380850ba2 0x5dc24c80650e45 0x18418a849702ea))) (q (q (w 0x18604282af0caa 0x5d42d4849703a1 0x18414d82a30e8e 0x200415787010006) (w 0x2d945d94061810a 0x1961df83bd066e 0x1d1c030816f0f0d 0x21c2030c1fd0546)) (q (w 0x174431780610b9e 0x216003808510d2 0x212018c91f0061 0xabc32a8061126e) (w 0x21636781ac80c3 0x1c03081230721 0x1841c880e3007e 0x8c20d4007807e)))))) (q (q (q (q (q (w 0x18632884da807f 0x29e32486df0ecd 0x2f62bc85910669 0x32e2bc86cb0669) (w 0x48615782ad03ad 0xc0ba84b103f9 0x4d60bc871c8247 0x1e1c091866b0ec1)) (q (w 0xe00182af0caa 0x1f440018711014d 0xc3c00382af0caa 0xb9c23940a78006) (w 0x17442cb81950c5e 0x107436583128247 0x1b0445c8151073a 0x6540e4829b017e))) (q (q (w 0x21dc6b8884700be 0x67421e892b1aae 0x12145c980a70622 0x54e2ff839c8287) (w 0x54c0a881730371 0x1cec05f84971172 0x2c6c44783b100be 0x19546ab8877108e)) (q (w 0x674157843d1256 0xe2c13241538636 0x58e175859682b7 0x118c1a784bd020a) (w 0x2345c3893506e2 0x2e4c0308151172a 0x3ac3914105890a 0x3ae2e883210266)))) (q (q (q (w 0x5be3d287f30f0e 0x5bc18d81050286 0x165c0a34105820a 0xe94343818d05ca) (w 0xda414480e50a52 0x185c28a851f0696 0x357c2a78a6d0d92 0x4140538311002e)) (q (w 0x127424b859681cb 0xc4400b807b089e 0x3aa0a1c0e5014e 0x5ba075c7f30f4a) (w 0x3940a1815301ca 0x7426d40e5820a 0x50e05380e5020b 0x10f46b886c1108d))) (q (q (w 0x5440a1816f0636 0x9407282d7069a 0xfda072c0e505ae 0x1bc15480010dda) (w 0x1b84130814380e6 0x24c046859708ae 0x1fcc2e083db0f4e 0x3942cc80070f4a)) (q (w 0xc440538017093a 0x1b4c19a414780f6 0x17c1de83bf0706 0x12740ca82d10536) (w 0x1144188807b002e 0x51e2d88147014e 0x1e1c17584590ec1 0x5c24e8597028e))))) (q (q (q (q (w 0x51e03d8311014e 0x4641ec80970aad 0x115c37082610286 0xf6c3f8808d0b2e) (w 0x1fcc3fd87870b82 0x29c2cc80070f4a 0xba408b415381ca 0x7bc08781db05ce)) (q (w 0x199c0be86530b2e 0x193c24e800f0f4e 0x29c00b800700f6 0x43c1e5400f8906) (w 0x984060410f9ae2 0x3041f588008183 0x1fe43fd83b1032a 0x1b5432a849b0b32))) (q (q (w 0x174431780af055e 0xfbc21f4117814e 0x62c280417d849e 0x5c03d817d031a) (w 0x5dc3bb417d8a9e 0xb3a0c3c0e50b6a 0x18bc0f784790dae 0x6dc0c3818b8ba2)) (q (w 0xb9c1748547015e 0x1b84495862f05d6 0x6742e88597032a 0x51c0308153011a) (w 0x3940538599000e 0x41605381050b62 0x332439a81770979 0x21ac337807b1082)))) (q (q (q (w 0xc4400b87fb006e 0x62a01bc0e5014e 0x88c1e5886910ba 0x166421e8597032a) (w 0x4140b780e5014e 0x35ec0914153806e 0x5bc057893709f2 0x174432a86d50c5e)) (q (w 0x4140a9849b055e 0xde0728007006e 0x18e401189db0b35 0x153c22d84830386) (w 0x4160be80f90047 0x39401b800f0621 0x3ac21e810e801f 0x1c2e8862f015e))) (q (q (w 0xc440728037020a 0x1baa007c00f014e 0x3ae053801d803a 0xdc00780e5022d) (w 0x1aac664813c821f 0x35c44238d7b10e2 0x45c21e810e822f 0x29c18880e5020a)) (q (w 0x43c01b800f01d6 0x48c24d8146801f 0x1e443c080070636 0x3943cb81ef0f32) (w 0x155a01bc00f0f0e 0xf4c370828b047e 0x76c287837b046e 0x1be429a8151011a))))))) (q (q (q (q (q (q (w 0x1e443ca806112ca 0x3943cb81ef0f32 0x3c01b878f0f0e 0x1e0424d8122806f) (w 0xdc18d40618f22 0x7bc3cc800700c2 0x3c3c380e50f2e 0xdc082831a806f)) (q (w 0xc44053800f0f0e 0x2d34065400f81ca 0x240a01bc485004e 0x367c45c81510196) (w 0x90439d805f0d82 0x21746b8884702da 0x2e4c18880170f9a 0x29c242800f004e))) (q (q (w 0x7f40c5853a80c3 0x1f3442e8d7110d2 0x532065c0a70b32 0x2ecc1de80e580be) (w 0x29a075c7f30ba2 0xc5a082c00f004e 0xc440538b930716 0xa6420f410f801e)) (q (w 0x18f45498341031a 0x29c188801703c2 0x1bac0138578822f 0x33040bb80328247) (w 0x5e46cf87a7006e 0x17440b688bb0e46 0x48c00b87a50fe6 0xce0538311001e)))) (q (q (q (w 0xabc49486550015 0xcc0538061011a 0x136420b84368067 0x3c013880101d6) (w 0x21c201bc033014e 0x48c013843d0196 0xdc01980a7001e 0x12ac01383ce8067)) (q (w 0x3c0538033099e 0xd64112863a8067 0x1b1c29280590a82 0x43c08b85110c7e) (w 0x29c18880170652 0xad40264017801e 0x5b426c8723082e 0x1e9418882b901d6))) (q (q (w 0x5c1bf87f10fe6 0x3c0198105014e 0x5c1bf83b5087a 0x3c0538311020a) (w 0x29c01980e30066 0x41418d400f801e 0x1d9a007c00f0f0e 0x1f443f1871102c6)) (q (w 0x1f4409d8766802f 0x3c0b58033800e 0x5a007c00f061e 0xc7c3c34017800e) (w 0x91c3b04037801e 0x165c27c853305d6 0x113c25e80af006e 0x3c21589791212))))) (q (q (q (q (w 0x3c07d82d0809b 0x14cc2cb4059806e 0x5dc6cc84bd048a 0x134007803700b2) (w 0x1d840bb822a809b 0x1e2c3cc859705d6 0xc3c0078037009a 0x37c3e84017802e)) (q (w 0xde0ba800f000e 0xdc15e893f07c9 0xde00b800302ea 0x1fb4013800b1049) (w 0x1c0432a8017001e 0x118c2bc400b855e 0x5c00780b50e26 0x2d42268578809b))) (q (q (w 0x11aa02cc017001e 0x24ac0058079009a 0xfa2005c003033a 0x2fc20e800b00b2) (w 0x2e007800301ba 0x44c0b681770e4d 0x10040a087a9102e 0x544007819d1256)) (q (w 0x1302005c0370016 0x13141ba821904b6 0x7bc0fe81c709e6 0x7fc3cb89650d3e) (w 0x14dc2d88acf03d6 0x1e043c38599002e 0x272c3ca878b0f22 0x3c21588a7011a)))) (q (q (q (w 0xc3c3831b090a 0x59419340378016 0xc00b800b006e 0x220c14d83228017) (w 0x1d9c17586cd1a62 0x1c3e88711117e 0x95a003c017001e 0x2d842888a9d0a5a)) (q (w 0x5c00385b9099e 0xc07180030016 0x2b3a003c0170016 0x2c18d80170db6) (w 0xe00387870006 0xc187803302d6 0x1e20581c28007 0x21f2005c2cb0005))) (q (q (w 0x1ba2007c867053e 0x21bc43884cb133a 0x5e15786f30fc2 0xa007c00f10e9) (w 0xbfc00140338492 0x1360fa8002806f 0xa02cc54d0005 0x4dc00140618272)) (q (w 0x2d60968002814f 0xa065c12b0005 0xb8c00140dd824e 0x38e00581f281bf) (w 0xa075c30b0005 0xb840014105861a 0x44e16e8002821f 0xa08bc2510005)))))) (q (q (q (q (q (w 0x19a400141238c86 0x4ae0058a16824f 0xa096ca350005 0x2c55441378d52) (w 0x4ee34580028273 0x2de209ec69d0005 0xfd400141418016 0x5462098002828f)) (q (w 0xa0a9cc050005 0x2c000416387da 0x59600583008003 0xa01dc03b0005) (w 0x2c0b3400384aa 0x2e005814282cf 0x25c04c85c50aad 0x320c2a84097819a))) (q (q (w 0x219a0a1c5c50fd2 0xa7c3f4416b8e06 0x7e43c2416f8fbe 0x34c35f8a9882fb) (w 0x3740cb41878592 0xa541df40cb8196 0x62e23c80dd85a6 0x1c443b3801f0fd1)) (q (w 0x5f60be879c803f 0x34cc0d0c1110941 0x1441a4813f152a 0x1f8a0d6c19d1256) (w 0x7a0b7c7e102de 0x28dc3b041b58c66 0x6de3ce83ff0f3e 0x72432f80d7003d)))) (q (q (q (w 0x1bec53941b98ba2 0x1a5c1d741cd87d2 0x40c07e41cf817e 0xfa434b815f039a) (w 0x7362ba859a8207 0x24ac09f80110391 0x1840cb41d1833a 0x30ec6a44061814e)) (q (w 0x7563f4886910e2 0x1b544db84f901c9 0xabc2e880a900da 0xa9409087de81cb) (w 0x2bc0ca84f9199a 0x242415786d5043a 0x16c40f281218856 0x164a0efc26f09ce))) (q (q (w 0x77c089840d041e 0x87c30881be8227 0x2e3c03641bf843a 0x138c08641df890a) (w 0x1bc2b686770552 0x33344c385e90322 0xbe417a84f9043e 0x75c0578121043a)) (q (w 0x10ac48482af0daa 0x2a403683a704de 0x13433281c503be 0x5ba086c1e509ce) (w 0x3e00b800f03f2 0x43608981e5021a 0x4fa072c0e504dd 0x4841374113865a))))) (q (q (q (q (w 0xd22090c4e70b62 0x86c1db41138226 0xfc40ca845704c2 0x196c04981c504de) (w 0x37c00181510462 0x4840c081d705ca 0x10ac05486e11212 0x4860868485011a)) (q (w 0x6440efc1cb0a71 0x10340f0c1ff0a12 0x1bc04981f70b26 0x13e422b800300e6) (w 0x65405782e504c2 0x242415786d503ae 0x484054826f0856 0x7846304121821a))) (q (q (w 0x5a20f0c4f909fe 0x3c0ea850b03be 0x24c15481e1002e 0x13e417e800300e6) (w 0x65405782e504c2 0x1b5448488a703ae 0xabc21585d10152 0x9bc090810d090a)) (q (w 0x48611880de821b 0xa4a0eac611097d 0x86c0efc0030126 0x1ab40ea81e183ca) (w 0x98417286551546 0x1cc0b68597032a 0x242405785d105fa 0xabc36a84f90856)))) (q (q (q (w 0x127c540800a83c7 0xabc36a8539071a 0x7ae2158909043a 0x64414580cf051d) (w 0x242410e81eb040a 0x165c0ca82610856 0x13e42e882fd00de 0x7140f082af0daa)) (q (w 0xccc3ec87a300a2 0x1f5452589b702a2 0x17c03981e30fbe 0x166424281fb05fa) (w 0x24ac2e885b1021a 0x234370819d0d2a 0xb942158909015e 0x13e42cb819504c2))) (q (q (w 0x4e20f1c2af0daa 0x7b610081eb9882 0x1e140d886110d5a 0x195427381e30f2a) (w 0x9842158909015e 0x1b5427c8597032a 0x7940ea41e3855e 0x10ac48480af02da)) (q (w 0x195455186d509f2 0x6c40c741d5855e 0x7dc14986c30322 0x1ab40ea80030126) (w 0xb9432a810d0b32 0x1cc2cb819504c2 0x2bc2e882fd00de 0x1b5427c842b1212)))))))) (q (q (q (q (q (q (q (w 0x26c17841d5855e 0xc0e487d903ca 0x2c04980970232 0xbf40ea85c50fc2) (w 0x17442d8810d0b32 0x2424057808d0dc2 0x65413082e50856 0xabc36a84f90b2e)) (q (w 0x4c0ef400b83c6 0x18442ae86ad03ca 0x1e543c287970362 0x98427c81e30016) (w 0x165c0ca80af05ca 0x10ac32a86d51212 0x31040b2400b855e 0xa4c09941658406))) (q (q (w 0x335408c829d03ab 0x351402881c501ae 0x26dc0a888410666 0x17c23a80731496) (w 0x24ac48485eb0226 0x12140ce842b070e 0x1e6442887c1021a 0x2c04488630fc6)) (q (w 0x229c02a80d883bf 0x23421586e11212 0x218c0ef802110d6 0x2c3e088510fc6) (w 0x2e08685990b62 0x36641e811d0321 0x21a45c781c905f2 0x76c30881bf0e5e)))) (q (q (q (w 0xa7432a86ad0b2e 0x13e422b8073032a 0x242405782af0daa 0x1cc0f081bf8856) (w 0x13e4172829d08ae 0x165c0ca80af0d5a 0xabc36a8655090a 0x195400f842b1212)) (q (w 0x186407141df855e 0xbd42f0804103c3 0x1ab410e822105f2 0x1e143cf81b10b2e) (w 0x77c3c087910f2a 0xabc21586551212 0x30443441df89ce 0x24c00141e390c2))) (q (q (w 0x1844049c29303ca 0xa7403981e30362 0x1ab427c82fd05ca 0x17442cb8195015e) (w 0x242415786d50caa 0xdcc45f41ef8856 0x28e410d826d00be 0x17140b787e108ae)) (q (w 0x1e843ed87df0fd2 0x7be04689cb03de 0x8841b883bb0f15 0x9b451c83370752) (w 0x1e5c3cf81b112ca 0x24240f787950f0a 0x77c046842b1396 0xa7414041df8b32))))) (q (q (q (q (w 0xbe409c41ef846a 0x22c0b8861f0266 0x22e44208ae306e2 0x11d4039806f171e) (w 0x21dc273811300be 0x10ac48487990f82 0x15407881fc8273 0x4e402ac02110d6)) (q (w 0x242445385eb03de 0x67421583871256 0x21443f188630112 0x121400581df0f82) (w 0x1992005c10d0b32 0x12140a989bf052e 0x5ac16240898016 0x4cc0fc820110b2))) (q (q (w 0x14dc0ee818103fa 0xe1c371842b114e 0x4360fc886681e3 0x4ca0efc5b101e2) (w 0x1be4284840d05ca 0x7d610d814c83e7 0x7ec17e8ba30fa9 0x7cc0fa84a7066e)) (q (w 0x1f6c3ef85c50fc2 0x229c2e881df0f42 0x79409041df8856 0x6c40f9828105ca) (w 0x1e743cb83ff02ba 0x17ac0ef87950f0a 0x2260058089070e 0x1d54090c2c10881)))) (q (q (q (w 0x7ce50a873082bb 0x22600580270111 0x44a101c1f910f9 0x6a089c19d1256) (w 0x15940668183091a 0x1bcc15282850502 0x17ac0d8811300e6 0x80c2b682af070e)) (q (w 0x3dc550420d8112 0xdc419b808b094e 0x26dc42283bd077e 0x319c41181ef038a) (w 0x1cc03c806f041a 0x6c4101811300be 0x2c24281530112 0xe1c2f5842b114e))) (q (q (w 0x2161b2808481ef 0x8440e283b30aca 0x21a4665856d054a 0x3dc3dc884910ce) (w 0x14dc15786550de6 0x121400581530112 0x1594042856281ef 0xa9432a86f30422)) (q (w 0x3de07b817c810b 0x8362e887db0299 0x1f641de83710115 0x1cc45f801b136e) (w 0x1fa43f3820d00be 0x3dc3d087db0f0a 0x70414140f78112 0x2e740ed81f103d2)))))) (q (q (q (q (q (w 0x1f3442e887108f2 0x6c4346842b114e 0x192107c3870bd6 0x1592032c42b114e) (w 0x25c152801b091a 0xe1c37182af0de6 0x60c08980730ada 0x83c15282850502)) (q (w 0x83e0d883870bd6 0xcdc02f807906b9 0x83c0b589af0aba 0x4340b5c42b114e) (w 0x144c0218420841f 0x130c37c80e70026 0x5a400a855c8087 0x154c346823d0086))) (q (q (w 0x25940d88b9d135e 0x265c3ce87970f3e 0x83c3c087910f2a 0x1b8c2f5842b114e) (w 0x97423d4015870e 0x9b2000c09f0002 0x11400081b30032 0x6744958349027e)) (q (w 0x61c386e30aa6 0x402f8377117d 0x17143f38c830fc2 0x1f7c3c281430fd2) (w 0xe1c37180150f42 0x6044800b01ee 0xa1c14d80d7054d 0xe1c2f581b10502)))) (q (q (q (w 0xcf40e58cd48033 0x26bc25184cd06c2 0xcdc5b340458362 0x14420e841f0db2) (w 0x27e0d880bf01ae 0x11424582a103a9 0xaa410386c30ce2 0x1bc03985990a6e)) (q (w 0x8f408980791212 0x27c1428019046a 0xe1c2f5842b114e 0x3de00c81830362) (w 0x50e1a480c302b9 0x50c0aec06903e5 0x54c04480f71996 0x3de242800b0002))) (q (q (w 0xc640ed82e50125 0x2424157865503de 0x1e041c385eb0856 0x1c72049c1c50f22) (w 0xf1c50a809300ce 0x3dc3ca83250362 0x2c000848502a6 0x17c0d8806480cf)) (q (w 0x71c0b480428127 0xa14143809b04b6 0x9b41b081870392 0x205c3d484791a92) (w 0x1bc049881d104a 0x6c4089807300f2 0x10ac45385990a6e 0x17ba021c3870bd6))))) (q (q (q (q (w 0x5b4263873102e6 0x107436c85a90536 0x2fc06180510eaa 0x6744958349152a) (w 0x24e02188490f72 0xe41ac80db072d 0xc04880050012 0xcbc10a8379042e)) (q (w 0xef41df82d30a82 0x332c2c482250472 0x1a40ae881b0e62 0x10c049805f00f2) (w 0x17c03287948007 0x141d5878a800b 0x25940d889af0aba 0x10ac45380030f2a))) (q (q (w 0x2c000808900ce 0x5b450a87208007 0x1f6c3d081530f46 0x62c45f40058f0a) (w 0x143f0820d00be 0x1f7c3c2842b114e 0x121404480010006 0x47414640018016)) (q (w 0x13e435688450322 0x75c13781f90402 0x9640ed818101ca 0x415786d50caa) (w 0xe08980730362 0x1605788590525 0x1ab4143809b03ae 0x14406b86a703f2)))) (q (q (q (w 0x44c0d880730006 0x674495800104b2 0x10ac48482af0caa 0xe08683870bd6) (w 0x169414280bf09c1 0x163c0cd8be90536 0x1445a28cd48013 0xe1c2f581b10012)) (q (w 0x12d416d40098b1e 0x218c55185390eaa 0xc09685090012 0xabc36a86550002) (w 0x260cf8c608007 0x4e2005c485037d 0x218c0ce892b0362 0xc00481e50016))) (q (q (w 0x1782001c001090a 0x7b410e400b83c2 0xe62cb8cd10542 0x1e443ca87990362) (w 0x412c80030f02 0x10ac48482af0caa 0x12d429c400389ce 0x4b42c785090b5e)) (q (w 0x1e842d880e90fce 0xa2a032c29b0fb6 0x7941b8821d0116 0x1fa40048ae305f2) (w 0x26dc45c87d900ca 0x334402f806f117e 0x1e143f1859708ae 0xc3d087db0fbe))))))) (q (q (q (q (q (q (w 0x412c848509ce 0x242415786d50caa 0xd8406940038856 0x352413681f10013) (w 0x8741d384f90506 0x334405782a109e2 0xdc104806d04de 0x242415786d50caa)) (q (w 0x19e0d8842b114e 0x12ec12380d30505 0xd8424681f10302 0x9b421588a71a92) (w 0x3c12f806d8362 0x1bc005400f802e 0x157427c820100da 0x334405782a1043a))) (q (q (w 0xabc36a86550b2e 0x2e0d8842b1212 0x2c3e0885100a9 0x6c4033800f0b32) (w 0x10ac453890904b2 0x78c1048866801f 0x165c66882a505ca 0x195400787b910c6)) (q (w 0x155a007c2af0daa 0x5a411e82870132 0x12ec10e855d0026 0x1e5c4b281b11a92) (w 0x3c3c887950f32 0x10ac453890904b2 0x3e1c386e30bd6 0x86c19b8bc301cd)))) (q (q (q (w 0x10ac45382d514f6 0x263c136401780be 0x5bc51c81f506e2 0x5c3f382090fd2) (w 0x115c172805f117e 0x1f8c2e287e10b2e 0x1e843ed87df0f0a 0x17444e38003001e)) (q (w 0x10aa001c0010856 0xafc05e400f93f2 0x4bc4db80d880ab 0x1cbc02f82f91036) (w 0x7ec49581af0352 0x6740ed800f0266 0x21243dc800104b2 0x1d52033c8690f2a))) (q (q (w 0x7940438055022a 0xc000848500ce 0x19c290812c80cf 0x19e08680030002) (w 0x1484573856b060d 0x37c172831880db 0x7740f280190462 0x6603382af0caa)) (q (w 0xa8417c885903d5 0x6040fe813303f2 0x10ac48481b103ba 0x1fa044c4e70406) (w 0x64044407f819a 0x66033800104b2 0xa8c04380550e7d 0x12140ee81fd03ca))))) (q (q (q (q (w 0x6403380030002 0x77200cc01902fa 0x644df808983ca 0x66001848500ce) (w 0x341445f4067836a 0x4b410f829100be 0xdc4df852103ca 0x64215890900ce)) (q (w 0x660018001090a 0x7a40f881a90381 0x242400782210692 0x5cc3aa40678856) (w 0x7f41b382a30eea 0x96403380690e62 0x443488490f72 0x19e00c88610f2a))) (q (q (w 0xc03380270219 0x38c100831880cf 0x19c4362804508f2 0x1e40b882070c3e) (w 0x6c429b807f00e6 0x10602081810b32 0x1043cb80751a91 0xabc32a81dd0aba)) (q (w 0xe1c2f5842b114e 0xc00c801500ce 0x67c0208ace802b 0x19540ee855d01e2) (w 0x17ac21588a7055e 0x19c00a85b1070e 0xe00c80030002 0x7c40f480970515)))) (q (q (q (w 0x242400782210692 0x561c386e30856 0xcdc27981f504d9 0x22fc1de83bf06e2) (w 0x174412c801500be 0x1f7c3ed842b138e 0xc3f085c50f0a 0x1754000c0010032)) (q (w 0x564a880528007 0x1dd42f781450631 0x5402888bd0196 0x26dc1df883d066e) (w 0xc02f80690e62 0x21a43dc853709ce 0x408482451036 0xabc2b680848007))) (q (q (w 0x7142ea815d10ce 0x212443480031996 0x12140a985370f72 0x89c20e40038002) (w 0x6c39c40159166 0x66034871f0e5a 0x44c02f89b50029 0x5608481c9017e)) (q (w 0x208c02a810f010d 0x205c3a587a90036 0x44c1228015104a 0x72406680c303a2) (w 0x6c19d40158212 0xcdc4d781850916 0x27c1018019077e 0x229c089805f03a2)))))) (q (q (q (q (q (w 0x72406680c30856 0x6c09088228083 0x205c3a587a9194e 0x14400a8041104a) (w 0x74406b80c3019a 0x91400181130392 0x12140a980010212 0xdc40a4878e8007)) (q (w 0x408485071872 0x563ca8089090a 0x2d4028811b036d 0x141c1b88393085a) (w 0x26d426181e5010e 0xabc32a84850002 0x67435180150f16 0x55200dc0030f2a))) (q (q (w 0x5e4600404187f6 0x1e2c3ca8c910082 0x141c08d83928083 0x12144da810f010e) (w 0x2dc020805102fa 0x17ac00a878b0036 0xe1c34a86a3114e 0x4001819d0856)) (q (w 0xef406387d88007 0x1a8c09f805f136e 0x9140ce87d51256 0x408480030f0a) (w 0x1ab417a81648007 0x218c2cb8081037e 0x139c3dc884910d2 0x107200ac2af0caa)))) (q (q (q (w 0x26d45fa80a5015a 0x1a9c02881c9017e 0x6e084819d1256 0x7bc1d886ad0525) (w 0x6c23a88170f52 0x33403780150362 0x9140e481d1027e 0x24ac0008109090a)) (q (w 0x24241578655033a 0xc1c385eb0856 0x1ab417c81ea802b 0x1e640d881ef0762) (w 0x1e043c887950f3e 0xabc32a84e7002a 0xe1c2f5842b1212 0xabc32a801f0006))) (q (q (w 0x121408789be8007 0xa7413e8292802b 0x6e66883b10d5a 0x7e3dc884910c6) (w 0x29c61c88b30311 0x12144da8a4b0666 0x7e435680048083 0x6c402081d703de)) (q (w 0xabc32a81d1003e 0xe1c2f5842b1212 0x72406b8051019a 0x674495813f00be) (w 0x40848003002a 0xec410080e2800b 0x1ea41548621043a 0x1bc0028ca908ea))))) (q (q (q (q (w 0x195448480cd027e 0xabc21581c91256 0x4241228015033a 0x1600184e70002) (w 0x1e640a98ced0df9 0x24242f581ef0072 0xabc21583870caa 0x7e3c8878109ce)) (q (w 0x11639f83c30269 0x143ca81b1003d 0xada002c003090a 0x33c06281f70c8a) (w 0x1e8c02081c500a2 0x98407480650fce 0x17c03781950b2e 0x24ac36a813f02a2))) (q (q (w 0xabc0e481d10faa 0x4242428245033a 0x1f6c3d085b109ce 0x543f187df0f0a) (w 0xe00280010006 0x352413684b901a5 0x26bc00484a2800b 0x10ac45387c10042)) (q (w 0x3425f40098362 0x724061819d1256 0x10c0b540158212 0x7e0008003002a) (w 0x7c00481ef0015 0x4fc03780150362 0x408482450392 0xe1c2f5819d1256)))) (q (q (q (w 0x1c40be400b8006 0x10ac4538d49096a 0xc00587950f2e 0x16c401380f08017) (w 0x160d88004802b 0x1442681ef0071 0x6c400a8009015e 0x4fc061806f097e)) (q (w 0x4240e4800d048a 0x22ec31782af0caa 0xe1c4f185d10c82 0x7f40e5802a800b) (w 0x3524371801303f2 0x76c0f4838713c6 0x174432081b103de 0x6c42e8862f0442))) (q (q (w 0x1e043c8879712ca 0x2c2d880050f2a 0xfda002c0030002 0x165c0958261002e) (w 0x1b8c157865519a2 0xd140304009870e 0xefc1de83971b0e 0x9c0ef88b70a56)) (q (w 0x1f7c2e280090fc6 0x17c12287d50fc2 0x25c15486ed0c6a 0x4fc1c386e30392) (w 0x174445d80010212 0x143c287a10006 0x86c20240098b62 0x278c3f1816f1472))))))))) (q (q (q (q (q (q (q (q (w 0x171404689cb070e 0x1fa402f87e10fbe 0x1f5402f800901ba 0x1e143ef8245027e) (w 0x22ec4f180050b8a 0xc08485d1070e 0x6c40f40018002 0x3340288943102e)) (q (w 0x1cc02f81c90d4e 0x22ec157865500f2 0xe2e8862f015e 0x165c35684f90525) (w 0x18bc15786d50caa 0xa1412d80058ba2 0x1904039807f050e 0x262e8862f015e))) (q (q (w 0xf041be83370865 0x39c27783710736 0x1602005c08d1396 0x2c5508235053a) (w 0x1bc02f81710ce6 0x86c0a7807900e6 0xd7c117400b8352 0x16040ab80ab07f2)) (q (w 0x2c04d809d1502 0x13e40f3850f0a1a 0xabc36a80090436 0x18bc057819d0d2a) (w 0x33fa004c14f0ba2 0x2d4430e800d82ee 0x144004861504de 0xc02f847f1286)))) (q (q (q (w 0x63c0c840098002 0x11643b540138d86 0xaa4147810b102a 0x165c356829d0026) (w 0x205c40f8cd103f2 0xabc36a865500f2 0x174431780af1176 0x4740094015829e)) (q (w 0x2d4430e829d107e 0x33440fc85970d5a 0x24435884d09e2 0x126c0578003002a) (w 0x1954039847f0002 0x174431782af0daa 0x21640b4821c8013 0xa140f782a50542))) (q (q (w 0x2c10281e6802b 0x86c619813300a2 0x18bc0398015034e 0x11fc02585d10c82) (w 0x5cc678400b829e 0x42c2c087bb134a 0x1a40a7800b0136 0xdb2005c47f0096)) (q (w 0x562e888bb0d4e 0x6040c1817f05dd 0x18bc02f80150016 0x208a005c5d10c82) (w 0x13c200bc07903f2 0x2402580170016 0x11fc00082af0caa 0x2e39782208013))))) (q (q (q (q (w 0x6e1a485d10c5e 0x2a8c02240098012 0x243cc82af0caa 0x8613c80a2803f) (w 0x1874110800b0f1e 0x1e340548cd116a2 0x1e6400f878b0806 0xabc32a847f0002)) (q (w 0x7e00485d10c5e 0x7c015c04b02f9 0x7e004847f0002 0x2423f802b0001) (w 0x2a8c0bc873e8083 0x3ec3cc82af0caa 0x24020801f0087 0x9f40688004808b))) (q (q (w 0xefc19b81550022 0x187414e878f07a6 0x1e340548cd116a2 0x1043cc80450806) (w 0x195434a801f00be 0x243c082af033a 0xaea002c47f0002 0x107c19b82431816)) (q (w 0x240bc8cc28013 0x5b43908349017e 0x1c3a004c7db0f42 0x1c8400487d502f2) (w 0x6741a4816d0cfe 0x1f6c3d087850002 0x22fa004c0050fc2 0x14000800901f2)))) (q (q (q (w 0x261348194800b 0x4602781f90df9 0x80401c82790c25 0xa7432a862f0dc6) (w 0x165c1c3800f0542 0x7e40fe82af0ba2 0x1e0427385b10936 0x1e6400080050f22)) (q (w 0x44021401f8022 0x1cbc0104041803e 0x18bc4a180390f1a 0x1744054829d0caa) (w 0x56c3c781fd055e 0x1e6400f805f0082 0x139c3c087910022 0x13d2008c001000a))) (q (q (w 0x4c407f88830caa 0x8622a8270803f 0x220c60884b30ed5 0x7ec27a88150caa) (w 0x2fc06b80510042 0x140088001003e 0xdc2118ca6803f 0x3ec4118d4100da)) (q (w 0x44000801f00f2 0x148454e8005009e 0x4200fc001000a 0x9d402840218036) (w 0x4400b8020806f 0x15c22a88148083 0xa8414e8013051e 0x1b5445d814f0536)))))) (q (q (q (q (q (w 0x174400181950b2e 0x205c2cc849b055e 0x8423a80790f52 0x44000801f0082) (w 0x2a0419f8100803f 0x4c31b82a907ae 0x18bc36a80af09f2 0xabc150829d0d2a)) (q (w 0x6542cb819d0ba2 0x3400a401380e6 0x17c0ad80130c2a 0xd340288027006e) (w 0x4002849b0b32 0xde00f83a70022 0x7c020c34d0001 0x4e0fc80128087))) (q (q (w 0x424d802104de 0xdc00f83a70022 0x16a010c04300a2 0x197c67688450966) (w 0x8402385d10392 0xdc021805101ae 0x40028011003e 0x1e1445f820c8023)) (q (w 0x47a010c011003f 0x17c14d88b9139a 0x1e14010845703fa 0x1400887db0f42) (w 0x115c3c240218002 0xde00887db0f42 0x288c00484eb0fc5 0x443c28021006e)))) (q (q (q (w 0x154a002c001000a 0x88413c81e516ea 0x165c28485b3001e 0x17443178081032a) (w 0x1e64004c3870dc6 0x126c00d87810f3e 0x762007c001000a 0x4626785ad0536)) (q (w 0x42010c1150e7d 0x4008c5d10cbe 0x6c0be800f006f 0x9e404e80aa801f) (w 0x16cc0c880390552 0x18bc28c82a1053a 0x2040ca85970cbe 0x126c23a85d10006))) (q (q (w 0x16e403c87a9102e 0x3c0028079104a 0x3c00b800109ce 0x3ec0bb83528087) (w 0x142e8865f08ea 0x5f40078043006e 0x359c040400f8086 0x1e423a87a9104a)) (q (w 0x14000849b0036 0x5c00d4037801e 0x11fc00080370096 0x16ec0404017801e) (w 0x1e04000849b0f32 0x143cf800f0037 0x11fc000802b002e 0x882007c017001e))))) (q (q (q (q (w 0x11dc1e6855704fe 0x35c0288403148e 0xd2431786e3017e 0x3a00bc5d1070e) (w 0xde02f80011286 0x1852009c3a70025 0xdc0288013001a 0x17c24d8003136e)) (q (w 0x36000800f002e 0xbe03d802f084d 0x210461583d30a09 0x4c30a802f00fa) (w 0x100c0018051029e 0x126c00b800d08fe 0x142001c001001e 0x3c1a480d7069a))) (q (q (w 0xd9c0a0400d8002 0x2a040aa83d3108e 0x26dc01b833700a2 0x5434a814f1746) (w 0x4002800f033a 0x34039806f00be 0x1cec0bc86f4801b 0x1cac08c80188027)) (q (w 0x106400986f502f2 0x12c1a4807300d2 0x14406b80050006 0x3c006847f0806) (w 0x228400440038002 0x143cf87810936 0x3c1c580030002 0x932004c0030f32)))) (q (q (q (w 0xbd42d9803904f2 0x197c04083b1032a 0x243c785d10c5e 0x126c3cc834d0f1a) (w 0x1e7c3c88781001e 0x139c0018001000a 0x416b800e8013 0x4e020800e801b)) (q (w 0xc1c28482fb0165 0x5d43b0879d08da 0x265c3ce84390e7e 0x1e3c009878d0956) (w 0x1e7c0078009001a 0x260018001000a 0x14001879f0036 0xc004847f0056))) (q (q (w 0x5e41aa40038002 0x36001801e8013 0x197c38883c50ecd 0x3e3f487e30ba2) (w 0x288a009c003000a 0xf4c3a2814b02f2 0x1d9c3ec8ac70222 0x12ac38882d70fce)) (q (w 0x98a00ac34d00a2 0x6743518b390dd6 0xd340288013002a 0x140018785001a) (w 0xce401640018002 0x14e44284003812a 0x1cca002c48d091e 0x165c060895b02ee))))))) (q (q (q (q (q (q (w 0xabc36a8599032a 0x4140758000801b 0x13dc10980de8003 0xb0c2e380330276) (w 0x153c30b851f028e 0xa8c3ea401380c6 0x3fc29f40158e96 0x1e1200bc0010092)) (q (w 0x174200cc73f0546 0x2e43ec401b82ce 0x1dc0e787110ece 0x7f400a800101fe) (w 0x5607581fd0032 0x28200cc0b90ecd 0x41400a401f8002 0xae1518194802b))) (q (q (w 0x3b2009c0010025 0x172016c19503a6 0x40d2402f8002 0x3ac18e803e8067) (w 0x3f421f40378002 0xde00080eb006e 0x87c0f28ca50191 0x1ad2020c30500be)) (q (w 0x227402083e301fa 0xdc5b78cd10caa 0x400a80eb0076 0x2c9c0de8c2a806f) (w 0x168c0a887150686 0x407584810d12 0x196c1a885cc8083 0x4f45ca815100b2)))) (q (q (q (w 0x10600084810082 0x1440098b6f0059 0x5402080eb006e 0x103c231817a8027) (w 0x4c290802707a2 0x52009c0150082 0x19ec011402d869a 0xb424180150a9e)) (q (w 0x652011c0010026 0x3ac01d802316de 0x2bdc02c40238002 0x1ec1f4815f00d6) (w 0x120c0b180270892 0x540008023005a 0x40b040238026 0x10607586f5006f))) (q (q (w 0x70c08b844d0815 0x10400984830cea 0x3ac37a80230002 0x1b54002814c8027) (w 0x2e3a011c2af0ba2 0x15d40d140418902 0x10e00085a90b5a 0x1cfc3c2802b0f31)) (q (w 0x1d642858080808b 0x4543a0875f0eae 0x9400e8014808f 0x343f4401d8002) (w 0x11434d80470fc6 0x174431788bb015e 0x3ac01683af003a 0x36008849b0026))))) (q (q (q (q (w 0xe2c0918c6b0149 0x54009807b0002 0xfa40b1899a8023 0x11a00ec00101d6) (w 0x11400780010036 0x44241801d075e 0x3e006801301d6 0x31ac0cb81930851)) (q (w 0x1ec1c586b70246 0x7401840118002 0x3c008848307ce 0x3400980150002) (w 0x7600d8754801f 0xa4a016c0010056 0x1bc15582f90516 0x165c08c862f00e6))) (q (q (w 0x17441a48159032a 0x1d143ef87d90fd2 0xb601687a10fb6 0xe741f180fd08a5) (w 0x4075805f1172 0x1cfc01587848063 0x1f8c09287588057 0x1e140798794808b)) (q (w 0xebc022802d0e7e 0x3341508292808b 0x2bc0da8261198a 0x1b543178073000a) (w 0x17440ca85970046 0xac075802d055e 0x407580450076 0x4e007800d0026)))) (q (q (q (w 0x1604039806f0951 0xa8c37883490392 0x76000801d0002 0x8e43d1402b811e) (w 0xb600081270b6e 0xb4241803105f9 0x17440b68721142a 0x3ac01587a10fb6)) (q (w 0x3bc00a800d0026 0x740104013802a 0x72200ac0eb075e 0x543c287d90342) (w 0x340078013075e 0x41407586f501d6 0x3fc0b3881a801b 0x6a007c0010ba2))) (q (q (w 0x4dc02c40138002 0x12041f4815f0052 0x9ec19a40158002 0x4240857b163a) (w 0x51c29486868037 0x4105851f0696 0x760008063001a 0x632010c32b0399)) (q (w 0xe2c03d812314d6 0x4dc1764029971e 0x3433c83e901b6 0x35c007402b8002) (w 0xc84390400f80a2 0xc66cf80a4805b 0x6ac17a82f90c1d 0x3d41ab83dd084a)))))) (q (q (q (q (q (w 0x35c00b403b801a 0xe3c02c8452802f 0x342c28180e10192 0x4006804d0a4a) (w 0x11e00080ba808b 0x340bc836f06ad 0x11c06b81070362 0x1f5400880288097)) (q (w 0xec34082730006 0x288c3b3832105f6 0x1fa438887df0e42 0x402587a10fb6) (w 0x10bc023859909ce 0x14400e800d02f2 0x2a3c04140118056 0xc145c483a302f2))) (q (q (w 0x4010802f0192 0x31ea010c00d008e 0xbc48980b1008a 0x82c01081750242) (w 0x86006801d0002 0x4c0ba81790611 0x11c010805101ae 0x86008800d003a)) (q (w 0x44417d82730451 0x1f643f487110ece 0x34008801d0042 0x318200bc0170023) (w 0x69c0f28b9f0332 0x1d9c17d86af0cb2 0x5c3f48711117e 0x54028801b0082)))) (q (q (q (w 0x113400880010902 0x36c09b8444802b 0x34000867907d2 0x3ec30d8308802f) (w 0x3406b817502f2 0x9cc34080028037 0x5e439083210abe 0x22fc3ea876705f6)) (q (w 0x1f6c3f487110fbe 0x10bc006801b0f42 0x6240c68c388007 0xe2c03d812318d6) (w 0x5400b80510006 0x442738001089a 0x94017800e8007 0x1f52007c0010006))) (q (q (w 0x3c3ec87110032 0xa94666400f8006 0x1c6a00ac42506ae 0x1cac1198cf1073e) (w 0x5c0348014802f 0xf2402880d7002b 0x94006817902ea 0x4a400640178002)) (q (w 0x22f401840198002 0x7e439c40198032 0x6c03480228037 0x4c18440198032) (w 0x5e419880d5017e 0x94006801902ea 0xc00780170002 0x5e4006400f8022))))) (q (q (q (q (w 0x5d40bc8014802f 0x34007805101ae 0x400180250022 0xd6c01e8034801f) (w 0x186414881b301c6 0x17843f182210bea 0x3a42fb89090322 0xb9417b82f30562)) (q (w 0x6ec2e486dd0c0e 0x288c1908c1104e6 0x3d42d881790e42 0x1f6c3d084e7001a) (w 0x1d9c08887df0fce 0x3c3ec81b50e22 0x40088003004a 0x3e17d84068007))) (q (q (w 0x16b43cc84d909bd 0xa6c236829d0072 0x10ac0fe86551212 0x1243ca81b1055e) (w 0xc3c087910f0a 0xe07584e70002 0x45c003803f00b9 0x1e00086750386)) (q (w 0x4614d844b0085 0xd240348cf103f9 0x7c028801581ae 0xdac01b800d02f2) (w 0x1a00cc00d02f2 0xb2003c027089a 0x5400ec7a10fb6 0x1a6a00ac5d100a2)))) (q (q (q (w 0x242400d80690016 0x2e0ce892b0856 0x120c00385d1003a 0x340bc80030032) (w 0xdc24180068033 0x1e001801902fa 0x1252008c01103f9 0x64200cc0110002)) (q (w 0x14057872b051e 0x1a40a782a1053a 0x6e436a89091256 0x6740d681b503fa) (w 0x7fc36d82af0856 0x5c00c80510d8e 0x341058bcf0022 0x52002c001000e))) (q (q (w 0x140198011802e 0x441a6800100ba 0x3240814005800a 0x600083e70896) (w 0xdac06b8013020d 0x14241800100a2 0xc82000c0170006 0x123c17d871b0ec6)) (q (w 0x16a42b584710ade 0x5d40fe8d8f0536 0x24a449585d1001a 0x5c003808d033a) (w 0x5e400540018002 0x22000c001001a 0x3400087a10fb6 0x1e7c00781328003)))))))) (q (w 0x3ac00680070002 0x20a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h23 h24 h32 h40 h55 h59 h61 h95 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u110 (R u98 Z2160 98) 110),Z3460⟩,⟨Z344,(R (R Z1363 u31 31) u59 59),Z2525,Z3688⟩,⟨(R Z591 u16 16),Z1535,(R Z2749 u119 119),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2992,Z3961⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨(R u65 Z440 65),(R u32 Z1399 32),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),Z2781,Z3901⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R Z3096 u59 59),Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1256,(R u110 Z2307 110),Z3579⟩,⟨Z516,Z1440,Z2657,Z3794⟩,⟨Z671,Z1777,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3920⟩,⟨(R Z964 u87 87),(R (R Z2010 u111 111) u119 119),Z3221,Z4009⟩⟩,⟨⟨⟨Z302,Z4153,Z302,Z302⟩,(R u18 Z1299 18),(R u112 (R u110 Z2370 110) 112),Z3620⟩,⟨Z547,(R u95 Z1487 95),Z2696,Z3835⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z3940⟩,⟨(R u82 Z1011 82),Z2091,Z3323,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1100 u24 24),Z2177,Z3465⟩,⟨(R u40 Z366 40),(R u95 Z1368 95),Z2541,Z3703⟩,⟨Z618,(R Z1552 u96 96),Z2753,Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,Z2998,Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1229 u87 87) u96 96),Z2239,Z3539⟩,⟨(R u65 Z447 65),Z1404,Z2623,Z3763⟩,⟨Z651,(R u98 Z1735 98),Z2788,Z3907⟩,⟨(R u23 Z922 23),(R u40 Z1959 40),(R (R (R Z3120 u108 108) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,(R u112 (R u110 Z2356 110) 112),Z3591⟩,⟨Z521,(R Z1446 u96 96),Z2670,Z3803⟩,⟨(R u110 (R u80 Z701 80) 110),Z1781,Z2920,Z3926⟩,⟨(R u18 Z974 18),(R (R u40 Z2033 40) u48 48),(R u63 Z3235 63),Z4013⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4157,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1316 82),(R u110 Z2380 110),Z3639⟩,⟨Z556,(R u32 Z1502 32),Z2710,Z3841⟩,⟨(R u80 Z804 80),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3945⟩,⟨(R u23 Z1027 23),Z2102,Z3328,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4101,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R Z2193 u59 59),Z3491⟩,⟨(R Z402 u104 104),(R u95 Z1373 95),(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨Z622,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2761,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,Z3007,Z3973⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,Z1235,Z2289,Z3553⟩,⟨Z455,(R u32 Z1412 32),(R (R Z2645 u119 119) u123 123),Z3774⟩,⟨Z657,(R u98 Z1740 98),Z2802,Z3912⟩,⟨(R u23 Z935 23),Z1976,Z3177,Z3997⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4145,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,(R u110 Z2361 110),Z3602⟩,⟨Z528,Z1455,Z2679,Z3817⟩,⟨Z739,Z1791,(R (R Z2933 u59 59) u61 61),Z3932⟩,⟨(R u82 Z997 82),Z2070,(R u63 (R u32 Z3268 32) 63),Z4034⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4161,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1325 82),(R u63 Z2399 63),Z3651⟩,⟨Z560,Z1510,(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R u112 (R u80 Z812 80) 112),Z1852,Z2969,Z3953⟩,⟨(R u23 Z1039 23),(R Z2112 u97 97),Z3339,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),(R u98 (R u82 Z2587 82) 98),Z3725⟩,⟨Z631,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2768,Z3895⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1906 34) 40),Z3071,Z3977⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4125,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1247,(R (R Z2299 u46 46) u61 61),Z3572⟩,⟨Z472,Z1424,Z2653,Z3789⟩,⟨Z664,Z1763,(R (R Z2881 u24 24) u55 55),Z3916⟩,⟨Z951,(R (R Z2006 u104 104) u111 111),(R (R Z3200 u46 46) u61 61),Z4005⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1288,(R u110 Z2365 110),Z3616⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),Z2690,Z3829⟩,⟨(R Z750 u31 31),(R Z1796 u97 97),Z2946,Z3936⟩,⟨(R u82 Z1007 82),Z2083,Z3317,Z4040⟩⟩,⟨⟨⟨(R u23 Z320 23),Z4165,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1343,Z2499,Z3682⟩,⟨Z569,(R u32 Z1515 32),Z2736,Z3861⟩,⟨(R u112 (R u80 Z821 80) 112),Z1867,Z2977,Z3957⟩,⟨Z1069,(R u34 Z2131 34),Z3434,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R u110 (R u98 Z2161 98) 110),Z3462⟩,⟨(R Z347 u87 87),(R (R Z1364 u31 31) u59 59),(R Z2537 u97 97),Z3691⟩,⟨(R u80 Z597 80),Z1536,(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2994,Z3962⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2227,Z3528⟩,⟨(R u65 Z441 65),(R u32 Z1400 32),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),Z2782,Z3902⟩,⟨(R u82 Z914 82),(R u110 (R u98 Z1948 98) 110),Z3112,Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1259,(R u110 Z2309 110),Z3582⟩,⟨Z518,(R Z1441 u96 96),Z2664,Z3799⟩,⟨(R (R Z694 u16 16) u46 46),Z1778,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3921⟩,⟨(R Z966 u87 87),(R u40 Z2021 40),(R u110 Z3222 110),Z4010⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4154,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u18 Z1303 18),(R u112 (R u110 Z2371 110) 112),Z3632⟩,⟨Z548,(R Z1498 u125 125),Z2697,Z3837⟩,⟨(R u95 (R u80 Z758 80) 95),(R u40 (R u34 Z1811 34) 40),(R (R Z2960 u123 123) u125 125),Z3941⟩,⟨(R u82 Z1012 82),Z2093,Z3324,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2183,Z3467⟩,⟨(R (R Z374 u16 16) u24 24),Z1369,(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨Z619,(R u127 (R u95 Z1592 95) 127),Z2755,Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),Z1892,Z3001,Z3969⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1230 u87 87) u96 96),Z2243,Z3540⟩,⟨(R u65 Z449 65),(R u32 Z1406 32),(R (R Z2641 u119 119) u123 123),Z3765⟩,⟨Z652,(R u98 Z1736 98),Z2793,Z3908⟩,⟨(R u23 Z924 23),(R u40 Z1965 40),(R (R Z3121 u108 108) u123 123),Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1271,(R u112 (R u110 Z2357 110) 112),Z3593⟩,⟨Z522,Z1447,Z2671,Z3806⟩,⟨(R u110 (R u80 Z713 80) 110),Z1782,Z2921,Z3928⟩,⟨(R u18 Z985 18),(R (R u40 Z2037 40) u48 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4014⟩⟩,⟨⟨⟨Z309,Z4158,Z309,Z309⟩,(R u82 Z1319 82),(R u63 Z2394 63),Z3641⟩,⟨Z557,(R u32 Z1503 32),Z2719,Z3847⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1829 98),Z2965,Z3949⟩,⟨Z1032,Z2103,Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R Z2194 u59 59),Z3493⟩,⟨Z406,(R u95 Z1378 95),(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨Z625,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2762,Z3884⟩,⟨(R u82 Z901 82),(R Z1900 u97 97),Z3015,Z3974⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1236,Z2291,Z3559⟩,⟨Z459,(R u32 Z1413 32),(R (R Z2646 u119 119) u123 123),Z3784⟩,⟨Z658,(R u98 Z1742 98),Z2804,Z3913⟩,⟨(R u23 Z936 23),(R Z1984 u55 55),Z3195,Z3998⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4146,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1282,(R u110 Z2362 110),Z3613⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),Z2680,Z3823⟩,⟨(R (R Z747 u16 16) u31 31),Z1792,(R (R Z2934 u59 59) u61 61),Z3933⟩,⟨(R u82 Z998 82),Z2076,(R u63 Z3269 63),Z4036⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4162,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1329 82),(R u63 Z2401 63),Z3665⟩,⟨Z564,(R u32 Z1512 32),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R u80 Z814 80),Z1854,Z2971,Z3954⟩,⟨Z1048,(R Z2114 u97 97),Z3341,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1141 23),(R (R Z2218 u108 108) u111 111),Z3510⟩,⟨(R u1 Z423 1),Z1394,Z2594,Z3733⟩,⟨Z632,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2776,Z3896⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3085,Z3978⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,Z1248,(R (R Z2300 u46 46) u61 61),Z3575⟩,⟨Z486,Z1429,Z2654,Z3791⟩,⟨Z666,Z1764,Z2898,Z3917⟩,⟨Z952,(R (R Z2007 u104 104) u119 119),(R (R Z3201 u46 46) u61 61),Z4006⟩⟩,⟨⟨⟨Z276,Z4150,Z276,Z276⟩,(R u18 Z1290 18),(R u112 (R u110 Z2367 110) 112),Z3617⟩,⟨Z542,(R u95 Z1474 95),Z2691,Z3830⟩,⟨(R u80 Z752 80),Z1799,Z2947,Z3937⟩,⟨(R u82 Z1008 82),Z2086,Z3318,Z4042⟩⟩,⟨⟨⟨Z330,Z4166,Z330,Z330⟩,Z1344,Z2511,Z3683⟩,⟨(R Z586 u16 16),(R u32 Z1516 32),Z2745,Z3864⟩,⟨(R (R u80 Z824 80) u96 96),Z1872,Z2978,Z3958⟩,⟨(R Z1070 u87 87),(R Z2140 u46 46),Z3445,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),Z2170,Z3463⟩,⟨Z353,(R (R Z1366 u31 31) u59 59),(R Z2538 u97 97),Z3696⟩,⟨(R u80 Z608 80),Z1546,(R Z2751 u125 125),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z2995,Z3964⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2232,Z3536⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨Z643,(R u34 Z1719 34),Z2783,Z3904⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,(R u110 Z2311 110),Z3586⟩,⟨Z519,(R Z1443 u96 96),Z2665,Z3800⟩,⟨(R (R Z695 u16 16) u46 46),Z1779,(R (R Z2911 u104 104) u128 128),Z3923⟩,⟨Z970,(R u40 Z2027 40),(R u110 Z3223 110),Z4011⟩⟩,⟨⟨⟨Z305,Z4155,Z305,Z305⟩,(R u18 Z1306 18),(R u110 Z2374 110),Z3633⟩,⟨Z551,Z1500,Z2699,Z3839⟩,⟨Z761,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z3942⟩,⟨Z1023,Z2094,Z3325,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2188,Z3488⟩,⟨(R u80 Z384 80),Z1370,(R u34 (R u18 Z2557 18) 34),Z3708⟩,⟨Z620,(R u127 (R u95 Z1595 95) 127),Z2756,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z1893,Z3003,Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1232 u87 87) u96 96),(R Z2249 u48 48),Z3542⟩,⟨(R u65 Z450 65),(R u32 Z1407 32),(R (R Z2642 u119 119) u123 123),Z3771⟩,⟨Z654,(R u98 Z1737 98),Z2794,Z3910⟩,⟨Z926,Z1971,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4143,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,(R u112 (R u110 Z2358 110) 112),Z3595⟩,⟨Z524,Z1452,Z2673,Z3813⟩,⟨Z724,Z1789,Z2922,Z3929⟩,⟨(R u18 Z986 18),Z2064,(R u63 Z3265 63),Z4015⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4159,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1322 82),(R u63 Z2396 63),Z3644⟩,⟨Z558,(R u32 Z1504 32),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨(R u80 Z808 80),(R u98 Z1841 98),Z2966,Z3950⟩,⟨(R u23 Z1037 23),Z2106,Z3335,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),(R Z2196 u59 59),Z3495⟩,⟨(R u1 Z417 1),(R u95 Z1379 95),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨Z628,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2763,Z3885⟩,⟨(R u82 Z902 82),(R Z1901 u97 97),Z3016,Z3975⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4122,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1239,Z2294,Z3560⟩,⟨Z460,Z1414,Z2647,Z3786⟩,⟨Z659,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2805,Z3914⟩,⟨Z937,Z1997,(R (R Z3198 u46 46) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4147,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1285,(R u110 Z2363 110),Z3614⟩,⟨Z530,(R (R Z1470 u31 31) u61 61),Z2681,Z3826⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),Z3934⟩,⟨(R u82 Z999 82),Z2077,(R u63 (R u32 Z3271 32) 63),Z4038⟩⟩,⟨⟨⟨Z318,Z4163,Z318,Z318⟩,(R u82 Z1332 82),(R u63 Z2402 63),Z3666⟩,⟨Z565,(R u32 Z1513 32),Z2732,Z3859⟩,⟨(R u112 (R u80 Z816 80) 112),Z1855,Z2972,Z3955⟩,⟨Z1058,(R Z2115 u97 97),Z3357,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4109,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3517⟩,⟨(R u1 Z424 1),(R u32 Z1395 32),Z2598,Z3735⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2778,Z3897⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1917 34) 40),(R Z3093 u59 59),Z3979⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4127,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1251,(R (R Z2301 u46 46) u61 61),Z3577⟩,⟨(R Z510 u66 66),Z1430,Z2655,Z3792⟩,⟨Z667,Z1768,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3918⟩,⟨Z953,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3203 u46 46),Z4007⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4151,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1293 18),(R u112 (R u110 Z2368 110) 112),Z3618⟩,⟨Z545,(R u95 Z1475 95),Z2692,Z3832⟩,⟨(R u95 (R u80 Z753 80) 95),(R u40 (R u34 Z1800 34) 40),Z2948,Z3938⟩,⟨(R u82 Z1009 82),Z2088,Z3319,Z4043⟩⟩,⟨⟨⟨Z333,Z4167,Z333,Z333⟩,Z1349,Z2512,Z3684⟩,⟨(R Z588 u16 16),Z1525,(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨Z830,Z1874,Z2990,Z3959⟩,⟨(R Z1072 u87 87),(R u110 (R u98 Z2148 98) 110),Z3452,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),Z2175,Z3464⟩,⟨(R u40 Z357 40),(R (R Z1367 u31 31) u59 59),(R Z2539 u97 97),Z3697⟩,⟨(R Z615 u108 108),(R Z1547 u96 96),(R (R Z2752 u119 119) u125 125),Z3876⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,Z2997,Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,Z2233,Z3538⟩,⟨(R u65 Z446 65),Z1403,(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2787,Z3906⟩,⟨Z917,Z1958,(R (R Z3119 u123 123) u128 128),Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1265,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z520,(R Z1445 u96 96),Z2666,Z3801⟩,⟨(R (R Z697 u16 16) u46 46),Z1780,Z2912,Z3924⟩,⟨(R u18 Z972 18),(R u40 Z2030 40),(R (R Z3225 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4156,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1311,(R u110 Z2375 110),Z3635⟩,⟨Z554,(R u32 Z1501 32),Z2700,Z3840⟩,⟨(R u95 Z767 95),(R u34 Z1815 34),(R Z2962 u123 123),Z3944⟩,⟨(R u23 Z1025 23),Z2096,Z3327,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4097,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),(R Z2191 u59 59),Z3489⟩,⟨(R u80 Z387 80),(R u95 Z1372 95),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z2757,Z3882⟩,⟨(R u18 Z890 18),Z1894,Z3004,Z3971⟩⟩,⟨⟨⟨Z146,Z4119,Z146,Z146⟩,(R (R Z1233 u87 87) u96 96),Z2276,Z3543⟩,⟨(R u65 Z452 65),(R u32 Z1411 32),(R Z2643 u119 119),Z3773⟩,⟨Z656,(R u98 Z1739 98),Z2795,Z3911⟩,⟨(R u23 Z934 23),Z1973,(R (R Z3123 u108 108) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,(R u112 (R u110 Z2359 110) 112),Z3596⟩,⟨Z525,Z1453,Z2678,Z3816⟩,⟨Z735,Z1790,Z2932,Z3930⟩,⟨(R Z995 u24 24),Z2065,(R u63 Z3266 63),Z4016⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4160,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1323 82),(R u63 Z2398 63),Z3649⟩,⟨Z559,Z1507,(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R u112 (R u80 Z810 80) 112),(R (R Z1850 u104 104) u108 108),Z2968,Z3951⟩,⟨(R u23 Z1038 23),Z2109,Z3337,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),Z2211,Z3496⟩,⟨(R u1 Z420 1),(R u95 Z1384 95),(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨Z630,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2767,Z3886⟩,⟨(R u82 Z903 82),(R Z1903 u97 97),Z3017,Z3976⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4123,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1242,(R (R Z2297 u46 46) u61 61),Z3564⟩,⟨Z471,Z1418,Z2652,Z3787⟩,⟨Z663,Z1746,Z2859,Z3915⟩,⟨Z941,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3199 u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1286,(R u110 Z2364 110),Z3615⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),Z2682,Z3827⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z3935⟩,⟨(R u82 Z1000 82),Z2080,(R u63 (R u32 Z3273 32) 63),Z4039⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4164,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1341,Z2488,Z3670⟩,⟨Z568,(R u32 Z1514 32),Z2733,Z3860⟩,⟨(R u112 (R u80 Z818 80) 112),Z1866,Z2975,Z3956⟩,⟨Z1059,(R u34 Z2125 34),Z3395,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3521⟩,⟨(R u1 Z426 1),Z1398,Z2604,Z3737⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2779,Z3898⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z1936 98) 110),(R Z3094 u59 59),Z3980⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,(R Z2302 u61 61),Z3578⟩,⟨Z512,Z1436,Z2656,Z3793⟩,⟨Z668,Z1769,(R (R Z2907 u119 119) u128 128),Z3919⟩,⟨Z963,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u110 Z3220 110),Z4008⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R u18 Z1297 18),(R u112 (R u110 Z2369 110) 112),Z3619⟩,⟨Z546,(R u95 Z1484 95),Z2693,Z3833⟩,⟨(R u80 Z755 80),(R u34 Z1801 34),Z2958,Z3939⟩,⟨(R u82 Z1010 82),Z2089,Z3321,Z4044⟩⟩,⟨⟨Z341,Z1355,Z2513,Z3686⟩,⟨(R Z590 u16 16),Z1533,(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2991,Z3960⟩,⟨Z1076,(R u98 Z2151 98),Z3458,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
