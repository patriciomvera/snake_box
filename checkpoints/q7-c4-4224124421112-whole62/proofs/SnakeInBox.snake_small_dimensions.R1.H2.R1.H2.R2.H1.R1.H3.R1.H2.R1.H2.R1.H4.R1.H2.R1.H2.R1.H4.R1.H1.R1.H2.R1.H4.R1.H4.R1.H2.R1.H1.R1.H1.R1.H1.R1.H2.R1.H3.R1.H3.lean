import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 786499) (lf 90119) (lf 90119)) (lf 12684992683) (lf 14295916693) (lf 3522871)) (node (node (lf 3288473609) (lf 128658296356966) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 8929260084949279064226) (lf 3244397)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 68726792233005) (lf 10201333784)) (node (lf 1466531) (lf 15638012103) (lf 66528306077753) (lf 13087653934))) (node (node (node (lf 581639) (lf 737358) (lf 581639) (lf 581639)) (lf 11812593830) (lf 53332287348761) (lf 3490121)) (node (lf 10134659219) (lf 31339772813337) (lf 127558852821190) (lf 3252619)) (node (lf 837755303000948874) (lf 1581121) (lf 1974385) (lf 13087506460)) (node (lf 127004935774343) (lf 128656552321218) (lf 1711436585663037532) (lf 13087719478))) (node (node (node (lf 1138699) (lf 16107044950) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 1558295504352788506) (lf 3539287)) (node (lf 30238247673875) (lf 136901614297241) (lf 136905372803303) (lf 85771570872336)) (node (lf 1319067) (lf 1630403) (lf 64329148555347) (lf 12482723875)) (node (lf 12416524455) (lf 15906611405) (lf 3293443) (lf 12482887738))) (node (node (node (lf 42333143965709) (lf 15704342624) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 138553297830044) (lf 3309923)) (node (lf 48929945346069) (lf 103366643826858) (lf 130307900334283) (lf 131951059927056)) (node (lf 10805813393) (lf 1630279) (lf 68727329415221) (lf 1876131)) (node (lf 129204227498123) (lf 114912656949392) (lf 3522845) (lf 12885639232)))) (node (node (node (node (lf 1138823) (lf 15436636262) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 16443482325) (lf 3277119)) (node (node (lf 97317584773261) (lf 138553901154406) (lf 97317584773261) (lf 97317584773261)) (lf 3691307031) (lf 893029) (lf 3408241)) (node (lf 32437539397651) (lf 139101174472861) (lf 132507057873101) (lf 128653061865496)) (node (lf 1417379) (lf 14027399305) (lf 1693419987324829752) (lf 11677728814))) (node (node (node (lf 11208417415) (lf 15435874382) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 53332287234073) (lf 3457357)) (node (lf 14161207443) (lf 66524279136281) (lf 127008761233574) (lf 3449251)) (node (lf 85835946946058649289785356) (lf 106115557171361) (lf 1657386792527724592) (lf 10469769244)) (node (lf 127005875298439) (lf 6241755211) (lf 139104664527037) (lf 12214599734))) (node (node (node (lf 2885902347) (lf 786522) (lf 2885902347) (lf 2885902347)) (lf 106114751766673) (lf 68725987057755) (lf 3473755)) (node (lf 47832447000599) (lf 136901614182553) (lf 136905372803273) (lf 100065222246416)) (node (lf 1318945) (lf 827469) (lf 1666395090623021106) (lf 1597475)) (node (lf 11879653513) (lf 1712209) (lf 3482023) (lf 12483076154))) (node (node (node (lf 774704907479523466) (lf 16912449632) (lf 774704907479523466) (lf 774704907479523466)) (lf 133603213631667) (lf 12986944727638820388896) (lf 3424615)) (node (lf 84628054144109948558278664) (lf 1548349) (lf 129758144315562) (lf 85772107743256)) (node (lf 12953329809) (lf 56630687948871) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 129205167022219) (lf 50033483997203) (lf 3260709) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 1540279456911474758) (lf 3178821)) (node (node (lf 936845489248239752) (lf 138554169589866) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107859607) (lf 1941733) (lf 3506545)) (node (lf 50031738724379) (lf 1135012671898615964) (lf 130307900154029) (lf 138548666662936)) (node (lf 125355869667490) (lf 50033081294923) (lf 136905574121688) (lf 128654538260526))) (node (node (node (lf 1122313) (lf 16643981390) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 136354006204616) (lf 3457359)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 62129454243881) (lf 3375485)) (node (lf 121508719763613) (lf 106115490054304) (lf 132507057660081) (lf 131951865233436)) (node (lf 1384489) (lf 7315496973) (lf 139104597278908) (lf 128655075131446))) (node (node (node (lf 13624254603) (lf 15704342618) (lf 13624254603) (lf 13624254603)) (lf 132504104607913) (lf 53332555767837) (lf 3375457)) (node (lf 100615582834835) (lf 1116998273120665752) (lf 9150634525732254580904) (lf 13087408144)) (node (lf 35736342732817) (lf 1745091) (lf 134156727894194) (lf 1335374)) (node (lf 15637749897) (lf 62127843434569) (lf 3244303) (lf 131953878499386))) (node (node (node (lf 5301739527) (lf 15705350250) (lf 5301739527) (lf 5301739527)) (lf 1089971177395601554) (lf 12986944727638820388896) (lf 3342697)) (node (lf 101715631349911) (lf 68723570860061) (lf 68727060930667) (lf 100065759117336)) (node (lf 864779649611399312) (lf 109964519030918) (lf 139104664576213) (lf 16643981347)) (node (lf 1417261) (lf 63228026183699) (lf 3309863) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (lf 97318524510375) (lf 1777753) (lf 3342661)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 101167352135830) (lf 1612345848116297766) (lf 3506547)) (node (lf 10537361547) (lf 483383) (lf 139104127393965) (lf 100066027552796)) (node (lf 96218610196615) (lf 50033081278475) (lf 136904768684216) (lf 138550143057966))) (node (node (node (lf 92919001325703) (lf 827478) (lf 92919001325703) (lf 92919001325703)) (lf 97318524526737) (lf 51133398278219) (lf 3408215)) (node (lf 117108525703317) (lf 106115288719513) (lf 66528037642281) (lf 3473789)) (node (lf 8117414157133615939724) (lf 581699) (lf 132506990543024) (lf 11677319203)) (node (lf 7046832169) (lf 15906480331) (lf 3187075) (lf 138550679928886))) (node (node (node (lf 909820593553113227) (lf 16912449626) (lf 909820593553113227) (lf 909820593553113227)) (lf 8855234388183685070992) (lf 139103053652125) (lf 3490145)) (node (lf 12282159251) (lf 103916399648939) (lf 1630362445917470794) (lf 9664462864)) (node (lf 53328528744465) (lf 1745101) (lf 2007157) (lf 1335386)) (node (lf 96218878664843) (lf 62128917192777) (lf 3473689) (lf 12885450816))) (node (node (node (lf 1215997189231296518) (lf 16242221170) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 4094107701) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 101715631349897) (lf 106115557187757) (lf 68726792478765) (lf 13087473688)) (node (lf 417827) (lf 7047028745) (lf 1135041812513980628) (lf 100067235512366)) (node (lf 4094042157) (lf 102762974726248130400632852) (lf 3162419) (lf 704579))))) (node (node (node (node (node (lf 286727) (lf 1597536) (lf 286727) (lf 286727)) (lf 11611234445) (lf 14832836821) (lf 3211577)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 3825655859) (lf 8929278099347788546210) (lf 3309933)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 1859747) (lf 13490512009) (lf 1693419988130267224) (lf 11677581358))) (node (node (node (lf 2617434119) (lf 786510) (lf 2617434119) (lf 2617434119)) (lf 11745444006) (lf 66526426882073) (lf 3342667)) (node (lf 12013707411) (lf 35737953558553) (lf 127558852821158) (lf 3375481)) (node (lf 1286173) (lf 4362477601) (lf 62129722695729) (lf 10469621788)) (node (lf 100617059360903) (lf 112163810721930) (lf 1711436585663037500) (lf 12214452278))) (node (node (node (lf 221195) (lf 16241279062) (lf 221195) (lf 221195)) (lf 106114751783057) (lf 1810525) (lf 3359067)) (node (lf 47830433718291) (lf 106115288604825) (lf 132506789404841) (lf 9663963152)) (node (lf 1319063) (lf 1663171) (lf 1666395641519816786) (lf 12483584058)) (node (lf 11342766217) (lf 15906480269) (lf 3326211) (lf 12482953274))) (node (node (node (lf 86321394720907) (lf 16107044960) (lf 86321394720907) (lf 86321394720907)) (lf 63225878454323) (lf 53332555800657) (lf 3342691)) (node (lf 31338296188951) (lf 103366643826842) (lf 130307900334251) (lf 133050571571216)) (node (lf 12953329821) (lf 47834058006599) (lf 68727597867093) (lf 15435874339)) (node (lf 102816082649227) (lf 1728595) (lf 3178789) (lf 12885688384)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14832803989) (lf 3350935)) (node (node (lf 114910844559497) (lf 131957099724906) (lf 114910844559497) (lf 114910844559497)) (lf 11437233557518980268054) (lf 958565) (lf 3441009)) (node (lf 50029725442067) (lf 139100905906333) (lf 132507057873069) (lf 131951596797976)) (node (lf 1417385) (lf 15638143177) (lf 136905641238713) (lf 11677769774))) (node (node (node (lf 13355901063) (lf 15704342606) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 66526963769369) (lf 3359055)) (node (lf 12013756563) (lf 66524279119897) (lf 1908841) (lf 3506553)) (node (lf 85837127537679366701088780) (lf 106115557105825) (lf 1657386792259289136) (lf 15369207836)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 139104127525053) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 827482) (lf 5033385995) (lf 5033385995)) (lf 132504104607917) (lf 53332555816989) (lf 3490139)) (node (lf 47832446984211) (lf 864792845495894168) (lf 136905372803241) (lf 102264245534736)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 134706483716275) (lf 1335363)) (node (lf 15637815465) (lf 53331750412365) (lf 3514795) (lf 15369453626))) (node (node (node (lf 918828891648401546) (lf 15435874405) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945163411) (lf 1585320401323098144) (lf 3457383)) (node (lf 84628054252200188107210772) (lf 35738222026781) (lf 1062978719843958954) (lf 10200834072)) (node (lf 106113677893785) (lf 47834057990151) (lf 112434676557187076642734132) (lf 16107044899)) (node (lf 6862972516324592599178) (lf 63227623530515) (lf 3309861) (lf 128655746220096)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 1540279456911474710) (lf 3195205)) (node (node (lf 936845490254913676) (lf 133057014022256) (lf 936845490254913676) (lf 936845490254913676)) (lf 100617327796375) (lf 2007269) (lf 3359091)) (node (lf 50031738707979) (lf 532539) (lf 139104396091597) (lf 10469269532)) (node (lf 1368103) (lf 58829174317131) (lf 136905574121656) (lf 131953073193006))) (node (node (node (lf 13745036271623) (lf 16912449614) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446929) (lf 119311240331416) (lf 3490127)) (node (lf 15944596496403) (lf 94298575369917379513745432) (lf 66527500755017) (lf 3391869)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 132506990739664) (lf 133051376877596)) (node (lf 3825541159) (lf 100344827939109294114947084) (lf 139104060407996) (lf 131953610063926))) (node (node (node (lf 11476885643) (lf 16107044954) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 53332555702301) (lf 3408225)) (node (lf 10268893319) (lf 1531963) (lf 9150666052578913616040) (lf 9664315408)) (node (lf 53328528777233) (lf 1679561) (lf 134156727763122) (lf 704547)) (node (lf 1400875) (lf 62128917192783) (lf 3326223) (lf 133053390143546))) (node (node (node (lf 5301985297) (lf 16107044965) (lf 5301985297) (lf 5301985297)) (lf 1089973376418857106) (lf 1859683) (lf 3359083)) (node (lf 101715094462601) (lf 68723839311901) (lf 62129722712141) (lf 102264782405656)) (node (lf 1335331) (lf 1646665) (lf 139104933028053) (lf 16644333688)) (node (lf 3288703019) (lf 116562394103954) (lf 3162411) (lf 138551351017536)))) (node (node (node (node (lf 873787397950750854) (lf 16912449603) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 53332287348821) (lf 3375433)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 1612345848116068390) (lf 3539315)) (node (lf 12550643867) (lf 483375) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 127005338443943) (lf 58829174300683) (lf 1121530463204868280) (lf 102266795671606))) (node (node (node (lf 92919001391241) (lf 1876054) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849709) (lf 1558296054712647754) (lf 3424599)) (node (lf 116558434312338) (lf 136902151184567) (lf 62129453998121) (lf 3506557)) (node (lf 8117414155484147122316) (lf 614467) (lf 132506722107568) (lf 11678277678)) (node (lf 7046897705) (lf 13758980237) (lf 3195139) (lf 105565599039546))) (node (node (node (lf 15944059559947) (lf 827488) (lf 15944059559947) (lf 15944059559947)) (lf 8855301943827497320592) (lf 138553297895628) (lf 3514795)) (node (lf 12282159239) (lf 103916399648923) (lf 1630362445917470762) (lf 15369109520)) (node (lf 53330676293657) (lf 1876173) (lf 68727597867123) (lf 786467)) (node (lf 129204361732267) (lf 53331750363153) (lf 3522841) (lf 13087801408))) (node (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 119309428072601) (lf 106115557187741) (lf 59930564993069) (lf 10201186328)) (node (lf 811043) (lf 99135754527527676485877768) (lf 1135043461982748884) (lf 102266258800686)) (node (lf 7315267629) (lf 14564368595) (lf 3277107) (lf 1597526))))) (node (node (node (node (node (lf 548871) (lf 1597541) (lf 548871) (lf 548871)) (lf 15906218155) (lf 16443449557) (lf 3162431)) (node (node (lf 26939175837705) (lf 133056342933606) (lf 26939175837705) (lf 26939175837705)) (lf 31339772796951) (lf 827491) (lf 3285391)) (node (lf 7969822190145161560200) (lf 106115557073053) (lf 110016824868412175078228012) (lf 15369175064)) (node (lf 335907) (lf 14564335817) (lf 1693419988130267192) (lf 11677646894))) (node (node (node (lf 4764917767) (lf 827470) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 66526963769429) (lf 3391821)) (node (lf 10403111059) (lf 66524816023607) (lf 1044962122311188646) (lf 3408249)) (node (lf 33537319477275) (lf 11806208974138999439392) (lf 62129454063665) (lf 10469687324)) (node (lf 127005875364007) (lf 1679437) (lf 1711436585662906428) (lf 12214517814))) (node (node (node (lf 352267) (lf 16643981398) (lf 352267) (lf 352267)) (lf 132504104607919) (lf 53332555817045) (lf 3391835)) (node (lf 30238247673863) (lf 136902151184553) (lf 136904835915977) (lf 10939924496)) (node (lf 1269911) (lf 1728707) (lf 1666395641519816754) (lf 12885426211)) (node (lf 15637749927) (lf 44535523139655) (lf 3350935) (lf 12482986042))) (node (node (node (lf 95117487743115) (lf 16241279072) (lf 95117487743115) (lf 95117487743115)) (lf 92484965266054652776169490) (lf 53332555735073) (lf 3359079)) (node (lf 31337759301641) (lf 103366643761306) (lf 129758144512202) (lf 136349106503696)) (node (lf 10805780625) (lf 56630151028807) (lf 68727597867061) (lf 15436374118)) (node (lf 129205167055019) (lf 50033618231379) (lf 3195173) (lf 12885729344)))) (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 16443416725) (lf 3522881)) (node (node (lf 792721505079361672) (lf 133056611369066) (lf 792721505079361672) (lf 792721505079361672)) (lf 101717107957927) (lf 1876195) (lf 3457393)) (node (lf 32437539397643) (lf 1135012671898730668) (lf 139104127639757) (lf 133051108442136)) (node (lf 1876137) (lf 15638012041) (lf 136905641107641) (lf 15369355310))) (node (node (node (lf 13356032135) (lf 16107044942) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 136903762026649) (lf 3408207)) (node (lf 14161240211) (lf 66524816023593) (lf 66528037642343) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 132507057856721) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 139104597410012) (lf 15369420854))) (node (node (node (lf 10403029131) (lf 1876058) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 68725718605853) (lf 3539291)) (node (lf 47832446984199) (lf 1116998273120780456) (lf 136904835670185) (lf 105562780467216)) (node (lf 35736342732825) (lf 1646787) (lf 133605898215603) (lf 1597603)) (node (lf 12416524425) (lf 62127843434573) (lf 3547567) (lf 126456320278586))) (node (node (node (lf 918828892453707914) (lf 15436914790) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 1585320401323032608) (lf 3506535)) (node (lf 84628054252200188107210760) (lf 68723839311931) (lf 129207784521898) (lf 10939990040)) (node (lf 106113677893777) (lf 56630687883271) (lf 139104933028083) (lf 16107462768)) (node (lf 8633859947400709554314) (lf 63228026216531) (lf 3326245) (lf 131954281152576)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 3288719403) (lf 1540279456911376406) (lf 3260741)) (node (node (lf 936845490254913672) (lf 136355548954736) (lf 936845490254913672) (lf 936845490254913672)) (lf 828762948696850582) (lf 1892455) (lf 3391859)) (node (lf 10404224881745549475850) (lf 532535) (lf 139104396091565) (lf 10940022812)) (node (lf 88858040197222780681601030) (lf 58829040082955) (lf 136905573990584) (lf 133052584837166))) (node (node (node (lf 22541666230281) (lf 737366) (lf 22541666230281) (lf 22541666230281)) (lf 91880723694654925561987088) (lf 136354006204568) (lf 3424597)) (node (lf 29139004497941) (lf 94300641405253634983526424) (lf 57731273269289) (lf 3416479)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 132506990739632) (lf 136349911810076)) (node (lf 7046766631) (lf 14027432139) (lf 1139544861982818492) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 16241279066) (lf 13624369291) (lf 13624369291)) (lf 132504104607889) (lf 68725987057693) (lf 3440993)) (node (lf 12282175639) (lf 4094124083) (lf 1925227) (lf 9664380944)) (node (lf 53330676293661) (lf 1745097) (lf 1099011914909499570) (lf 1335382)) (node (lf 90067113590792198824411146) (lf 53331750412305) (lf 3522833) (lf 136351925076026))) (node (node (node (lf 5301985291) (lf 16108003440) (lf 5301985291) (lf 5301985291)) (lf 3825639475) (lf 63229100089443) (lf 3391851)) (node (lf 101715631349909) (lf 68723570810909) (lf 62129722712109) (lf 105563317338136)) (node (lf 319523) (lf 7047028807) (lf 1135043461982863588) (lf 16912449571)) (node (lf 4094009387) (lf 1744981) (lf 3309867) (lf 639043)))) (node (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 53332287348809) (lf 3424585)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 1612345298024710182) (lf 3277173)) (node (lf 12550627475) (lf 450607) (lf 9298226494919463764140) (lf 105563585773596)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 900812294115631238) (lf 15435874390) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783081) (lf 1558296054712647706) (lf 3473751)) (node (lf 116558702747794) (lf 101717107875993) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 8117414157133615890572) (lf 680003) (lf 1085497268139327664) (lf 12214255651)) (node (lf 7046766601) (lf 14832771277) (lf 3227907) (lf 12482797626))) (node (node (node (lf 24740957888523) (lf 1876064) (lf 24740957888523) (lf 24740957888523)) (lf 8855301943827497287824) (lf 121510263619740) (lf 3539297)) (node (lf 819738705199775878) (lf 103916399583387) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 53330676293649) (lf 1876181) (lf 66528306159701) (lf 1335392)) (node (lf 102815948431499) (lf 62128917192721) (lf 3244315) (lf 12885540928))) (node (node (node (lf 3288473613) (lf 16912449637) (lf 3288473613) (lf 3288473613)) (lf 7852204085) (lf 133606435250403) (lf 3539307)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 68727060930637) (lf 10201251864)) (node (lf 1368227) (lf 14027399367) (lf 2039929) (lf 105564793733166)) (node (lf 7315365933) (lf 14832804051) (lf 3309875) (lf 737347))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876163) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 14564368533) (lf 3211583)) (node (node (lf 82209907429036952849055752) (lf 136354877866086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825655831) (lf 860261) (lf 3375473)) (node (lf 1269787) (lf 139101174472877) (lf 139104396091627) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1693419988130136120) (lf 11677679662))) (node (node (node (lf 11208302727) (lf 1876046) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 66526963769417) (lf 3440973)) (node (lf 12013723795) (lf 31339772715033) (lf 127558852591782) (lf 3424633)) (node (lf 33537051025429) (lf 106115557171377) (lf 1657386792527921232) (lf 10469720092)) (node (lf 127005338427527) (lf 5436448843) (lf 1711436585126035516) (lf 12214550582))) (node (node (node (lf 614411) (lf 16912449622) (lf 614411) (lf 614411)) (lf 132503030849681) (lf 53332555817037) (lf 3440987)) (node (lf 47830433718279) (lf 136902151184537) (lf 136904835915945) (lf 95667175669776)) (node (lf 10738679958) (lf 1859779) (lf 1666395641519685682) (lf 12886237248)) (node (lf 12416589993) (lf 1504246261309063238) (lf 3449251) (lf 12483035194))) (node (node (node (lf 95118293082253) (lf 16643981408) (lf 95118293082253) (lf 95118293082253)) (lf 102816619585683) (lf 1585320401323098192) (lf 3408231)) (node (lf 84626873552489231146975240) (lf 102816283967642) (lf 129758144512170) (lf 138548129792016)) (node (lf 12953329817) (lf 56630687899719) (lf 68727329169461) (lf 15704342563)) (node (lf 129204361715851) (lf 63227757764691) (lf 3227941) (lf 15369502784)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 47834326425623) (lf 3547567)) (node (node (lf 936836693155217544) (lf 136355146301546) (lf 936836693155217544) (lf 936836693155217544)) (lf 101717107957911) (lf 1908965) (lf 3482023)) (node (lf 50029725442059) (lf 1135011022429847708) (lf 139104127639725) (lf 136349643374616)) (node (lf 1876141) (lf 1663051) (lf 136904835801273) (lf 126455514972206))) (node (node (node (lf 891803995751907463) (lf 16241279054) (lf 891803995751907463) (lf 891803995751907463)) (lf 35737416572945) (lf 136903761928345) (lf 3440975)) (node (lf 14161436819) (lf 66524816023577) (lf 62129454243913) (lf 3219847)) (node (lf 85837127663781805736230924) (lf 106115490054320) (lf 132507057856689) (lf 128653330300956)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 139104597409980) (lf 126456051843126))) (node (node (node (lf 11476770955) (lf 15435874394) (lf 11476770955) (lf 11476770955)) (lf 106114751733905) (lf 68725987057749) (lf 3318163)) (node (lf 10268893331) (lf 1116994424628641944) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 53328528777241) (lf 1679555) (lf 134156727894226) (lf 639011)) (node (lf 15637881001) (lf 53331750412361) (lf 3383707) (lf 128655343566906))) (node (node (node (lf 5301739531) (lf 15704342629) (lf 5301739531) (lf 5301739531)) (lf 837769598262853778) (lf 1585320401054597152) (lf 3211625)) (node (lf 84628054252200188107194376) (lf 33539064504349) (lf 1941613) (lf 95667712540696)) (node (lf 106113677861009) (lf 126457260597442) (lf 136905641320661) (lf 16241680498)) (node (lf 8633913990596238000266) (lf 50033618214931) (lf 3211559) (lf 133053792796736)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 385063) (lf 1540278906820018198) (lf 3293509)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352135846) (lf 1612345848116297798) (lf 3424627)) (node (lf 10537361555) (lf 532527) (lf 132507057627309) (lf 95667980976156)) (node (lf 100617059377319) (lf 58829979639883) (lf 1121530463204868280) (lf 136351119769646))) (node (node (node (lf 40133852274697) (lf 786518) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783085) (lf 136354006106264) (lf 3359063)) (node (lf 46731190542357) (lf 106115288719529) (lf 66528037642313) (lf 3441021)) (node (lf 8117414157133615939732) (lf 1597507) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 3825606697) (lf 14832738507) (lf 3162371) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 16643981402) (lf 13624500363) (lf 13624500363)) (lf 7084346957107568115856) (lf 139103053717661) (lf 3473761)) (node (lf 100615582834823) (lf 4094124059) (lf 59930565173323) (lf 9664413712)) (node (lf 35736342700049) (lf 1876169) (lf 133605831098546) (lf 737315)) (node (lf 102816082665643) (lf 62127843434513) (lf 3375385) (lf 138550948364346))) (node (node (node (lf 5301985287) (lf 16241279077) (lf 5301985287) (lf 5301985287)) (lf 7852171315) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 119309428007061) (lf 68723570745373) (lf 68726792478797) (lf 10201096216)) (node (lf 352291) (lf 4899528713) (lf 1117027414004498644) (lf 16912769148)) (node (lf 7315234859) (lf 7852433491) (lf 3211569) (lf 1597518)))) (node (node (node (node (lf 188423) (lf 704590) (lf 188423) (lf 188423)) (lf 11812593834) (lf 66526963769431) (lf 3457353)) (node (lf 5570256915) (lf 1515577) (lf 128108608643239) (lf 3342709)) (node (lf 12550627467) (lf 1432179869768663086) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 127005875314855) (lf 129206375243915) (lf 68727329366109) (lf 12214362166))) (node (node (node (lf 900812294652502150) (lf 15704342614) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 1558296054712582170) (lf 3490135)) (node (lf 1237015) (lf 136901614297257) (lf 108807751488355205353373736) (lf 83572547584016)) (node (lf 10805797015) (lf 811075) (lf 1990771) (lf 12215148598)) (node (lf 11879653543) (lf 15906513101) (lf 3260675) (lf 13087752250))) (node (node (node (lf 24740957921293) (lf 15435874400) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827363070096) (lf 138553297895580) (lf 3162467)) (node (lf 1253401) (lf 102816351084699) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 10805813401) (lf 1026937276964864194) (lf 68727329415253) (lf 1335397)) (node (lf 129205167038635) (lf 131955422757064) (lf 3326235) (lf 12885606464))) (node (node (node (lf 2214731785) (lf 16913309820) (lf 2214731785) (lf 2214731785)) (lf 93091568025198314593337364) (lf 8634112179769926238370) (lf 3178861)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 68727060930605) (lf 10201284632)) (node (lf 1400995) (lf 14564270279) (lf 66528306077785) (lf 11677491246)) (node (lf 11879686315) (lf 16443416787) (lf 3506485) (lf 1597530))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df244fc4890a09 0x1b32115c22b0466 0x8a611586c70452 0x125a115c3d3078d) (w 0x1262450c339067e 0xd7a451c17502f6 0x1af433248a5870a 0x217c2568866914f)) (q (w 0x17362e6860c9153 0x1a2a306c6a90d4d 0x14ac455c6a70d52 0x22be23e84a0915b) (w 0x22c618b83150ef1 0x1a9c459c6a90ca9 0x161c45bc46f116b 0x22ee25685829173))) (q (q (w 0x1a8a45ec6bd0ca1 0x22ec24b88bf914e 0x193c2f548c1895a 0x230e1a581870c2e) (w 0x1274462c5c90cd5 0xa740e08298918f 0x232e0e284d29193 0x161a466c6bd0d0d)) (q (w 0x172c35548cf916a 0x23460f282228b97 0xa62456c8ad1175 0x112c39848d384d2) (w 0x2fc14c48d590a6 0xf740ac846e91af 0x236e18d877c91b3 0x237618983150f35)))) (q (q (q (w 0x237e18b83130ef5 0x1bf4225815f0e49 0x11b420f842b106a 0x6a470c14908de) (w 0x17e2471c18104da 0x9c01f45f98d5a 0x149c466866491cb 0x23a611d821e91cf)) (q (w 0x8142d748eb83b6 0x141c29948ed8402 0x23c60d284a291df 0x1f5a479c56d0aa5) (w 0x1eea47ac7f305f6 0x23d647a83090606 0x23de35986b50ca5 0x23e63fd87550035))) (q (q (w 0x196247dc5cf0d61 0x1a3c31848fd8cb6 0x18ce32d86328c63 0x194447fc6bd0c85) (w 0x1ffc3ac801a9203 0x240e47f86b08eb3 0x20763bb881d0035 0x1d1e3ed87470035)) (q (w 0x1d763ae88030035 0x24163df87430035 0xcc419a8207061d 0x24261058332920f) (w 0x6a485c2c30321 0x172c2c347618ec2 0x124424985ac8b97 0x243e354863a921b))))) (q (q (q (q (w 0x1a8c488c6bd0c6d 0x1e8439f801a9227 0x172e2e5863e922b 0x87a48bc90f0c5d) (w 0x8dc199491983b2 0xa7248ec3071237 0x107c3db491f834a 0x1942490c7a90f4a)) (q (w 0x1ad435949239222 0x249e0e28190924b 0x1792494c1cb0b25 0x24ae0c386030d5e) (w 0x1de4496c23d0321 0x24be10387ad0e7e 0x20ec3aa892d0f09 0x1ddc485492d840e))) (q (q (w 0x24c617c82fd10fe 0x1ddc3cc82370321 0xbe4485493390fe 0x1cfe3cd87ad0e7e) (w 0x242c18e82370ef5 0x1d0e3a187cb0f36 0x24ce499823d0f31 0x1d5641d87550321)) (q (w 0xb8249ac6110695 0x16ba49bc17f0302 0x242c49cc4910926 0x1ddc0c84937926e) (w 0xb0c49b877790fe 0x61c2e285ec9277 0x17b60f182228b8b 0x105249ec28d0445)))) (q (q (q (w 0x15b42ca493f8c6e 0xcbc0ff82e09283 0x124c493494385f2 0x249e0be85950b32) (w 0x12344a2c4930aa1 0x252617e82e2928f 0x252e171805305c1 0x25360be81810539)) (q (w 0x253e08f811d0eb1 0x6a4a8c31d0ef9 0x13a24a9c11f023a 0xc543d4495583ca) (w 0x91419749578fc6 0x256e47b847092b3 0x139a4aec56d0aa1 0x694110495f88fa))) (q (q (w 0x258e35e862a92c3 0x1ad432249658ca2 0x10f44b3c6390c8b 0x2224260889692d3) (w 0x25b62b6859092d7 0x126c4b7c8c50c79 0x6424b9c41512e3 0x25d610385990396)) (q (w 0x25de183824b0665 0x88a4bcc1a5094d 0xfb4427497b834a 0xbac39b497d910a) (w 0xbcc3cc42eb85da 0xd1c25442ed8e2e 0x12b424d497f8682 0xad649582b49303)))))) (q (q (q (q (q (w 0x24ae39d87810035 0x6a4a6c94d0035 0x153a3a8c7f70ea2 0x87a4c1c48d0926) (w 0x5f40d6498583c6 0x261e0e2853a835b 0x14e429a838709a1 0x65c11e82209313)) (q (w 0x123c24985929317 0xd5c1ae8430931b 0x26461338298931f 0xe2c29d499381a2) (w 0x17243464995870a 0x1e1420f87968b93 0x21a422688488d1b 0x83c27449978e52))) (q (q (w 0x1af433949998402 0x267645585889337 0x1a5a4cfc18b059d 0x233433946978d52) (w 0x268e35e86929343 0x1a4a4d2c4ef0a69 0x1a8c2c448fb91f6 0x14a44d084dc934f)) (q (w 0x16942e386b69343 0x124428e45c78d4e 0x1ade49286a48a3b 0x16da4d4c1d7043d) (w 0x1c2f189ab8d5a 0x15742c349ad830e 0x26c62158586935f 0x1a8a4d9c6b50d29)))) (q (q (q (w 0x1ad433349b59346 0x152424e86958d2a 0x26e620380bc936f 0x16de2dc85b7000d) (w 0x16e606d80d90035 0x1a22339c67309b9 0x173c33949bb924a 0x26f62ad85468ce7)) (q (w 0x1c3a4dfc1ff03dd 0x1692151c2a3054a 0xaa44d842a58ab6 0x60c24684809363) (w 0x14c02a84ec8903 0x14e41c383e09383 0x22d42c449c38a6a 0x139a4e3c471138b))) (q (q (w 0x233431549c98a0e 0x272e0f2821e919b 0x16c24cec99d0a55 0x19e24e6c4430ab2) (w 0x81c10f49cf8d1e 0x6fc10f49d18402 0x19d635a867493a7 0x8824eac2b7065d)) (q (w 0x13bc29949d7847e 0x276e20485b293b3 0x271e1ee84ad138d 0x16c24eec5590b0d) (w 0x14ec3f649df85fa 0x1e4c11386e093c3 0x13c42d342278452 0x2796488868693c7))))) (q (q (q (q (w 0x14a24f3c2a90fe1 0x100c1af49e989e2 0x27b6029821e93d7 0x15642ad85910fe1) (w 0x27c6039877c93df 0x13424f9c0730fb9 0x27d629985390396 0x150a4fbc18b05a1)) (q (w 0x1faa349c5cf0d26 0xff41af49f989d2 0x27f62bc859093f7 0x161a4ffc6b50c71) (w 0x62c12d4a018846 0x15642c8425b84ba 0x12ac2cc425d8956 0x16540e784ce9407))) (q (q (w 0x72c2cc4a058b22 0x28260f38222940f 0x282e14c81c10359 0x1bb400d4a0d853a) (w 0x1a2c29546ed8df2 0x173c35885a6941f 0x93c01f808e8b9f 0x26ac3084a118126)) (q (w 0xcc308c34b000e 0x3b405b80b3006e 0x6424d5c14b01d6 0x71c1674a13838e) (w 0xa7250ac3330662 0x9a41734a1784d2 0x286e17c82e49433 0x16b24bac9750661)))) (q (q (q (w 0x123423f4a1d880a 0x287e1bf837088ff 0x117e22f835908c1 0x1a42230c3dd08dd) (w 0x10242a74a218cb6 0x16440e785949447 0x289e2d88798944b 0x3b2514c2690aad)) (q (w 0x1842515c0350562 0x129a516c3910732 0x642517c38706fa 0x28c651285ad041e) (w 0x173e21d85cf0c85 0x28ce3d383ed0f49 0x119a51ac2510a69 0x13c426c4a3792ca))) (q (q (w 0x28ee260853a9473 0x28f620a892308dd 0xcc2509ca130b31 0xf943084a3f82d6) (w 0x1a3c3244a4187de 0x19e626f843b0cf2 0x22dc2c44a43872e 0x291625688b78856)) (q (w 0x88a523c449087d 0x240423549d393a6 0x196c34c4a49887a 0x188a525c64b0a86) (w 0x1c1ce85c30c16 0x188e5108658873b 0x149a510c2690aa1 0x147a526c4af07b2))))))) (q (q (q (q (q (q (w 0x6fc172853b0b52 0x293e0d5826f0316 0x1664528c50f0af5 0x293c0cf828d0322) (w 0xfcc251854f0aae 0x287c1aa838106fa 0x293e23e84e706e2 0x644529c50b09a5)) (q (w 0x16545294a558ade 0x15441fd828d0322 0x7141af8a550a9e 0x295e3c083f294a7) (w 0x295c2a78a510321 0x6ac5298355098a 0x1cec25084a9038a 0x293c23e87810f1a))) (q (q (w 0x13b4273839f00aa 0x11f43c0878d0e76 0x7a413741ab8022 0x1cec23e81ab0aae) (w 0x9842a9439f8022 0x293e2858190898b 0x1e3439d83d30f26 0x294e4cc819094a3)) (q (w 0x296601d8a578662 0x52435e85d701d9 0x32420a81470c6e 0x4437780dd0552) (w 0x175e3c280310ef2 0xf1a52dc165028d 0x2976237896592ca 0xf54363803b14a1)))) (q (q (q (w 0xda42be868d14ba 0x1df2528c78f0f0a 0x1cec01d8a571162 0xcd43be403b8f1a) (w 0x1b1c01e815d0392 0x175c52881490076 0x1e243c2868d06d2 0x15f43c1839f0f1e)) (q (w 0x242c4cc89088baf 0xfc07c82cd1217 0x1e3439d85d7039a 0x22402c45d78afa) (w 0x51c363853b09c6 0xf241ea87930a9e 0xf1c11585590956 0x1a8c31789b10b12))) (q (q (w 0x18dc31d86bd0d52 0xda421180c9082a 0xaa43c280dd0f12 0xe7c3c780110dde) (w 0x14c41ef40898ef2 0x18c047c08d011e 0x242c05c80fc8a63 0x5740a9877d0e2e)) (q (w 0x1b1c1ea8a5d0292 0x1e243c6873b14b6 0x1df40aa846a8173 0x18c12a84490e2e) (w 0x141c04780950f32 0xf241ea87930d8e 0x194431783c70456 0x18dc31d86bd0d52))))) (q (q (q (q (w 0x2e405f8143082a 0x1e143c483690d1a 0x1e3c1ac85d70112 0x15f43c38783073e) (w 0x1dec17482e48113 0x1e6418c84490b4e 0x153c3c984e30a0e 0x26c42c48559095a)) (q (w 0x18dc35e86a30d62 0xda421180c9082a 0x1bbc15487850f12 0x1de41cf878f09de) (w 0x175e28387988173 0x1e4c32d86911499 0x7241bd853b0c42 0xf425983cf03a2))) (q (q (w 0x33452d8a2d07c2 0x1ce43bf80bf0196 0xda41fa83590f16 0xc601887890f06) (w 0x59452d80f30075 0xcd40ae877c8077 0x7340e48a3d11c2 0xec363803d07aa)) (q (w 0x105431b86bd0ca2 0x2243bc84ef0062 0x1e141b487870172 0x1a341cf878f0f06) (w 0x1df2018c57d0f12 0x5543c9809504aa 0x119c23584ad0792 0x112c328866d092e)))) (q (q (q (w 0x1c5c35e865b08e6 0x18c31b863f09da 0x2fc0478415009e 0x1e0c1b4816514b6) (w 0x1fc237403b8f12 0x1af430d865106f6 0x198423d84970cca 0x28b42e084b30c9e)) (q (w 0xda406580cd000e 0x11243cc407f87aa 0xcc4233830901e7 0x1df438b86511216) (w 0x5240ae81530d7a 0x1fc20a8a3d0c6e 0xc401d86c707aa 0x1e141b487890d1a))) (q (q (w 0x1dfc2be80890172 0x1e343c5873b0e72 0xfd41ac84d50a7e 0x1e0c3c787790082) (w 0x2812018c787073e 0x64201dca25149e 0x266403fc77d058a 0x164c13782e5062a)) (q (w 0x196c33684970956 0x1e3439d84150c7e 0x32437740898ef2 0x1e141b48089085a) (w 0x11cc271803b0832 0x1cec2b7854f0aa6 0x2263c787790f1a 0x11aa05cc5d70f25)))))) (q (q (q (q (q (w 0x1e5a2ebc63b1166 0x443c180890062 0x7342c94031873e 0x149a1cfc03f03a2) (w 0xc643bd461b87a6 0x1e0439d89531167 0x53c08c87169217 0xc4485877892a7)) (q (w 0x29360f48a188063 0x67c527c4c30945 0x15c40c8851f14a3 0x11f40d5854f03c2) (w 0x7861ac878d0e76 0xcd252fc42b08d5 0x298e52b8a61849e 0x111c1e780c71481))) (q (q (w 0x11ac23784150822 0x1af434786510c7a 0x12ac24b86650cd6 0x237c3be82bb0b26) (w 0xda43c587390efe 0x1b1c298871694cb 0x29940a48159029e 0x1e24377839f0f0e)) (q (w 0x11cc01d8419085a 0x1e3439d856f0a9e 0x1e143c7804106b2 0xc40f08783149a) (w 0x14c60b48146873f 0x11ec51684b3092d 0x1c2e0864f0cc2 0x299e1b480c70186)))) (q (q (q (w 0x299c3778167028d 0x297432c865b0cda 0x14c436383d508de 0x1e2c39c877f017e) (w 0x11aa533c3690082 0x1e4c328850701e6 0x28f431b83d30d7a 0x237c3be8a67082a)) (q (w 0x1e143c1836909aa 0xfd4346878701e7 0x299e29f87890f2e 0xa6c534c1bf0359) (w 0x56437782b9066a 0x29ae0a485310d8e 0xfc0e6808b0669 0x1c5c031808f1422))) (q (q (w 0x1bbc0ac814f0d8e 0x237c3be8a6b01aa 0x22e1ac80638292 0x2846330847b092d) (w 0xe7c533808b0f11 0xc40f0878f149a 0x254c53287868117 0x106421687890dde)) (q (w 0x15bc2a9803b04d2 0x1e3c020878d0e76 0x12cc516439f83c2 0x125c20a843f0046) (w 0x19b431b8643093a 0x19441f7865b0d7a 0x112c2358a490cb2 0x1a3408c87870e2e))))) (q (q (q (q (w 0x41c3c587390efe 0x1e5c3c2878306d2 0x170432785f094cf 0x125c00381b5032a) (w 0x299c3c441b5893a 0x14c276847307ea 0x29620f0c1e10f1e 0x1b1c3be808f0572)) (q (w 0x46438b815302aa 0x1e3439d89530dde 0x7843c48149009a 0x13b42398783073e) (w 0xd643c2808b00a6 0xa1c20a40318062 0x1e241b4868d0b0e 0x1ad435286390f0a))) (q (q (w 0xb9417485a30d66 0x1e5c39d877904de 0x1a3403180f2809b 0x1e5c3c783f506b2) (w 0x1e640268a4d0f12 0x1e3c2ac856f0ae2 0x1e1c0d5854f0aae 0x15c02a84e10f06)) (q (w 0x13bc29f80110062 0x155c27182e68063 0x242c3c088b311c6 0x8140f5404d8062) (w 0x18e2ab84ed11c6 0xf2414b8a690a75 0x119c14f87930956 0x194c2c388bb0b06)))) (q (q (q (w 0x168435986b50d4a 0x1a343c3878f0892 0x15c43cc87890f2e 0x9ac2a985590ade) (w 0x18c23e804d0ef2 0x1e04018801b09de 0x1e041d1404d8e76 0xc41ac804d00c7)) (q (w 0x1e6418187168063 0x24fa026c4490896 0x134513408b8d7a 0x5a404a408f8892) (w 0x1e4c36380270a5e 0xf4c1ea829b0b26 0x1df452e82bb0792 0xda453288df0732))) (q (q (w 0x1e0439d80090b72 0x1df415d8a6281e7 0x5240ac815b0d8e 0x1e120d5c78d0e76) (w 0x1e1c3c1878901e6 0x11cc2a982690356 0x642079c7890a9e 0x1df416281411212)) (q (w 0x164c13782db062a 0x196c33684970956 0x22406484150c7e 0x1e0c1b480f30ef2) (w 0xec20c842d0dde 0x153c2a9878508e6 0x2c3c6873b0ade 0xa6a044c78f0062)))))))) (q (q (q (q (q (q (q (w 0x23a079c19d057a 0x294c170408f8886 0x9a450b84e3033a 0x18641a541ab9452) (w 0x52407f86ee83c3 0x11ac20a829f01c6 0x1a9432986390b0e 0x11242d086b30d6a)) (q (w 0x10142b8840d0f32 0xadc0c8439f8ab2 0x64c3c9829b0a16 0x1cec24b849d095a) (w 0xf4c05c44e18f1a 0x2e6235846f0892 0x41c1e38465087d 0x16242598147145a))) (q (q (w 0x1e2c39c877f01c6 0x295a071c149003a 0x38c37780f30572 0x10541f780b90292) (w 0x18f4324862f0822 0x1a3c35486510d46 0x199433586690d7a 0xe7c2a7847309c2)) (q (w 0x16e40d588df0efa 0x1e043c6873b0f0e 0xda400483f509de 0x38e3bc87830f0a) (w 0x2fc35989ff0829 0x1e64224839f0b42 0x1052079c5590ae2 0x19b431b849d0512)))) (q (q (q (w 0x1964328865b0d7a 0x2540e683348357 0x1b1c28582550322 0xf241e983d50f26) (w 0x6ac05c84670292 0x1cec04783150efa 0x13bc1b480f30f1a 0x153c2a9847304de)) (q (w 0x13bc39d878701e6 0x1e0c3c283690016 0x1e5c34680e30502 0x1e3c01880890f12) (w 0x2241ac80628113 0x293a044c0310012 0x23e0c8851f0342 0x1284071c02d0945))) (q (q (w 0x15c4047818b14aa 0x2241ac847d0a9e 0xc63c6873b0062 0x1642044c8e7092d) (w 0xf4c044408f8a5a 0x196c31f41a1895a 0x11960f488e2873f 0x1386137801103d5)) (q (w 0x12b445d88ab0a4d 0x1802296c78f0f26 0xf4c29645b98c1e 0x188c233452d8f26) (w 0xf8429d45f18a4e 0x196c35d85a68c03 0x94419746198cb2 0x12ac20c85988c7f))))) (q (q (q (q (w 0x1e0c1e9852708ce 0x89404986c68cd3 0x20e29480830292 0x19ae016802b0535) (w 0x14a2455c2bf0b31 0xcbc3c1822507a6 0x1df43bd82c505b2 0x1ad434488b10632)) (q (w 0x16842bd81910d66 0x1cec2a784ed0ab2 0x239e3bc87990f1a 0x12ac2c988b100fd) (w 0x1cec50284190be2 0x17c203fc7930f1a 0x24263cb84ad0d1a 0x152c3c183d300fe))) (q (q (w 0x11243c7879311ce 0x1a24334407f8f32 0xafc35986b50ca6 0x153c2ac857b0b42) (w 0x1e3439d81910f32 0x106425585f08cd3 0x242450282bf0b26 0x19a42a5878307a6)) (q (w 0x13bc39d807f0322 0x1e3c3c985110772 0x14343cc84490a12 0x1e343c0803106be) (w 0xb1404b822880ff 0x1e5c2cc8191039a 0x106425584ad044a 0x119c29385290292)))) (q (q (q (w 0x1a243c183d308da 0x168435986b50ca6 0x112403f85530ab2 0x14441df84ef0e76) (w 0x14243c787930786 0xc41af850d0f32 0x1fe3c4878d0f02 0x1e1a044c4ab0111)) (q (w 0x1194270407f80fe 0x1284251802d033e 0x13b40c8857b098e 0x1fc23e854f0aae) (w 0xd7c1dc850d0a22 0x1e043c6873b0062 0x1fe480846c8063 0xda429389e50821))) (q (q (w 0x4dc38b422987a6 0x5241748107024a 0x191c05c85a7087a 0x1af435486510d62) (w 0xda420886370c76 0x20c23740b98f06 0x18dc35e86510d0e 0x222041c3d30822)) (q (w 0xb24330859908f6 0xd2c30b81910c9e 0x1074210841b0dde 0xda404184190d1a) (w 0x14441e1878307a6 0x1ce43bf83a5077e 0x14fc3c6878b0e76 0xc41f184ef09aa)))))) (q (q (q (q (q (w 0x20e3c287930f1e 0x1a3425682290f05 0xfec1ff8a050f2e 0x1e343c2808306be) (w 0xc41f184ef0f02 0x125a041c7930f1e 0x71c14d4089895a 0x20e0418788824b)) (q (w 0xffc1fd873b0075 0x1e04041850906be 0x104a01dc0310f1a 0x2e2270c655121e) (w 0x13bc224803b0d1a 0x1e1c1fe840107c6 0xd7c3c285070f32 0x1e343c080830a12))) (q (q (w 0xee3c4878f0062 0x131c25181c10b31 0xd7c28881908107 0x20c2ca80b987fe) (w 0x67c251440188fa 0xff451885b08c77 0x14342b6835f07f6 0x52404b86c68cd3)) (q (w 0x194c233846b07ba 0x11242d086b30d6a 0x11f404180b8812f 0x1e0401884190076) (w 0x25a344c73b0f1a 0xf0c25181c3037e 0x2e41af84c7077e 0x11f4277855907fe)))) (q (q (q (w 0xc433487990076 0x25e39d878d0f02 0x119c05cc3d30f05 0x190c35e865111cf) (w 0x814276838f0876 0x2bc1f983590a3e 0x11f41f180970aa2 0x1e6422487930076)) (q (w 0x1e343c080310cd2 0x46c17640978e76 0xb1c137877d05ca 0x1e1421086ef0582) (w 0x83c276838f0b9e 0x15440578191040a 0x106434480830802 0xf8c2778449012e))) (q (q (w 0x19a43cc803b08fa 0x1cec3c687810062 0xdc204bc7870f12 0x100625084a3005a) (w 0x190e25088cb0951 0x10041e984ab0a4d 0x18dc35e86870f06 0x1e043c2868d0822)) (q (w 0x1e4c01883e309de 0x11f404b864306c2 0xc63c4878d0076 0x11f420084c30321) (w 0x1e3439d80310a16 0x16b2018c03b0f02 0xe3c274403b8ada 0xcd40e584ce812f))))) (q (q (q (q (w 0x190e16381670b32 0x2842334c2ed0ef9 0x29042e084af0c9e 0xe641f7801f000e) (w 0x18dc1158411082a 0x196c35e866d0c56 0xda423386590ca2 0x714267468987a6)) (q (w 0xa6c484c5991197 0x1e0a485c2c101aa 0x242c458493f8d12 0x108437786430efa) (w 0x1e2422486890832 0x1e343c587390efe 0x1e0c3c287930f1e 0xe9426a853f0c87))) (q (q (w 0x242e3c6878106be 0x10544a9c92308cd 0x242e485878693cb 0x10643c3893f0f11) (w 0x15b401d8a050886 0x1dfc3c2890b0f32 0x135429f878b0e72 0xd7c1d2878f0062)) (q (w 0x242e3c9878d0f02 0x193c1b286170695 0x61c23985eb092e 0x158c2b281b70a9e) (w 0x22ec2c4852b0ab2 0x196c355866d0d22 0x17c423384ff0cb2 0x153a49fc3d3095a)))) (q (q (q (w 0x15ec2a749ff88e6 0x1aa40fd8a0e9423 0x14b433f86a70a0a 0x197c2ac86ad0b06) (w 0x1dfc239847b0a9e 0x135429f878b0e72 0x1e4c1e9878f095a 0x119c22185ac8a0b)) (q (w 0x19942ac86bd0ca2 0x1e3c25684971182 0x1414296c79307a6 0x160a282c78306d2) (w 0x24fc3c1467f916a 0x1e2c39c877f0892 0x1a9e3cb83a50f1e 0x1a3435385050f31))) (q (q (w 0x1e5c3c983a50f1e 0xd7c48587890f0a 0x1e1c018878d0f02 0x14cc26581908a0b) (w 0x16bc1db83bd1332 0xa6a353c56d0076 0xa242a787790b16 0x10542398193017e)) (q (w 0x19b431b84970936 0x1964328865b0d7a 0x9340c842898956 0xa2423383d50d8e) (w 0x1cec29985390996 0xa6a485c3690f1a 0x64c21981910592 0x7fc3bc849d1426))))))) (q (q (q (q (q (q (w 0x196c29a81ab0cda 0x2fc32c828908e6 0x279423384e509d2 0x112448583c9076a) (w 0xd7c35387990f12 0x1cec3c680310f02 0x25d2353c78506d2 0x234a4bac2c702ce)) (q (w 0x22c446f80d50582 0x59c4ba833491a7 0x1bbc469877d058e 0x1e1435384190842) (w 0x14143c787890f06 0x28b2353c73b0f1a 0x12cc01183ef07ca 0x125c24e83c70822))) (q (q (w 0x1af4336862b0c6e 0x279432c86510cb6 0x1df2011c36908ce 0xc0c184862b91be) (w 0x112c3cc87170b66 0x1e1434680230892 0x1e0c272878908e6 0x27d41e483b5077a)) (q (w 0x1ce43bf86a70f2e 0xd7c3c780310f16 0x1e1c282878d0f02 0x18de32d864a8a0b) (w 0xf4c1c88a370455 0x10643c1864306d2 0x14fc3c68793140a 0x11243c2856f0f1e)))) (q (q (q (w 0x94c0ff81908c87 0xf8423382890a6a 0x1e3439d890b0792 0x1df2144c78306d2) (w 0x165437782c711a6 0xa24325c4190842 0x119a144c4490f1e 0xda448583c912ca)) (q (w 0x13a41c787830c96 0xc426a86430512 0x1e14282856f06b2 0xa263c484490f1e) (w 0x64418083070c55 0xec2d78403144a 0x1e3439d82890f32 0x1e1c282856f0062))) (q (q (w 0x112427e86888513 0x190e27e85f08c57 0x192e46f82691161 0x139c27280570745) (w 0x12ac35285828cb3 0x94c35985370d6a 0x7c40fe81910b4a 0x185c32786830a06)) (q (w 0xf2c1ea834b0d8e 0x1e4c01183c9079e 0x1e0c32c862b08e6 0x1e2c39d87390efe) (w 0x112426a87810f1a 0x24fc1e986428a07 0x167c4604537895a 0x6861b485370342))))) (q (q (q (q (w 0x1e4c0d0852d0f31 0x11cc3c587390efe 0x6863c783690a9e 0x110c22485ad0f31) (w 0x1e2c39c877f0046 0x14b645e86648047 0x27d41e480230f0d 0x1e0c3c4868d0342)) (q (w 0x1e143cb878f0f1a 0xc4144854f08e6 0x14fc28180f28047 0x1e642ac83f506b2) (w 0x1e1c3c183690ae2 0x8c3c4868d0f1e 0xc428287970f0a 0xba419740238512))) (q (q (w 0x46c17d82e281e7 0xa2625585348343 0x8aa281c369078d 0x8040f5450586d2) (w 0x15c031453785b2 0x11f4272895f06b2 0x1df2031c0230062 0x6440ff832f0c96)) (q (w 0x1e3439d84c70b16 0x153c2d98a110802 0x257c2ab80570a6e 0x18c1af83b70e76) (w 0x11f4272878d0f02 0x14ca011c0230062 0x47c17340638982 0xa6401482968b3f)))) (q (q (q (w 0x18ae15d85948c2f 0x2392240c3470901 0x28c05e46438386 0x11fe0c1847e8ccb) (w 0xfca139c18104e5 0x124c2bb43f3868a 0x15e624985788aef 0xdba241c1830905)) (q (w 0xd041b8436f8682 0x9c60c0827086e3 0x7ba0f5c17f03d5 0x5fc0f641ef82fe) (w 0xe8e1a183a283db 0x15d20d7c17d035d 0x60413745758926 0x15ee249857a84df))) (q (q (w 0xe8228dc4910a35 0x123c26743a18686 0x134e24784d2899f 0x134228fc4910a3d) (w 0xc8411344d1891e 0x1a0e0bf89be844f 0x14da352c341143d 0x121c25e45378302)) (q (w 0x12fe24384be897b 0x15a22b5c48b0ad5 0x5e413245698916 0x6560ba819482f3) (w 0x11e20eac17703a9 0x5ec23b426582f6 0x11e60bd847a88ef 0x24ea23dc2b90e7d)))))) (q (q (q (q (q (w 0xae43a146a79262 0xe7619d839c8d67 0x290235ec33b1459 0x1704003473b867a) (w 0x170e2e180068b83 0x1a2ddc5bb000d 0x16fc00345bd8b7a 0x16fe2f18186800f)) (q (w 0x61a2f1c5e5030d 0x17a40c345e58bce 0x61e2f581868bcf 0xc7a13fc5ff04fd) (w 0x181c18f45e98c12 0xc7e302831e8bd7 0xd2a2ffc6130695 0x187c1bd434b8c2a))) (q (q (w 0x181e310837a8c0b 0xeca1bdc61d06f5 0x18941d946098c52 0xece31383b28c27) (w 0x184a1fcc63507f1 0x1aa41bd46138d6a 0xfe635483f886f7 0x1822302c68f0c09)) (q (w 0x196c30346098d1e 0x175630785d48c0f 0x17822edc60f0bb5 0x1ab432f45e18c1e) (w 0x17ce35685f28c1f 0x16ea18fc6ad063d 0x1abc2f145bb8d5e 0x17fe35785fe8bc7)))) (q (q (q (w 0x17922dec6a10b79 0x1a1400345e58d42 0x179e34285e6800f 0x17021a5c6850695) (w 0x182c2e945c18c9e 0x177e30585de8ba7 0x6a2e1c60b0b85 0x60c00d417d82fa)) (q (w 0x5ce0b9801a8307 0x6a0bfc17f0035 0x62400d41818302 0x182e3a5801a8313) (w 0x6a30ac75f0035 0x1dbc00d461d8eca 0x18863b6801a8c3f 0x6a312c7150035))) (q (q (w 0x1da400d46278ee6 0x6e362801a8c53 0x642006c00d0321 0x5c0c840138026) (w 0x6463a68190802f 0x11da132c33f04c9 0xcfc23c4477867e 0x996242826488f3)) (q (w 0x11e223bc48508ed 0x201c3b04479890a 0x193e1a3847e8c6b 0x60a241c48d0905) (w 0x1d240b94183868e 0x182e19b860a82e7 0x64230ac8050c29 0x202430e4191900e))))) (q (q (q (q (w 0x187e40a861e8c3b 0x1892310c8110c41 0x206431346258e42 0x18a640686288c4f) (w 0x24da00dc6d10035 0x2bc1f9465b85fa 0x140e1cb85028cbf 0x1de2342c6450c59)) (q (w 0x1a3e18c877d0576 0x1a86009800d0301 0x7b2354c05303d9 0x1ab617382e30402) (w 0x1abe2c389130825 0x155a35ac3fd1445 0x11021ffc55107fe 0x82c28e46c592ce))) (q (q (w 0x146a368c5330a76 0xb8a38ac5b1041e 0x3640c1473f8236 0xf8c4ff474381b6) (w 0x1d2e0d4829a8e93 0x168a3a6c5c30cc5 0x24aa3afc5291376 0x1d860098017001a)) (q (w 0xcc419982c30496 0xf8c2a947658f1a 0x1db600581208ed3 0xa623b7c1070881) (w 0x16ca3b9c26b01b2 0xf8c209480585fa 0x22f62ac854e9033 0x23062a186970c5d)))) (q (q (q (w 0x199a342c6850875 0x259c20948d3924a 0x18dc21e48e5887a 0x2fc20b490b8d32) (w 0x324357493186c2 0x13c41cb85ce8d5f 0x10ec31b866c926f 0x24ee1cb8369092e)) (q (w 0x24fe3c682c50ec1 0x1a3e3bd88df0d1d 0x259629388cd078d 0x25d606d80d91255) (w 0x104a4dfc3030b61 0x98446b49f58192 0x1abe15486ae91af 0xbcc2e3c5c70b0d))) (q (q (w 0x1af24ffc55b089a 0x1d3423b4a0586c6 0x13644e7863c8e9b 0xe5c1b484750822) (w 0x30c35e4a0f87da 0x287e17485a49427 0x230a511c55b0f31 0x14aa513c4ff09fa)) (q (w 0xa7c2c08335044a 0xcc41038258945b 0x28b42c44a31866a 0x1a8c2c186870d46) (w 0x92c17c8332945b 0x293e27885269483 0x16b2529c3ed0f09 0x29562b987158e2a))))))))) (q (q (q (q (q (q (q (q (w 0x166252bc5590b29 0x292c21d4a598576 0x1d863c687609497 0x1342d94a63840e) (w 0x11641af4a658886 0xf8c21d445788ae 0x29a61c7843a94cf 0x8c23e83e309ca)) (q (w 0x29b61cb8a5c94d7 0x168250ec4031439 0x12ac4ec4a6f89e2 0x57c0b3866893b3) (w 0x29c61a986588cd3 0x14d2539c3970f21 0x29aa53ac539070e 0x29ae3c0847d14e2))) (q (q (w 0x1052508c47d1421 0x1392538c36b003e 0x58c1984a7788fa 0xeb41d483c694f3) (w 0xeb60ca849c8753 0xf1c023801f0b85 0xa161428178808f 0x29e253dc16d0665)) (q (w 0x95419a4a7d8612 0x19c62e2867084ab 0x11aa45ec3e31179 0x2a062d28a7f91ee) (w 0x1e3450883550045 0x29be2ad8a6e9423 0xc410283530a3d 0xc623e8a7709da)))) (q (q (q (w 0xe0625483810945 0x11aa541c2fd05c9 0x9c417344e189c2 0xe141c588ee950b) (w 0x2a260558298950f 0xc4508838f14cd 0x299e1b484109423 0xb92545c8af0f1d)) (q (w 0x2a3e17c8a8d83be 0x2a461e684fd0a4d 0x2f2549c269052d 0x41608181050142) (w 0x14a254ac3010ec1 0xaec19748cd919a 0x2a661068092952f 0x1154178861908d9))) (q (q (w 0x6a4139829c9537 0x13241af4a9d81b6 0x113c20d8466953f 0x12841bf8400889f) (w 0x10bc216835e9543 0x2a9616383349547 0x229620183bd1149 0x27f61aa84c913f9)) (q (w 0x2a9e28783010b65 0xb8417280ab04e1 0x16fc2f981d49553 0x2ab625584a09557) (w 0x149a557c2670539 0x195c2e485a104ba 0x16ca12ec653124a 0x22aa558c50f0616))))) (q (q (q (q (w 0x71c2cc4ab3898e 0x2ad628384cb0a6a 0x2ade37780c90ef1 0x10fa55cc2671255) (w 0x14ea55dc46b1202 0xac3524abd8792 0x2b060838146957f 0x2a82561c3ed14cd)) (q (w 0x17c2562c78108fa 0x16c2563c3d309e2 0x188c2364ac9841e 0x1d2e06b874a9597) (w 0xb8a566c8fd0cf5 0xf4c5274acf84d2 0xd841b48a8a95a3 0x2b4e28a85ae9517))) (q (q (w 0x197e2a7865f0aa1 0x1c5a56ac2f9065d 0x72c2674ad782c6 0x2b6e284835e95b3) (w 0x15aa56ec1590ddd 0x15ae2a1854904ee 0x27d256fc50f0b5d 0x29541af49f58842)) (q (w 0xf740a9846c94ab 0x2b8e311852895c3 0x1a4a572c1530d8d 0x22d4235469388e6) (w 0x2b9e1838760916b 0x1e62574c35508b9 0xaec1984aeb854a 0x27ae1db89ea95db)))) (q (q (q (w 0x287a40cc0bf1031 0xfec0114a1f8ab2 0x2bc6128876095df 0x141c5438a1d06bd) (w 0x2bbe5778430950f 0xa62579c1630665 0x130c51a4af581aa 0x2be613682e695ef)) (q (w 0x10524fdc3b713f5 0x17ec0bc4afb86c2 0x2bf60e984de8bf7 0x287e1718a1f0aa5) (w 0x2bfe293862308dd 0x11ba580c41f08dd 0xf6425b867f8cfe 0x2c161cf86989607))) (q (q (w 0x1662583c03301d1 0x146a584c4c70592 0x188c2954b0b86b2 0x2c3e1ee8461161b) (w 0x1042588c3ed0825 0xfb43574b1387da 0x259c20b46af8ab6 0x108c3cb4b158876)) (q (w 0x2c665738330962f 0x2bc258dc16907c1 0x1a142814af18496 0xb142cc4685872e) (w 0x2c7e10585ae963b 0x17dc30280810469 0x158451385e306ca 0x1ce43bf878b0abe)))))) (q (q (q (q (q (w 0x1724293852b03f6 0x115430c846a8103 0xcc40e58a628c0b 0x2b543b04a63866a) (w 0x4445298a489643 0x2043c74a538ef6 0x294c59081b1098e 0x1c5c22a85a50642)) (q (w 0xba4329892502c6 0x17242958225065e 0x298c0a4846f0cae 0x1e12040c4ab07a6) (w 0x29ac3c78a538d12 0x1dfc3c580810f2a 0x2a4432888ff0e72 0x149c2778ad10f22))) (q (q (w 0x17240b1871708aa 0xf4c0a4846f0cae 0x163c53184ab0f06 0x1e643c987870832) (w 0x2bbc3ca40818f12 0x1694278855b0f22 0x11ac32989250b4e 0xba40b1871708aa)) (q (w 0x73c19a832f0292 0x1e4c3cb84d30396 0xe2c20c87890f32 0x10142bc40818102) (w 0x1182531c5930b1f 0x9ca535c3dd15c6 0x2a4614b829b01b2 0x11545404ae38ef2)))) (q (q (q (w 0x5240b187171643 0x56451e4b2385d2 0x3543c286ef1516 0xc643bc829b017e) (w 0x11540a98a80964b 0x3141cd85c09503 0x3bc0768a5d0166 0x184a593c37906ea)) (q (w 0x2c9c0f0839300c2 0x1e3c52987868727 0x1e2c529c783158a 0x135420c87390efe) (w 0x14fc2ac85a109fa 0x11ac32989250af2 0x52453c871708aa 0x10643cc87930662))) (q (q (w 0x1dea593c593080a 0x1e0c38b8b2505f6 0x93c36383dd1502 0xcd41038761037e) (w 0x2c9c1748b230af2 0x156420c87990f26 0x1682593c593080a 0x52438b845514fe)) (q (w 0x10643cc833114f2 0x1b1a53cc5930ab2 0x1d7c3b083dd049e 0x2c8c19a8225040e) (w 0x1e442788a7905d2 0x1e4c2c98559164e 0x1e523afc4190f32 0xf8c1f6828b098a))))) (q (q (q (q (w 0x244425389f50326 0x1974328878f0b72 0x2794233836106d2 0x1e0c22480c907a6) (w 0x1de437787870f0a 0xa7c2c682bb058e 0x1e243cc87930ebe 0x1d82262c0810832)) (q (w 0x29ac363824f0492 0x2b8a2c6c149044a 0x1dec3b08319037e 0x1e1a3afc20705f6) (w 0x12b44564a798892 0x35456e8a6a915b 0x93c3bc829b0d8e 0x1dec3b08319037e))) (q (q (w 0x2b76103822505f6 0x15141f5828302f1 0x198c2fc84770a86 0xfae51385c50b7e) (w 0x161c17a82f10972 0x18342d285831176 0x194c32a89a3124a 0x1c5c22a846b0ca2)) (q (w 0x1e2c2ad8b0302c6 0x13c40a487390efe 0x5bc3774ae389fe 0xf7451386c70562) (w 0x14ac2b2856307b2 0x1e3c25688bb0b12 0x19542e4860d158a 0x1c5c22a846b0cae)))) (q (q (q (w 0x1e44571879502c6 0x8940a4858d09e2 0x1dfc3c5832f0662 0x163620c87930e72) (w 0x169435d88fd11cd 0x1d7c2ad871708aa 0x2c923afc2e90f2a 0x1e443c186c707a6)) (q (w 0x1d8427881bf049e 0x81c17d8add0ef6 0x1b1c1278760958b 0x2b7610382e91502) (w 0x29ac5778373144d 0x6c412786c702a6 0x2b742b285630ec2 0x89439c877f0f16))) (q (q (w 0x10643cb875f040e 0x2e42944add8f12 0x169c35c85c915df 0x115456e879109e2) (w 0x8943af8ac50e2e 0xba43cb84190f12 0x13f452987908ebf 0x194c49285a709e2)) (q (w 0x156c22a879508d6 0x5240b18b230e2e 0x1634174875f066a 0x1e4c39c877f0f16) (w 0x16363cb84190f12 0x1bbc22180f70279 0x1b1c1ee88d908ce 0x10643b082490412))))))) (q (q (q (q (q (q (w 0x1de207bc333038e 0x1dec3b08319056e 0x171a09ec2fb060a 0xe540ea475f8ab6) (w 0x289c577439589b6 0x12e425b85650ac6 0x172430685890b0e 0x1dfc3c586570caa)) (q (w 0x106407b8a538e72 0xccc1128793053e 0x2b1652988e681ef 0x89407b871708aa) (w 0x1e4c14f84190666 0x169c291858881ef 0x1954492860d14a6 0x11544738add8ca6))) (q (q (w 0xa7c174813d0e2e 0x1e0c1c9879095df 0x18241c780310bd6 0x17dc0f0823500c2) (w 0xbc42f185c5030e 0x294c2d3852503f2 0x158c3c78795144e 0x12e425b855b0aca)) (q (w 0x18342c48587095a 0x194c32a85db124a 0x1154473865d0cae 0x3ec37781630e2e) (w 0xa7c57780f70292 0x20426287970b1a 0x1e4c39c877f0f16 0x10643c483210f32)))) (q (q (q (w 0x15942b18a268103 0x3ee1dd806a81ef 0xbc425c84b707d5 0x160c45d82f705ea) (w 0x169453785a10b0e 0x249432889a30ab6 0xe4e32a860d0ca6 0xeee2ad8ae30b41)) (q (w 0xfae25c82b10b11 0xe3c01883950f21 0xc611a80610c12 0xe561ec84b70a55) (w 0x3dc25c80b90a55 0x15642ca8797072a 0x172449285a50b4e 0x1dfc3c586570ca6))) (q (q (w 0xba419a82250e72 0x1d8205cc8e70662 0xcc419a8207140e 0x1e4c53c80b90d1a) (w 0xf74501852a8173 0x195c2e481690d8e 0xcbc112814908d6 0x1e3c508878687b3)) (q (w 0x1e5c1dd84ad0f2a 0x14ac278879107b2 0x5a436383dd14d6 0x23fc3c9832f044a) (w 0x249432b85c90ca2 0x2e40a4846b0ca6 0xf663cc87890102 0x1e1c262c1110879))))) (q (q (q (q (w 0x16241f182a9063e 0x16fc1b984b70046 0x59c37783eb01ee 0x1e5c1dd85650f2a) (w 0x13c427f87910b2a 0x2c8c2d387170ab2 0x18341ec82e902c6 0x194c32a88ff124a)) (q (w 0x1dfc3c5846b0ca2 0x52419087930e72 0x1e643c480810172 0xeee2108784863f) (w 0x16642e484ab0a55 0x1b1c1ee846d0cae 0xf66112814902d2 0x15fc51382f50b49))) (q (q (w 0x249429585290972 0x11b432b86530b92 0x5bc38b86c707ba 0x109c21586ef147e) (w 0x8941ec8797084a 0x1ce43bf878b065e 0x295c2d243d98292 0xf740b486c6884b)) (q (w 0x109435d88fd08da 0xf661ec82e90292 0x1e5c21581670ddd 0x2e43c9831f07b2) (w 0xc7e3cc87890102 0xc7c1ecc45515ad 0x2043c487990172 0x16442a584ea8173)))) (q (q (q (w 0x1e1c138843f071e 0x12ac1708107023a 0x17243c8852b151e 0x194432b84f111fe) (w 0x5641ee88d914d6 0x9240ff86ef0d8e 0xaec49f82c70416 0x1e5a18fc2250d1e)) (q (w 0xccc112831f158a 0xbe449f431f853e 0x2a643b044258d1e 0xf2436386ef0586) (w 0x11ac2338153029e 0x1c5c212879715ba 0xc7c1748327027a 0x4f63c98a79053e))) (q (q (w 0x1a3416383bb0ddd 0x504547413d827a 0x24fc34784f10f22 0x1b1c1ee846d04ba) (w 0xc212ec14902d2 0x7842fb85f304ca 0x178c2df878f0cc6 0x12dc29285630b8a)) (q (w 0x1e540dc8523095a 0xe4c17a85890b0e 0x266c30681f905e2 0x195c32a8a530e2e) (w 0x11ac56e81630ca2 0x1e4c39c877f0f16 0x52414f83210f32 0x4f43c9825d0f2e)))))) (q (q (q (q (q (w 0x1e643c480810172 0x20405c813d07b2 0x972018c7990f12 0xc4215879707b2) (w 0x2e409e81670dde 0x2043c487990f26 0xa4054817c8063 0x8840d3847e8103)) (q (w 0x153c3da40b983ca 0x4f61f184730a82 0x112c3dc83030e31 0x78c17241f98892) (w 0xc7e15787b684bb 0xb9a1ecc1530e31 0x1cc3bc442583ca 0x13ae16f8556884f))) (q (q (w 0x148e25b84b9144d 0x1eca292c1e905cd 0x15fe1e986c9048e 0x1eb400b80131229) (w 0x17ae2258a488b1b 0x2ab22c6c00d0b19 0xfec2a748e788e6 0x11243d34a03880a)) (q (w 0x28fe23787a89423 0x87a529c4730941 0x7941724a57848e 0x2b1623e8a02955b) (w 0x25a256bc3fb07e5 0x88a4b4cb1307da 0x882341c2210d06 0x66c2514add848e)))) (q (q (q (w 0x2bbe306858295c7 0x1cea4d3c911134d 0x240421d4b0380de 0x1b145614b2388d6) (w 0x259c20846c587da 0x47448a4b258882 0xee41d14b27823e 0x10da594c4ed09ce)) (q (w 0x195221ac43506aa 0xdc0ac846f06f6 0x16363d6858c886f 0x93c595c2c30669) (w 0x2cbe13682e2965b 0x126a598c3050b19 0x6ba45fc589117e 0xe2c1af4b33838a))) (q (q (w 0x2b1623e8ac51542 0x1e8a59ac1690669 0x66c10e4b3780e6 0x2cee17c858c9673) (w 0x2cf617280ab05c1 0x1b2259fc9670875 0x16325a0c7b307ae 0xeac2934b438586)) (q (w 0x19b431983cd078e 0x278a5a2c8a70d0e 0x150a4adc3dd12b6 0x87a34ac49d0d2a) (w 0x8ec4c44b47840a 0x81c1884b498316 0x2d3614982e69697 0x155a5a7c0a70301))))) (q (q (q (q (w 0x78c5424b5184de 0x2d560d2829a96a7 0x2d5e0bf817d0445 0x129a5acc24502e1) (w 0x188c2384b5b8716 0xf0422e447193d2 0x21ea5aec5b10b5e 0x10642c84b5f931a)) (q (w 0xcfc24289ac96c3 0x2d9603986d896c7 0x127426f86750ccd 0x36c06c88f896cf) (w 0xa5c06d8b4e96d3 0x1adc2d14b6b8536 0x146628c85b28d6f 0xa7256dc99515b5))) (q (q (w 0x26b25b6c22305be 0x4b202fc05b00be 0x197a4d6c10b0166 0x2dc65018b6f8ada) (w 0x1a8428783010b5d 0x28942c8826f091e 0x153c1a280af16e2 0x13b2057c56d0aa2)) (q (w 0x1b4a137c4e70772 0xf5c29543b987a6 0x22c44a8879c96e3 0x2bfe1e98afe92a3) (w 0x4d609a83350621 0x164a5b9c45508d5 0x142c2734b75838e 0x13bc466822a96ef)))) (q (q (q (w 0xf4c27684e7071e 0x112c03f843e919b 0x7542e085f480ff 0x4c006861e8beb) (w 0x1dbc1714b7990f2 0x1dbe514826907c6 0x2dee11e82370019 0x2df611e82370d41)) (q (w 0x1f2c009800d1209 0x245418c890496ff 0x1f1418c87a69703 0x22ce18e88b29707) (w 0x22cc23d831b0ef1 0x5f410e447b8572 0x4c00688b382fe 0xb7410f4b858322))) (q (q (w 0x59c0698333028e 0x26140c888b2970f 0x4740a348b3970e 0x22cc0b38b87819e) (w 0x2e2647e86989167 0x29225c5c41f1491 0x59c1994b8d87da 0xb0c45982f9171f)) (q (w 0xbe418e87609167 0x59c1998b919676 0x22ce16182b91166 0x11ee459847b171d) (w 0x2d0c5c7c201043d 0xae423d81670666 0x59c5c783329727 0x2e5e00b8b7e972b)))))))) (q (q (q (q (q (q (q (w 0x2e4c18c87cb172a 0x11ee16188b308f6 0xc6c5a182370ef1 0x197a459c2b90632) (w 0x12345c9c49306ba 0xb8c3508271172b 0x2e6e5c38b998322 0x47c0bf818105c1)) (q (w 0x54c1cb807e973b 0x2174413887107ba 0x21d4426872b0cb2 0x12341ad84910db6) (w 0x41c08d8b9d16f6 0x90c1228b871736 0xb0c15c82370322 0x22cc3598327065a))) (q (q (w 0x1a342c3465988f6 0x11b42ac86550c1a 0x29941ee81530b5e 0x1e1c38b87890062) (w 0x1e4c3cb82e50236 0x82c12486c70eca 0x1b223b2c76103fe 0x2d0c1248b37966e)) (q (w 0x1acc32c8765063a 0x11ec19683271166 0xb0c16382b9053e 0x196608f82e488f7) (w 0x2744359c0171709 0x22ce0d182228ecb 0x2d0e2d784090aed 0x1d1a35bc6b70b09)))) (q (q (q (w 0x78c0068b85802e 0x2e125cdc7e703ae 0x2e163f3800d0026 0x1fb427884ad0d6d) (w 0xffc2bd46b79312 0x86c3be457b8aa2 0x35450b87bb0636 0x2e7e4c487ec973b)) (q (w 0x1fbc35bc55b0d6d 0xba43f487e7173a 0x83c10382010fe2 0x1f9c35b4b9d970a) (w 0x81c3f882e90fd2 0x15ec3f78b85041e 0xa7c15e8b9d051a 0x11ec26a864f0b3a))) (q (q (w 0x14ec1df851c8d6f 0x7041104b9d8a6a 0xb345d1c1c71743 0x1ade23d86b712a2) (w 0x25445d2c9d11709 0x11ec35b82c10592 0x2e9e5cd82228d6f 0x1e7418c87bb12a2)) (q (w 0x71c11089509753 0xf5403f4bab88f6 0x2eac5d44bad872e 0x35414e4ba988f6) (w 0x2ebe11d82209757 0x2ec611181ff0441 0x1f8c3ee83d511c1 0x2ece0a381650d9a))))) (q (q (q (q (w 0x2ed63ef841f0fc5 0x151434c88fd1765 0x285c3f7855b08ea 0x2ec43be831b0f76) (w 0x11344854bb781aa 0x1fbc3f0871d0a8e 0x242e0838a170236 0x1fbc3f083ed0fbd)) (q (w 0x35423d8a171216 0xc6c5d8877c9217 0x2e145db890b0f76 0x11ec16087f1057a) (w 0x1f741f18228976f 0x2ed42a787df0fc6 0x2ebc3f684f1095a 0x285c3dd831b0efa))) (q (q (w 0x2edc2ac855b0fde 0x2e143f88bab04c2 0x2ea416082bd01aa 0x1354327847b0fd2) (w 0x1674146857a8453 0x11ec2ad87ef0afa 0x1354327847b059a 0x2ea62be82290382)) (q (w 0x8a40e0847b0599 0x244c5614bab8afa 0x1f743f085870fde 0xa7c5da857b0fbe) (w 0x1a52489c57d08f6 0x2eb234ac36907da 0x1b343f18bb78222 0x5240af81650e3a)))) (q (q (q (w 0x22d645a85869773 0x244a5ddc41f0fbd 0x16745d48bab051a 0x1354327847b0fd2) (w 0x54c5d649138452 0x1b343f187dd1753 0x46c11c87e10e3a 0x2e6c172821f020e)) (q (w 0x1e745c283190f76 0x244c3f882c112a2 0x11ec35b82290382 0x47408f87468453) (w 0x244e4e882e48d6f 0xc643dd8b9b0d6e 0x25443ce8b85034e 0x2eae0e0847b0582))) (q (q (w 0x2ef6173820105c5 0x2e143be831b0f76 0x11ec166828d034a 0x99426c4bbf8382) (w 0x24d4299860f09de 0xf4c1e783cb0fda 0x12ac2b1855b0792 0x19442c4858708ce)) (q (w 0x191c47f89cf0c1a 0x2efc0838a470c92 0xe5c5d587f1176a 0x1f8c3ee87e10892) (w 0x11ec3f287d9053e 0x1eea114c229092a 0x6a43be86b70636 0x1adc3dd4a47834a)))))) (q (q (q (q (q (w 0x25443ce81a70632 0x236c3dd4a47948e 0x41c5d687e091b7 0x78c4718a1e9757) (w 0xd8411187ef005e 0xf1c3be83e307da 0xe5c03987bb0876 0x2eac3ef87e11772)) (q (w 0x194447f89630fb6 0xf542368653124a 0x5240b286cd0fba 0x1f8c0af871d08aa) (w 0x8a423d80f101f2 0x2eae1c0837081e3 0x88c18c81e30f75 0x33c4a8879d0e8e))) (q (q (w 0x2e125e0c0d501a6 0x88c11081c703fe 0x156c3f74bc388f6 0x1fc413082691216) (w 0xc6c160829d0f76 0x51c5e1877d12a2 0x11ec11480f11782 0x2ecc5da88ce81e3)) (q (w 0xa74130890a8453 0x285c3f7855b0452 0x1fc43be831b0f76 0xa7c23d89510582) (w 0x12642568b9e919f 0x11cc21f8649118a 0x1f9c4cc84e7071e 0x1fa410782070fe2)))) (q (q (q (w 0x46c3f0871d089a 0xb9c1708107148e 0xb044678193051a 0x1eec15e8b8503be) (w 0x1fac4a8877d0636 0x1f8a467c47b01e2 0x11f4254490b88aa 0x1fa41b487de973f)) (q (w 0x274417287ba9783 0x1e745c2831903b6 0x2f0e23d82c10592 0x2efc5e2c47d0945) (w 0x10441f786bc977f 0x1c41b484b3078e 0x1fbc2558bbf0fd2 0x2ed42ad85630b12))) (q (q (w 0x18345e187f10452 0x194432a89631222 0x1b341ea844d08da 0x1f8c3ee87e10e3a) (w 0x5240af81650fbe 0x1d143f2829f028e 0x11ec07887eb119e 0x76c0e38b848453)) (q (w 0x12ce23d82230442 0x1c743f0890b087d 0x1d1c33681170c6e 0x11cc1c780550932) (w 0x1fb427384e9095a 0x68c5c2823b0416 0x64c08380f10fd6 0x8a452387e90382))))) (q (q (q (q (w 0xb34467821908f6 0x242e23d87f10382 0x2efe23d81db1709 0x1f7c5e3c3690fb9) (w 0x1924462849d1793 0x1f8438e844d087e 0x13a408d8473071e 0xc6410587bb09ce)) (q (w 0x242c160879d170a 0x291c3f48193020e 0x7045df821f0452 0x11ec07887eb0966) (w 0x2f0c1664229919e 0x1eec0e086b7119f 0x25443ce83190966 0x1fac11480d501a6))) (q (q (w 0x233a078c47b01e2 0x35406981af148e 0x8a625981c108f6 0x12cc0e0847b119d) (w 0x16bc2b68270919f 0x2e14180820b05c2 0x1eec467811d059a 0x3c43f9879d0632)) (q (w 0x7045df821f08f6 0x2b42a948cf8966 0x1542ac87471217 0x23f43518bb30b0a) (w 0x120424c866d114e 0x139c27484ad08e6 0x1fa411d820b0fda 0xa340d28b850fe2)))) (q (q (q (w 0x8a446782c10346 0x64c0e08bbf043e 0x8a623d829f0966 0x12ce0e381c10439) (w 0xc042878b43154d 0x233e17082690b0b 0x1eec5c281df0602 0x254418d82c1057a)) (q (w 0x3c43f982290efa 0x23fc3b7422988f6 0x291c1cb86a30c9e 0xb8c3ee87e10b0e) (w 0x15dc50b8269176a 0x16cc2d785590812 0x35411487eb053e 0x1fcc18082c10fe2))) (q (q (w 0x11ec15e8b8501e2 0x1fa41b084a88edf 0xfb45078397164a 0x2d0e5da87df0fba) (w 0x2d0a5d9c44b1595 0xa343f087ef0906 0xb94170810704d2 0xc043b784ef040a)) (q (w 0x1fac07887f30fb6 0x2e1416087f10452 0x2e123b7c47b057a 0xc6c3be82bd1762) (w 0x2d0e23d876f0f76 0x1fba5d8c60d13b9 0x1b141f18bbf8aae 0xe5c0a38107164a))))))) (q (q (q (q (q (w 0x1f7c3ee87e11772 0x1fa43278bb51792 0x1df45a1828d034a 0x1fac3b787bb0636) (w 0xb043f880d50452 0xfb45c5422988f6 0x231e46386488edf 0x88c11081c71735)) (q (w 0x2e2e1808aa89687 0x2d0c0e08b851736 0x1eec4a880f10fe6 0x11ec114879d0632) (w 0x15b458f821e9773 0x2e141668b9b0602 0xfca166cb430382 0x16c42a98b4387fa))) (q (q (w 0x25441668bb89787 0x8a43ce83190f76 0x3c623d80f10fe6 0x86a114c9db0aed) (w 0x76c34142cd85ba 0x237c00b89db8446 0x3c418982670f96 0x2ee614e8011057a)) (q (w 0xc5c46f8bbd0ec1 0x2ee414682bd01e2 0xc4422e85ac977b 0x124c1ad835d0922) (w 0x75c0a3801702be 0x299a5e5c2e705c6 0x194448887c3083e 0x2d225e6c3e311c2)))) (q (q (q (w 0x143c2734b498a2a 0x2f325e8c1db179f 0xc4c3e687d507aa 0x3d43e386cb0162) (w 0xc4c3e0814702ca 0x2ef40d28bcb01e2 0xb0423d8bb9051a 0x271c3e840b1857a)) (q (w 0x1c6c11d841f0896 0x87c3e187c70f8a 0x51c365814902be 0x276a07ac1d914b6) (w 0x296e48289c78346 0x76407a897b0f99 0x3d63ea8b7f14b6 0xb9a489c1d71225))) (q (q (w 0x128c1b7493d927a 0xbc2468357091e 0x78c5ab81a3001a 0x3e44898191127a) (w 0xa7c07a82bd028e 0xaf416080f10626 0x2bac3ca40b18162 0xb9413482e9152a)) (q (w 0x256c3c940f585ce 0x1e4429a87990cd2 0x77c0ff820511da 0x161c255855901ea) (w 0x1954492860d0b12 0x112c1ea846d0ca6 0x1e1c38b86c7083e 0x5943c287890f06))))) (w 0x1e5c0a3814902be 0xaf405888df0ec2 0x3c418b829f0582 0x163)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(9,125355869667467),(11,125355869667475),(13,657604719695413264),(17,8966176081197418266670),(24,1135039060446134318),(29,1139547611231781084),(35,8296332496021207130562548075782162),(38,57128644842754463595454510),(47,16616688715103144019930474951534026758),(49,1121528814205984976),(63,29319808793404826892607514),(64,950366185211486346),(65,1121523315976634537),(68,13208413754460270772294),(69,1860035030454681622),(71,9187577559523492823249),(75,129758144053323),(87,9335174031210683580598),(88,833266546713501846),(92,68613698442100704057581703),(113,1044962122311196807),(120,12416393280),(121,106115221553213),(123,20771641895413477735266988153133924386),(125,914325292021031050),(130,65289816507427531120648328),(146,824256049930616982),(154,41875144465334605295567828700955312268),(158,9002830827430517301302),(185,80273610948643),(188,11289668611578937106450),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873793445264703622),(200,13087637672),(202,10846928735012546469894),(208,106115422896285),(213,106691504051671356668428343),(214,1035923583082487942),(215,1035927981128999046),(218,487301465229079083184048208329127470645254),(234,10994520702001000833034),(240,15052993570294320398402),(245,837765199746654346),(246,1053937981860438154),(247,1053944578930204810),(252,57128644878783260614418486),(275,1080959577744744497),(276,9335169528711037681852),(277,12322934001327489499206),(298,1085473625417711761),(301,1080969475564880016),(302,846779546028163211),(306,194621209362531),(311,129207784546474),(312,133053122240658),(313,133053390676114),(319,129359342613637189834522644),(322,92484965279565451658190866),(324,132506990280809),(337,1116976274834137143),(338,14020088512500852293692),(346,2434136757675242939008448914014232),(358,6973711529761297449115),(373,1134992872366907451),(374,9297942725251046023214),(399,9150404751430072582169),(421,14794739153262386675778),(439,15436677319),(440,13423403142),(445,127243279833567804797796360),(448,127008761258150),(457,480499473734255572127530993747382554083357),(458,13577348635934058946608),(462,262466865186225991416331452422),(463,3514711),(464,15705145547),(465,13691871370),(468,1504253408134668358),(470,7261830577983853547571568783458310),(473,126941195970631135958482956),(476,648580475258544144),(477,783679667449479193),(492,6715317457702084681745),(501,13872496541112807530521),(505,14228807826),(508,127243722573444371188432916),(511,133605831123122),(512,1044962122311205058),(530,1058448728716075162),(531,819750794995089425),(538,16644776088),(539,257520847869472037016447426577),(551,12987070831177098764368),(555,9335079443521531822237),(559,16913244316),(560,12987016787981636993041),(562,73450914385104509913620614),(568,2535581007247682056356713288040480),(571,194620672491619),(572,194621209395299),(573,12953526425),(575,128658297348290),(576,16242229475),(577,133056612294850),(601,101716571013289),(606,13282196222757367775272),(607,13282196226605859799080),(610,12765561280206010277917),(615,1080992019110232232),(616,1117020816129196200),(617,1117024664621220008),(624,29319845722928921511723030),(629,8966135548799899492507),(641,100949254004974105169363023),(642,100949475365906288218857546),(652,1139531665762648237),(653,1080994218401956012),(654,1135037413930401964),(655,1135039063399170220),(657,20771641885508748347590385332159676450),(658,1058448728715903115),(662,2941281),(664,106113208074385),(667,851278747542053002),(692,13724918087124272185396),(693,921139219441970303187357958226),(698,138555110105330),(699,136355885498580),(700,138554908754132),(701,1135043461848514738),(703,450663675724193686901982937104),(706,9335169527061300076717),(710,100067102228534),(711,138554908754137),(719,102816283967627),(731,14351864145614343323654),(732,3547447),(733,14499438098204019736582),(734,14647012050793696149510),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,37783396497491139636985912),(740,3481969),(741,1544801200426909752),(742,3547457),(743,37782916774058281973399612),(745,3350799),(746,3547409),(747,1544788004676763680),(749,3547417),(751,3350811),(752,3547421),(753,14499591230488700059682),(754,14647165183078376472610),(755,14794739135668052885538),(756,1801475039213043758),(757,29319808829438021958082586),(758,102816082608267),(760,34156139369260889183813712),(761,3186987),(762,1338782648789837784812605715595270),(764,3186995),(765,14757656497436332810258),(767,14499591248083033849922),(768,8892375590805163081872),(770,37782916796574629366071325),(771,129661131472797063147208712),(772,128452353245149422426865676),(773,80273610948675),(774,3449209),(775,3187043),(776,2028448957264014187361744988487686),(777,126034501605920164077453324),(778,80273610948709),(779,101167352135815),(780,1589839395187032124),(781,13577312604388730871887),(782,1035908187906162790),(783,1089951383434608754),(784,1080944184179867760),(785,3023201),(786,702641815480746012),(787,1116972981198831736),(788,1053922586415644778),(789,1121530462130938039),(792,3481935),(793,3514703),(794,125903880405126),(795,3514715),(797,1044962122311065769),(799,1085473625686343849),(801,109962371203209),(802,3416411),(805,133602676686913),(807,15705358563),(812,103366643761291),(813,9334921798841869369497),(815,134156727894228),(818,116560246309013),(820,9297942728005730672686),(821,109413756493959),(824,13318999609771288756258),(825,1860046026913169450),(826,3416427),(828,32342381650910976496189482),(831,36574286156395326617550880),(833,1053944579131490442),(834,264950301641537240492568870991),(836,85315250605123499506184511839931206082456947326992418),(838,1116988371609788462),(839,1121498574213201966),(841,1860111448459337810),(842,287236849531992826346637746214),(843,3449203),(848,8412589094357100200082),(850,14564253830),(851,7121285487298574753916),(852,1053937981860438171),(854,8633918497494601515146),(855,309521584070549424160954048537),(857,1026917483809177768),(858,133605831188693),(859,864793943195304000),(862,2028466290842674116885172300431366),(866,284757342233196325944452268058),(872,9298244509318241714380),(886,684627416971264024),(906,9335151511563212128460),(925,2028466291749516060052333485178886),(927,103366643826845),(929,124806851911818),(931,864771402066083904),(932,134156726853715),(933,1040432681274515591),(934,262474119589653374185372729350),(936,80273610948686),(938,11544100950),(940,80273610948698),(942,80273610948704),(943,37783396492987540009615416),(944,95669055717422),(946,1026924630701891752),(948,134156727500883),(950,837755303000883335),(951,299616249703458678613349761050),(953,133603012305043),(955,138550009200764),(1026,1139540462862344379),(1036,1540347081171599447),(1038,1134987379708313724),(1103,13429788191944845393964),(1104,196819561537603),(1105,196819561537571),(1106,1026942225639678146),(1107,3383655),(1108,1117019159009239136),(1109,1121523865061089449),(1110,36574286196931021798768688),(1111,1094503917638443206),(1112,12215238721),(1113,100617059385479),(1114,36574286124867380446691360),(1115,36573843403003012200005657),(1116,36574286124865180886564896),(1117,13872496542763753201752),(1118,133605830336595),(1119,36573843430029008950460454),(1120,1508769654561849426),(1121,2028448957264014187371642338213922),(1122,3481959),(1123,1562805702123634726),(1124,100617260703894),(1125,8855486620552901755047),(1126,581900129045338900901715820592),(1127,626472621950035020297843089578),(1128,129205167055014),(1129,3121511),(1130,1080949679992873053),(1131,101167351095319),(1132,12987016787981636935697),(1133,105565599940672),(1134,12483739713),(1135,12483674177),(1136,1585355587641417808),(1137,8965991420966902775942),(1138,27808651554922487624187926),(1139,127006881423459),(1140,132502896615594),(1141,132506923163821),(1142,139104596893867),(1143,1139543212648366288),(1144,1044962122311065775),(1145,1139547611231568050),(1146,851266649557827642),(1147,3121505),(1148,80273610948694),(1149,3121523),(1150,3514721),(1151,3383643),(1152,2892123),(1153,3121499),(1154,837749804301860922),(1155,9298028310144627245212),(1156,616566683599825468032359530663),(1157,1099011911687823507),(1158,16980418780),(1159,3449175),(1160,3383639),(1161,102816082665626),(1162,819735405792378934),(1163,2810191),(1164,96768768712843),(1165,869298093920985248),(1166,1139516820342284448),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,3416445),(1171,1121515066820493479),(1172,1121530459983323305),(1173,783706608773414958),(1174,869298643810304046),(1175,7121294492848896786478),(1176,1540340484101824594),(1177,1135013220848730158),(1178,14315123807345938333762),(1179,309519165923766794971811274812),(1180,16980418748),(1181,2170475350252355925755882562535503),(1182,6899915550115495231642),(1183,9187347845151943131182),(1184,1139547611231617208),(1185,869297544769192109),(1186,133606032556210),(1187,16309330098),(1188,1139516821147631770),(1189,103366643826827),(1190,7158160941804285935750),(1191,102814740168794),(1192,12886393006),(1193,1544788004676763728),(1194,1062978718233223343),(1195,12886392928),(1196,1085473625686343855),(1197,2535581007247682056356711945732113),(1198,1139547611231699122),(1199,1094504467595583658),(1200,127005875372207),(1201,3383631),(1202,34156139369251542462447686),(1203,2842967),(1204,34760011924706101771681818),(1205,9298280537558256320614),(1206,1139547611231748312),(1207,2941271),(1208,1544791853705510950),(1209,31435871735624143372337174),(1210,824254399454986286),(1211,1139543209829310624),(1212,1044962120432017583),(1213,127005875364010),(1214,1089997560506671187),(1215,15503745190),(1216,13208413754460270542886),(1217,16309330130),(1218,102816149790859),(1219,1085481871218122919),(1220,74962293209726508034556072),(1221,106115154436265),(1222,16711983288),(1223,16644874457),(1224,842274297670189203),(1225,842274297670213779),(1226,132505715417264),(1227,138548934869085),(1228,129206173802669),(1229,3383659),(1230,36574175475925936020848688),(1231,1116994424628682904),(1232,34156139382762341008801834),(1233,3383667),(1234,132506721845357),(1235,1544801199621603384),(1236,102816149790893),(1237,3122240455364105195389349438561857214248787978),(1238,703177750965524787600633831443),(1239,13872496542212319518776),(1240,13872496542762679066649),(1241,3416435),(1242,3088755),(1243,34760417784597621097512998),(1244,119307481817234),(1245,3121521),(1246,13651153631026661179442),(1247,1139544860908806301),(1248,129207784136843),(1249,1085497266260017296),(1250,1589837195895308344),(1251,6863013050370640396423),(1252,1139543212648317098),(1253,129205167063215),(1254,139100838338653),(1255,3481963),(1256,12685009069),(1257,11745444009),(1258,869298094457880745),(1259,96218610188433),(1260,132505110683753),(1261,837765749569536138),(1262,1693488158186602552),(1263,1139544860908855483),(1264,8560226104488653357120),(1265,14020088508102268911676),(1266,29319845722928921377816598),(1267,9150449786876590481433),(1268,13577366650333239574576),(1269,8412710712439840768194),(1270,96768768565387),(1271,70125667395848190443806784),(1272,864786791268876305),(1273,105557411618833),(1274,12618009843415447429145),(1275,1116998273120706712),(1276,8707773035480162844736),(1277,8412710709141305884866),(1278,76171514204273961640591561),(1279,309521584070549424159477661725),(1280,13872496542762007986201),(1281,133605831155925),(1282,16617195862012337906097615151594356742),(1283,1121515066820534441),(1284,129204361674891),(1285,69519986937908557633470598),(1286,8486326530506415587462),(1287,284758853980834210783664201807),(1288,819723858168487990),(1289,136128068501605072126751667825461067702278),(1290,9150454358654328242328),(1291,1094477526070509718),(1292,1094477526070542490),(1293,869297544030929050),(1294,139104060383445),(1295,940907879848905379600898433116),(1296,1099011914909311159),(1297,9297942706013082640430),(1298,136905573990569),(1299,20771479616325677961960456857401491490),(1300,1094498968359362743),(1301,693282995252667918627511648273),(1302,1020120928945452853645913292880),(1303,127007620407462),(1304,72542670448848202592682128),(1305,100063276326966),(1306,1085497268139204777),(1307,1508759207657799760),(1308,13356005721448725102666),(1309,1121528813870252208),(1310,29319698144468883111936022),(1311,12987327531407586541600),(1312,1085473625619144864),(1313,32342381650910976496230442),(1314,299615645461932312132019552281),(1315,1040437078247301184),(1316,29319845736440270149648410),(1317,35063091961364546388115530),(1318,8966176068551893532811),(1319,13577366650333239771216),(1320,1085494518957400233),(1321,127558852591715),(1322,5132066196407620016681475903127746),(1323,132502896590993),(1324,1121523865061171383),(1326,29319698112943136233275424),(1327,12987052816778924392473),(1328,869295894494970001),(1329,9298280542513307263160),(1330,626468993401625645455355109422),(1331,12618036865563303231567),(1332,1558357077675171922),(1333,34156139337730741036646417),(1334,264948488215900815754013491232),(1335,114852565094406983399596124),(1336,1540279456911450119),(1337,8633859902864313901102),(1338,132506990485680),(1339,1094504467595583690),(1340,783695061149524014),(1341,869298093987963025),(1342,139101174431901),(1343,1715924790516842528),(1344,37783211944479808718872593),(1345,1139516821147566234),(1346,8929066404872709161106),(1347,76473450479740094625972418),(1348,828762947153215635),(1349,601709892044670097435440767022),(1350,1058449279075852442),(1351,1058452027854921882),(1352,1089973376754573478),(1353,1094477526137757862),(1354,9334903784442621657134),(1355,1121502422705299632),(1356,7674696811761380884625),(1357,37782916796570231252451357),(1358,8929264565456209068167),(1359,75264524651118265860980930),(1360,1044962122311344322),(1361,9187505488733100589209),(1362,1121502421899804825),(1363,1139539913106481325),(1364,1089974476467519658),(1365,2028384577127457100133599765872650),(1366,1058449279075868826),(1367,842273746773524627),(1368,1139539913106366621),(1369,1121523315305275561),(1370,9335174030111171870889),(1371,6715398552734161813527),(1372,56524034381554891686461486),(1373,29319845736440269612777498),(1374,132506721845329),(1375,14564253847),(1376,10738647067),(1377,103367400792108542938767439),(1378,73450914551760238665105602),(1379,309519165923820841466545766479),(1380,1139544862049927341),(1381,1661881594988331040),(1382,2974049),(1383,1094478076094898330),(1384,111225787599529900205940815),(1385,1139544862318100653),(1386,869297544769175725),(1387,14564352146),(1388,1080992019110232241),(1389,596758736461362113949749231792),(1390,132502896558225),(1391,1139544861915447469),(1392,12987016787981905403921),(1393,1044962122311000233),(1394,6420115509326666539037),(1395,9334921799940642766894),(1396,121509726724252),(1398,1121502422705299616),(1399,1896081971361939544),(1400,1085473624948064302),(1401,106115489988765),(1402,101167352135833),(1403,1085497268072095913),(1404,1094477525197996179),(1405,1540340479873966102),(1406,1630397080533745738),(1407,34156139369260888915304480),(1408,12987052816778589241376),(1409,16617195862012035674647215643683856390),(1410,3039575),(1411,693273019548548698589418889223),(1412,1121523315305160857),(1413,1080994218402029740),(1414,1589832797848731696),(1415,34155991763778151360233489),(1416,12618090910408166268950),(1417,12618090910408166268998),(1418,27808651550416138681237526),(1419,9150368735829206351897),(1420,76471679362595747410477102),(1421,941364485729820833),(1422,1121523865061171369),(1423,1139544858761240749),(1424,37783211944479808718897181),(1425,29319845736440270149992480),(1426,27506309415048039130251290),(1427,842273196279382070),(1428,129207784259722),(1429,869291496448458905),(1430,869287647553724561),(1431,1094478076094660755),(1432,7121294492848293650486),(1433,1049465169229701254),(1434,106115221553297),(1435,100065222246447),(1436,1040428282691272873),(1437,7121294495598012334134),(1438,103366643761299),(1439,1544785255830536266),(1440,8855256889683039871030),(1441,14832787602),(1442,13245271208861257801798),(1443,130303940485293),(1444,76473708761179824573505709),(1445,1135012671898656924),(1446,6899906535768877908119),(1447,873796744135131270),(1448,8966135548799832473746),(1449,73146911988719982226849931),(1450,1040432681274695830),(1451,873794544776331398),(1452,72844311567401956903420048),(1453,1040450824424702118),(1454,1139544860371943580),(1455,15369437304),(1456,136905574121561),(1457,245127845437653925773738852358),(1458,79171280298031),(1459,32342566145363964701524006),(1460,100615448510550),(1461,873799495061913738),(1462,6899906538517589876886),(1463,1139547611231699156),(1464,13577312602188029493265),(1465,12987070831177165439005),(1466,1121530463204548777),(1467,1085496717980573866),(1468,1089965679099134066),(1469,1026926829792256135),(1470,68915929924027608517173394),(1471,837764099966386234),(1472,837769596048064646),(1473,12483739738),(1474,105564660367424),(1475,102815075868819),(1476,3039585),(1477,9335142475223409205418),(1478,284755528881373903497283764250),(1479,103915661418669),(1480,7121294495598012383400),(1481,16309330146),(1482,1990885),(1483,1026922981165957178),(1484,56826413423920840040464530),(1485,7084391993653530525760),(1486,9298244509318241452204),(1487,1094503917571063974),(1488,101716638163113),(1489,12416573609),(1490,864795044049387584),(1491,7084391993653329182784),(1492,32342344752912628822786065),(1493,1040455772092547206),(1494,264948488215860256965732286481),(1495,132502896615590),(1496,1896150141418274872),(1497,13614134025594652065821),(1498,105561237168192),(1499,264948488215860271809340612625),(1501,864757655418904640),(1503,8338874182803527712832),(1504,1035933472713662528),(1505,9335151513209392218258),(1506,1094503917638443174),(1507,864747759143018560),(1508,105560029061184),(1511,1139539913509019818),(1512,1139539913509036205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d60788ba31161 0x22c407a89130b19 0x3c418983150f36 0x71c00940b18162) (w 0x24540f1821f1226 0x33c458879b0f5a 0xc4c05880d501a6 0x1ec2058c0f1062a)) (q (w 0xf5c5d6807f012e 0x82c11c87b30d92 0x41c10f858d11d2 0x3d40aa87a31162) (w 0x1e6c3d3811b0e32 0x3c418a80b10626 0x163207cc47b12ae 0x22c407a80f903ae))) (q (q (w 0x3c418a83130f36 0x3e6114857481eb 0x8a61ea83dd1059 0x15d6224844b0e6d) (w 0x1f12458c8b301e9 0x1f04365871b175a 0x41c08f88b38f9e 0x41c08e88b294b7)) (q (w 0x24145d6894e9167 0x6c31487510c4a 0x22ce0838a5b1166 0x1f1c08f811d0eb9) (w 0x112c565852a94b7 0x1f1425683dd02ba 0x1f443e686cb0e36 0xc4c08e81170faa)))) (q (q (q (w 0x1c6c5d987c495d7 0xf740ae81190a56 0x1f343658905095a 0x2bac18987d50fa2) (w 0xa340d28a5b05c2 0x2744112823b0472 0xc4c458821f0446 0x3d416080b101e2)) (q (w 0x2bae3468a489163 0x19541348bb10aa5 0x1a341f6846b0f2a 0x1e5c14f83e30f0a) (w 0x5543c3844b0582 0x46c38b80f50f12 0x3c418b80b111be 0x1e24225815515d6))) (q (q (w 0x1e1c08d871715d7 0x3c418b88b111be 0x3d416080b1020e 0x4743e580169163) (w 0x112c0aa876e9763 0x1cac42e884d10f2 0x68c0068a1710f6 0x2ece18b876101aa)) (q (w 0x25325dcc17d0539 0x47c08d87551766 0x22c40c88bb116fe 0x2c408380f10626) (w 0x3d406a82bd0582 0x2dfc08d8bb29163 0x6445d8875502fe 0x253602981070626))))) (q (q (q (q (w 0x1c5c3c3810715d5 0x25340eb83170236 0x3d416082bd1162 0x882575c0f10162) (w 0x7fc57588df0346 0x3d416082bd129a 0x2bae45880f10162 0x1f4c30689dd0aa9)) (q (w 0x11ac3b7864f0caa 0x107c2258155034a 0x41c14f8a5b13b6 0x237c0ed87c30faa) (w 0x3d416082bd129a 0x45c38d80ad0156 0x14c57589050f8a 0x3c418980b11162))) (q (q (w 0x4740eb892a93bb 0xc5c4a68aeb13ba 0x3d415e82c101e2 0x2c605888b100a6) (w 0xee623083b908dd 0x22c638b814f0ddd 0x236a4a6cbad0f21 0x4442f548db91be)) (q (w 0x1c5c37787890856 0x277618d87970f0e 0x1f02575c3dd1489 0x5645754bb180e6) (w 0x1e3c3c4879315d7 0x2ece3cb86ef0d8e 0x2ef65bf83131709 0x23743dd83190f39)))) (q (q (q (w 0x2dfc18c858c9797 0x1f1c225871a979b 0x163418c87ca97a7 0x141c29a4bd5802e) (w 0x2f6606289aa97af 0x17145edc66304c9 0x2f7e1cb83c697bb 0x2f8610f82dd0665)) (q (w 0x137a5f1c2ff002d 0x112c1cb846b159a 0x1fac18a87b0959b 0x1cac5d6885c97cb) (w 0x2fa6162800c97cf 0x1ee25f5c47516cd 0xc5c3b04bed8892 0x2e242a34bef970a))) (q (q (w 0x16f42e8807897e3 0x163418e893e8ba3 0x2cda5f9c2c50576 0x25343c44b37863a) (w 0x1b1c3c387830e2e 0x2cde59b8030929b 0x2fd63c3831d0f4d 0x2fde3c4831d0f51)) (q (w 0x15d4393845510b1 0x1b5c039882097f3 0x2ff603986de97f7 0x1cc3724bff872e) (w 0x1b9c2ad86e29803 0x11343af4c0380e6 0x1c5c3cc87970f2a 0x1abe21186ae8ebf)))))) (q (q (q (q (q (w 0x1e4a602c1ab08d5 0x1e12603c7b3063a 0x1d82604c7a5063a 0x302e19981c703fe) (w 0x2c42606c56d0b5d 0x11d43d745d78bae 0x30461b487ae981f 0x13bc2918a35180d)) (q (w 0x249430685a70b12 0x53c23586530caa 0x171c38c85650ac6 0x71c19982e905f6) (w 0x254416787b7039e 0x1eac39e879f053e 0x2c43788bf70842 0x7fc1724c139812))) (q (q (w 0x2fcc59d8c158666 0x1ee259dc951058a 0xccc17e81f91826 0x254459d82cf038e) (w 0x2cee3d38bf70162 0x1ebc23e84eb09d9 0x198c23c8217093a 0x1af43d885c306c6)) (q (w 0x10fc1c783970732 0x19443da88ff114e 0xf8c1f783e507da 0x53c22585eb08d6) (w 0x2c9c08d801d0e32 0x1e8c2108b3b020e 0x1cf43d58bf70f4e 0x2c437887790f3e)))) (q (q (q (w 0x1af43c142179812 0x3b420a843f06ee 0x19442ed891111fe 0x11ac1f783e50cba) (w 0xa7c21088b111ca 0x1bbc06487390f16 0x46c0838c090162 0x47c495801d17ea)) (q (w 0x2fdc08e8217063a 0xddc2258bf686ef 0xc7408d8bf50e2e 0x2a2c4f24377842e) (w 0xefc28e87950792 0x71c51a86af0a76 0x24fc3b08797039e 0x1e6401884491482))) (q (q (w 0x1bbc3c484210192 0x2a0a275c0b1063a 0x1e0c27582fd1816 0x85c18e8c0912a2) (w 0x85c18e878706ee 0xdde5c88950842f 0xddc128824f166d 0x254419a833105fa)) (q (w 0xc743644217842e 0x26e407e43778d8e 0x34c01c84eb8206 0x23963828b7a8d5f) (w 0x32166c2cd0665 0x91411e823710ea 0x90411d8b84927f 0x85c49f89b98fda))))) (q (q (q (q (w 0xe641c8873a927f 0x10fc21e83951517 0x195c08388ff0b92 0x34c23381470ca2) (w 0x1f7c3a287e507a6 0x743f087dd0dea 0x263c0138104872b 0xb745bd822306ba)) (q (w 0x34c23d81470662 0x24fc1ca88e5020b 0x2efa1cac225042e 0x40c1cb8ad70d8a) (w 0x1f7c3f587e901e2 0xccc3f087dd0dea 0x51c08382df05ba 0x2e40138029034e))) (q (q (w 0x2c10f822103ca 0x4143f840b9801e 0x85c05c83950e1e 0x1b164c68b7a872b) (w 0x1b14058870517d1 0x1abc5c246c5846e 0x10b405e493f8016 0x88c013810301fa)) (q (w 0x34c07886af1736 0x2e41ca86c50dea 0xc5410b800b17f2 0xcd436281048173) (w 0x41419a439588f6 0x107c37e410588f6 0x2fa2082c1050e1e 0x87c19a870503ae)))) (q (q (q (w 0x41608286c5154a 0x40c0138039174d 0x41437a80d301e2 0x85c18a80b90832) (w 0x1f8c1ca87008073 0xe618a82170072 0x1c2205cc3c10a35 0x1ba438086fb1752)) (q (w 0x90c05886bf0dfe 0x3c449f41058662 0x41419943958dea 0x7940eb82dd072a) (w 0x2c41674105820e 0xbf419886c5072b 0x3c4275442d842e 0x9c0cc842d0dea))) (q (q (w 0x514082821f0446 0x85c18a80390016 0x88447286f48073 0xe40a3802901a6) (w 0xcd201cc217062a 0x1632078c331125e 0x15fc03f41058332 0x13aa216c397175a)) (q (w 0x2f940f28223004e 0x41c07a800b085a 0x5543d387a3028e 0x34c3d487190f3a) (w 0x75c082442d842e 0x3c4216821f0442 0x84c01c86f101ea 0x6641104039842e))))))) (q (q (q (q (q (q (w 0x87c0f1891481e3 0x2c9c10b8147019e 0xb9c0df86a0820b 0x244c48a81e30446) (w 0x1bc40828147019e 0x85c3d087ad164e 0x2e5435041058072 0x244c10f8223037e)) (q (w 0x47c0f18b5305ce 0x642216c217002a 0xcd45ab82f9047a 0x10b43a3847b8662) (w 0x13ae07a8b87042e 0x117c11e8ba10269 0x244c17e8069002e 0x51c05080a705c6))) (q (q (w 0x1bb2034c011023a 0x41418a84eb085a 0x70400b40a18072 0x90c19a82211226) (w 0x1c14050811d00d2 0x41418a84eb0dea 0x2e6201cc2170072 0xb8c489823d014e)) (q (w 0x28610b81470666 0x1bd408d810585f6 0x4d601c86f1062a 0x2d5c23d83150fb5) (w 0x51c21680d3122a 0x4d407a811b170e 0x28f201cc2170072 0x129c0ac87e91792)))) (q (q (q (w 0x9040e586cd0452 0x2cfa07ac421047e 0x3d45c2413587da 0x28cc270442d8fbe) (w 0x129c6088a3c89d7 0x9040e586c90452 0x1e8c210858d047e 0x10b418a815b0f4a)) (q (w 0x244c01580290442 0x51c4ab80bf01ba 0x46c01c80df042e 0x2ca2082c11b020a) (w 0xf54238457f83ca 0x209c22a841f029e 0x217436d887510e2 0x2dec0f2872b16be))) (q (q (w 0x914193892d1266 0x88411182250486 0x28417e80dd0052 0x37c10b8213028e) (w 0x1eba050c1050072 0x1f7a238c7e9062a 0x140c3d140f581ea 0x3d418a87a50f4e)) (q (w 0x129c328896308e2 0x97c11481cb08da 0x3d64ab815900f6 0x2e14357c3150b19) (w 0xfb42398bbe8d8b 0x10842708acd07c6 0x23963ef87e10fba 0x28cc23985570f69))))) (q (q (q (q (w 0x10842708acd07c6 0xc543d287a70f46 0x13aa472c95711ca 0x13ae3d287b50842) (w 0x1f843f784210bad 0x255c27583150fbe 0x1c6418a871c89d7 0x10b62168956925b)) (q (w 0x3d447282410d41 0xc543d687a70896 0x8844ab8159085a 0x88c0f28be503a6) (w 0x1b2411f800c81eb 0x3d421683150f5a 0xac0148221125a 0x2fc06e8913001e))) (q (q (w 0x37c10b80a1028e 0x11c2050c1050072 0x11cc23e8193093a 0xd8c0f284ed0446) (w 0xe3c1cb86bd17ca 0x1ed447f88a7087e 0x28cc1f783e50ca2 0x10842258a4908d6)) (q (w 0x1eac39e89570f46 0x1e9c00e879d029a 0x41c01c8b270f4a 0xe5c55d40f5842e) (w 0x1f740a784210896 0x1f7c083803912ae 0x10b607a83150fc2 0x53c210844b1809)))) (q (q (q (w 0x2ca45e4895708e6 0x79446881a708e2 0x1f843a3842d17ca 0x24b407a83150fbe) (w 0x47c0828039042e 0x260c5bc40f58142 0x10b610f823716f6 0x10b416e82190665)) (q (w 0x21c45bd42dd8332 0xb3616e82cd11a2 0x18a416ec1e509d9 0x10fc1c782cd0306) (w 0xf8c1f6865111fe 0x53c2108a4908d6 0x2dec10f42cd820e 0x1d74430842d83ca))) (q (q (w 0x10b4397492f90ba 0x23e249fc72b0c4a 0x10b641d883f085a 0x2dec2468b2910e1) (w 0x112c1664983843e 0x21440f28982859b 0x24fc21682cd129e 0x1da2166c11f125e)) (q (w 0xb3410b442d8ab2 0x3d405081050072 0xe5c1eb89a0859b 0x85c5bd80f48ed3) (w 0x1b6c5f38826925f 0x1cac36d884d0296 0x41401c8243125e 0xb3407a80a1020e)))))) (q (q (q (q (q (w 0x3d40508be1042e 0x2eb43fb492f842e 0x6c0a58b571006 0x41c01c82170486) (w 0x41431282cd01ea 0x28408f892f0eb2 0x85c05080f517c2 0xd5c24784008143)) (q (w 0x5c0d7848d01eb 0x6400583350382 0xb3618a87e0820b 0x239422588038f4e) (w 0x23964ab8be5029e 0x85c48981050441 0x1da2082c0a1023a 0x21c4426882709e2))) (q (q (w 0x24cc03486db10ea 0x4141128243048a 0x74c171821305fa 0x51c05382e703ca) (w 0x1a610b80a1023a 0xe403488e51259 0xb9c0f281d3017e 0x28408e8147014e)) (q (w 0xc543dc4069842e 0x23dc50f41058fe6 0x8a40ac84eb08da 0xc5436648e592ae) (w 0x112416648f78d92 0x66c23f42cd9422 0x13ac12085570442 0xb9c0f2815911ca)))) (q (q (q (w 0x10844f248e592ae 0x56c3ef8bc9125f 0x11fc1e4855709d6 0x70c0cd809508e2) (w 0x239447b823f0442 0x255c3628105059a 0x79403481a10606 0x29c48982e305ce)) (q (w 0x85c0a380bf0152 0x28408e80190072 0x1a65fc89968073 0xcd2050c1e50965) (w 0x242c5974217858a 0x16bc05c85b0859b 0x10ac0ac8a6a8173 0x13ae0d3822088ff))) (q (q (w 0x115c1dec3bd08b9 0x76c5bb48e58812 0x16541c588ca9217 0xd5448448cb8b26) (w 0x24264658579080a 0x294a49fc35907c1 0xf4c236498386c2 0x104448b83c6931f)) (q (w 0x9d404e8284922f 0xa1617e832e84eb 0x23962d788e50b65 0xa124cbc4c10a69) (w 0xe5c21f49a1858a 0x287e49286389423 0x16fa59bc4c70945 0x110c2d945f98bf2))))) (q (q (q (q (w 0x115c18585b49677 0x2cfe15d82968b6b 0x87a58ac3ed1629 0x1a343c44b91846e) (w 0x2e5605880fe8d1b 0x2e663ea84230de5 0xc643d484210f49 0x189a5d3c3190de2)) (q (w 0x2daa5d6c6ed0846 0x4c00b8bbf82fa 0xcd41038b7b0322 0x2f8615d898d0662) (w 0x2f9e42e841f16bd 0x2fa620f84230e01 0x2fa4387842110cd 0x20dc21586fc97e7))) (q (q (w 0x2fce5f98845180b 0xcd25f0cba717c2 0x2f84605c23d056e 0x10843f14be1974e) (w 0x2f84608c6f50fbe 0x23042814be18626 0x14d2460c47507da 0xc4c6084c13968e)) (q (w 0x305e15d8bf29823 0x126260cc8fb0b45 0x108438448d391a6 0xc1c1974c1b90c2) (w 0x27441974c1d846e 0x249c610c237183f 0x305c5f981430536 0x30445f08ba70832)))) (q (q (q (w 0x1bbc1dd8788924f 0x1d82493c31b124e 0xcc419a82070392 0x1de40b380d50206) (w 0x726058841911b6 0xe342cc8bb50fe1 0xa6c0cb81a3007a 0x1fc25d3c0d50832)) (q (w 0x199420685951776 0x5940af8ba70202 0x2eee06a82990832 0x2e143a382391231) (w 0x2e5408180a3174e 0xa640cb81a31776 0x2f2c3f180d50536 0x2df25d3c0b10832))) (q (q (w 0x28c0c8875517ce 0x106406a8b950532 0x59c19a8237047a 0x8dc11e858d0162) (w 0x2e9c0588167066a 0xc6c18982d30392 0x87a0e4c9270632 0x79c10f492783b6)) (q (w 0x164c2028ada96fb 0x152256dc599173a 0x2e9e1f68b11160a 0x2eee0e581c50441) (w 0x26425f0c4cb1739 0x47c12e499181b2 0x308e10c82e49823 0x15fc4594c25865e)))))))) (q (q (q (q (q (q (q (w 0xda451e4c2785a6 0x1fec06484211853 0x18740a481670dda 0x66c1e987a10072) (w 0x1d740c887f7032e 0x20b2615c17d0c42 0x20ac41986d312b6 0x211c4ad8840985b)) (q (w 0x25f2617c83f0daa 0xf8c2ab841506d2 0x30b461780c90826 0x30b623586511222) (w 0x30be20c859917e5 0x1afc385895b0e21 0x256c3dc4c318e12 0x30b43d886c90f66))) (q (q (w 0x256e5998c2f1862 0x3d60cd80f50d65 0x3d45998b9d12b5 0x193c0cd86b292b7) (w 0x287c4f14c2d891a 0x3241b48863082a 0x208c4348b9d185e 0x1ea4380885f106e)) (q (w 0x3d44ad8b3310c2 0x1a40f282d9185a 0xcac17c82fd043e 0x58c0b4816705d2) (w 0x26440a38c250292 0x30aa4adc019023a 0xcac17c86b3130e 0x5a461383e1184a)))) (q (q (q (w 0x60c3ae814902c6 0x5f41a7834d0c6a 0x11ee4ad847b12b6 0x30440a3832b1309) (w 0x120c07a495b823e 0xa3447181e5035e 0x244c17182e50322 0xcb419481c10282)) (q (w 0x2052194c95b08f6 0xd142ab844b12d2 0x23e4312875106d2 0x296c30e817d0306) (w 0x41c08d894f023a 0x51c0d2828d182e 0x11ec05883290072 0xa62194c2d312b6))) (q (q (w 0x1be405880ff0cca 0x20544b484190842 0xd141a8844b1452 0x23e4312875106d2) (w 0x18740be875d0306 0x46c08f894f023a 0xe40a381a5020e 0x24540cb8190865b)) (q (w 0x11ee00c87db062a 0xda448ac39717d5 0x256e3d287a30f6a 0x2f243f789150fb9) (w 0x7945f2895b062a 0x66c10f847103a6 0x64c47186c5037e 0x118c21d49159006))))) (q (q (q (q (w 0xe7c31b85030822 0xea4c3c3970c66 0x1a143f987f10886 0x1fb41e984f1095a) (w 0x137424d84ef0a6a 0xf8c4c3867b0cda 0x2d9c23a87ef0aae 0x64c2388b331792)) (q (w 0x1f741cb87df12ae 0x8640e980f51006 0x264417381e517ca 0xf4c29d87b2930f) (w 0x155c1f186850792 0x3d40e2847112b6 0x7e43d287a30d8a 0x255c0c98987062a))) (q (q (w 0x8640e982e31006 0x264417381e517ca 0xb9c0f28219185a 0x11ec0be8991122a) (w 0xcb40a089130652 0x11d44b7849c81eb 0x2de443883691586 0x69413484e710da)) (q (w 0x1244426882717ce 0x1a843aa86c5091a 0x78c4c282e7037e 0x244c07a80150022) (w 0xcb419481930282 0x11d4463844081eb 0x15fc406432d872e 0x18741f68369065a)))) (q (q (q (w 0x2c9c51481a5102a 0x23e418a83450fee 0x47435b817d0306 0x64c083811f129e) (w 0x123c219859088f7 0x16461ab849306ba 0xb4449e82190d66 0x244c05881c10d8a)) (q (w 0x3d6194847b01ea 0xca63d283150fbd 0x231e1a983590865 0x202241c3470905) (w 0x14407d4081868a 0x3ee0b78b2c80a3 0x27aa48acbe91809 0xd144fd493d8686))) (q (q (w 0x1a8600b86a092b7 0x2f324c3c18f1691 0xd5c4fe49eb97aa 0x27f60bd8b6293f7) (w 0x17d250fc00b1539 0x263446545f582ee 0x296e0a98bb69197 0x2f822dac18f0b69)) (q (w 0x12245134a9d8316 0x148e2438522944f 0x10da07bc48901ed 0x15c1d143db87b6) (w 0x1a8221bc4e509ce 0x9b416644898322 0x1a860088b52859b 0x146a1edc42907b5)))))) (q (q (q (q (q (w 0x267c56a4429840a 0x2c9e3e58b968a37 0x172e589855b0b95 0xc640e48149147d) (w 0x1e9c1848bec947f 0x1b2438c82430666 0xf62596c159029e 0x90c11e86c91662)) (q (w 0x1bc405883350662 0x1ea4233846f165a 0x2f2c0e48651147e 0xc64169831b0ef2) (w 0x2cb611e89ea87b3 0x1de45e58b31846e 0x2d2618c82d30636 0xccc5d089d113d5))) (q (q (w 0x1de45e58b49066a 0x2d2618c82d30636 0xeb25a9c3ed0bd5 0x10fa1d6c7af096a) (w 0x44452484b59516 0x7243d38b638896 0x52447f87ab0e7a 0x1c40b187190f52)) (q (w 0x2f2c5a481690d92 0x2e5e1ec831905a6 0x22bc23e80e306e1 0x1ec43da8479075a) (w 0x244418d8a5b1626 0xdcc0b18719114e 0x28fc32a837b0956 0x17bc0238663006e)))) (q (q (q (w 0x1b24038806f0b76 0x1e7c1ec896302d2 0xd8c51e80c30e7a 0x5243d481c9172e) (w 0x2f2c5a481670de2 0xb4c5c1831905a6 0x114c0fe88c2806f 0x2cc095812908a2)) (q (w 0x1bc4fe40e38212 0x4a65dd86b28213 0xde18c80370f49 0x4ae0e481111719) (w 0xde18c80370f45 0xcba1bdc0090ed9 0x9145a043ad933e 0xf4c3d443d98486))) (q (q (w 0x27aa228c319006e 0x14ec10f82051776 0xf6422887b30a72 0xb4c18d87791796) (w 0x1e8c01b83c90632 0x1acc3b040378632 0x14ec29c848f041e 0xc6c19a8333056e)) (q (w 0x1e0a1ecc3c9006e 0x1b1c3c4845187aa 0xf6618d83d902d2 0x114e41983d50dcd) (w 0x1db636083d50e45 0x1aca178c2f10c09 0x123c10f8bbb040a 0xf2429d853907b2))))) (q (q (q (q (w 0xbc60e482f087b3 0x1aca457c3530a39 0x1d1a51fc221032e 0x190a5a0c0150032) (w 0x24c1c6864382ca 0x87c0f7804f0122 0x1f743f183d50d9a 0x14e429d82210a2a)) (q (w 0xf6446d83c90626 0xd4c3214b4985a6 0x13c28e80910126 0x88410f820503de) (w 0x1b341ea87e28a3b 0x14e43ee851d0c87 0x2d2416988db0792 0x126a28ec3d90626))) (q (q (w 0x1b25a4c8a706d2 0xe3404a809102c2 0x2eec0d281e709a2 0xf543668221043e) (w 0x1f8c3ee850b0a12 0xf2401b83130a72 0x147416983d911b6 0x68c0f3874680db)) (q (w 0x2e125c6c221043e 0x1b426585390a16 0xf241ec851d157a 0x172c3f0406d8626) (w 0x138c25187e91792 0x2f5c29a87f10fe6 0x2e143f781cf057e 0x76c14f826b0fbe)))) (q (q (q (w 0x72410e8b6b053a 0x6416988db0626 0x6601b80d90022 0x2b0c24e866308f1) (w 0x258c48888a7008e 0xf6623389e50ca2 0x2e1228ec3b50745 0xc4c00c8197124e)) (q (w 0x6601b82d311b6 0x19b43ee86330a05 0x1fa43f584ab0932 0x1fac23a85350fc2) (w 0x2af63f482210326 0xb4429a858b0aa1 0x2e5e3b9826b0162 0x8145cb8abd0fdd))) (q (q (w 0x6940cb81ef0c9e 0x1b41898221043e 0xdc00882d311b6 0x6618987df0032) (w 0x5243f18a6d0fc1 0x29b618981c9028e 0x18f431885030fc1 0xda453680bf082a)) (q (w 0x2e343f5806d0392 0x14c3ef81a50fd2 0x87c11081a30e8e 0xb4c46d8019006e) (w 0x6618987dd0626 0xa4455ec1430669 0x2e5e01b82210032 0xd5c1ad848f0c01))))))) (q (q (q (q (q (q (w 0x7645cb85310d66 0x6401b898b043e 0xd6c24884368c03 0x1acc5dbc48d172f) (w 0x2a5c4c44bcd83de 0x87c0c7820513a2 0x2f5611081a51316 0x87c4c58601179a)) (q (w 0x180600c803705a6 0x1cec3ca83730045 0x1c41c8839907c6 0x253421f8a490256) (w 0x1944088844b11fe 0x11bc3c386c70e2e 0x1e240a4816902c6 0x1e2c39c81c9028e))) (q (q (w 0x171a5f0c31b0f0a 0x22c44ee875f085a 0x1e5c182879900d2 0xa3c174801315ce) (w 0xccc14f82b70576 0x50c3c48787066a 0x3543c680190392 0x171e18d803712ea)) (q (w 0x12d6088844b0969 0x1b430085c717c1 0x2f5435945c78032 0x171c3c188271316) (w 0x171e00c80370636 0x262c5ea80531799 0x6401b82d3043e 0x16243cb46018b8e)))) (q (q (q (w 0x1d823afc29f0576 0xa242c449dd856e 0x1e5c23786550c1a 0xaec4ee820f1162) (w 0xcd4199829f0162 0x6403680370392 0xc6c3c481410636 0xccc18289dc80db)) (q (w 0x18040368163066a 0x6401b831b0b8e 0x123c24885348033 0x20cc1b4888880db) (w 0x134645784d08513 0xc42e3c9d1061d 0x180615d833502c6 0x236c186c9d10619))) (q (q (w 0xc6c169856d0c02 0x2e92300c019006e 0xdc1898593057e 0x1a22444c2d311b6) (w 0x10fc2f883ab072e 0xf4c0e481110896 0x1c7418581288be3 0x14fc44484ab0be2)) (q (w 0x1f9c3ec87450c02 0xb4c46d80190fda 0x1f743ef87e30fca 0x119a094c3130fc2) (w 0x194411584110872 0x191c47f8631121e 0xf4c5e481290c92 0x1f8c3ef87dd0fc2))))) (q (q (q (q (w 0x1fa400c87ed0392 0xdc16988db12c2 0xeac34441298626 0x236c094830c8873) (w 0x694465412985a6 0xa6a2f8c221061b 0xc457381c50286 0xaec2c983350be2)) (q (w 0x6418d86010252 0x7645c24129806e 0x87c0cb81a30e8e 0x1f722f8c7730442) (w 0x1b345e483dd14da 0xbc438e811702c2 0x1f8c0a484f10626 0xbc618987e90fe6))) (q (q (w 0x51c300c0ad0aad 0x1fac327874705e2 0x1fb410f81db03b2 0x6942b682bf170a) (w 0x17c4148828d0346 0x4a454b82d311b6 0xbc601b83130032 0x1a2606c826b0539)) (q (w 0x87c0ed864f0aa1 0xafc5c2828d05e2 0x236c11081a50be2 0xdc0948a9705a6) (w 0x7640c441298626 0x6265a0826b170a 0x5a178c8c10fd5 0xe5c3f58b8d03b6)))) (q (q (q (w 0x1f841e983ed122e 0x2f243f187df0fba 0x87c0d281970fd2 0x1fb446d87ef0442) (w 0xc4c0e482d30fce 0x17c60948019006e 0x14dc100898b002d 0xf5c5f045378022)) (q (w 0x1e4c36388898f06 0xa641398537043e 0xb4c0b481410286 0x4a400c80370636) (w 0xcd42be8b5f152e 0x4a62f880370576 0x1e1c095c44b0255 0x1c5c3c487950f0a))) (q (q (w 0x8a437045378636 0xee623783b90be3 0x1f8a186c30d0535 0x2d040c048af8a0a) (w 0x88410f81a300a6 0x25c456148c18156 0x53c38e497186d2 0x1bd43a38a45022e)) (q (w 0x2c402983d30fd2 0x1f8c52381a3053e 0xa7414c821f0fba 0x643f688c10fe2) (w 0xdc16988db0252 0x27b43a348c18626 0xdc46080db01b2 0x230618982d311b6)))))) (q (q (q (q (q (w 0x1fa42568bc712e5 0x1f7c1108193034a 0x236c01b81c9017e 0xc4c3f687f105a6) (w 0x126a536c1290032 0x12b41b4846f0a5a 0x6943f187e907a6 0x8843ef81490326)) (q (w 0x1fc401b81c9028e 0x1f7409480190fda 0xb4c46d88c114da 0xe04269452d8626) (w 0x269c20a43818946 0x30a2460c369095a 0x2a6419949a787a6 0x2a6619a852c94db))) (q (q (w 0x51a5c6c6350ec9 0xccc5c6821f00a6 0x208c5a48a2c971b 0x22a442f8867106e) (w 0x4a400c81c910c6 0x8840d281930a5a 0xc142ba4b49806e 0x2e963aa8835060e)) (q (w 0x112418383050e6d 0x1bec41086b3029e 0x11bc5d28369104e 0x229c47e849b08ce) (w 0x12b42c48a2d0d56 0x21b43b247378666 0xdc11081a5032e 0x1cdc43d8764945b)))) (q (q (q (w 0x64c09481c9145a 0x65c54c80b1053e 0xccc5a480370442 0x21d43b247378a5a) (w 0xdc0cb83330e6e 0x1cde00c852d0442 0x225441883d310cd 0xf5453686e08ecb)) (q (w 0x21d4416801710c6 0xda441b48958792 0x29b400b4a2d9046 0xf4c1ee88270da6) (w 0x225425688bf145a 0x68c0c981c9171a 0x65c3b2829f0792 0xdc11083350522))) (q (q (w 0x64094852d0e6e 0x20a41e9885e8ecb 0xa445c68765112a 0x14b400c8737066a) (w 0x8840d281a3032e 0xf5c4114737806e 0x14b40b487658db2 0xf7436948958e6e)) (q (w 0x14b40b4889507a6 0x17c443148958e6e 0x14b40b48019112a 0xda41ec45f18e6e) (w 0x72452d844b1082 0x220c407876b0326 0x21021ecc037034a 0x4442f583d907de))))) (q (q (q (q (w 0x5240e4882d10a6 0x6439886e110c6 0x14b40b481630442 0x7821ecc5f10e6e) (w 0x2194023841107ce 0x1dcc319839f0c0e 0xa7c3368b4501ca 0xda445f849b12e6)) (q (w 0x217c3808823106e 0x22a43ad880110b6 0x26401b81c910ce 0x10444c0897c87cf) (w 0x11bc32888a71222 0x1dae095884e8e63 0x4ac4104883910a 0x1cc44418369105e))) (q (q (w 0x2b0c42b47318392 0x1cc444388311132 0xf9c23786511222 0x694296816707b2) (w 0x4a41108193006e 0x17c439b81490392 0xf8c23985568e63 0x20c41b48411093a)) (q (w 0x213a44ac1c9110e 0x20a436e807116c6 0x121c25684b70ec6 0x9ac14f88950b12) (w 0x24440b487310ee6 0x183432888a711fe 0xf641f3846f0caa 0xdc0d2852d02ce)))) (q (q (q (w 0x72409482210326 0x1cc62f887370292 0x149c15581fb0211 0x291403884990a56) (w 0x211436a83eb095a 0x1cc437e883d103e 0x195445385c90c1a 0xf9c23786510cae)) (q (w 0x64c09481c90132 0x52401b8221034a 0x1cdc296816902ce 0x38a084c3d90be2) (w 0x15742e081e10762 0x122c47c88430082 0xacc40f836500e2 0x178c2fb8603046a))) (q (q (w 0x6dc13e81870b8a 0x14ac293858903f6 0x18344c088a11146 0x122c2f088a70b92) (w 0x197432886570caa 0x72418d846f0cfe 0x68c0c983190626 0x20f211ac4ad006e)) (q (w 0xace01b8221034a 0x20dc15982351089 0x1cdc0a482210252 0x8d608483d90be2) (w 0x219c44c812b10ad 0x170406184128257 0x1d440c385410082 0x6dc13e86fb105e))))))))) (q (q (q (q (q (q (q (q (w 0xda41b6848b03f6 0x149c2c488a11146 0x260445d84990a56 0x19444538911095a) (w 0x195430686570b92 0x64c0e4846f1106 0xc6601b81a50346 0x208c43289711091)) (q (w 0x4ac18c88a910be 0x6940c981c9046a 0x8840b381490252 0x14b41ec85f1006e) (w 0x24d2095c1090e6e 0x181c208858307ee 0x3941cf86a30b6e 0x229c5a280c3018e))) (q (q (w 0x26044b988bf0cda 0x208c3ae83690082 0x200442d885f0e02 0x197a072c8a90eb6) (w 0x20cc2d682358d6a 0x11cc0db84ef01ee 0x16241b383690ab2 0x228c24c852b0a4e)) (q (w 0x12b44c088bb1142 0x112c25a84c4836f 0x1d8c435884f0633 0x12dc1b183da87cf) (w 0x20a436e807107ce 0x172430681b70e0e 0x195c32a88ff114e 0x724072846f0ca2)))) (q (q (q (w 0xf642f881490326 0x5a4094812b0212 0x694296873702ce 0x39601b82210346) (w 0x4c54d8c1d1139 0x127423c828d09ae 0x24444538661112a 0x297406186510b82)) (q (w 0xda4614846f003e 0x1c3c41888670082 0x205c43d88870c4e 0x4a40e480e50ee2) (w 0x6940d181970326 0x59c0a480370442 0x4242f887370a5a 0x38a072c12b0a7e))) (q (q (w 0xd940fd89fd00fa 0x1c44c084990a56 0xaac2f088a70b92 0x197432886570562) (w 0x1b542378aff148a 0x1fe441c86fd103e 0x72402088370ea6 0x12b42f881670326)) (q (w 0x5242968169108a 0xacc09482210e6e 0x39447c83d901ca 0xdc11081a30212) (w 0x26041b4872480fb 0x1ca42378651114e 0x1f439a872d0e46 0x7240b185f107b2))))) (q (q (q (q (w 0x6940c9852d0252 0x1cdc0a480370442 0x64018852c80fb 0x38e2ce831b00fa) (w 0x183426d83eb17b9 0x39632886551336 0x2772033c0670125 0x42619a8333060e)) (q (w 0x2160778085025d 0x1e4c0a081431111 0x14b40b486c70032 0x1e64084807d0636) (w 0x1f4296803701c6 0x15c0f540198636 0x7aa03ec4e709ca 0x257c53b805703fe))) (q (q (w 0x183c23b85450f2a 0x1e4416a82790b7e 0xb4c4f484ff0b4a 0x125418d878b0e72) (w 0x64112852909de 0xeac21f878680af 0x13544a640e3913e 0x58c0b4868101c6)) (q (w 0x9e419885e50292 0x1ce417482d703fa 0xc4c3be829f0f16 0x2dc46140e38636) (w 0x1bbc09682ab0213 0x5240b181670e2e 0x4a63bf878b0e72 0x4b4377827b0211)))) (q (q (q (w 0x1b1c14d815301aa 0x2b9c38b824f037e 0x1ce409483310612 0x42614f877f0f16) (w 0xe5c538873b0875 0x1e143c187870226 0x1df427984f50212 0xdc3c587390626)) (q (w 0x1e64488865d0bc2 0x249402b80e30636 0x12e425b85811346 0x89432b85c90a52) (w 0x194c32888ff0032 0x1e52084c1c908ce 0x10fc1f6838f14ee 0x29f438b8111098a))) (q (q (w 0x4243c887850f0e 0xa7c2c080570f32 0x23fc18d83130efa 0x194c49286511346) (w 0x195c2e4852909de 0x6411281c908ce 0x1c436340578972 0x1e1c5738319049e)) (q (w 0x642d787850f06 0xc4c3be878b0e72 0x194447f87170636 0x3dc3cc855909de) (w 0x14a432a860d0b0e 0x72423386570b92 0x1dfc39c8019044a 0xc242d741098636)))))) (q (q (q (q (q (w 0x156407b87990212 0x12e425b80570b0e 0x1dfc39c83130efa 0x13bc32a860d0636) (w 0x119c32b85c90a52 0x15e00c82250392 0x98c17780b504fd 0x42633884bc81ef)) (q (w 0xec402d801f0c21 0x3b404380b70166 0x3dc08481bd01de 0xcc00f80e880b7) (w 0x4b404f810d0b76 0x19bc131827b0a8e 0x6ec07184bd0212 0x1ce411281c900b6))) (q (q (w 0x156424a877f0f16 0x29f438b87950b3a 0x924363814903e2 0x59c37780190ec2) (w 0x2a440cf8ae70662 0xdc25585930ada 0x1e5c34785210062 0xc6c189877d05a6)) (q (w 0x16c1b9843280b7 0x67c573833102ce 0xc4202856d1522 0x1e5c3478a590b26) (w 0x268c2e4852900ae 0x17542ed85e111fe 0x1974328865711fa 0x6411281c908ce)))) (q (q (q (w 0xc6c189877d05a6 0x15e29084ab006e 0x92457389dd0661 0x1b1c0188169049e) (w 0x1e6202dc52107ba 0x9244ee8b1914f2 0xc2043c169049e 0xd84252854b0b5a)) (q (w 0x5645358a3d09de 0x2fc06a87850dde 0x6fc548829b052e 0x8940e489dd04b2) (w 0xc4c3be805b0a42 0x1b1c01b801905a6 0x103405d40e38636 0x2cec53c893281ef))) (q (q (w 0x21c07182070416 0xdc02d80570886 0xc6c189877d0032 0x15e18d87890956) (w 0x6402b8af10f25 0x15e18d83130efa 0x89401b805b0a55 0xc6c189877d0032)) (q (w 0x7243af40e380ae 0xc6c189877d006e 0x11bc0438ae48213 0x38c34888fd08ce) (w 0xdc0e4879300b6 0xc6c189877d0032 0x1df400c878915e2 0x16e18d87170626))))) (q (q (q (q (w 0x422043c4c10b25 0x38c53e868b0c1a 0xc4c3be87890062 0xc6c3c9805b00ae) (w 0xc4c3be801915e2 0x2bc400c40578636 0x16e18d83130efa 0xeac1b683670e75)) (q (w 0x2924535807f13ca 0x8940e483dd0896 0x1e3c3c587390032 0x1e24088831b00ae) (w 0x1043c286ef0296 0xa6c5b580bf01aa 0x1e0412781bf0d8e 0x1df402d87870f26))) (q (q (w 0x1c5c01b80190626 0x303429b40e38636 0x172429584ad0f2e 0xc41ee84610cae) (w 0xcc436381490f12 0x1d8410382490416 0x1e3c11281c901c6 0x1df402b805b0f26)) (q (w 0x38e18d80190626 0x16c0718a7d0061 0x38e18d83130efa 0xaec4ee82491765) (w 0xdc071829f0162 0x15c189877d0032 0x5f202bc31b00b6 0x2aea02dcb6b0346)))) (q (q (q (w 0xc4c3ee40e38896 0x42412186d28213 0x15c00c83dd07a6 0x1f8a089c765021b) (w 0x6418981130486 0x2c92086c10d00ae 0x2bbc345411387da 0x139c137851e8253)) (q (w 0x221425688988257 0x4c00b8b568297 0x8f40c88b7b036f 0x72445641eb846e) (w 0x7c60868019044a 0x8940e481290a55 0x1872094c10d0032 0x8dc5bd8013002e))) (q (q (w 0x36c14a41fb847a 0x7244ce41fd8346 0x98e0868019044a 0x7ee43681fb0fd1) (w 0x3400980170c4d 0x8dc15d827990f6 0x271c3a3427b838e 0xc4c02b803705a6)) (q (w 0xa5646c87e284ff 0x1bd40e4869111fa 0x15c11c86cd0162 0xc4c00c81c7170a) (w 0x1f842ac82f08557 0x12042d784e70fba 0x1f7c0868c0d0fde 0x25ec0fd820b040e))))))) (q (q (q (q (q (q (w 0x15c0e38b8503fe 0xac618980370032 0xda40a48a5d0fc5 0xe3c02a87dd028e) (w 0x1fcc4f487eb09d2 0x43411281c90562 0x25ec0fd827f0416 0xdc5c2805703fe)) (q (w 0xc4c3ef8019038e 0xa44111427f8556 0x2e140ff805704fe 0x6418981c7006e) (w 0xaae5d584a884ff 0x71c5c282d313b5 0x15c13f80110626 0xe5c4fc427f8032))) (q (q (w 0x1f8c0ac8a5d071e 0x7245e487dd0fc2 0x6940fd810d0626 0x8e410586cd04fe) (w 0x1fc437a8b8503fe 0xc4c05881c704f6 0x9ee02b8019006e 0xc3213fc0d91511)) (q (w 0x27a405f87f30ada 0x243c34387ef082a 0x245c317896307da 0xc4c0e483690a06) (w 0x15c00c8225006e 0xac61cb810d0a42 0x141458984390a51 0x195c4b189110b92)))) (q (q (q (w 0x8940e484670ca2 0x1f643a2810d0032 0xace1b483130fca 0xb4e2b689291709) (w 0xa6c5b580db1681 0x120216ac21903ce 0x1fcc55888cd05a6 0x110c22584490e3a)) (q (w 0xb541b482250566 0x12543ef82b10fd6 0xc4c01b801900ae 0xc4c3f081090fc6) (w 0x243c57d89788213 0x137c0c486770396 0xe5c15584730906 0xdc0d280190392))) (q (q (w 0xc4c3f587df00ae 0x28244bd87dd03a6 0xa5c5b580bf01b6 0x1fa40d2897f16aa) (w 0xdc18987e10212 0x9ec18987f100ae 0x16c00786268213 0x16a158c87b002e)) (q (w 0xac44c680170322 0x8f411b827b006e 0xac600c80570212 0x21944248b11106d) (w 0x9ec4c680128567 0x15c084823d046e 0x4a13dc2b10032 0xac411b827b10f6))))) (q (q (q (q (w 0x6402b8109047a 0x20f43b5872c8213 0x172429584ad0296 0x6411288e10cae) (w 0x524084857d021a 0x11242d689328297 0x1a4447e84670886 0x21b4256852b109a)) (q (w 0xdc0e4831b16aa 0x124c084810d044a 0x8dc009885d0922 0x9ee02b8019047a) (w 0x98c256840110d9 0xd5c247827b053e 0x42400a8013091a 0x6402b823d046e))) (q (q (w 0x128c246848884f7 0x12b40fd81a5053a 0xc4c14f82630956 0x8f411b8109006e) (w 0x52a0fdc01900ae 0x9fc42e814702c6 0xa6402d84890ee6 0xdc0c881fb16aa)) (q (w 0x6402b823d046e 0xe5c220414b84f6 0x229c5e4898083f7 0x64c256852b0d0e) (w 0xc4c5aa829b0fd2 0x15c00c8225006e 0x9ee084814b021a 0x2c413fc1c705a1)))) (q (q (q (w 0x15f400c814b04f6 0x9fc00c414b8212 0x52c06a81090afa 0x120c1c0427b806e) (w 0x194414a41898312 0x25e41b084151222 0x62411f81cb0d9a 0x2fc29080190392)) (q (w 0xa5c3ef80d50dea 0x4242be822304f6 0x36406d87471412 0xc4c02b80370296) (w 0xda404586868313 0x1fa425687dd0a56 0x6411281c90312 0x1f7c08480bf021a))) (q (q (w 0x1fba045c3130296 0xf8c2a084730aaa 0x244445384130932 0x12b42ac852b0d0e) (w 0x69414987e903e2 0x7243ef808b0326 0x15c00c82250626 0x52c05f8109021a)) (q (w 0x1554417408b806e 0xda424c84730a82 0x229c01b82930326 0x244420a841307c6) (w 0x7240a580bf0d0e 0x4a608481290ab2 0x1b7438388d910bd 0x22c12180d50252)))))) (q (q (q (q (q (w 0xdc02b8019034a 0x7240a5869111fa 0x1c1c46c88a88253 0x23f409484ad0dba) (w 0x4242be81c90d22 0x694045824301aa 0xdc0a580570032 0x62643681ea8253)) (q (w 0x894094852b095a 0x6940458109021a 0x4a601b80570032 0x1a4447e88d9106d) (w 0x1bf441e84ad0a56 0x7240d281290daa 0x354084810d044a 0x22c12180370296))) (q (q (w 0x211a094c01900ae 0x209a0f8c8430ab6 0x1d54436841506d2 0x52c05f81c90912) (w 0x15c045823d046e 0x89429586871222 0xa7c14b810d0032 0x4a401b810904c6)) (q (w 0x7262468012821b 0x4344bf838100b6 0x52c06c857d0a42 0x15c045823d046e) (w 0x424131829f0032 0x4a086c129006e 0x22c11e823710da 0x36406d861d0032)))) (q (q (q (w 0x12b401b80570296 0x60a086c109021a 0x4341c0848d0026 0x22c11b823d0252) (w 0x15f40a580d901b6 0x6401b85210212 0x120c155403780ae 0x21d45bd86208117)) (q (w 0x21d40098017048a 0x4261228237047a 0x26e2086c39709bd 0x15c00c83130212) (w 0x75c4744019806e 0x15e1c6803e806f 0x1aca084c3d5116d 0x2b0c422412985f2))) (q (q (w 0x221c44c883110ae 0x1954488860d0b12 0x294171414b8ca2 0x9ee35482e284c7) (w 0x2c8213fc25113a9 0x15c41de42958856 0x9a42bd42b18a72 0xb561f6854285a7)) (q (w 0xb5e28a80f915a5 0xbbe21584551169 0x168a178cab90531 0xc36278847511a6) (w 0x21ec43c855b10fd 0x20742ad8b788627 0x3400980170c4e 0x5c0c143198626))))) (q (q (q (q (w 0xc6e246800d0026 0x2b521b2c01702f9 0x23ec2a34367846e 0xeae0fa8aaa86db) (w 0xec63da855b0f6d 0xb141dec23d065d 0x278c4dd89e887b3 0xb9417f848887b7)) (q (w 0x9a417043e785ce 0x2a4c014829887d7 0x122414c443984d2 0x16ba014c029033a) (w 0xfc42db419d81f2 0xbe40ef88ce87e3 0x674585857688ef 0xf7445c44a58172))) (q (q (w 0xe142cc44b58856 0x2c142a34387870e 0x131613485788973 0x135e17380a50531) (w 0xc3227ac9250549 0x672186c55b095a 0x24ea28fc4a50416 0x65c110452787da)) (q (w 0x13462688b9c8a5b 0x122229bc1a5052d 0x150614c829b033e 0x10b621e842d0b49) (w 0x2ce22aaca6314b1 0x163c2cc4571847a 0xb1426385818b26 0x15c60f285708bab)))) (q (q (q (w 0xc6a2f2cc190a89 0xe437945f1857e 0x36c37645f78032 0x5c376460381b2) (w 0x1c1400687050026 0x4c00686288c0f 0xa6a307c871002e 0xaf615e862f832e)) (q (w 0x5fa32fc1d71679 0x644338c017001a 0x19de14e82990382 0x5c009800d0ea1) (w 0x144c1f04681904e 0x164a345c5350a76 0x1dea297c5af0a5e 0x11d4293468f8032))) (q (q (w 0x14be297832e8a4f 0x5fc17080191209 0x64400b8013001a 0x18fc29784930912) (w 0x2c9a297c32f0496 0xc1c17e863f8032 0x16a451a46a98a5e 0x1aa429784cb0b26)) (q (w 0x16a62b685928a5f 0x1e6a354cbb10d95 0x27aa35ac019063a 0xb1428a82bb05fa) (w 0xb844f547318a5e 0x6440bf82bb0e62 0x12240098017001a 0x14bc16285150922)))))))) (q (q (q (q (q (w 0x1cde17e82e08e63 0xb1415d831d0b19 0xbf42d747538a5e 0x91403686b28ebf) (w 0x14bc16287530ec2 0x2c4449184688ea7 0x2b4a234c0c90842 0x92c29785350b16)) (q (w 0x14be3988753060e 0x4c00b800d0eb9 0x54c0a786be8e63 0x6e009801a8ea7) (w 0x2de2398c85d0e61 0x5a41994763802e 0x1dc60f289d28ed7 0x2f3a40bc1a311a1))) (q (q (w 0x77c1f5481d83be 0x216e5b28822907b 0xcca435c0290535 0xa3410e48838486) (w 0xe43e0488785c2 0x9a42a948898032 0x26144c8805a912b 0x22861248332913f)) (q (w 0x228e10f81d309b9 0x2f72454c53f1521 0x2342456c55b0aca 0x2eec1c048b78326) (w 0x17e40bc48bb8946 0x17e60ed85f082f3 0xbec4f184550e49 0x2c457a48bf85d2)))) (q (q (q (w 0x23360a786049187 0x27da467c1a301e9 0x66c59b48d38162 0x90411d875491b3) (w 0x23ee1198b7091c3 0x33e0678117028d 0xfce2ab83ff07e5 0x10b21ffc0190f85)) (q (w 0x1d52216c9250c8a 0xccc19a83050586 0x66c110416b82d6 0x8f411b87549253) (w 0x29ea0b5c16b1267 0x24cc199493b8486 0x25c60aa8836929b 0x2caa4b9c56d0b61))) (q (q (w 0x11e424e497982ce 0x2be23e80ae9303 0x267640f80730da9 0x13a24dcc4ab16c1) (w 0x2a7a4ddc1ff0416 0x145e29c853b0a2e 0x33c0a3811900b5 0x11d42a449c781aa)) (q (w 0x239653a88e493ab 0x2b62470c8e11081 0x27de4a085a90716 0x2a4231dc1cf0c75) (w 0x2b6c29a49f9832e 0x244c3578b9a93fb 0xc543db46af85ca 0x3c407a4a2d8fe2))))) (q (q (q (q (w 0x254411086af146b 0x254448983108d5f 0x140c45646af8d5e 0xf5456684f9055a) (w 0x1e8c3028b21064a 0xc5417987ab0e7a 0xd8c27b873a855b 0x1c403784dd0876)) (q (w 0x1f741ea839717be 0x2f9415687e50e8a 0x19742e6892d1006 0x19444cd88ff12c6) (w 0x794516810508d6 0x244c18882e503a6 0xab6357822512a2 0x107c49083150fe1))) (q (q (w 0x227a156c069055a 0x1abe15e89130322 0x1eae3f783170f29 0x1fcc456c3170f31) (w 0x1eae3d582a5148b 0x1f843f783ed1379 0x11ac32889a3062e 0x296418b87f294b3)) (q (w 0x194c49287ab0cd2 0x1e5a334c14908d6 0x19a633487f1062e 0x107c34683170fe1) (w 0x19a603486690d1b 0x244c35783111845 0xa6c13082690cd2 0x5040a182ad0532)))) (q (q (w 0xbfc2c642ad8292 0x1abe0eb8b9c8cd3 0x12223d5c3ed0a8d 0x296e1f38a5983ae) (w 0xab2531c361094d 0x13d437142ad82be 0xbcc23582690ca6 0x50c36080690532)) (q (w 0x1b3420f88f702be 0x52415686e70dca 0x340098bb8855b 0x29b62448191002e) (w 0x11b420f83d51061 0xa7188d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(9,125355869667467),(11,125355869667475),(12,59),(13,68915118154680230455853072),(17,8966176081197418266670),(20,8412544060559849742471),(24,1135039060446134318),(27,132503701938349),(28,12550848672),(29,1139547611231781084),(35,8296332496021207130562548075782162),(38,57128644842754463595454510),(40,111611974123661),(43,1049431082355728518),(45,7158165463547801387146),(47,16616688715103144019930474951534026758),(49,1121528814205984976),(51,7674638263316085186705),(52,16912711773),(54,16175112368),(62,8707921672960638042284),(63,29319808793404826892607514),(64,116009685147786),(65,1121523315976634537),(66,3167086949730206889318536343312767618132377617),(67,1121530463808970936),(68,13208413754460270772294),(69,1089999768187617414),(71,9187577559523492823249),(75,129758144053323),(80,1058448729185837225),(87,9335174031210683621558),(88,1515673),(92,9335151511563211866284),(103,87971467567251),(113,29319808829433623911571482),(114,264157013802066686670622294039328351100254361189892121),(120,96768768680071),(121,106115221553213),(122,842269348794122374),(123,134700376170642),(124,1117027414004564156),(125,106114214731921),(130,138551351492732),(132,299612925157396172342818971665),(134,13355924648408021327914),(137,34759975017706604842237978),(146,824256049930616982),(148,68915893012529460567990440),(149,9298240006267967209642),(154,12654984399105542512714),(158,9002830827430517301302),(165,106696854256049145246318648),(181,869290945887281238),(185,80273610948643),(188,2028384577732141402395546015252498),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,1035934029046997094),(200,13087637672),(202,10846928735012546469894),(206,1139547061408858300),(208,106115422896285),(213,106691504051671356668428343),(214,1035923583082487942),(215,1035927981128999046),(218,487301465229079083184048208329127470645254),(219,8412589092158076944518),(228,124806113853579),(234,10994520702001000833034),(240,15052993570294320398402),(245,125357279027375),(246,1053937981860438154),(247,1053944578930204810),(248,1135040155125456982),(252,57128644878783260614418486),(253,12765628834200420999194),(254,828762948696924295),(267,1121502421899878560),(275,1080959577744744497),(276,131947905556497),(277,12322934001327489499206),(282,134156727894237),(298,1085473625417711761),(301,1080969475564880016),(302,846779546028163211),(305,846779546229465235),(306,194621209362531),(311,129207784546474),(312,133053122240658),(313,133053390676114),(314,1378133375638200343),(316,136350985945208),(317,70729097265498520043225259),(319,1085473625686335657),(322,1139516821147680944),(324,1135033558256771143),(330,309521584107469918509283385369),(337,1116976274834137143),(338,14020088512500852293692),(341,127008760971398),(342,41875712380232054767515053579756642391),(344,626471715551056932226150563996),(345,1540364119910842390),(346,2434136757675242939008448914014232),(350,824254950418882710),(358,1099011912359174291),(361,9298276039463032807607),(362,13651113095330339184727),(363,9335169527061702738093),(366,1058470170803527855),(373,1134992872366907451),(374,9297942725251046023214),(375,309521584107469916310260129817),(376,463045192032726535539801505838),(390,309521584070648513799190446118),(393,1135043461781430389),(396,9298276038909652959349),(397,15235121320),(399,9150404751430072582169),(404,12886392918),(406,2332742054721546701969483549163546),(421,14794739153262386675778),(434,68915929829445968357048454),(435,869297544769167533),(438,1715935237420761138),(439,15436677319),(440,13423403142),(443,100067236249616),(445,102265051635847),(448,9150666051479267508390),(451,136903225057464),(457,480499473734255572127530993747382554083357),(458,136351858475176),(462,262466865186225991416331452422),(463,3514711),(464,15705145547),(465,13691871370),(468,1504253408134668358),(469,2028392006581302911773276692037642),(470,74960522106096258035064984),(472,9150675031733708955702),(473,126941195970631135958482956),(476,12987588770973440737312),(477,783679667449479193),(478,869298094524981417),(492,1121502422705234089),(493,37783101309053563100954672),(499,8412557564211637756058),(501,1094478076094898346),(504,963152110539021030930667094022),(505,133605830836370),(508,127243722573444371188432916),(511,1523798),(512,1044962122311205058),(530,1058448728716075162),(531,819750794995089425),(532,1080994218401956011),(534,1032515441575152628765896966170),(538,16644776088),(539,129758144512204),(540,1094477526137757831),(551,12987070831177098764368),(552,783679666912608273),(553,1134986279256858705),(555,9335079443521531822237),(559,16913244316),(560,12987016787981636993041),(562,73450914385104509913620614),(564,2332717292596215012942302222221337),(568,126456723587174),(571,76473708734137883092770989),(572,194621209395299),(573,7084391993653261983878),(575,36574175493945280184918033),(576,16242229475),(577,16242262243),(580,125356339462312),(594,76473708765688922161774764),(601,101716571013289),(602,299616552525231891382341410833),(604,1544798451580682290),(606,13282196222757367775272),(607,13282196226605859799080),(610,9298262511619103187123),(615,1080992019110232232),(616,5111781311226231937892171847663784),(617,1117024664621220008),(619,6899911046516069187731),(624,29319845722928921511723030),(629,127005405601927),(634,15385147573955359113276),(641,100949254004974105169363023),(642,100949475365906288218857546),(651,616566985757421333402327842989),(652,1139531665762648237),(653,74960522101592658407694488),(654,14027415690),(655,76473708765688922161774769),(657,2535600816102142132265419658395682),(658,1058448728715903115),(659,284758551638698843234070356047),(662,100617126535337),(663,139104932995265),(664,106113208074385),(667,1040432681274720431),(672,8523422683936205406358),(682,76171514204269011489194167),(692,13724918087124272185396),(693,921139219441970303187357958226),(696,8671010152272834715817),(698,1134992874514653275),(699,136355885498580),(700,138554908754132),(701,1135043461848514738),(703,1058470169796796554),(704,1135044011537268920),(706,9335169527061300076717),(710,100067102228534),(711,138554908754137),(712,16711983256),(719,102816283967627),(724,1139547611231748280),(730,76473561164692741804105885),(731,14351864145614343323654),(732,3547447),(733,14499438098204019736582),(734,14647012050793696149510),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,1135011022429872284),(740,3481969),(741,309521584070549424160954171448),(742,3547457),(743,37782916774058281973399612),(744,19948973277228446670471174),(745,3350799),(746,9298280542513239957673),(747,284755528881373903497283764246),(749,3547417),(751,3350811),(752,3547421),(753,14499591230488700059682),(754,37783212025555599678210098),(755,14794739135668052885538),(756,1801475039213043758),(757,29319808829438021958082586),(758,102816082608267),(760,1121521114201645228),(761,3186987),(762,163425616307353245215308726278),(763,100066296791064),(764,75264303263144142135746731),(765,14757656497436332810258),(767,14499591248083033849922),(768,1094498966211616915),(769,824242304827080728),(770,37782916796574629366071325),(771,94569275523096),(772,128452353245149422426865676),(773,80273610948675),(774,3449209),(775,128654404550762),(776,2028448957264014187361744988487686),(777,126034501605920164077453324),(778,80273610948709),(779,101167352135815),(780,1589839395187032124),(781,13577312604388730871887),(782,1035908187906162790),(783,1089951383434608754),(784,1080944184179867760),(785,3023201),(786,702641815480746012),(787,1116972981198831736),(788,1053922586415644778),(789,1121530462130938039),(791,828762948495548566),(792,3481935),(793,3514703),(794,125903880405126),(795,3514715),(797,1040455771153162409),(799,12483657896),(801,864770298728800320),(802,3416411),(805,133602676686913),(807,15705358563),(812,103366643761291),(813,9334921798841869369497),(815,846779546028318867),(818,116560246309013),(820,6973711533059362496566),(821,109413756493959),(824,8412589090508742393994),(825,1860046026913169450),(826,3416427),(827,68915524028100143802925194),(828,32342381650910976496189482),(831,36574286156395326617550880),(832,11544100942),(833,1053944579131490442),(834,264950301641537240492568870991),(836,133602945056915),(837,9335137996364001443984),(838,9150449847352414642263),(839,12483674158),(841,1860111448459337810),(842,287236849531992826346637746214),(843,3449203),(848,8929066404873044705419),(850,14564253830),(851,7121285487298574753916),(852,102264245534767),(854,8633918497494601515146),(855,623994626214584604382704558251),(857,1026917483809177768),(858,12483739695),(859,864793943195304000),(862,2028466290842674116885172300431366),(866,105565331488936),(872,9298244509318241714380),(886,684627416971264024),(906,9335151511563212128460),(920,11544100960),(923,1139516821147631786),(925,2028466291749516060052333485178886),(927,103366643826845),(929,124806851911818),(931,864771402066083904),(932,134156726853715),(933,1040432681274515591),(934,262474119589653374185372729350),(936,80273610948686),(937,684626314707345437),(938,11544100950),(940,80273610948698),(942,80273610948704),(943,1139544861982597307),(944,95669055717422),(945,1089996465693327474),(946,79172421288017),(948,279807093823638639888784769041),(949,106115489988753),(950,702640713217220636),(951,299616249703458678613349761050),(952,129205167055017),(953,133603012305043),(955,138550009200764),(981,13651113095329869389874),(1025,12886392922),(1026,1139540462862344379),(1035,1058448729051619463),(1036,1540347081171599447),(1038,1139539913509134509),(1054,8966176069101918019757),(1069,9664462895),(1077,8412544060559849603207),(1089,869298093920878737),(1091,56826413437437686773571754),(1092,12215124046),(1098,1099011913835569335),(1103,7158178974896976429231),(1104,869298093786661009),(1105,13356235439114648641610),(1106,1026942225639678146),(1107,3383655),(1108,837770698042949747),(1109,1121523865061089449),(1110,138550143057985),(1111,827001978851403605087036719168),(1112,6420169582762187407393),(1113,579403092211662194060695126048),(1114,36574286124867380446691360),(1115,129205167054887),(1116,36574286124865180886564896),(1117,9150666051479267565734),(1118,133605830336595),(1119,7707793551371443539972945437532246),(1120,299615645461891783585207615510),(1121,12282380441),(1122,3481959),(1123,14564303000),(1124,100617260703894),(1125,9187577558973266985127),(1126,37782916796574629366046745),(1127,842273747377643670),(1128,129205167055014),(1129,136352328261805),(1130,1080949679992873053),(1131,101167351095319),(1132,1121523315976298665),(1133,12886425774),(1134,12483739713),(1135,12483674177),(1136,97318524026966),(1137,8965991420966902775942),(1138,626470506366924338924667502768),(1139,127006881423459),(1140,132502896615594),(1141,132506923163821),(1142,139104596893867),(1143,1139543212648366288),(1144,1044962122311065775),(1145,1139547611231568050),(1146,851266649557827642),(1147,105565331259408),(1148,80273610948694),(1149,13577312602188029632529),(1150,3514721),(1151,3383643),(1152,2892123),(1153,3121499),(1154,837749804301860922),(1155,9298028310144627245212),(1156,623997044361407791260415492263),(1157,1085496717980590253),(1158,16980418780),(1159,3449175),(1160,3383639),(1161,102816082665626),(1162,10201538649),(1163,26599578134329822517215302),(1164,96768768712843),(1165,869298093920985248),(1166,1139516820342284448),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,3416445),(1171,129204428857517),(1172,127005405601961),(1173,783706608773414958),(1174,105565331357724),(1175,29319845718421472788291606),(1176,1540340484101824594),(1177,106114751782998),(1178,14315123807345938333762),(1179,309519165923766794971811274812),(1180,16980418748),(1181,869298093920854161),(1182,1026942225639629000),(1183,117112015749264),(1184,1139547611231617208),(1185,869297544769192109),(1186,133606032556210),(1187,16309330098),(1188,1139516821147631770),(1189,103366643826827),(1190,869298093920878678),(1191,102814740168794),(1192,12886393006),(1193,1544788004676763728),(1194,1062978718233223343),(1195,12886392928),(1196,1085473625686343855),(1197,1026942225236975816),(1198,1139547611231699122),(1199,1094504467595583658),(1200,127005875372207),(1201,3383631),(1202,34156139369251542462447686),(1203,2842967),(1204,34760011924706101771681818),(1205,9298280537558256320614),(1206,1139547611231748312),(1207,2941271),(1208,47283362340893),(1209,1139547611231649980),(1210,824254399454986286),(1211,1139543209829310624),(1212,106114684625049),(1213,127005875364010),(1214,1089997560506671187),(1215,15503745190),(1216,108211921663782136048042022),(1217,127558851780679),(1218,102816149790859),(1219,9335169526511208620205),(1220,74962293209726508034556072),(1221,106115154436265),(1222,16711983288),(1223,12987016787981905813536),(1224,102816686727315),(1225,842274297670213779),(1226,132505715417264),(1227,1121528814205984944),(1228,129206173802669),(1229,3383659),(1230,9664380975),(1231,1116994424628682904),(1232,9335174003719671251113),(1233,3383667),(1234,132506721845357),(1235,279805582297415733729370046486),(1236,102816149790893),(1237,3122240455364105195389349438561857214248787978),(1238,703177750965524787600633831443),(1239,13872496542212319518776),(1240,13872496542762679066649),(1241,3416435),(1242,3088755),(1243,34760417784597621097512998),(1244,136905573081177),(1245,129206173704365),(1246,13651153631026661179442),(1247,1139544860908806301),(1248,129207784136843),(1249,1085497266260017296),(1250,1589837195895308344),(1251,58639691477383589903179929),(1252,1139543212648317098),(1253,129205167063215),(1254,139100838338653),(1255,3481963),(1256,12685009069),(1257,11745444009),(1258,13651108587333000773682),(1259,96218610188433),(1260,132505110683753),(1261,837765749569536138),(1262,7121276478999942758446),(1263,1139544860908855483),(1264,8560226104488653357120),(1265,14020088508102268911676),(1266,29319845722928921377816598),(1267,9150449786876590481433),(1268,13577366650333239574576),(1269,102266796605608),(1270,96768768565387),(1271,70125667395848190443806784),(1272,864786791268876305),(1273,105557411618833),(1274,12618009843415447429145),(1275,76473745663680668939780273),(1276,8929061902373466005673),(1277,9298280542513911234761),(1278,5111783787106126014170596113776812),(1279,309521584070549424159477661725),(1280,13872496542762007986201),(1281,133605831155925),(1282,16617195862012337906097615151594356742),(1283,1121515066820534441),(1284,129204361674891),(1285,69519986937908557633470598),(1286,8486326530506415587462),(1287,284758853980834210783664201807),(1288,12765628834750780792858),(1289,136128068501605072126751667825461067702278),(1290,9150454358654328242328),(1291,1094477526070509718),(1292,1094477526070542490),(1293,869297544030929050),(1294,139104060383445),(1295,1089998115900416135),(1296,1099011914909311159),(1297,9297942706013082640430),(1298,136905573990569),(1299,2535581007851665260734022372622370),(1300,1094498968359362743),(1301,693282995252667918627511648273),(1302,136352328237176),(1303,127007620407462),(1304,72542670448848202592682128),(1305,100063276326966),(1306,6899875013320399708310),(1307,1508759207657799760),(1308,13356005721448725102666),(1309,1121528813870252208),(1310,29319698144468883111936022),(1311,1026921332167008428),(1312,1085473625619144864),(1313,32342381650910976496230442),(1314,138551351427196),(1315,1040437078247301184),(1316,29319845736440270149648410),(1317,35063091961364546388115530),(1318,8966176068551893532811),(1319,13577366650333239771216),(1320,1085494518957400233),(1321,127558852591715),(1322,5132066196407620016681475903127746),(1323,132502896590993),(1324,8412557569159909957800),(1325,68915671606557982172881050),(1326,29319698112943136233275424),(1327,12987052816778924392473),(1328,869295894494970001),(1329,127558852329543),(1330,626468993401625645455355109422),(1331,12618036865563303231567),(1332,1558357077675171922),(1333,34156139337730741036646417),(1334,1026921331898515606),(1335,114852565094406983399596124),(1336,106394622148047674540294161),(1337,8633859902864313901102),(1338,132506990485680),(1342,139101174431901),(1343,1715924790516842528),(1344,37783211944479808718872593),(1345,1139516821147566234),(1346,8929066404872709161106),(1347,76473450479740094625972418),(1349,2028466291749516073564784185065478),(1350,1058449279075852442),(1351,1058452027854921882),(1352,1089973376754573478),(1353,1094477526137757862),(1354,9334903784442621657134),(1355,1121502422705299632),(1358,9298280541963685331113),(1360,1044962122311344322),(1361,9187505488733100589209),(1362,1121502421899804825),(1363,1139539913106481325),(1364,1089974476467519658),(1366,1058449279075868826),(1367,842273746773524627),(1369,1121523315305275561),(1370,9335174030111171870889),(1371,6715398552734161813527),(1374,106115221553303),(1375,14564253847),(1376,10738647067),(1377,103367400792108542938767439),(1378,73450914551760238665105602),(1379,309519165923820841466545766479),(1380,1139544862049927341),(1381,1661881594988331040),(1382,2170460493158237499332609477705757),(1383,1094478076094898330),(1384,111225787599529900205940815),(1385,1139544862318100653),(1386,869297544769175725),(1387,14564352146),(1390,132502896558225),(1391,1139544861915447469),(1392,12987016787981905403921),(1393,1044962122311000233),(1396,121509726724252),(1397,36574175471427282584936465),(1398,1121502422705299616),(1401,106115489988765),(1403,1085497268072095913),(1404,1094477525197996179),(1406,1630397080533745738),(1407,34156139369260888915304480),(1408,12987052816778589241376),(1409,16617195862012035674647215643683856390),(1410,3039575),(1411,693273019548548698589418889223),(1412,1121523315305160857),(1414,1589832797848731696),(1415,34155991763778151360233489),(1416,12618090910408166268950),(1417,12618090910408166268998),(1418,34760011924705551143452694),(1419,9150368735829206351897),(1421,941364485729820833),(1422,1121523865061171369),(1423,1139544858761240749),(1424,37783211944479808718897181),(1425,29319845736440270149992480),(1426,27506309415048039130251290),(1427,102266125484090),(1428,129207784259722),(1430,7121280982050015666348),(1431,1094478076094660755),(1432,869296994879152303),(1433,1049465169229701254),(1434,106115221553297),(1436,1040428282691272873),(1437,139104060145757),(1438,103366643761299),(1439,1121502422369714342),(1441,14832787602),(1443,130303940485293),(1445,1135012671898656924),(1446,6899906535768877908119),(1447,873796744135131270),(1448,8966135548799832473746),(1449,284755528844466903997535723546),(1450,1040432681274695830),(1451,873794544776331398),(1452,72844311567401956903420048),(1453,1040450824424702118),(1454,1139544860371943580),(1455,15369437304),(1459,32342566145363964701524006),(1460,100615448510550),(1461,873799495061913738),(1462,6899906538517589876886),(1463,1139547611231699156),(1464,13577312602188029493265),(1465,12987070831177165439005),(1466,1121530463204548777),(1467,1085496717980573866),(1470,129204428857483),(1471,837764099966386234),(1472,837769596048064646),(1473,12483739738),(1474,105564660367424),(1475,102815075868819),(1476,3039585),(1477,9335142475223409205418),(1479,103915661418669),(1480,106114617548970),(1481,16309330146),(1482,972865490711134356),(1483,15772459234),(1484,9150422813659485626426),(1485,7084391993653530525760),(1486,9298244509318241452204),(1487,1094503917571063974),(1488,101716638163113),(1489,12416573609),(1491,34760233285634986286137366),(1492,32342344752912628822786065),(1494,74959009283906837427200087),(1495,132502896615590),(1498,105561237168192),(1499,1925349),(1501,15637799081),(1502,864793394580619410),(1503,7158165463545855164550),(1504,1035933472713662528),(1505,9335151513209392218258),(1506,1094503917638443174),(1509,12886425782),(1512,1139539913509036205),(1513,837755298839748666),(1515,1139543212648366256),(1516,25577393810342749760629556947743772732714110763015),(1517,224308023312483),(1519,12322906976431257542726),(1521,8412566580756741333139),(1522,128655746842730),(1524,83571004612695),(1527,105564794618024),(1528,1589834447854387250),(1529,16644243545),(1530,12215238746),(1531,12215238752),(1532,138548934877277),(1533,9664413743),(1534,1053921484756082735),(1535,8633724794875492786223),(1536,1116971880478793775),(1537,76171255508438188076687407),(1539,131953610571888),(1540,12215238742),(1541,869295345141883040),(1542,1139547611231781052),(1543,8486321992267675230262),(1544,103366643802251),(1545,1085495065357705389),(1546,7121289991997780918426),(1549,1053925882802675799),(1550,1139516820946280621),(1551,869295894964854957),(1552,106115221545133),(1556,255044967790932805512935505942),(1559,127555698098265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2156c0b10559 0x80418849a98472 0xb9253bc2e305ce 0x29ee1078a79840a) (w 0xa92156c1650559 0xdb62ad83ed06da 0x29dc130826910ca 0x504034884912ae)) (q (w 0x1f8c0af872905e6 0xab6156886910ce 0x2a26172804f0275 0x13a254cc4490b49) (w 0x8e410f45118a22 0x2a7e26589fc9537 0x2aae0f2831105c9 0x16642ac84191501))) (q (q (w 0x11543934a818b26 0x22dc5f245758aea 0x140c1b4849b0ef2 0x1ecc26087af00e6) (w 0xbcc54084ab11f6 0x172405886c907aa 0x194432b8963114e 0x1e9c36483d508da)) (q (w 0xc5438c81650f46 0x57c15681490aea 0x83c1038996916f 0x10741e78a3c91f7) (w 0x22dc0824ab186c6 0x69452b8908916f 0x9a453b4ab9931a 0x244c15e84889577)))) (q (q (q (w 0x78c55c8222857b 0x13bc27287909573 0x169c1c7839708e6 0x268c492843b0a92) (w 0x11b4328865311fe 0x1e1c36383ed07aa 0xaf417687830f2a 0xc5c0a181650aea)) (q (w 0x50455d8a7704c2 0x15d6160898d0292 0x26340a182bd1159 0x15d40a08a770582) (w 0x15d6156815f116e 0x14fc2e2850317b5 0xbdc17a8be5159a 0x74c0f284190b1e))) (q (q (w 0xb942c985991502 0x2e1418881b11776 0xf5438e87450fca 0x2c44a889130fe6) (w 0xf54236865112c6 0x1fcc38e84550fba 0x52436681410fc2 0x15d4156816502be)) (q (w 0x22b62af86bc855b 0x1f7453b82bd13e1 0x1b340af81410286 0x59415685750fce) (w 0x29da2bac957055b 0x5040a18789057a 0x21742ba831702be 0x87a156c2ad0fc6))))) (q (q (q (q (w 0x107c37242bd85b2 0x2c022baca7108d6 0x2c02372c7350eda 0x1b9422a889d08a6) (w 0x13043d945758aea 0x94454f46e58f5e 0x1db64e58a9c8e6b 0x8a436983d30dc1)) (q (w 0x2b540ff8a1a8453 0x11541c98ae0913b 0xab60b382ac916f 0x16524f8c4c7094d) (w 0x2ec138856f080e 0x29c6101813b0146 0x14403583c309c9 0x2ec544813b03da))) (q (q (w 0x9b4172856f0a96 0x4ec1a9806a80a3 0x164c20280bb0866 0xf0e0f18bbb0b32) (w 0xd44327802f08c9 0x131c219854f06de 0xe2c56b81d1038a 0xf0c02885950b26)) (q (w 0xb944c6826d0912 0x15e42198594805f 0x4ec035835306b2 0xbc13880110146) (w 0x2082017c2e514e2 0x11ac237844907aa 0x100c1c5843280a3 0x12221b7c5950b26)))) (q (q (q (w 0x1b121e1c1d71776 0x11964a882d913a6 0xd4c2b7c4330b31 0xdbc204845b0786) (w 0xbe172898d005e 0x11940178ba30595 0x5040a189511226 0xd34471402f855a)) (q (w 0x164c202858f0866 0x8fc5dd80f10b32 0x10164d4898d0912 0x1bc2017c161005d) (w 0x1bd218fc2a3063e 0xf0a151c2a313ce 0x64c53143c3891e 0x30a414589e508e2))) (q (q (w 0x1bd43ee80c907aa 0x137a145c3150546 0xe5c5ef84711306 0xa2c3d183d50a06) (w 0x258c4cd8be50786 0x19440e981e50b72 0x112402882e50cba 0x41440188f708ca)) (q (w 0x5240a089511226 0xbc1568bf304c2 0x71c078402f82c2 0x9b436284050e8e) (w 0x32460885d70fde 0x26a437a83110842 0x5244a88803062a 0xbc156806902e2)))))) (q (q (q (q (q (w 0x2b3409e843a8517 0x74c0f28be5072e 0x25444d4831105ca 0x23fc49285a50ab2) (w 0xbcc23586510ca6 0x1e8c3d387190842 0xa2c378879d0f72 0x1a40a081710292)) (q (w 0x1fba09ec02f055a 0x156c4fa8acd0e92 0x22d437a87dd0ab2 0x22f2145c2a3062a) (w 0x22d43da843b08e6 0xabc4ff8397159a 0xa2c378879d0f46 0x74c0f28be5145a))) (q (q (w 0x24b44d4831105ca 0x23fc4a881051006 0x2fcc23586511222 0x5c40a08069027a) (w 0xbe1568149005e 0x4f61348ab90809 0x18ba145c2bf0911 0x1bba1e1ca5b057e)) (q (w 0x22b2202c6f5062e 0x2c4c21d854706c6 0x30c48888ff1346 0x1442eb8651018e) (w 0x1ce43ca844907da 0x1e1c36387830f16 0x27cc36640518842 0x2914028831708b7)))) (q (q (q (w 0x5841e18051880a 0x9840a481410286 0xab42c8802f04d2 0x119621084048787) (w 0x157c2bcc0c71409 0x175c589843b0abf 0x1e541f689ad0b4a 0xbb43c1878b0e72)) (q (w 0x17843c3877d0e2e 0x194447f89110cba 0x16e62358653124a 0x151c21d810b0abd) (w 0xfb45a985d71626 0x1c743ee87e10fde 0x16e418b87e50e8a 0x19444d188ff1222))) (q (q (w 0x1014522855f88d6 0xa2a232c4650b73 0x11942c8813d1226 0xf0c0b8814100d2) (w 0x9a413082ad0292 0x584028413d805e 0x1a42dc40518292 0x1465f9814900a2)) (q (w 0x882145c23f0a59 0x3d21e1c197024a 0x64402d829b0012 0x50c48983c305a2) (w 0x99c09e80510282 0xab4130802f04d2 0x6440098670805f 0x4f605e810080a3))))) (q (q (q (q (w 0x16cc2ac84431169 0x9ec17044658b5e 0x16e643c876284f7 0x29e2317c3011519) (w 0x239428b46718602 0xb9456981ff0ae6 0xa5a28bc3010ce2 0x1d26006801302fa)) (q (w 0xb044c680d710d5 0xd544ca813c8ec7 0x19c40ce413d8d16 0x24e4171848904d2) (w 0xd7422e890c90d7 0xc0443548ad86b6 0x1e44281878e917b 0x1fa2472c7870f06))) (q (q (w 0x1f743f087eb0a06 0x19444b188e5062e 0x1e22472c2290772 0x2392486c7e3062e) (w 0x9c0d481010832 0x2f41a785170302 0x16bc0ee840908ba 0x19c431782e50b66)) (q (w 0xa6c45689930602 0x24344a880b10532 0x24ac18b8746817b 0x7a41378aa2869f) (w 0x1a2c472834f002a 0x12042cc8419085e 0x1d8c2a081bf038a 0x22b44c980bd17de)))) (q (q (q (w 0x2c414c82690536 0x22f205ec90d12a2 0x7a4252442f8316 0x1a34486467185ca) (w 0x1e54561878e8d17 0x1fa2346c7870f06 0xc5c3ee87ed115e 0xe3c4b189110d1a)) (q (w 0x23941dc84ed0ca2 0x4f433882d90d16 0x6fc0e28481069e 0x2fbc2a080290386) (w 0x9a448680bd085e 0x59445682990536 0x264c0af81410286 0x52415680b112a2))) (q (q (w 0x263c311861a817b 0xf4c586898e827b 0x122402882e6855b 0x1e1418b87de8c37) (w 0x2a4205ec0bd0c47 0x121c2c14671833e 0x2f446d45838916 0x1a2e2608598817b)) (q (w 0x10e41f9894b0305 0xd04250476384d2 0x60c1f94341868e 0xb92457c2690872) (w 0x139a45ec30103ba 0x1992472ca7b03be 0x3f608180fd080e 0xb9c327819f00a1))))))) (q (q (q (q (q (q (w 0x9a454983f3149a 0x80c0994103917a 0x6a203c2ff05ca 0x186a00dc00d002e) (w 0x9c07e461b8602 0x9e06b86170536 0x35e18584590a31 0x20f207ec4890e91)) (q (w 0xc2c60644598602 0x3441f945198a1e 0x13142ca40d18532 0x73c0e084a28e93) (w 0x47c013892a917b 0x3540a389930236 0x260e34780b112a2 0x16f62de85dd0229))) (q (q (w 0x57436045dd813e 0x11cc24e49a982aa 0x2f418b898293cf 0x9c0c18b289307) (w 0x27ce06a8146804f 0xfcc32781a90305 0x285c171894b023a 0xb7c0134a2d84d2)) (q (w 0xa644c9811b023e 0x1272013c9f301aa 0x13c4416499386d2 0xc6c59449f39056) (w 0x1892522c0510026 0x296e009800d002e 0x26ea185c30b164d 0x5c3104a63871e)))) (q (q (q (w 0x2e72538c013001a 0x1f253cc535041e 0x10da03ec4e70402 0x5c07e4a8188fa) (w 0xda423a89b681fb 0x2a260c989e6936f 0x1cea546c20f09cd 0x1d403b83cb079e)) (q (w 0x1c7203ac3c70876 0x112c2d8807791ea 0x1b3247ac59d0886 0xf241ea8539049a) (w 0x9840c989b6849b 0x1f8414c829b07da 0x236a54fc0d50fbe 0x2a7a068c0d104d2))) (q (q (w 0x34254fc7dd0162 0x254454f87ef0162 0x193c4c187eb0fd2 0x236c058802681a3) (w 0x9e05e895101a2 0x34625489310535 0x932289c51300c5 0x9361e987ed0a2a)) (q (w 0x1d2c06a86b7028d 0x254405e88db0162 0x1522013c983004e 0x243c34b8b1111ae) (w 0x240c2d040bd87da 0x235e0b383308e97 0x72c481c1ff00a1 0x260e18382d69263))))) (q (q (q (q (w 0xb8c17382f900a1 0x1a9c16b851e953f 0x16741998331058e 0x5c1f946a785fa) (w 0x1cc36e4ab98912 0x123c1f086d08dbb 0x2ae2368c35706b6 0x1b44bc8ab98636)) (q (w 0x2ae418d8b929577 0x2aee5208abb04a2 0x3f2566c0d50535 0x5bc12a40fd8322) (w 0x9560b3833482df 0x6fc14d4ad58572 0x35419a8a3115af 0x29b2518c2b902ce))) (q (q (w 0x290435382510da2 0x59c06a8abb066a 0x14c20b7c2b902de 0x28c4198829905b6) (w 0x14c615c816701aa 0xe4353c6b50d1d 0x3f256cc1671577 0xcd414d8207037e)) (q (w 0x1f2c0b380d50662 0x5bc56dc0b10032 0x9c56c8adb0a62 0xc6c248807c82df) (w 0x2b640134531948a 0x291418d8b9695b3 0x291417c8330948b 0x81c2984adb82ce)))) (q (q (q (w 0xae40b383350662 0x2b6c0138ad902de 0x9c56c82b902de 0x25e41288a3082df) (w 0x9c56c816f01f6 0x3ee17c88a0804f 0xcba0b7c30701f9 0xdbc2d845318496)) (q (w 0xe1e1c383de9463 0x1d62033c16100cd 0xf7e00b8013001a 0x20c2538c87514e1) (w 0x228256dc6fb0856 0x21341ef416d82da 0x145412589c287bf 0x228618480d702da))) (q (q (w 0x27824e1c42b0fa9 0xcca4f0c3c907a6 0x5140a08a2d0a3e 0x16ca0a2c86b08ee) (w 0x2b4c12582d70562 0x1daa158c3070a2a 0xfac3ea42d78492 0x16bc2ac80f91172)) (q (w 0xccc114820b03fe 0xb5c00c81631142 0x643544477860e 0x11dc15881451143) (w 0x9c14f82bb17e6 0x51618382d70426 0xcc40a0889d0d51 0x6418382d7028a)))))) (q (q (q (q (q (w 0x12240288736828b 0x11de17e82b19272 0x51600c8145164e 0xcc4197814315ad) (w 0x5a45304a2d856e 0x298417e86a894c3 0x640a282b7145a 0x1bf40ac86d4828b)) (q (w 0x6e36d801a95a7 0x1b02435c11b10d5 0x1d4e3a986e902b2 0x296e303814f14b5) (w 0x1d4c52d830705ad 0x22b40b74ad7915a 0x1d4a0b7ca7d0662 0x29f615b8a7d14c2))) (q (q (w 0x1bcc0b681590d95 0x29f4184886b164e 0x5bc53e8ad70576 0x5140a48a7d0032) (w 0x2ea0a2c213004e 0x9a45e1416f8146 0x15cc05d4a7d8ada 0x285c40c889495af)) (q (w 0xa6c0a180949033 0x94c4f081c503a2 0xf4c1ea87ed0d9a 0x3da04ac7dd0792) (w 0x46c171813704ce 0x94e5a987ee81ef 0x23b43f785590f55 0xb8c172826104d2)))) (q (q (q (w 0x29f4129871c8f57 0x1eac083811d0236 0x93423786511346 0x1f843ee82d117de) (w 0x1f7c01386f50842 0x2b5c203425391b6 0xb945f7826711da 0x1c7408d886b05c6)) (q (w 0x1bd41298149029e 0x2fba129c8db004e 0x236c12984078602 0x10ec0638a1284a7) (w 0x1fbc1f685d7135e 0x115c171837304d2 0x1d143f387dd0236 0x10843f087db0fca))) (q (q (w 0x15e421d43738fbe 0x175c589810b08af 0x22543f7876f07da 0x1c7422e83f507fa) (w 0x23fc30683c106e6 0x19542d888f51222 0x22e423785590ca2 0x1f943a287dd08ca)) (q (w 0x643ef84210fc2 0xfd6147814686e7 0x53c38e811b05c6 0x9c37a83730292) (w 0xafc3f8829f11b6 0x94c0e381cf13c2 0x2fc27043738fba 0xff644a8a1707c6))))) (q (q (q (q (w 0x175c4d784571625 0x26b41fe87ef07da 0x178448888ff0c1a 0x156432e86510caa) (w 0x53c22588b908de 0xdcc17483030e3a 0x7040e787f113c2 0xa7c12982bf038e)) (q (w 0x1f843f287450fba 0x1f7c01386f50842 0x2e24237425391b6 0x46c5f7824d0f56) (w 0x1bd421087e10fba 0x93646d87df004e 0x15021b9c7730ec5 0x1fa408380bf0f56))) (q (q (w 0x268c5618b530bae 0x112c23586511222 0x1f9c3ee824d0e3a 0x9c37a84210fc2) (w 0x94c1b987ef0fbe 0xe1c033424d91b6 0x21ac0ff80d70a2e 0x1b3408d82e517de)) (q (w 0x9340a781590e3a 0x1f6c3f380270dea 0x236c203825311b6 0x1fa40cf80d080cf) (w 0x244405e8ac308e6 0x2f61f686510caa 0x110c47a80f70e39 0x11bc2338149029e)))) (q (q (q (w 0x1f741b987ef017a 0x1f7c37a84210fc2 0x1adc08140d1812a 0x1fbc3b98439115e) (w 0x1c740a7846f017a 0x19c04a80d10606 0x108400c88db04a6 0x1bd43f387e10fbe)) (q (w 0x84c01381450fba 0x3464e186f280cf 0x35e39184551065 0x3de3888421108d) (w 0x6fc0e58a930aa9 0x28a42aa4103856e 0x1cd42658347068a 0x51615b818d0316))) (q (q (w 0x2634198830501f9 0x14e2126c1630576 0xc3c10383351636 0x164c1c5843306b2) (w 0x169c2ac84ef0c56 0x94e17482bb0b4a 0xfca1b9c4210e0d 0x9a445789430392)) (q (w 0x22742a041c98ee6 0x3f21c3c1430282 0x9a448443fd85f2 0x50c1c3829b0532) (w 0x6340a28103042e 0xff41984145856e 0xb921fec2bb131a 0x53c39544078236)))))))) (q (q (q (q (q (q (q (w 0xbe422bca5b0c0e 0x5a4354445d85f6 0xaec28bc33108cb 0x127c23e8a908aab) (w 0x1f3c1c5807d099e 0x13bc278862b0b26 0x2c8446687d10ab2 0x24942aa82e904a6)) (q (w 0x1c6c210846b0ca6 0x9c3eb86f30f86 0x1a415d80190426 0xa40d6407d849a) (w 0x5041c3829b113a 0xaec4c683fd0286 0x1c6c0a7807c835b 0x9c12681ad0de6))) (q (q (w 0xcd203ec0190426 0x1dcc5bf820708ca 0x145c17482a50fa6 0x112452f8653124a) (w 0x9c37987c50fae 0x1f400c87d50426 0x14d429187d0835b 0x924174820f0b4e)) (q (w 0x159425588a105ae 0x28042c48b270ac6 0x249430681ad053e 0x112452f86530caa) (w 0x1ef43e187c50faa 0x643eb86f30e82 0x84c013807d17e6 0x124421b86d0835b)))) (q (q (q (w 0x964244831b06b6 0x5040b48299113a 0x926198832f0286 0x112445a82d30631) (w 0xf7c3bb82790636 0x46c60a424d853e 0x2c4c44c425382c6 0xd842c48857108a)) (q (w 0x262424184a90956 0x2a3c14682690a6a 0x92c0a082e314f6 0x92e0c7829f1482) (w 0x20ba12cc43f17f5 0x207c391882116a6 0x214c1c9885485a7 0x215c39388590eae))) (q (q (w 0x121c1698bff06b7 0x26ec24183810296 0x41c12c833b071e 0xfac17082e5051a) (w 0x1a4126829f03fe 0xd6a0a5c65111fe 0x2bac41442598ffa 0x1bec41886d3105a)) (q (w 0x300460188b485a7 0x9a4241838105a6 0x5041718a8f051a 0x1834125814b0666) (w 0x11ac32886551222 0x93416b825300d2 0x1f45f98249053e 0x52e0d68213004e))))) (q (q (q (q (w 0x72432984f50b71 0x9e4126806914be 0xbe417d87770c0e 0x2fcc0d6814b05d2) (w 0x1f6109802700fa 0x2c9a0a5c16d164d 0x1c6c365814b060a 0x52e379814f02b2)) (q (w 0x115c08d83f50341 0x94c3a9416d8292 0x1174124816d05ae 0x84c013807d0296) (w 0xa2403a407d8032 0x21f442c88471066 0x13bc1c785a70eea 0x1d65ce853509da))) (q (q (w 0x52e41989f30b4d 0x5b65fe85030db9 0x211c42088bf107d 0x30042c1825902da) (w 0x1d4114812b0296 0x71416c82690902 0x50c1c3829b0532 0xba40c6818b0656)) (q (w 0x249432888ff12c6 0x11ac32a860d0ca6 0x1d4c0a28bf300d2 0x298451688a105f6) (w 0x84c013807d056e 0x21140f885a480eb 0x30a40a5416d908e 0x129c240897d0256)))) (q (q (q (w 0x5b42708a3d06c2 0xa5c54980bf05b2 0x6fc0e582290536 0x249403a833504a2) (w 0x1a43a9846b0ca6 0x22840a282fb17e6 0xadc5168a6105d2 0x84c013807d0316)) (q (w 0x84c03388db00eb 0x4e420580ba80fb 0x80c133802f0266 0x46c17f82e505c6) (w 0xba441e87ea805f 0x29dc083842d1422 0x23fc32987f304d2 0x41c53b40bb8ca2))) (q (q (w 0x1fbc2af8b5304c2 0x11243ee846b0176 0x1bd421087f30fc2 0x1f7c5c2802f0e3a) (w 0x1d4109802700fa 0xbc38e814f00ce 0x1bd403e87df170a 0x84c013806700ea)) (q (w 0x2ee0e789e0805f 0x67c35b8a4d0c9d 0x2a4c21c83f3115e 0x2ea099c2690ee6) (w 0x2563ee8095038e 0x1f8405e81330fdd 0x1fba05dc7df0fba 0x161c2ac89ef1032)))))) (q (q (q (q (q (w 0x7040e787f1086a 0x183405d829f057e 0x119c32886551222 0x1f7c2248421012a) (w 0x1bd4017807d0fc2 0x9c03380750fe6 0x2d7c244402f8426 0x280c266843280cf)) (q (w 0x1b8a03ac5a91282 0x14c203ec82f07aa 0x341b24095860e 0x2e205dc0130322) (w 0xc1c56f40bd963e 0x4e62b688ca8267 0xc1c28780f90265 0x5b65e987c48267))) (q (q (w 0x68600b817d167d 0x67c0d6c1cb0945 0x72660d883e838b 0x7c637984210f85) (w 0x92637484210e49 0x92e5df81a916d5 0x2340498389007d 0x24e190802e807f)) (q (w 0x180a02bc1d100ad 0xc0c18541d181aa 0x96600c85e8849b 0x94a067c15f019d) (w 0x14bc4c14253860a 0x98e053826285ff 0xeaa185c06d1311 0x53c177435b82ee)))) (q (q (q (w 0x4260ac810885df 0x12d21b2c2010ced 0x5944e3438782b2 0xe4e00c88b28713) (w 0x1cd21d5c98d1211 0x1b44fe43df8a5e 0xff623e854e87eb 0x4ba1efc18d07bd)) (q (w 0xd5449f412f816a 0x36c06c817e8817 0x204c58987f888af 0xbe416b445d8672) (w 0x1b5c22586c088cb 0x12d61028050893f 0x133636581590de5 0x153a27ac4f110c1))) (q (q (w 0x11d45d34345868a 0x148e5cc87c28a2f 0x14c63e2844d0e35 0x19c00680130341) (w 0x26342be81030322 0x213a081c2070576 0x68620a8b1106d2 0x4c00b817d0555)) (q (w 0xac22aac191001a 0xbf41f5833303fe 0x157e0d283808563 0x158e3e1841f0f8d) (w 0x1aca2bcc0070bf5 0x13441854583968e 0x1346182891a8617 0x17962ad84750bc9))))) (q (q (q (q (w 0xc161828237065d 0x1d5413c841f0e61 0x158e2b187d48bd3 0x112c4c789011421) (w 0xadc15841118222 0xbf419983310a3e 0xa5c10c82e08563 0x17ee0eb80508a3f)) (q (w 0xfa301c4890a3d 0x1b3201fc21f0406 0x56c379415982b2 0xc5c3c942038f76) (w 0x29fc54c462b8fda 0x282c55746778892 0xb9418080128d53 0x1b7622585d68da3))) (q (q (w 0x4a39acb9b05cd 0x5fa368c6d103ba 0x1d8e17282e304ce 0x1dbe08e811b0c49) (w 0x47431047ab823e 0x56437a47fd823e 0x79413382e682b3 0x1f840fd87dc9027)) (q (w 0x47c31341fb8fd6 0x99c3544627823a 0x20661f689d48d53 0xb9c27683430301) (w 0x14b240fc81303ca 0x65c10e452d8482 0x1d8a417c2411053 0x704168425d84ba)))) (q (q (q (w 0xe0c08047638162 0x2f043ee438386fe 0x18060558600907b 0x21ae0ae815b0d7d) (w 0x1adc08f81550edd 0x1f7423a810c8edf 0x22863f787e10fd6 0x26a438e81530d99)) (q (w 0x88c0e385fa9167 0x78c17348cb8442 0x7ac48c801291eb 0x242615789fe9203) (w 0x228a339c1d30ce5 0x109c36449199336 0x45ec491b8f46 0x24fe11983da8003))) (q (q (w 0x278a4beca230f29 0x70419a498385e6 0x270e05a80ea9313 0x1aca49fc2f3127d) (w 0x141c21b49c7842e 0x1bcc0a6871a93ab 0xa8e151879c93c3 0x27be37f814d0e4d)) (q (w 0x21ac38081570db1 0x22ae26588aa90d7 0x1364568836111cd 0x258c4cd85c917be) (w 0x13c41e986b10d72 0x2842473c39713c6 0x218a3a5c4f10e96 0x8f410b44f589ea))))))) (q (q (q (q (q (q (w 0x20841e9885293fb 0x282e1a98ae893ff 0x56643581590fc5 0x168249fc3d7127d) (w 0x1c42ee49f393e6 0x23fc21d8a110086 0xe5c1ea846d0ca2 0xb9452c82e28bbb)) (q (w 0x1ab647186ac9427 0x27c20dbc00d036d 0x8f459349f18336 0x5fe0f1817e9447) (w 0x41c358867305c9 0x13c41cb874b0b42 0xf041db89548ce7 0xb4e16988228783))) (q (q (w 0xbf405c80bd0a35 0x87c11e8488817b 0xbf449c81e50e6e 0x1d2e0e389f68a37) (w 0x14e567805307d5 0x29b40cb84b30535 0x29362658b1c87d7 0x2a5a1a2c3470689)) (q (w 0xb143594a5993a2 0x297e1cb87b094b7 0x1d52530c2fd1551 0x211c4d08a6103ae) (w 0x298449c85fa94db 0x120a530c2fd1342 0x13ac10e82ab03b6 0x82c51d44eb8472)))) (q (q (q (w 0x23f4233406380c6 0x6401c87d294fb 0x149608f852494ff 0x752548c0a304e5) (w 0x2284507804903ee 0xfb400c87eb03f6 0x18e4322863d139e 0x1f743f087ef1586)) (q (w 0x5941c480388093 0x1bd438e80270162 0x1a143f184210896 0x643dd87db122e) (w 0x7563ee839706d2 0xe4134802f0091 0x17cc181816105c6 0x24d43f9871d020e))) (q (q (w 0x1114224844b164a 0x1eec3ec87e508c6 0xe5c26a83690032 0x7543f183cf0796) (w 0x91c44f80388093 0x1bd401380b102ca 0x191c48784110842 0xf4c3f680490876)) (q (w 0x643dd87db0fc6 0x1260ea839706d2 0x25cc45041d58c86 0xb943f8867503a6) (w 0xc0c08d841f0c5a 0x1fcc38e89170a06 0x1f8c224844b07aa 0x13541cb80190f76))))) (q (q (q (q (w 0x1b320fdc44306d2 0x1a12024c1fb0092 0x1f8a024c04903aa 0x7ee3be81d5805e) (w 0x1df40f2891307d5 0x1df21c4c7e7005e 0xf3e35b802f102e 0xf5423644118fc6)) (q (w 0x19443ee81490fc6 0x1fbc1f6843d11fe 0x118e3f081070fbe 0x1f8c37a842116a5) (w 0x1fbc23186cd02ca 0x1f843ef81070292 0x3241e7879c88c7 0x2a2c1cb8ab10fd6))) (q (q (w 0x1f8c2108a4901c6 0x5243a287e50fc2 0x7408380190f76 0x17cc0b286f48be7) (w 0x190e465829a8be7 0x86a26bc26709ad 0x12210dc2931696 0x99c0be467587da)) (q (w 0x1e7614d82990346 0xfb4024857f0fd5 0x205e3ee80190f76 0xe244fc4490fc5) (w 0x1eec06c88a18286 0x274c00949358032 0x1eea54bc1e31226 0x1df2450c0191142)))) (q (q (q (w 0x1f9c3f1802f152e 0x643dd80db0d6e 0x228449a80db0e8e 0x228649184148e8f) (w 0x15242a1827702f1 0x9d42a341798032 0x17044d7855d0bfa 0x9d61cc80190d7a)) (q (w 0x643dd83cf0711 0x69425443898fc6 0x17f61b0883d079f 0x1df42fe8ac10225) (w 0x1fac241802f072e 0x1d1c5da83890fc6 0x9d2089c53f0fc2 0x268c3068b1306c6))) (q (q (w 0x11ac32886551222 0x112c08580c71646 0x2fa438e86dd16a6 0x5940b087e30dea) (w 0x1f643a287e50292 0xe213ac7e107da 0x643dd82750226 0x1fac07a8a088227)) (q (w 0x120433a88170012 0x1d1c00c87bb0fd2 0x3d213ac53f0fc2 0xf5448b4389834e) (w 0x12a41b08bb50fc6 0x23443f58483072e 0x116c3be82750712 0x643dd81130d9a)))))) (q (q (q (q (q (w 0x1f841f6853f0e8e 0xbc4a841138fba 0xe2017c7e30efa 0x9d4231838916da) (w 0x46c38e853f0e8e 0x112c3ee80190f76 0x643dd811b0e3a 0x116e01787e30fc2)) (q (w 0x2e1213ac2750fb9 0x2344489848311b2 0xbc22d82750712 0x14fc3a380190f76) (w 0x285a089c1130fe2 0x229c4f3445b919e 0x11b43f586510afe 0x17cc36683d51752))) (q (q (w 0x41c08d871d0896 0x5243f080190f76 0x274455c44638012 0x2f040cc84631426) (w 0x64c1c480f50fd2 0x1d1c22d80390fce 0x19ca231c0190f76 0x15643f987ed0892)) (q (w 0x1b142a789730482 0x1241f983e305b2 0x116c3f087e90c9e 0x244c11088d10fd6) (w 0x1d1c11180190f76 0x44c3f7802f08c6 0x236416c8a128093 0x10641dc45fd87e6)))) (q (q (q (w 0x90411f81c70b32 0x19ec47e8ab91776 0x1242fe8473021a 0x884489822303a6) (w 0xe40a487e10fce 0x23443f5874708b6 0x44c3f7802f08c6 0x1b32024c0190f76)) (q (w 0x1c742258ba90be6 0x2c02481070236 0x1d1c22d80390fc2 0xbc23188d10fd6) (w 0x643dd81130fde 0x140c132810c8be7 0x17044b1899b0cc2 0x2ea403880430ca2))) (q (q (w 0xf5400c85dd08da 0x227c22580768087 0x8fc39a40778032 0x74c03b80430d9a) (w 0x9b457c8b2f0442 0x17cc35b80490132 0x52423188d10fd6 0x1f643a2845b0072)) (q (w 0x1f843a380190f76 0x1f8c08987ef005e 0x1eec23188d0805f 0xa62024c9510032) (w 0x1eec1348a170ec6 0x1d1c02482658032 0x118c4a845f38fc6 0x1b3411f8ab888c7))))) (q (q (q (q (w 0x1f9c59183ef0086 0xe5c3f787d90e8a 0x29ac3f640438fc2 0x58412084ef0d9a) (w 0x1fcc38e8a130b66 0x10c44f844b00ee 0x244c11081d3044a 0x1f843f384630446)) (q (w 0x1f8c20f80190f76 0xbc2f987eb0fe2 0x25440a481130fde 0x46c071871c80ef) (w 0x52400c87bb020e 0xe5c132803900ee 0x1f8c20f85f30fd6 0x643dd802f0fe2))) (q (q (w 0x44c3f787e10e8e 0x7045c2402f8fba 0x2b3c03bc2990402 0x1eec1348a171432) (w 0x1dc17142658032 0x1de00c87bb05ce 0x92c3f486750fb9 0x1f6c0ef81dd0fd6)) (q (w 0x1fbc3f080190f76 0x7ea132c74704ca 0x99424481fb832e 0x643dd82670fce) (w 0x9963a38077051a 0x12241f3830108bd 0x1dc13282e503f6 0xbc00c87bb0fce)))) (q (q (q (w 0x232c3be40778e8e 0x1f9c03b829b03aa 0x1de3a380190f76 0x2c8a0eac55b1401) (w 0x2ed43f587e3072e 0xbc22181a711a2 0x643dd80390292 0x9d43f083ed0fba)) (q (w 0x22a0fdc07712a2 0x643dd80f511a2 0x25443a387ef04ea 0x16ac188408b80ee) (w 0x4c41d189551332 0x4c61e086a1155a 0x7ee3f781fb0115 0x1eec01c8131005d))) (q (q (w 0x4c603b89510032 0x13043f1822b0fd9 0x69c25484a306c2 0x1924318808b0fba) (w 0x1fac24183970876 0x9d40fd87f10262 0x110c3f087ef07da 0x1dc4a887dd005e)) (q (w 0x88c0e980428117 0x107c23182211226 0xbc22187f10fc6 0x25443ee80390292) (w 0x1eec045853f00ee 0x250422f41318032 0x108437a80b102be 0x88c0e980430832))))))))) (q (q (q (q (q (q (q (q (w 0x244c3f184630442 0x52401784430262 0x1dc4a887dd0072 0x643dd808b0a7e) (w 0x1fac02487e2805f 0x1dc3ee808b005e 0x10e0a08038805f 0x643dd874708b6)) (q (w 0x10444a84049805e 0xbc00c87bb0092 0xfcc523864e8093 0x4743a38269142e) (w 0x12400c87bb005e 0x643dd802f0086 0xbc08987ee805f 0x2dd429d402f8fbe))) (q (q (w 0xe7c58940498996 0x22e1f6844080ef 0x6da089c3b70745 0x13041a0413191d6) (w 0x8ae18f82a283f7 0x120a132c3410801 0x132c4b68083156a 0x9d608f86d08107)) (q (w 0x105a151c3ed0879 0xed421b431187da 0xdf4250431f89ca 0x154089437d8802) (w 0x44e4dd8aa70c5e 0x2a6a1d1c44d0859 0x7ac11043b583b6 0xef615b83bc876f)))) (q (q (q (w 0xd9c1de8603065d 0x5dc0bd84de8783 0x100617d893a87cf 0x104614d8abf0b31) (w 0xb0c37e814f106d 0x25c43ef42c38e4a 0xcd417d82c2885b 0x3ec3aa824f0666)) (q (w 0x10b407dc14907fe 0x34c54b88f88587 0x9c08d8147019e 0x1c9441b815b0dfa) (w 0x3ec1ff87df0586 0x9a07dc1491076 0x2b4c3ef872502d6 0x1b5441b815d02a6))) (q (q (w 0x112423540fb81f6 0x576261853a82a7 0xeda0b5c1d71721 0x20ec0b587550336) (w 0x10b60a083308587 0x10ca22dc2f90ea9 0xb0c194445f804e 0xdba161cc0907fe)) (q (w 0x272a231c9411546 0x6b459c44df8416 0x146c19441ad8336 0x14841ff81e50256) (w 0x146e11e832889cb 0x2d5a2d5c1c1076d 0x1fec136898501e2 0x30ba136c51b07fe))))) (q (q (q (q (w 0x5a441b83b91776 0x168c35d88fd02ce 0xf6410b855905d2 0x9b42bd855114b6) (w 0x3ec42384f10652 0x20fc28d85211076 0xa12136c18b09ca 0xca441d83ff0b56)) (q (w 0xca2136c51b04da 0x9b43aa83b982d6 0xee41ff426d87fe 0x6fc46843b98eaa) (w 0xb0c136864f0772 0x193c0f2821f07fe 0x9b616183ff04da 0x240a161c3dd08d9))) (q (q (w 0x303455443b9838e 0x11ba272c1ff0416 0x9b4421451b87a6 0x75c55445519812) (w 0x29bc42283d90eaa 0x11541618653124a 0xffc604853f01f6 0x2f42ac83868b47)) (q (w 0x168c4238a6d108a 0x20fc290832f053e 0x59c37e81630e4a 0x24cc41b81690daa) (w 0xffc604853f0072 0x1aec47e82c2870f 0xbf442388bf08aa 0x1c9436a8837070e)))) (q (q (q (w 0xffc01c816302d2 0x154441f832901f6 0x9b61368c0881f7 0x116c09585710901) (w 0xe1e0b581e505fa 0x25342a8c1411559 0x302407d826d070e 0x3ee19483ff0a42)) (q (w 0x75c25283d900a1 0xe1e1c4822084db 0x16cc0ce88a50105 0x120426188ef0a0e) (w 0x163c34540838906 0x2e841974507810e 0x1d5460482fd04a2 0x163e07d884107fe))) (q (q (w 0x290404a8167133d 0x3ec420852f07fe 0x154c1668b428b47 0x168c2c742cd93be) (w 0x2eec22d45538652 0x116e1ff83291812 0x25640e781411425 0x20ec19480391812)) (q (w 0x116c1ff80fb1082 0x116e4e28b728653 0x163e60480fb11c1 0x87a2d1c31d0f49) (w 0xca44e585ab8d5e 0x163c07d88410aa6 0x3ee1ff85a30f0a 0xca600c80390f35)))))) (q (q (q (q (q (w 0x106e20d841d03c1 0xf361e883cd03c1 0xee619983b90661 0x108423789231621) (w 0x88c4e981ae87a3 0x163e51b85028aa7 0x16fa2d1c47d1651 0x29c22f9c2f505ee)) (q (w 0x9722fec9d1032e 0x1ff42fe88110346 0x21d432145fd8346 0x1ff447a45fd8bfa) (w 0x17f406c80db0c42 0x180c14982228c07 0x78c22b46038bfa 0x17f62fe88110c06))) (q (q (w 0xcd209ac1351625 0x40e15d8aed0206 0x8dc0eb82f9110d 0x262c00d460386ce) (w 0x3241e846218c06 0x1f143e386f30fa6 0xcfc26c880a8c87 0x58c1dc433f8676)) (q (w 0x198608d830305ca 0x1cfa203c303080d 0x7a432c46738606 0xd541c587488ceb) (w 0x133e1348581099e 0x874345c23b0911 0x12e420946af905e 0x16541f684210ab2)))) (q (q (q (w 0x187c22f87590eba 0x9a414780bf04c2 0x99c0c08351069a 0x240a22fcb6903a2) (w 0x88c1108433140e 0xd341a880d508be 0xa3c13381810c6a 0xda418841818526)) (q (w 0x117e0ef84e88623 0x1aba0c0c0db0301 0x102c29c44b983c6 0x83c1038143011a) (w 0x2406a80570cb2 0x132c244818103ba 0x9a4147898d0b02 0x1e3c28b878680af))) (q (q (w 0x2363ca87850f22 0xb9228bc317005d 0x3542198057041a 0x6040ee84c9023e) (w 0x26342c084cb0912 0x14e202bc269051e 0x162104c2090422 0x145c1dd40598742)) (q (w 0x162106c405121a 0x2ddc08f840b0412 0x132c244818103ba 0x141c240898d0b02) (w 0x1654262835904d2 0x162104c28f00ae 0x12240ee811f00ca 0x165426283590412))))) (q (q (q (q (w 0x12240ee8b7700ae 0x160428384cb0902 0x604147898d04d2 0x16628b808c80af) (w 0x2afc25384811392 0x19620c852f017e 0x7a40418a5100b1 0x22ac20c806505b2)) (q (w 0x15c13a852f0996 0x9a4130898d0972 0x54149828f017e 0xaac26740578302) (w 0x24149828f04ea 0x28b202bc18100ae 0x15c032c14505fa 0x16202bc2690906))) (q (q (w 0x2fc54b82ab041a 0x120c08f80d50012 0xa4c134826100ae 0x10cc2cb40578302) (w 0xd5c249835d091e 0x15e06a828f00ae 0x8340ad804d0bad 0x1e1c37787850f12)) (q (w 0xbc28b86750f2a 0x2a3c032806680b3 0x15f402b8a0900b2 0xa4c14780bf04d2) (w 0x15e0c0811f01aa 0x166114876510c5 0x19615f84cb0b01 0x19414d85410755)))) (q (q (q (w 0x15c1348489057e 0x2634160859080cb 0x23645887888107 0x22720a2c1411139) (w 0x26f20c0c2f9085a 0x20dc1f681d5136a 0x219443487011092 0x25f445a420990ce)) (q (w 0x82404988b10f2e 0xaec1298bf300d2 0x9a41308181053e 0xac20c0c603004e) (w 0xbfc2c2842f0282 0xaec0a28aec8413 0x9a417c81810412 0x24e45168488828b))) (q (q (w 0x1cc20c0c14505fa 0x8260a28093145a 0x21b425685e90cfd 0x217400d855f07ba) (w 0x17f4246887b0626 0xc41e08243047a 0x6040a282690412 0x82619783310292)) (q (w 0x91439880930ec1 0x514197820904fe 0x2124034836c8413 0x219c4328869106e) (w 0x9a413082118126 0x94e17d82e90302 0x1c5c3cb897d0529 0x1e643c486ef011a))))))) (q (q (q (q (q (q (w 0x604134802704a6 0x4a2046c2fb05d2 0x234122882f00da 0x13c42f2408d85b2) (w 0x157c095886d0c1e 0x1ddc2dc831b00ce 0x20a2033c2610912 0x9a42fe8067047a)) (q (w 0x19c108803080cf 0xba416c82fb011a 0x51413482610412 0x79427340678302) (w 0x151423a8871011b 0x27742c386a31346 0x128c049842b10da 0xc64303848f0922))) (q (q (w 0x16e418d873104f2 0xa3415c82b70912 0x9a41308067053e 0x192033c181028a) (w 0x19c2be82bb16be 0x3f2032c1450302 0x50c0814067832e 0x40e15d80650532)) (q (w 0x98c3ae80931255 0x19c08182fd1296 0x2d7c4a182990c2e 0x1942be82bb167e) (w 0x3f40df8abc80cf 0x19414c82971286 0x183c18688748207 0x135c40982190616)))) (q (q (q (w 0x16e443f8193014a 0x634249848d1442 0x167a052c86d10f6 0xba4052817d03c6) (w 0x201c30b8299052e 0x124c248875f1286 0x296049878d0a6e 0x1e34052851f065d)) (q (w 0x194081885d0126 0x91403640a580ce 0xbbc200872a8207 0x40c43a8aeb0c42) (w 0x21fc4ee88f110da 0x28843af80930632 0x124443d885d0e0a 0x1234249818f091e))) (q (q (w 0xadc15c829f00ce 0xc9c1704067814a 0xadc30186b300a2 0x1cc404989dc8207) (w 0x5041dc4145856e 0x51417c82e10303 0xadc0338a9f0206 0x3f2032c065014a)) (q (w 0x156445a4067983a 0x2ae2052c067053e 0x2fcc0528149123a 0x110c07c80670572) (w 0x24e41de85af0b66 0x1acc19380fc80cf 0xc244c588ad014b 0x292033c067060e))))) (q (q (q (q (w 0x29624883071316 0x29c400d847f0c0d 0x89412282430572 0x214a00dc6b301fa) (w 0x124400d40f98bae 0x19c05283bd09de 0x6c11b8b468037 0x643ea401b80ce)) (q (w 0x6e00d806780ca 0x2960a482b9120d 0x2943a985c71105 0x134431f40a58292) (w 0x1a3c0a48c0b014a 0x1a3c4c5863e814b 0xae460f410380ca 0x516032823701a2))) (q (q (w 0xa340ed864f0af5 0x63c1db821f034a 0xa7c0ea87d3046e 0x1f0c56a86f31842) (w 0x51423586550c1a 0x19c05287d70892 0x1a3c08182370036 0x11aa00dc01900ca)) (q (w 0x8dc52c40679142 0x19400d87c4814b 0x29400dc0190426 0x40e00c87c6814b) (w 0x1cc2052c065014a 0x3f20a2c0a51316 0x20e05282bb0106 0x20a00dc01b0289)))) (q (q (q (w 0xc3a00dc01b1316 0x24c081408382c6 0x6e00d80650d1e 0x276a032c1c100a1) (w 0x2960d282ab0012 0x105207ec1fb1021 0xcba0a2c4210192 0x87c09481d714b6)) (q (w 0x35c56589e8831f 0x8dc34042099066 0x160c6064211847a 0xa0417e8a611342) (w 0x15a210cc315005e 0x27d41fb882108d2 0xbd42f3869d01f6 0x2444492814b13e6))) (q (q (w 0x8c411686510ca6 0x20cc06b820908da 0x209441582110432 0x1d3c00c87c1104e) (w 0x58c39186d30292 0x8a441681670df6 0xa04444882302d2 0x35e18a802f0afa)) (q (w 0x52e00c89cb0f81 0x35c0a5832b0aa1 0xa044448315005e 0x234206bc0190f82) (w 0x4fe09f814b8712 0x1f042b8816b0d01 0x74c07242118032 0x1594112822d043e)))))) (q (q (q (q (q (w 0x20cc10484f1116e 0x209418a802f017a 0x1d3c3fa80190f82 0x20b4575846f0e46) (w 0x1bec15488b90ab2 0xa0444481491062 0xb4c108882b15b6 0x8a406b88310552)) (q (w 0x208c0b486d302c6 0xa0444481670df6 0x116a05ec315005e 0x35e4198b9d0956) (w 0x643e082fd05f2 0x8260e7868081cb 0x102c45c855916b9 0x35c104853b0792))) (q (q (w 0xaa40728959133e 0x5a40a4883115b6 0x1bec41181630e46 0x914140888902ce) (w 0x35e05e8315005e 0x35c2978a9d031d 0xc540178245104e 0x272c05e80190f82)) (q (w 0x643e080bd048a 0x302205ec315005e 0x1e2456c86ef0842 0xc7405e878281af) (w 0x46c5a98716817b 0x39600c877b020e 0x98402b8b17174d 0x145c04988228413)))) (q (q (q (w 0x24e05e87830f46 0x234205ec0bd0f45 0x68c5b64211919e 0x1f043fb811d16ae) (w 0x86604980bd0032 0x8641e189130d01 0x643e080bd0126 0x2407a85ec8433)) (q (w 0x1f0404982190453 0x17b43e042198032 0x36c06c87510032 0x2d3404980bd0432) (w 0x3643a8811f03c6 0x2f43e0821901b6 0xa6a049c0190126 0xac50b405780ae))) (q (q (w 0xc6c4a2402d805a 0x9a450c820100ca 0xa6414e8acf0382 0x90449440bd84d2) (w 0x94e20f846a8433 0xa5a131c2470a75 0x132c29d405780ae 0x9fe24884b484f3)) (q (w 0x153a14ac1d90445 0x13434742b18ada 0xade54a868e809b 0x23a215cc0710125) (w 0x2ea404942bb83b2 0x426084809285a7 0x232170c00b0d51 0xd0455042ef89be))))) (q (q (q (q (w 0xbee532868e85f3 0x24a184c6950125 0x30a4049430b8ed2 0xc3e4608092861b) (w 0x24a189c2c507bd 0xd041be4319934e 0x6460c881b6864f 0x24a0dbc20709c9)) (q (w 0x47c54b4207865a 0xfe0c5803e865b 0x9b2000c0030001 0x62c189400383ca) (w 0xfe11c803e84db 0x239a000c0050001 0x131c32740058892 0xb3617e82cc8627))) (q (q (w 0x1bfa198c1df1651 0x11b421080f70892 0x80c3e340f788de 0x29142618ae28407) (w 0x24c4299435d9216 0x9bc284831f0a72 0x1bcc15787d484df 0xdb656485ac863f)) (q (w 0x4921bec1db0b45 0xa543414125837e 0xe8601085b6852b 0xea137c26f13a9) (w 0x3c201dc973041e 0xbcc3eb420f847e 0x1a2a175c2eb0e36 0xf141ce43ab8482)))) (q (q (q (w 0x27401283a70096 0x104c21d843d137a 0xfb448888ff1346 0x247a012c41f0892) (w 0x11cc240854904c2 0x6c07d404b8a7e 0x1f8c0a886d8873b 0x1b2a0a8c8b30e52)) (q (w 0x266460643b782c2 0x90413c43bb8a1e 0xe361c6810084f3 0xef628d892314cd) (w 0x4dc171840d02dd 0x21e2ac8086826f 0x2261b484750111 0x22ea0b7c56d1449))) (q (q (w 0x9440ae43c18336 0xb6016837082bb 0x67c54981cf094d 0xf162ce857486e3) (w 0x42c0f982150be9 0x13744f48021021e 0x266c2e48bdf1422 0x194432b896311fe)) (q (w 0x1b8402c84f1131e 0xe5c36c84550d9e 0x44636c86e10222 0x258c5ef80210ba1) (w 0x11b4087810b0ca2 0x19420f9c39700fe 0x1b5210ac3971232 0x13bc10a846b0842)))))))) (q (q (q (q (q (q (w 0x1afc0f983c90a72 0xc741bb824502ce 0x1b0c367801b0d92 0x52408886d908aa) (w 0x230c01b8488842b 0x11ac13c84210d7e 0x1b2c36a86db078a 0x225437142798032)) (q (w 0x16941f183ed0ab2 0x194c47f89250876 0xf2413c43c58ca2 0x1b3c4d481f30222) (w 0x1b541e281230d86 0x6436585170d8e 0x113436682f311ee 0xe2088c6d9072e))) (q (q (w 0x1b2a10ac01b042a 0x44410ac2150032 0xe9c1d784d884f3 0x6ec0d98498874f) (w 0x265c1df8a3a8367 0xebe23e86008377 0x1ba438081550de9 0x1f3c23a87cc878b)) (q (w 0xf7e60787b087bb 0xb34244874b1341 0x15b423142cd8ada 0x21dc16a88388803) (w 0xb5624584851096 0x9dc04ec09d0af1 0xa740e78488881b 0x2f2209c48f0536)))) (q (q (q (w 0x28a41f980ad0152 0x2ccc11040a984d2 0x8040f783f50012 0x2b64ac8245043e) (w 0x14e174805305d5 0x22ea0f7c50b09d1 0x36c31243f3834e 0xbbc09543f581b2)) (q (w 0xbbe1b9885e8257 0x1c5c37789090f2d 0x1ac4152879686e7 0x10ec3c988ff0982) (w 0xbb41cb844d126e 0xa962ce87910e2e 0x143d982411571 0xe2455582210f62))) (q (q (w 0x5040a189571226 0x254449687ad05e6 0x24c5e587b50072 0x10ae01783150b3a) (w 0xa7c18f80870fa1 0x1ac419289830b4a 0x43433e899b0b9a 0x1f3c38d853113c2)) (q (w 0x8944bd81d303c6 0x3540c1822100a6 0x11cc049801901b6 0x16740d284830d12) (w 0x1f44002810280a7 0x1f3c1758ab9175e 0x14c5aa8a171746 0x167404980190906))))) (q (q (q (q (w 0x160d2848d005e 0x1423e88d10fa5 0x162158019034a 0x25d4029c11f14ed) (w 0x236c1348517142e 0x14e1348052810f 0x14c495811d0d59 0x1e5423e80870352)) (q (w 0x16741a3800511b6 0x1e52002c42b0a2e 0x14e28b88db0152 0x19ac4bd863b00a1) (w 0xf3c0d282ab014a 0x882043c8f1091e 0x25ec31d80a59206 0x23c424782ab0cd6))) (q (q (w 0x14c1e7c1a5079e 0x104a002c42b000a 0xa94004802b0662 0x24c25484a30556) (w 0x1e141f688db005e 0xae00283cf0a2e 0x1e4c4fd8bf306e5 0xa9449b82f904ca)) (q (w 0x1e141f6853f0f22 0x16741768717089a 0x24ac08e8a768663 0xa3419883738a4a) (w 0x236c058802b0352 0x167400283cf005e 0xbc2015c0930a2e 0x2a3424442f192ea)))) (q (q (q (w 0xbc4292867503d2 0x10ae3c6819f0352 0x10b6254866b0555 0x230c1aa86650705) (w 0xcc413284a101aa 0xac216842b054a 0xbc049878507da 0x145c00283cf11b6)) (q (w 0x266431b8a688057 0xbc42a486750d32 0xa642a081a904c2 0xa341b942a58536) (w 0xbc646d85170352 0x1e5c277845f0be1 0x10ec0ea85a7071e 0x268c31b86a30d62))) (q (q (w 0xa7413085490d32 0xa7c05886ef05e2 0xbb42468473054a 0x120c38b844d005e) (w 0xac46d878507da 0x1428b859d0a7e 0x1bbc1048524854b 0xa9405f80d512ea)) (q (w 0x11cc28b88db0f0a 0x1429f802b0906 0x1f542fc821c8413 0x1a8c19281d5044a) (w 0x12c34d89a30b9a 0xffc4f086f307da 0x2c414f801905d6 0x14fc2418a090e86)))))) (q (q (q (q (q (w 0x28245b588d10b3a 0xd1c2418209034a 0x1429f802f0056 0x50c1c482228057) (w 0x248409a420983ca 0x28cc49b80fb0dca 0xe2425484a306c2 0x24b4179844d092a)) (q (w 0xe5c002853f0906 0xe44a882090f62 0xac01783151796 0x2f2c01c81430126) (w 0x17743d840058056 0x255c47b82090892 0x1cf43cf814902c2 0x645e5803912a2))) (q (q (w 0x48c01783150126 0x120c1e7402b800a 0x251c1968456854b 0xa9450b82691432) (w 0x6944bf811b11a2 0x1f4456e86ca85e3 0xdac1e383cd00e2 0x284408a85bd0bbe)) (q (w 0xfbc33d86330c6e 0x74c521810d07ca 0x11cc341804112f6 0x24c3e78397010e) (w 0x1ef43e48741034a 0x21a020c3ff0032 0x31c20b408788fa 0x10f41cc85bd06d6)))) (q (q (q (w 0x1a641cf86370876 0x1d0c0c1804b0132 0x1f4c1e78a1f07da 0x2dac05886f3010e) (w 0x1ef41ff80411412 0x6944bf82f10e82 0x10609180930032 0x30c06383990b79)) (q (w 0xfb42eb8b231492 0x1e5423e80528097 0x2434106815b0096 0xbc04980190c46) (w 0x145c37787390efe 0x23f40ad846a822b 0x43433d890d041a 0x286402981d308e6))) (q (q (w 0x1bbc01780930a7e 0x1e4446d811b004e 0x83459143318a2e 0xfb4486815b121a) (w 0x145c377802f0f0a 0xcc43ca8093072e 0x48c28b81150f22 0x12a020c041004e)) (q (w 0x24c00c890d041a 0x1e1437787390efe 0x10400241158a2e 0xbc43e340418056) (w 0xac0208449121a 0x88a002c019000a 0x68c06d83c3014a 0x46408b802b920a))))) (q (q (w 0xaa020c0190f96 0x64c4c0402b8f96 0x229c2e186890cc6 0x19441cc80c70fa6) (w 0x11b452e89e50096 0x11242ee83d503e2 0x5240b087c70d96 0x33c06c86f3028e)) (w 0xffc1b4802b0132 0x1ef43a081230126 0x143e680410032 0xae01788dd0032))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,5132048865246848502785162515701931),(2,127006478934107),(3,14794586003383372562438),(6,125355869667463),(9,125355869667467),(11,125355869667475),(12,59),(13,1581239),(17,8966176081197418266670),(18,562167241795280801243010030236815235538978),(19,1425561),(20,8412544060559849742471),(21,58035302318513876053762139),(22,1094484673970004151),(23,1572928),(24,1135039060446134318),(27,132503701938349),(28,12550848672),(29,1139547611231649965),(31,6457139636505010118790),(32,837770147750191259),(33,12550848667),(35,8296332496021207130562548075782162),(36,1121530463808782505),(37,10505624729697026240236227756963466298830100856857),(38,6973652939529928794158),(40,125355869692072),(41,1017919081184346226),(43,1121499123901980838),(44,16107307089),(45,7158165463547801387146),(47,16616688715103144019930474951534026758),(49,1121528813870252205),(50,1026922431410167975),(51,29319845722928920706416662),(52,16912711773),(54,16175112368),(58,76473745663672969271255192),(59,15827824379233628250182),(62,1089950282312065105),(63,29319808793404826892607514),(64,116009685147786),(65,9298028311794029002913),(66,3167086949730206889318536343312767618132377617),(67,8966176092741350908079),(68,886401642377635721902182555727),(69,12765664862997775466522),(70,1062978719843836079),(71,9187577559523492823249),(73,78),(74,1139543209829400749),(75,129758144053323),(78,1338782651207984607975840772341766),(80,1058448729185837225),(84,133605830910135),(86,343046002966314916616456699264685797982383),(87,9335174031210683621558),(88,1515673),(92,9335151511563211866284),(93,125355869667495),(94,1094477526070411414),(104,9150422813660022513722),(107,100067235799086),(113,29319808829433623911571482),(114,3529523067207765513798879319277600),(120,96768768680071),(121,106115221553213),(122,842269348794122374),(123,106394769969700992501547040),(124,4868063064938938571150033720442902),(125,1491030),(126,136904701403248),(129,1523808),(130,138551351492732),(132,4464580493529030270993),(134,13355924648408021327914),(136,475412501027260105832150573072),(137,1139539910891806893),(138,475421568967067424878856765468),(146,100617193595030),(148,68915893012529460567990440),(149,76171182131347188388061354),(151,703177749821795129833250037772),(152,8892389114797782065320),(153,9335169527061300125869),(154,34760011924706101771714630),(155,606657117106733172121756975256),(156,76473745663680668939780263),(158,34156139369260889183739936),(159,8671010148973494411419),(162,12618009843414642122777),(165,1058472918575866006),(168,105563586428961),(169,12987070831177367224352),(172,105563317993505),(174,1085494517749522601),(181,106115422871725),(182,102265051127866),(183,1139547611231617193),(185,80273610948643),(188,61479127529774408629065690526653890578),(190,873790146729820294),(191,7158178969948368552070),(192,1026926830530420891),(193,124804368777350),(195,14905419600110310195234),(196,1035934029046997094),(199,75264044855605821913292968),(200,125356071026856),(202,10846928735012546469894),(206,1139547061408858300),(208,103371643597287042329468950),(213,106691504051671356668428343),(214,1040455770481967273),(215,1035927981128999046),(217,1612345298024603689),(218,487301465229079083184048208329127470645254),(219,9335174000420800831661),(221,1121528813870227632),(226,1040455771018895529),(228,128653061865561),(232,100615448510488),(234,113643639274792352479641625),(240,15052993570294320398402),(245,125357279027375),(246,1053937981860438154),(247,1085496716369961130),(248,837753100084912186),(249,1193221912967721511090734563112366176152559632),(252,57128644878783260614418486),(253,136905372786883),(254,828762948696924295),(257,864793393237540897),(259,284758551601751306392154980378),(260,1058472918575866017),(262,105564794454105),(263,96218610016391),(264,1058448729051619478),(266,477888381105830866381948821520),(267,1121502421899878560),(268,132506654728361),(269,5111642646223803824223026765070487),(275,1080959577744744497),(276,102816082477195),(277,1116998272919207993),(282,134156727894237),(292,702645111263797276),(293,8523269561548874596490),(294,1139514620849135674),(297,12987052816778924843040),(298,106115221553305),(300,219906620964910),(301,1080969475564880016),(302,58639839069354977142194310),(305,1085495067505189009),(306,127558852821192),(310,1121528811387101353),(311,1139543212648333538),(312,133053122240658),(313,133053390676114),(314,1139536062601035915),(316,43525941674080270886871056),(317,8633923006042299809964),(319,15906201768),(322,1139516821147680944),(324,1135033558256771143),(325,100617059377297),(330,1053944579131547814),(337,12765664863547799822362),(338,1089999768187756719),(341,127008760971398),(342,34155991763780352463994912),(344,1139547611231699154),(345,1540364119910842390),(346,2434136757675242939008448914014232),(347,1139514621251878958),(348,139271),(349,132502896615563),(350,851283145924149423),(353,12987016787981905428497),(358,5132066197314535751332928861724844),(361,3948040130967424417809),(362,24832262245),(363,106115489964177),(366,1058470170803527855),(368,8486344547653704138899),(373,1135009371148263485),(374,9297942725251046023214),(375,1035911484024758359),(380,127558852821209),(381,76473265737507753926811694),(383,1139543762806513837),(386,869295894897729693),(388,35063091983885843059892262),(389,34156139382768386577874961),(390,31133418919791602235080726),(391,36574175471422336863240214),(392,103367400792108542871592982),(393,1121524965713928361),(396,34155954870290006558375958),(397,15235121320),(399,9150422813657874776121),(403,127558852821201),(404,12215124022),(406,125356876357771),(415,199027308986435),(416,15571148995),(418,16376553667),(421,14794739153262386675778),(423,864786795765776518),(429,247606446115881703097323814922),(430,1085496718316552367),(434,68915745411550324989280394),(435,869297544769167533),(438,139104597278893),(439,1121530462466408600),(440,8966158060200966676649),(443,100067236249616),(445,102265051635847),(446,8966176092740612628618),(448,9150666051479267508390),(451,1040434330072375446),(452,1040434330005201046),(454,70427898891316682393043092),(457,70727916529743920173424672),(458,136351858475176),(462,1581142),(463,3514711),(464,14351886681205740027914),(465,1032515441575152628214060523546),(467,1630361895557537869),(468,1504253408134668358),(469,1085492866535792815),(470,74960522106096258035064984),(471,1094503917570711699),(472,9150675031733708955702),(473,126941195970631135958482956),(474,129204361732241),(475,837758051913515024),(476,1026926830530420896),(477,9335174031210683383981),(478,279805582297415733729571758112),(480,9150666051479267565737),(481,100617059377302),(482,864776900562919448),(488,284755528844462396549617623062),(492,1121502422705234089),(493,37783101309053563100954672),(494,8634112156672665083962),(495,8634112154473641828406),(499,199018785882147),(501,8412539552562175885462),(504,963152110539021030930667094022),(505,9150666051479267565703),(506,824244503850336284),(508,127243722573444371188432916),(510,1099011915513651410),(511,1523798),(512,626472924476817991812691542200),(514,105564794454040),(515,139100771664029),(517,14295900304),(518,2373205349243847972272472986828806),(520,9187523493234663153830),(521,1049439330035351702),(525,123314123386405015691821122),(530,1058448728716075162),(531,819750794995089425),(532,1080994218401956011),(534,1040455771086053542),(535,9335169496821240537242),(538,16644776088),(539,129758144512204),(540,1094477526137757831),(551,12987070831177098764368),(552,783679666912608273),(553,1134986279256858705),(555,873798944500670602),(556,9335147005211651268781),(557,309521583664748076135027572765),(558,1540364119575298115),(560,12987016787981636993041),(562,106115422855313),(564,2332717292596215012942302222221337),(568,126456723587174),(571,1139516821147582632),(572,194621209395299),(573,7084391993653261983878),(576,16242229475),(577,16242262243),(580,125356339462312),(591,702640713217318928),(594,76473708765688922161774764),(601,101716571013289),(606,13282196222757367775272),(607,13282196226605859799080),(614,6862873421734660751393),(616,869290946961080477),(617,1117024664621220008),(624,29319845722928921511723030),(629,8929264559408224190609),(634,1080992561818869856),(641,100949254004974105169363023),(642,100949475365906288218857546),(648,1058458625931321514),(649,9335174030110903369933),(651,1572911),(652,9335174031210683146397),(653,12987016787981637378080),(654,14027415690),(657,1116994972370542650),(658,129205167079563),(659,284758551638698843234070356047),(662,132503433502889),(663,139104932995265),(664,837755300987248698),(667,1040432681274720431),(672,8523422683936205406358),(681,1035927981598785670),(682,1040456873416163496),(689,136351924822074),(692,13724918087124272185396),(693,921139219441970303187357958226),(695,9187523500382562484376),(696,8671010152272834715817),(699,136355885498580),(700,1338782651207984607975840436797446),(703,1058470169796796554),(710,100067102228534),(711,2170472872558667260139255592779855),(712,16711983256),(724,1139547611231748280),(725,76171219020335034714685615),(730,76473561164692741804105885),(731,14351864145614343323654),(732,133052451061874),(733,14499438098204019736582),(734,163425615864559321056148537350),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(740,3481969),(741,309521584070549424160954171448),(742,3547457),(743,37782916774058281973399612),(745,3350799),(746,9298280542513239957673),(747,284755528881373903497283764246),(749,3547417),(750,145656971797817566969107077688709546737681),(752,3547421),(753,14499591230488700059682),(757,29319808829438021958082586),(760,1121521114201645228),(761,117270416639030957860732957),(762,163425616307353245215308726278),(763,100066296791064),(765,1026923531123122344),(766,1080966727188471920),(767,14499591248083033849922),(770,37782916796574629366071325),(771,94569275523096),(772,128452353245149422426865676),(773,80273610948675),(774,3449209),(775,128654404550762),(776,2028448957264014187361744988487686),(777,126034501605920164077453324),(778,80273610948709),(780,1589839395187032124),(781,9335079425928473149594),(782,1035908187906162790),(783,1089951383434608754),(785,12886327382),(787,1116995522328051832),(788,1053922586415644778),(789,131954281660528),(791,1139539910891774106),(792,3481935),(795,3514715),(801,599219199672938188867442761760),(802,3416411),(805,133602676686913),(807,15705358563),(813,9334921798841869369497),(815,846779546028318867),(816,1139536063003844765),(820,6973711533059362496566),(824,8929264565456276480169),(825,139100771729565),(826,129205234262155),(827,37783211944481459865616416),(828,32342381650910976496189482),(833,1053944579131490442),(834,264950301641537240492568870991),(838,103372086837106047573483566),(839,12483674158),(841,1860111448459337810),(843,3449203),(848,8929066404873044705419),(850,14564253830),(851,12483739822),(855,72846193171336169176514726),(857,1026917483809177768),(858,12483739695),(862,2028466290842674116885172300431366),(866,105565331488936),(878,284755528844466903997535723542),(886,684627416971264024),(906,9335151511563212128460),(923,1139516821147631786),(925,2028466291749516060052333485178886),(929,124806851911818),(933,76473745663680668939722921),(934,262474119589653374185372729350),(936,80273610948686),(942,80273610948704),(949,106115489988753),(950,76171514199740671709274281),(951,7084391982655930638369),(952,129205167055017),(953,133603012305043),(974,58639802162356030840946826),(981,102814740168732),(1025,12886392922),(1026,1139540462862344379),(1036,111829881547431942942285874),(1038,1139539913509134509),(1039,581900129672843494267743715462),(1069,9664462895),(1077,83572547919905),(1105,13356235439114648641610),(1107,3383655),(1108,837770698042949747),(1110,16980418716),(1111,8965959894120512241802),(1116,36574286124865180886564896),(1117,9150666051479267565734),(1118,127008761127081),(1121,12282380441),(1122,3481959),(1123,14564303000),(1124,100617260703894),(1125,1026923531794243750),(1126,37782916796574629366046745),(1127,842273747377643670),(1128,129205167055014),(1129,136352328261805),(1130,1080949679992873053),(1131,106115490054297),(1132,1121523315976298665),(1133,12886425774),(1134,12483739713),(1135,12483674177),(1137,8965991420966902775942),(1138,1058470169796780186),(1141,132506923163821),(1142,139104596893867),(1145,1139547611231568050),(1146,842270998598467723),(1147,105565331259408),(1148,80273610948694),(1149,1121528813870096557),(1150,3514721),(1151,3383643),(1152,1026926829657981067),(1153,125356205236392),(1154,837749804301860922),(1155,9298028310144627245212),(1158,12886327392),(1159,3449175),(1160,3383639),(1161,102816082665626),(1162,10201538649),(1163,26599578134329822517215302),(1165,100067236249654),(1166,1139516820342284448),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,3416445),(1171,129204428857517),(1172,127005405601961),(1173,783706608773414958),(1174,105565331357724),(1175,29319845718421472788291606),(1179,309519165923766794971811274812),(1180,16980418748),(1182,1026942225639629000),(1183,309519165923766788373600247825),(1184,1139547611231617208),(1188,1139516821147631770),(1191,102814740168794),(1192,12886393006),(1193,1544788004676763728),(1195,12886392928),(1196,1085473625686343855),(1197,1026942225236975816),(1198,1139547611231699122),(1199,1094504467595583658),(1200,127005875372207),(1201,3383631),(1202,34156139369251542462447686),(1203,2842967),(1204,34760011924706101771681818),(1205,9298280537558256320614),(1207,2941271),(1210,824254399454986286),(1211,1139543209829310624),(1212,106114684625049),(1213,127005875364010),(1215,15503745190),(1219,9335169526511208620205),(1220,869291496448516256),(1222,16711983288),(1223,12987016787981905813536),(1224,102816686727315),(1225,13208332681419566997542),(1226,132505715417264),(1229,3383659),(1230,9664380975),(1232,9335174003719671251113),(1233,3383667),(1234,132506721845357),(1237,3122240455364105195389349438561857214248787978),(1238,703177750965524787600633831443),(1239,13872496542212319518776),(1240,13872496542762679066649),(1241,3416435),(1243,284758551601733291994249576486),(1244,136905573081177),(1245,129206173704365),(1246,13651153631026661179442),(1247,1139544860908806301),(1248,129207784136843),(1249,693273020434118520415205924886),(1251,75264044855599774532206752),(1252,1139543212648317098),(1253,129205167063215),(1254,139100838338653),(1255,3481963),(1257,11745444009),(1259,96218610188433),(1260,132505110683753),(1263,1139544860908855483),(1264,6862891440529069260833),(1265,14020088508102268911676),(1266,29319845722928921377816598),(1268,13577366650333239574576),(1269,102266796605608),(1270,96768768565387),(1271,702645110793838625),(1272,1121523314097250473),(1274,12618009843415447429145),(1275,76473745663680668939780273),(1276,8929061902373466005673),(1278,1121502421832769696),(1279,131947905630289),(1280,13872496542762007986201),(1281,133605831155925),(1282,16617195862012337906097615151594356742),(1284,129204361674891),(1285,14832705692),(1286,8486326530506415587462),(1287,284758853980834210783664201807),(1288,12765628834750780792858),(1289,8412562077157583814810),(1290,9150454358654328242328),(1291,1094477526070509718),(1292,1094477526070542490),(1293,869297544030929050),(1294,139104060383445),(1296,1099011914909311159),(1297,7121280979301102354490),(1299,2535581007851665260734022372622370),(1300,1094498968359362743),(1301,693282995252667918627511648273),(1303,127007620407462),(1304,9335174031757284933784),(1305,100063276326966),(1306,6899875013320399708310),(1308,13356005721448725102666),(1309,1121528813870252208),(1310,29319698144468883111936022),(1311,1026921332167008428),(1314,15771992232),(1316,29319845736440270149648410),(1317,35063091961364546388115530),(1318,1121528812863496361),(1319,13577366650333239771216),(1321,127558852591715),(1322,5132066196407620016681475903127746),(1323,132502896590993),(1325,75264044855604722401665196),(1326,29319698112943136233275424),(1327,8633895931661332865078),(1329,129204495949899),(1331,12618036865563303231567),(1333,34156139337730741036646417),(1336,131952939434096),(1337,8633859902864313901102),(1338,132506990485680),(1339,9298023807094353002650),(1340,9298244509318241558704),(1341,130304678666394),(1342,1932097572630626384),(1343,133053122084978),(1344,1094504467595583692),(1345,1139516821147566234),(1346,8929066404872709161106),(1347,76473450479740094625972418),(1348,1612413472376414278),(1349,2028466291749516073564784185065478),(1352,133053390676117),(1353,1094477526137757862),(1358,9298280541963685331113),(1361,9187505488733100589209),(1362,1121502421899804825),(1364,1089974476467519658),(1365,623992811276126011666770133146),(1366,1058449279075868826),(1367,842273746773524627),(1368,3579060206902842753046),(1369,1121523315305275561),(1371,6715398552734161813527),(1372,133605965004968),(1373,12215238816),(1376,10738647067),(1377,103367400792108542938767439),(1378,73450914551760238665105602),(1379,309519165923820841466545766479),(1382,101167352037529),(1383,1094478076094898330),(1384,111225787599529900205940815),(1388,12215238809),(1390,132502896558225),(1392,12987016787981905403921),(1401,106115489988765),(1403,1085497268072095913),(1406,1630397080533745738),(1407,34156139369260888915304480),(1409,16617195862012035674647215643683856390),(1410,3039575),(1411,693273019548548698589418889223),(1412,1121523315305160857),(1415,34155991763778151360233489),(1416,12618090910408166268950),(1417,12618090910408166268998),(1418,34760011924705551143452694),(1425,29319845736440270149992480),(1427,102266125484090),(1430,7121280982050015666348),(1432,869296994879152303),(1434,106115221553297),(1436,1040428282691272873),(1437,139104060145757),(1438,103366643761299),(1446,6899906535768877908119),(1447,873796744135131270),(1448,8966135548799832473746),(1449,284755528844466903997535723546),(1450,1040432681274695830),(1452,72844311567401956903420048),(1453,1040450824424702118),(1454,1139544860371943580),(1459,32342566145363964701524006),(1460,100615448510550),(1461,873799495061913738),(1463,1139547611231699156),(1464,13577312602188029493265),(1470,129204428857483),(1472,837769596048064646),(1473,12483739738),(1475,102815075868819),(1477,9335142475223409205418),(1479,103915661418669),(1482,972865490711134356),(1486,9298244509318241452204),(1487,1094503917571063974),(1489,12416573609),(1491,34760233285634986286137366),(1494,74959009283906837427200087),(1495,132502896615590),(1499,1925349),(1501,15637799081),(1502,864793394580619410),(1506,1094503917638443174),(1509,12886425782),(1512,1139539913509036205),(1515,1139543212648366256),(1519,12322906976431257542726),(1521,8412566580756741333139),(1522,128655746842730),(1527,105564794618024),(1528,1589834447854387250),(1529,16644243545),(1530,12215238746),(1531,12215238752),(1532,138548934877277),(1539,131953610571888),(1545,1085495065357705389),(1550,1139516820946280621),(1559,127555698098265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c27688a71511 0x1f3c328838f1412 0xf542ee846b14ba 0x5840af86cb03e2) (w 0x1ef43a081230292 0x19a052c3ff06d2 0x2fc06a820303e2 0x1f1c22480a5028e)) (q (w 0x10401583ff06d2 0x24c00c87cd11ba 0x3d2015c005005e 0x2417382230526) (w 0x19e08d804183c6 0x187c025c4210095 0x1d74054844902b6 0x7445b481730c16))) (q (q (w 0x6406c80db0e86 0x174c03c40a58126 0xf54022801f0836 0x2c5409a86790796) (w 0x18a41cb84750d0a 0x24c1b4860b0c2a 0x1644168407987da 0x16c1e180b11196)) (q (w 0x31e005800f0346 0x1e2067c0f5155d 0x23e430f875d0892 0x12042bf80c7019e) (w 0xbc03380a5017a 0x46c09180050a2e 0x274c33440798056 0x17745f281e5155a)))) (q (q (q (w 0x5844ab88f70892 0xe439e879f0292 0xbc18a80930032 0x586015811b0246) (w 0x29406380cf0c39 0xac0338123005e 0xae0b08079000a 0xc92033c4211645)) (q (w 0x26b40bc81b3045e 0x178446286970222 0x19243238a570b9a 0x17f40e981f70c9a) (w 0x24dc33c843b0b9e 0x534179844d062a 0x24c1cb8475005e 0xa740d1847a80f3))) (q (q (w 0x187c1f68078814b 0x18542bf80a90c52 0x1d0c5b481d102e6 0x36c06c80050c3a) (w 0x97410d82e680f3 0x36c00a81e3023e 0x5403c83f4802b 0x10ea00ac02b0b3a)) (q (w 0xfb41cb86990c6e 0x23e430f86291032 0x1e613082670c3a 0x2f4240857f14ee) (w 0x1e405240cf8126 0x11ec0c18a170afe 0x1404980cf023a 0x113400a859d0056))))) (q (q (q (q (w 0x10203cc015018e 0x92409a40cf823e 0x1e7403487290162 0x1ccc2bf872f072e) (w 0x1c8406780bd0902 0x1cb42ce872506d2 0x158404e41118126 0x105c2a18549008a)) (q (w 0x273c4878697021a 0x11d422086490c8e 0x1ccc39783ed072e 0x740d18a170422) (w 0xda408881070f56 0x1cb4389871f0e4a 0x6400a80cf00f2 0x1401783150126))) (q (q (w 0x10e02180158056 0x90447b893f0f65 0x2ae447180f1041e 0x1674049891314ee) (w 0xc543d6892d0f42 0x244c55587b1005e 0x1e601783150b3a 0x149c2ac89b90761)) (q (w 0x3ec4ab8a4b1646 0x1ed400287af1466 0x24c1cb802f062a 0x12042bf87b107be) (w 0x1402180790f6a 0xe40a4802f062a 0xac00a892d089a 0x5401c81430452)))) (q (q (q (w 0x14b415d8190802b 0x10e00c87cb11ba 0x126c2d383c913b1 0x18c446286b10a06) (w 0x24c1b4864911fe 0x1f4c135855680f3 0x1e421d83e307da 0x64c0d1890507fe)) (q (w 0xe5c00c87cd0d06 0x10c26a864f0126 0x6429888dd0087 0xac2ce801505d6) (w 0x1f1a03cc005005e 0x27635d88fd131e 0x24c03c87d113c6 0x5417580190a62))) (q (q (w 0x524017802b0b3a 0x6404e809280f3 0x159c0c3409d8292 0x3c625784b103c2) (w 0x12b4258827d0569 0x8cc5b880df064a 0xc5404986cb02e2 0x643e48741005e)) (q (w 0xa2c59341118292 0x17240888161876a 0x263c32e86570b9a 0x169c2d284ff0f8e) (w 0x143e68093013a 0x1674175853111ba 0x1f3c0a4802f0056 0x27600c801500f2)))))) (q (q (q (q (q (w 0x4c2088c01902c1 0x1efc3e5829b032e 0x5c406a80b10032 0xac01788dd0222) (w 0x2743e880790f9e 0x2ae203cc019002a 0x643e588eb0a5a 0x1f3a04ec02f11ba)) (q (w 0x1f4c175809d0086 0x11ac32889111586 0xffc015853113c2 0x7c404980050f9a) (w 0x5446e859d0032 0x76c5934043805e 0xe3c1e184e9013b 0x1f4427885050f9e))) (q (q (w 0x1c6c30284ef0086 0x105405f896305d6 0x278423586511222 0xffc1b4802b0a62) (w 0x7c404980050f9a 0x5446e859d0032 0x38420b4043805e 0x191c2f0890f025a)) (q (w 0xfb44b4843d0c9a 0x5402187c681c3 0x5541c940438032 0x1f1c11c820b09d2) (w 0x51c0ec89ed00aa 0x16c0cb81a3164e 0x1c6c3df87730536 0x237406a80b10032)))) (q (q (q (w 0x2e5454888c28223 0x3541ff89690832 0x44456080190fa6 0xffc1b4804301aa) (w 0x1f3446e853100f2 0x24c00c802b002a 0x9c00ac005005e 0x193c0f484568057)) (q (w 0x1e540298a19017a 0x236c28b878112a2 0x1e64918ac28087 0x188c486820d08d6) (w 0x143c780930086 0xac377814d089a 0x5428b8717005e 0x1e1433389928223))) (q (q (w 0x285c23983a30326 0x24c3ca80530c96 0xbb438b80050f1e 0x47c4ba8107005e) (w 0x25442ce88db0222 0x382029c517002a 0x14c3c2809306d2 0x1bbc0a68111020e)) (q (w 0x1c5c176844d0056 0x145c3c7802f0b3a 0x2432015c015000a 0x452029c0150892) (w 0x1bbc029890d02b6 0x48c08d80270086 0x1400a88db0056 0xdda002c02f0a2e))))) (q (q (q (q (w 0x2aec049816900e6 0x182200ac0050036 0x28ac4d5805f09ee 0xae15485870aca) (w 0x1e42029c39d0009 0x182427784f71502 0x43c39d83a500c2 0x1e543c78a8b00fe)) (q (w 0x27d4234836906c6 0x1c5c02982b9028a 0x1de43c587390dde 0x194432b8911002a) (w 0x1a41bb83d508da 0x5240b1816917ee 0x24c2ce8ad91576 0x257a00ac0050036))) (q (q (w 0x13bc0cd808d013a 0x15641b085a1173e 0x244449283fd028a 0x1384328865307c6) (w 0x53c21080c908d6 0x5a029c47d0032 0x11f45a8801106fa 0xdec0a34017976e)) (q (w 0x2704090405f81a6 0x202046c47d075e 0x5c04681471202 0x59c02f82ab0336) (w 0x11f400d80190de6 0x82401c4017976e 0x1e6c029801680bf 0x1400d801900be)))) (q (q (q (w 0x5e0918449002a 0x53c21080c909c1 0x2c40b3890680a7 0x1f4c1f680530de6) (w 0x6c2ce80190f36 0x2360918449000a 0x4a204ec01b00bd 0x4fc17240d38656)) (q (w 0x7942b88bb701a6 0x6c00b808d0072 0x272a00bc015000a 0x6400b87cd0312) (w 0x6c07d8015000a 0x17c3964017800a 0x17e00d803902c6 0xa0c5888b051379))) (q (q (w 0x29f2046c3ed050e 0x172c35186ab004a 0x158c2ad808d0b0e 0x1d0407d84490faa) (w 0x64002801b0f36 0x2362688b26804b 0x643e980250baa 0x16740028163002a)) (q (w 0x58c46c808c81c3 0x2c9c1ae83c0811b 0x11f4046816309a2 0x17c38d87cd01c2) (w 0x5426a80050032 0x113c35e4017802e 0x258c32286510876 0x113a02fc4490c5a))))))) (q (q (q (q (q (q (w 0xe4435e841b00f2 0x24c1b4805f078e 0x254c561405f87da 0x1bc2e1805f083a) (w 0x112404983d500e2 0x90c0b489c680bf 0x154c0ed805f0d96 0x125400a84d5004a)) (q (w 0x1ef43e48741002e 0x6c07d80190f96 0x9604c800b000a 0x5a41108989035d) (w 0x1e6005801b0486 0x1bcc0f880c913c9 0x11c331408d8032 0x2794328847912c6))) (q (q (w 0x24c1b484670356 0x158c0f58aa4808f 0x2340b3804701c3 0x9403c86cb07aa) (w 0x112400a84d50132 0x1f2c3de8741092a 0x3ec1b480190f36 0x24c00b80050036)) (q (w 0x59c3e580e0804b 0x32c02f804680f3 0xf54046807913ca 0x1f243a0844909aa) (w 0xda400c879b0f7a 0x6c049801701f6 0x2c9a00bc015000a 0x2df41108b810332)))) (q (q (q (w 0x5c3658243076a 0x1400d8019004a 0x7ac4e54017802a 0x1400b8025976e) (w 0x943e34017802a 0x5c00c8005002a 0x1c6c1ea8278802f 0x1f34579876b0b1e)) (q (w 0x2b1c3e884c1171e 0x5c3e780930956 0xb144f5823701f6 0x112400280150036) (w 0x6405887c703e2 0x11e11b8c12804b 0x1f344cd8a531471 0x119c2c783610ca2))) (q (q (w 0x11c3e883d313ca 0x1f1c22481f1004a 0x3ec37989eb0192 0x1e6c00a82c50162) (w 0x5c3e783970036 0x9600280930032 0xba43e3861915c1 0x14c459a832f04f2)) (q (w 0x24c18282370e36 0x13c40128005002a 0x11e00c80170f9e 0x8f41ec80830669) (w 0x11e023801b13d6 0x9400a80050b3a 0x91453c895880bf 0x642ce805f0fa2))))) (q (q (q (q (w 0x940028017002a 0x6c26080ac80bf 0x1e402387d080f3 0x142ce802500be) (w 0x6400b87bf002a 0x1c6c0688604804b 0x58c0b382e90f8e 0x6419a832f0292)) (q (w 0x13c40128005008f 0x17e00c80170f9e 0x17c11e8237164d 0x17e00c8015000a) (w 0x1e615484ab0211 0x13bc3e386f30a6a 0x2cd402381670d96 0x17c3e88245066a))) (q (q (w 0x1400d879b002a 0x11e00c80250faa 0x2c400a8ba3059d 0x11c01280050036) (w 0x10ec04f843e804b 0x1c403788ff0bea 0x27a418581f50d0e 0x1b64400839707b6)) (q (w 0x84c00c886109ea 0x58c0348017002a 0x24c0b4852100b2 0x167400d80250072) (w 0x2dc3084047800a 0x3b4077806f0182 0x121c00080350976 0x8f411b860e80bf)))) (q (q (q (w 0x17244f48015002e 0x1a4023846d0cae 0x164112814902c6 0x9401c81690a42) (w 0x1be002859d0036 0x16f40dc82f506b5 0x169c0108045013e 0xf9c19f84dd0a52)) (q (w 0x24945ef8a110876 0x258c47f899b0b92 0x6432886570ca6 0x1a400b80150426) (w 0x5a4290805902c6 0x167400d80250072 0x24c1cb8487000a 0x273c451408d89e2))) (q (q (w 0x13c41cb806f002a 0xcc07340998126 0x49c2f985b7018a 0x10ec2d3809f021e) (w 0x176432486b91422 0x200402382310132 0x1b6439487a90eb6 0xe5c278808d131e)) (q (w 0x5c04984870392 0x1a40b381690292 0x6c012803902c6 0x17d2019c0050b3a) (w 0x13740108045013e 0x266c1168a110876 0xce436c804711fe 0x293c4b2813d0d0e)))))) (q (q (q (q (q (w 0x84c00c839709e2 0x58c0348149002a 0x24c0b4852100b2 0x167400d80250072) (w 0x5c0e480ad800a 0x6c012803902ce 0x3cc2d340d1800a 0xa7c27880990d72)) (q (w 0x5c06880330392 0xe40b1806902ce 0x142ce801b004a 0x234056403380de) (w 0x5c380870908da 0x58c03481670292 0xe40b4852100b2 0x142ce801b004a))) (q (q (w 0x16dc0628b0681a3 0x43c09385f3018b 0x10ec2d381b9013e 0x1d6c40080471422) (w 0x1ae436c87290f52 0x2644c785d90c92 0x24c1cb84f1011a 0x58c03481690292)) (q (w 0x167400d80250072 0x121c0688033000a 0x27c08783a0808f 0x24c03f8a5d1646) (w 0x15a403883f0811b 0x121c1fb81e1096e 0x49c06240998d3e 0xe6404c85eb0216)))) (q (q (q (w 0x16fc2e2808d0722 0x168417b82f50372 0x1640a4860514d6 0x34401980930a42) (w 0x202c3b387b1090e 0x194c492865d0bb6 0x5a436f872f15c2 0x1a400b804710c2)) (q (w 0x6c012803902c6 0x12f2046c0050b3a 0x3bc078856506f2 0x17cc15080b50cee) (w 0x17042e1866f0b7e 0x26624385bb0b6e 0x3a41f48379144d 0x2cc060843d05ea))) (q (q (w 0xcc0a4810b135a 0x202c3b387b101a2 0x23fc32e85e10bb6 0x1b7c3978ae10ca2) (w 0x5c023886102d2 0x9401c816300d2 0x234002859d0036 0xe64087807e813f)) (q (w 0x27c04c40c58126 0x202c3b387b10066 0x1c427e84ff0bb6 0x1a4570865d011a) (w 0x218406280d10dbe 0x5c0b180470e5e 0x24c0b4852100b2 0x9401c81490b3a))))) (q (q (q (q (w 0x17a04cc0050036 0x23427e8099054e 0x1b7c570865d0bb6 0x1d9c405872f10c2) (w 0x52400b80470f62 0x24c0b4816300d2 0x167400d80250072 0x11e0688033000a)) (q (w 0x16fc2f980b50109 0x44d580c10b6e 0x26b403885b68003 0xa842df832f05d2) (w 0x176c2f08001053e 0x197427f84fd0462 0x2b8457f80c5055a 0x21bc39788610dbe))) (q (q (w 0x2b43d887671016 0x1bc0688033008e 0x5c049852100b2 0x58c03481690292) (w 0x167400d80250072 0x2a740694001800a 0xa7c1548959111e 0x3ea019c24510e2)) (q (w 0xcc4d580478192 0x5a443786df1116 0x64202fc01b0072 0x75c5ce806f9776) (w 0x1674122806d043e 0x9400b8015000a 0x11c15089c280db 0x17cc46684f90b7e)))) (q (q (q (w 0x42c2db806d10e6 0x17c5ef8a110042 0x5c00a8093018a 0x42ce816300d2) (w 0x23fc4b1865d0bb6 0xe40a481530ca2 0x17e002801b004a 0x5c04982150dbd)) (q (w 0x6c012803902d2 0x1b43d94085800a 0x2141ea800100be 0x17e002801b0126) (w 0x1b600d842101f5 0x16dc2df85f3025d 0x182408580210a02 0xe44030807f14ba))) (q (q (w 0x195c062805f0692 0x524236865d0bc2 0x24c04283d500da 0x6c01c816300d2) (w 0x17e2ce8005004a 0x5dc0bd810d0ecd 0xce45ef880a80ff 0x266c03f805f011b)) (q (w 0xf54236865112c6 0x52400b8093010a 0x9401c816300d2 0x17e002859d0036) (w 0x1c7c36085dd0e5d 0xa9c07640998e26 0x42c0038259008e 0x24c5ef8a110042)))))))) (q (q (q (q (q (q (q (w 0x63c4474007830a 0x222c01982450212 0xc8400387b110e2 0x31401a81b10426) (w 0x176c00c81690132 0x194447f89630cba 0x1a404983d508da 0x6c01c814902c6)) (q (w 0x1b43288963011a 0x21402f83d508da 0x5404980190132 0x1a40b48149002e) (w 0x6c012803902c6 0x8600080050b3a 0x21745dd82450d65 0x5c12285ab02d6))) (q (q (w 0x1674012802110c6 0x8600280150002 0x1c3c14f891508b5 0x2eec069818f12b2) (w 0x91410f81d7173a 0x1c04382870b0dd2 0x52400b80150042 0x9401c816702c6)) (q (w 0x4002859d0036 0x15641c2808e8043 0xd9c2d083e1059e 0x2e7427783bf0316) (w 0x6c2ce85350a76 0x12fc01a80068067 0x16ec023866f0056 0x1b4038810b06ea)))) (q (q (q (w 0x1c2c1cb82d317be 0xc84407888b0f66 0x40b380150426 0x195c0628021090e) (w 0x23fc4b1865d0bb6 0x266c03f86550c1a 0x2141ea846d0ca2 0x1a400c81690132)) (q (w 0xe40a4859d02c6 0x5c002801b004a 0x91401940078126 0x11b43298925000e) (w 0x6404c808507aa 0x52400b80150126 0x58c034816702d2 0x167400d80250072))) (q (q (w 0x1e01084ab000a 0x1c43182450b55 0x9400080210956 0x16740028015002e) (w 0x1e1688298800b 0x97200ac1e50255 0x36c0634017902a 0x5c015c0090043)) (q (w 0x5e3f783150f6a 0x33c07a8aaf0c3d 0xabc211830e8067 0x226c0008854806b) (w 0x65c22b829c8003 0xc543ca87b503c6 0xbf402887ef0a2e 0xb8c17382010002))))) (q (q (q (q (w 0x643e9881510f2 0x145c00b879480bf 0x1e52034c0190fa6 0x6c3da8003063a) (w 0x148443c82d900d2 0xe02f80190fa6 0x35444c80350e19 0x12cc0198057017e)) (q (w 0x234415288850056 0x1e543da81971086 0x1fbc28b85b9062a 0xc1728a830602) (w 0x600080190fa6 0xb6c16f801b1551 0xe00080190fa6 0x1e543da80210c3d))) (q (q (w 0x1fbc28b8315023e 0x643e980ab0006 0x36c05240038002 0x4743ca87b50c3e) (w 0x1fbc28b8315023e 0xc00080190fa6 0x226c0f287368043 0x21541698005111a)) (q (w 0x1e5443287330dc6 0x29fc18e816302d2 0xc010801b0f6a 0x643e98001020e) (w 0x272c169888c8003 0x1f4c432810710aa 0x1b8c0b187330032 0x1e541228a7f02d2)))) (q (q (q (w 0x224c00d87b5063a 0x1442a40038002 0x1f4c00189491136 0x115c1b240218032) (w 0x21e417182e7065a 0x1fbc18a87b5102a 0x145c3ca80190fa6 0x232c0fe40338042)) (q (w 0x47c08e861f0346 0xc543ca87b50066 0x21e401087ef0a2e 0x1aba010c0190fa6) (w 0xc543ca87b50346 0xb7c30f87ef0a2e 0x21e408f811d0006 0x444980190fa6))) (q (q (w 0xaf400b40038042 0x1f4c43c801b0756 0x224c00180210032 0x32418640038002) (w 0x210c5f98885002f 0x25642dc8a5b0432 0x52443c82d903ae 0x59c3868021048a)) (q (w 0x643e9886500fa 0x1ed418a87ef02d2 0x4449800314fe 0xc543f78245043e) (w 0x444980030f6a 0x145c00d87b48003 0x60008795063a 0xe1108add16b1)))))) (q (q (q (q (q (w 0x8603184c1064d 0x952019c0d516a9 0x240c4bd405f848a 0x1b600482aa80d3) (w 0x1c629b83ab12c1 0x1bfa03ec01b005d 0x2e7203fc711000a 0x6c1228a79075a)) (q (w 0x23600c8202810b 0x181a047c0d90bed 0x52401f80dd0516 0xfe0a4808f10d6) (w 0x51c08c81170dd9 0xc841e28149007e 0x51c08d808c807f 0x2361908149078a))) (q (q (w 0xfc04680db0bed 0xfe19084050292 0x194447f82a30dfd 0x52435f80010586) (w 0x24e4032408d820e 0x5ac10f822105fa 0x11da032c2fd065e 0x196032823d046e)) (q (w 0x23e1a3834305b9 0x2fd423683ed17e1 0x984232805917ee 0xbfc07d80011292) (w 0x24e41dc81490ab2 0x81440282fd0886 0x19400d8b8b11da 0x2fd4234808c8133)))) (q (q (q (w 0x2fdc0a48001180e 0x119402c80fb1236 0xb1c22182ff00ca 0x2640ff832f033a) (w 0x201417e89390772 0x23600d8b8b040a 0x23b40ff856d0759 0x285204cc2fd0036)) (q (w 0xbf400d8333036e 0x2ae0328026813f 0x26404f81411435 0xb32046c08d0156) (w 0x6c2b680b9015e 0x14bc04682fd1272 0x72c201859a8133 0x11dc5ae89a1038e))) (q (q (w 0x27e17e89390cc2 0x72c2048a0b0add 0x27c23b89a1038e 0x23417e89390cc2) (w 0x35c0728788813f 0x1c2a055c01b0f0e 0x602056c6bf14d6 0x6c55482e31272)) (q (w 0x1e22060c2fd0132 0x235423440c790b6 0xdda068c7b310a6 0x31c05680d114d6) (w 0x3ec0008c2f00b2 0x1434035813b0292 0xb7c00880a303da 0x89412780c104e2))))) (q (q (q (q (w 0xee44d081c70396 0x201427784771552 0x6c2978099013e 0x23403282fd1272) (w 0x1ae00d8a148023 0x1eca04cc01105fa 0x1eba04fc70b0192 0x2ada056c78f063a)) (q (w 0xddc1ea830d00e6 0x24c5fb80ad02d2 0x445f981490036 0x26400d806501f6) (w 0xda41ea8a3c815b 0x31e00d87a28183 0x1af405b855d07f1 0xdac1b180c3081e))) (q (q (w 0x19400d842681af 0x31e00d86c9018e 0x26606381690131 0xefc0e08a2f07c1) (w 0x9440ae8af7065e 0x5a404682fd08ee 0x127c23540c7815a 0x32415940dd88c2)) (q (w 0x37446a40e18e02 0xe7c47e80e108d6 0xb8c18e80aa81cf 0x3e2055c14905fa) (w 0x27e431809f11aa 0x1bac374810f0e99 0x29242a480cd0196 0xfb4588845d13ea)))) (q (q (q (w 0x45f980fb17ea 0x1bfc4d888568197 0x277c2ac854707da 0x194448880cb0886) (w 0x1354056849501ba 0xbf4032808d094a 0x5a407386990d56 0x2fcc000809f0132)) (q (w 0x3ec0a480c70022 0x2ac1308bf70036 0xbf449c80fb0cc2 0x404c801b00ca) (w 0x6fc0e58bc48133 0x27e23e88bd050a 0xa140f681bf00d9 0x1940a088bd1506))) (q (q (w 0x9ec05c854b011a 0xbf404c8477013e 0x31c056808d00ca 0x1b4008806a80db) (w 0x196c46b406b85fa 0x1ae17e808d00d6 0x1b62d483130561 0x2046c3411011)) (q (w 0x11a442c409991e6 0x2bc4fb409f90d2 0xfe01f86f48157 0x2e0c012c0250fad) (w 0x2e600d80ad8032 0x32e11f82390321 0x2066c53f04e5 0x14fc2bb40dd88fa))))))) (q (q (q (q (q (q (w 0x3a629f848281cf 0x2077c54b0001 0x15b400040f18a9a 0x3e6134800081e7) (w 0x1202084c26b0001 0x28a4000410b8a7e 0x44650b8000821f 0x208bc7730001)) (q (w 0x280c00040238046 0x49e29f86a08243 0x2094c95d0001 0x2884000412b8872) (w 0x4be5498000825b 0x1752098c53f0339 0x16a4000413b8a7e 0x4fe4a08000827b))) (q (q (w 0x2057c0af0001 0x14fc3464145915e 0x54e29f8aa8829f 0x1172099c53f0265) (w 0x1d4000415d8a7e 0x4e609c800080eb 0x27e20b0c53f0ce1 0x1464000416b8a7e)) (q (w 0x5e622c800082ef 0x20bdc74b0001 0x2dbc00041819432 0x61e1a28000830b) (w 0x190a0c4c53f09d5 0x2b3c00041998a7e 0x6ae11a8000833b 0x2a1205ec0bd0001)))) (q (q (q (w 0x14fc5c541af8a7e 0xee01d80008363 0x20d9c3710001 0x5bc00041b78776) (w 0xb6016800082df 0x20dcc4010001 0x2b140004087810e 0x78629f82a4837f)) (q (w 0x20f1c53f05a9 0x14fc07040a98152 0x1b6036800081c3 0xf2000c0ab0001) (w 0x3fc08081c302ca 0xa3405380a30016 0x2c051838c8017 0x2e1608599019a))) (q (q (w 0xf643480051091 0x28e40180050209 0x1ee2053c315005d 0x2242055c7a7000a) (w 0x1b12066c851000a 0x75c03282210482 0x2d9a032c0190f36 0xe241ef87af06d2)) (q (w 0x1ec41cb80650326 0x1e6c0f280fb0286 0x74c00c80930652 0x1e64002878680cb) (w 0x6401287c481ff 0x94c4918b12804b 0x2972080c44b083e 0x1f1c1cb810587a6))))) (q (q (q (q (w 0x6404987cf0fa2 0x112c52f8b228387 0x244c0c887a90ee2 0x25443d383ed0282) (w 0x10643d680fb00d6 0x1e6c19481490126 0x79e05587190032 0x7b62c681d70361)) (q (w 0xca20fac19b13ad 0x9dc2bc41f78292 0x5606e801483fb 0x25dc04a8167059d) (w 0x1c6c0aa87c6812b 0x14bc04a41558f76 0x1f3204ac18b0502 0x2d6a0ffc01900d6))) (q (q (w 0x13343e3420186fe 0x40e0358102840b 0x79c194815f0869 0x1942148b3a8417) (w 0x46c203804b155a 0x4407d86f112a2 0x1e6c181820b1546 0x1cf400c80930156)) (q (w 0x1eb43d081f70f3e 0x1e9c3d481e70246 0xca40af84328023 0x441ac835303ce) (w 0x12e2558a4e8023 0x57e1ab848f04c9 0x1e6c37983ed00a5 0x2e0c38d87c702da)))) (q (q (q (w 0x6c07d806b0032 0x22ea0f3c16702c6 0x52c1c480e90006 0x59c0b180b90286) (w 0x63c056400383ce 0xc2c8813b03d6 0xe0f381670036 0x3fc09dc31d0155)) (q (w 0x6c0f380030297 0x6c01c80248007 0x2e8c593418f8006 0x6c0018abb123a) (w 0x79e0c7806b0032 0x79c48e8a230669 0x63c03580191576 0x1bca001c01b0006))) (q (q (w 0x134c046418f8162 0x640c7408d869a 0x2ce40f280e8831f 0x25ea0f3c1c7117a) (w 0x186a0f5c91f05be 0x79c202420b915a 0x77c28e81ee83cf 0x8447d80e90cea)) (q (w 0x44c4e5402180c6 0x181c03f840503c2 0x63c05881e70596 0x197c02d40638006) (w 0x29c20286f1065a 0x1fc18086f90e0a 0x181a0c7c00300c6 0x79e61781df898e)))))) (q (q (q (q (q (w 0x10120efc1df0b31 0x181c21982010336 0x7be0ef8a310ae6 0x19d40a98b3d0495) (w 0xd5413280e909c6 0x1ba2073c13101ce 0xb8c33981070bd6 0x150405386f08427)) (q (w 0x85638285d7017e 0x12ac2618aff0e15 0x110c2d8848901ce 0x84c09884ef042a) (w 0x1c1438081ef17e6 0x1bf437f83ed0df2 0xfc37d807f031e 0x26ba073c0630006))) (q (q (w 0x15043068a050456 0x2fc04d865506d6 0x29242358b230202 0xfc5f9870f0dba) (w 0xfb438186eb0e0a 0x26e380844b0dfa 0xbe432885590d25 0x77c263846b0b26)) (q (w 0x181c225809b03ce 0x1fc07383030dd2 0x1bfc37e83ed031e 0xc01f87010df6) (w 0x27c4362403f80c6 0x19444888b1306c2 0x2ec254409b88d6 0xd2c34e856b08e6)))) (q (q (q (w 0x78c1b0836313e2 0x24444d18b1302ba 0x112407d83ed0afa 0x225a073c447088a) (w 0xf24229896b04c6 0xc6c0fa80588263 0x166455182f90a26 0x5761e4898d004e)) (q (w 0x57426084c714e1 0x146c23780fd0262 0x26c22480e70ca2 0xcc07d8003092a) (w 0x28a04dc98d004e 0xc04d81d70362 0xc4ab80270066 0xc40180270066))) (q (q (w 0x7b204dc0270066 0x106458480a3014e 0x9c01980030136 0x23643b880e88137) (w 0x26c04940e7804e 0x3f608f81268137 0x49e00681a7175d 0x49c15580370175)) (q (w 0x9c10c80e902be 0x49e4758a44806f 0xde0138219006e 0xfcc0d388d101d1) (w 0x57646880268263 0x5740cd89130175 0x2edc2bf8183023a 0x244c0c8415d804e))))) (q (q (q (q (w 0x66c046817d023a 0x574074815f1176 0x125404d80370262 0xde013803301fa) (w 0x1dbc0d7891300a1 0x9c07e8b870eba 0xc0cd81a70292 0x146074815f004e)) (q (w 0x88411180e71205 0x3a40af80511176 0x14601b80270066 0x572046c02711a2) (w 0x3f4028808d034e 0xb92028c0270066 0x54408d81af17c6 0x3a40af85fb14ae))) (q (q (w 0xdc0288219024e 0xc01f80270066 0xcc5e5403780c6 0xdc0018063004e) (w 0x131c12f403781be 0x57a01fc4a31176 0x6ec1af4051891a 0x2f2a031c43103f6)) (q (w 0xdc00181710072 0x26e4b0820c811b 0x394033862f14e5 0x3fc3c3844b07da) (w 0x1a3c3c486ef0e2e 0x24c01b896117de 0x37e55980030a2e 0xfb432a80d700cd)))) (q (q (q (w 0x11bc1e8844b0202 0x1e5c3c387390f16 0xf543c486ef0e2e 0x24c01b89610f12) (w 0x1b1a033c0030a2e 0x145c06f806712c2 0xdc046809b02b2 0xc5c3c240678006)) (q (w 0x23403e806712c2 0x258422886c680cf 0xabc4e688b8811b 0x1e1c3cb81150606) (w 0x258446f840501fe 0xc03e8123006e 0xc01b8159011a 0x2344b08788811b))) (q (q (w 0x101c13f82fa811b 0x1e1c3c4868f022a 0x234559896101fe 0xdc0ac809b0a2e) (w 0x19e03381230006 0x2f2c01c8143070d 0x25440338003011b 0x162033c00300ce)) (q (w 0x4204dc3c91476 0x460338003014e 0x265451d840b00c5 0x67c31780ba80c7) (w 0x12ac17c84a701d2 0x2c4c0728b0f06c2 0x3fc3c386c70f26 0x2584113851711be))))))))) (q (q (q (q (q (q (q (q (w 0x4403e805100c6 0x56423786511222 0x10d404d84190006 0x1e12031c03700ce) (w 0x444b08063133a 0xc0088961121a 0x44c5b483ea8023 0x7844238a0903ca)) (q (w 0xffc3c281a5000a 0x4402880fb106a 0x1a2031c0030a2e 0x28244bf8b6b038e) (w 0x4402881e1034a 0x95c010842e80cf 0xf541e880bf024a 0x3fc3c386c701ca))) (q (q (w 0x83446f8405121a 0xdc0ac806704b6 0xbc28b80930022 0xfa031c0630006) (w 0x88c48980e900ca 0x5040a182090712 0x2f2c05188030652 0x44053806312a2)) (q (w 0x32c04640118006 0xfe00880510006 0xe7c47e846b01c1 0xc01f895080c7) (w 0xafc2f88554807f 0x6240c8406580a2 0x4402881a503ea 0x7cc08a4067807e)))) (q (q (q (w 0x1e4c17d879107a6 0x1ec0108a7b0c5e 0x3fc04988df0022 0x1e1c07287390efe) (w 0x56c10685170c46 0xdc0338405121a 0x46001803f00fa 0x15040cf827512e9)) (q (w 0x144008806500ae 0x3fc01f807d11be 0x4603380030a2e 0x13438b8137137d) (w 0x50c2eb86dd0886 0x863c380ff017e 0x15241b080770d31 0x232423984a704c2))) (q (q (w 0x2fbc0cf88bd039e 0x4421780210a82 0x3fc3c383ed01ca 0x1014486851702b6) (w 0x19c106862311be 0x14401b803f00fa 0xe5c3a840038006 0x4744a7808b0c52)) (q (w 0xf542374011820e 0x1b2c04987c7040a 0x9342d740218032 0x2134002887f115a) (w 0x642488493031a 0x32009c013006f 0xdc52a400d806e 0x13601b8a86807f))))) (q (q (q (q (w 0x256a028c0371279 0xdc3594065806e 0xa601b802880cf 0x284a034c0371195) (w 0xdc0c84077806e 0x1f601b8a5a80f7 0x2ea04dc037147d 0xdc35740bb806e)) (q (w 0x35e01b826e8197 0x6fa06fc0370371 0xdc06940e1806e 0x1c601b807081a7) (w 0xf201bc03700dd 0x1154029406f8206 0x1fe440d86f70e3e 0x1ac0b381631002))) (q (q (w 0xa040538039067a 0x6b405d838080a7 0x540f280af103a 0x14c3de401581ba) (w 0x33c3ce40538032 0x108437b80b101aa 0x1dfc00c87bd066e 0x1e7c00d87d9062e)) (q (w 0x75c03340e580a6 0x1b3c52b82470516 0x245c1e983d5101e 0xc5c3de877f01ca) (w 0xce43fc87f50032 0x6c3ec833d0676 0x14e029879f1002 0x412033c5fd0fa1)))) (q (q (q (w 0x244c03d40e586c2 0x2eec09e407b8ee2 0x28c06a812481cf 0x28a07ec027047a) (w 0x2b3207ec0fd12f2 0x39c07e4101832e 0x39e16480270202 0xafc0cf8411094d)) (q (w 0xd4421940fd898e 0x944526899504da 0x40e00d813a8203 0x40c00082850d69) (w 0x39c08082c50036 0x16b4271821c8207 0x4142836f0d1e 0x3cc03a80af0272))) (q (q (w 0x608082c50036 0xf644fe818b0105 0x40c073800101fe 0x40c00080ff0ee2) (w 0x6c0a5400181ce 0x50c51a82208107 0x94041823d13fa 0x231c1b787148107)) (q (w 0x4041816f01e6 0x607382c50202 0x1d603a83130279 0x1241f081f512a1) (w 0x8042198403007e 0x61c0b788c70002 0x1d40e082bf01e6 0x4840c2403f81ce)))))) (q (q (q (q (q (w 0x12401f864e8093 0x12cc4a8403f82de 0x28742718001057e 0x20e0b78049007e) (w 0x4e410e85170045 0xfec50e84e30106 0x5ec024800106aa 0x231c01f804d01c2)) (q (w 0x5bc079818701ce 0x25440508bca8047 0x10cc1c5813d057e 0x39c0b7803f0046) (w 0x405140238002 0x149432740018046 0x45c05480f9028a 0x415f8023004a))) (q (q (w 0x18aa000c00101fa 0x8e00c801b00ce 0x1ac44b800510a5 0x17a01fc0190fa2) (w 0x1e43ea40498162 0x13600c852f17ae 0x8842c7819b03fd 0x3ec0f889eb0f9e)) (q (w 0x2e0c0b68095009a 0x124379879b015a 0xcd43e383d502c6 0x641228b350d96) (w 0x2e8c4f5404d8126 0x1e6c04a804d00bf 0x136012801b0032 0x13403582450ed9)))) (q (q (q (w 0x272c5dd808480cf 0x1ac024824500ce 0x50403b4049809a 0x13401c804901a6) (w 0x31c0a540498036 0x1243538abb15b2 0x2cb419a40498036 0xc3a026cc1d0036)) (q (w 0x1bcc29182a90192 0x27ac0ff823d12f2 0x3ec3ea81330006 0x1e6c02487d10d4e) (w 0x19e00d801900d6 0x1643e38421002d 0x2cd40a480178de6 0x27ac03e821712f2))) (q (q (w 0x3ec02481ff124e 0x1ac35380190f36 0x2f4459640798036 0x19c001810b00f2) (w 0x19e00d806b0d4e 0x1e600d8b310d4d 0x5240b4801703fd 0x12410b88d912f2)) (q (w 0x1ac3cd86a701f6 0x66200bc01b0032 0x1b2c058814907ae 0xc1c16b8c1d123a) (w 0x3ec049801713d6 0x1e6c02487d10d4e 0x19c074801b0032 0x307200bc06b00f2))))) (q (q (q (q (w 0x19e00d818b072a 0x324187892903fd 0x25e437985230552 0x5c3ea806713d6) (w 0x1f4435380fb00f2 0x64035879b0092 0x59c02640178036 0x19e00d86a70162)) (q (w 0x128203cc0170171 0x27407480cd0096 0x2794427869106c2 0x344031809f061a) (w 0x2fe4064842107a2 0x52c055807f007a 0x5a40b3816300b2 0x5c03c80390292))) (q (q (w 0x5e024801b01f6 0x69c069839300ed 0x1b9c2798b02807b 0x2bfc3ba887d10b2) (w 0x66c01e404b95a2 0x1bc0b181690292 0xe40248017002a 0x324497403d8036)) (q (w 0x18e055807f17f2 0x58c0b384a706c2 0x3ec0b4805900d6 0x6c01c804900de) (w 0x12c01f403d807a 0xd8c1b584e10b92 0x18c21080c90cae 0x1fc5fc80cd01ee)))) (q (q (q (w 0x1bc01e84ab0156 0x59c0a48017002a 0x24c02c806b02c6 0x3ec01c81690092) (w 0x1442740158036 0x1ac04983690512 0x18c00a801b01f6 0x164035816302ce)) (q (w 0x3ec01c81690092 0xc2002c06f0036 0x24c1bb806b00e6 0x6c01c81690092) (w 0x7c43e34005800a 0x1400c81690042 0x8600280b8802b 0x13cc3e780dd086d))) (q (q (w 0xe94030861309de 0x7fc1b58a8b0e76 0x28f427080c51562 0x5b402386530182) (w 0x3ec00a81f11706 0x1b2c3e380590e36 0x24c0a4816902c6 0x1d043cd80490fa2)) (q (w 0x19c37980170f92 0x64002801b0042 0x13448e805e802b 0x143538021002a) (w 0x80c18c40058036 0x5600280190f8e 0x29740ed850f012d 0x80c1e981f10386))))))) (q (q (q (q (q (q (w 0x237c29087c50f8e 0xffc1b480b1005e 0x5e04980050032 0x5b43e781f10b1d) (w 0x643e288eb0f8e 0xbc46f83ff0126 0xf242c585b5000a 0x145453a85390a6a)) (q (w 0x237c00b87d10476 0x2c400287bf005e 0x21c14a40178032 0xbc46f81a50006) (w 0x1405380190f36 0xe2c02885108037 0x4fc47680df0c9e 0x3cc01d81ab027a))) (q (q (w 0x230c1b7836c8043 0x26dc18482610ab2 0x64c5e887cf07ba 0x84454810b07da) (w 0xbc46f80930f8a 0x29c3cd83ff0f7e 0x6400d87cd000a 0x2c9c00d87cd002e)) (q (w 0x2c416840178032 0x1f444c38bbc8043 0x2fc06c80d5002a 0x5c2b1802f11be) (w 0x1e6c1ff87cd004a 0x5600280a70032 0x64018c987164d 0x5c002802f11be)))) (q (q (q (w 0x230c0034039804a 0x144694007800a 0x5544dd81c2807b 0x16c08c805513da) (w 0x2c9c0038109007a 0xda400a81470072 0xbc46f80930f9a 0x158c3e283ff0f7e)) (q (w 0x29c3cd8025002e 0x237a003c019000a 0x2c9c002802f052a 0x237c00381a5010e) (w 0x29c00c879b005e 0xc8c1de4007800a 0xbc1e984ad0a56 0x299c31e85c9000a))) (q (q (w 0xc43e840158126 0xc1f687cd002a 0x1f543e38563000e 0xffc3e28025002e) (w 0x1401788df0032 0xf541db816c800f 0x19443e3846f08d6 0x5240498ac31222)) (q (w 0x1f1400c87cd000e 0x642b140158032 0x354005829a802f 0x1f1c0f888c30582) (w 0xffc00a8419002e 0x6400280a70f36 0x561608acc8017 0x3cc59388ed0445))))) (q (q (q (q (w 0x1401788df004a 0x9200bc0190016 0x16c59382bb0272 0x1e6c00587bf022e) (w 0xbc46f80a70032 0x282c0324031800a 0x193c04c8177036e 0x9459381290076)) (q (w 0x2c00b8031051a 0x6400280a70f36 0x860028020802f 0x70c10f8a630209) (w 0x2c9c4c381d90046 0xda4010811700b6 0xffc2b187c5004a 0x1efc01788df0126))) (q (q (w 0x2c3e680070292 0x1f1c00280a70f36 0x2c9a003c019002e 0x1e00380190036) (w 0xf5c1b08a3d0f8d 0xffc29184a702ae 0x72c05f86f30046 0x26c5aa803300e2)) (q (w 0x65c0c580931746 0x7d436580a70f36 0x1c002802f11be 0x1b4012400b8032) (w 0xafc0b58b6b1412 0x1e6c00381970f7e 0x1401788df014e 0xc3c01140178032)))) (q (q (q (w 0x14b418f83ff0a46 0x65c14d80bf01aa 0x237c053879b000e 0x643ea8005005e) (w 0x65c0e382208037 0x1e6c01788df000e 0x8600280a70032 0x129c00586a50b2d)) (q (w 0x36c0e281cb01de 0x2d5429b896102c2 0x643cd8007032e 0x1401788df014e) (w 0x1f3400b801a8017 0x2e00c80210016 0x9200bc0210035 0x5ac5b58a0900ea))) (q (q (w 0x1efc3e68017002a 0xbc46f8007032e 0x1405380190f36 0x3c421640158042) (w 0x8400a853702c2 0x237c00381970016 0xbc05380190f36 0x77405d4007800a)) (q (w 0x67c495811f169a 0x45c09582990a6e 0x145c00180f9025e 0xef2005c007000a) (w 0x524013890d041a 0x7a44e48023028e 0x1e1c1f689b70f22 0x24c28b878f0f0a)))))) (q (q (q (q (q (w 0x14003811f0216 0x240058a0d04c2 0x56002851701fe 0x19b41cf820d0829) (w 0x14943c88475093a 0x5405f80d50526 0x1e3c3c28369000e 0x24c00580050a2e)) (q (w 0x20743c840158326 0x3fc3c383ed136e 0xd3c14c802904c2 0x24c0c9801512ea) (w 0x145c3c78785000e 0x56005810b000a 0x1e1a00bc1e91391 0x1e6400b87911032))) (q (q (w 0x24444d986a303aa 0x108c01184150c72 0x9842028035055e 0xa5c3cb80bf01aa) (w 0x5402b829b16d6 0x1e04003802f0216 0x145c3c7878506d2 0x56049800b000a)) (q (w 0x4ac495811f0085 0x2c00380050a2e 0x1e1c4e7810c802f 0x5400b401b8c7a) (w 0x5406c82e0802b 0x1ffa00ac00b000e 0x3e431489b707da 0x2024047819304c2)))) (q (q (q (w 0xa6c14c800f0ff6 0x2c04980cf0f3a 0x3e00380151322 0x1ffc24e896f0621) (w 0x18a4087836908ea 0x2045b4861d00b6 0x36c05f89910126 0x54212864f0326)) (q (w 0x2c0078293000e 0xa4c00a800711ea 0x81c4064017801e 0x15fc087836907da) (w 0x2045b4861d00b6 0x41c08f894f0e86 0x2c0498193002e 0x36c00380151322))) (q (q (w 0xd40114017801e 0x2da40e8861d0196 0xbc08f82df0c4e 0x2fc00a89910016) (w 0x15c002800f01b6 0x8600b8297000e 0x203423a8ba70ffd 0x2da430e881f175a)) (q (w 0x2fc00a8991169e 0x15c00780d501b6 0x2c003812f0216 0x8400b829704c2) (w 0x5400380210082 0xc444b380108017 0x1d0c4a788d10152 0x24c05f80db0522))))) (q (q (q (q (w 0x3e003811f0016 0x7c02280c303f9 0x43420b88190a86 0x191c4e7890f0d2e) (w 0x441f684750c92 0x253c0b986ed0c52 0x47408f80a70032 0x24c1b48005000e)) (q (w 0x114206401180a6 0x11d408688190a86 0x24c00280a70032 0x72200ac05307da) (w 0x5200bc00b0162 0x192432389cf0d2e 0xe5c103808b02ea 0x561f6809306d2))) (q (q (w 0x5c0a68b5310c1 0xbc00a87090e5e 0x4400e811b020e 0x47c24a810b0afe) (w 0x2c0588007000a 0x1cbc2258860802b 0x1914220843d072e 0xfb400a83110c72)) (q (w 0x42c2bf811b020e 0x24c003811f092a 0xe9c27d83b2802b 0x178c02e839b0752) (w 0x6542f785bb0bfe 0x2d405b80b306f2 0x3ac24e8497037a 0x18c446289cf01da)))) (q (q (q (w 0x190431e890f0bb6 0x1428b80a70342 0x11d40498369092a 0x1084424401780a6) (w 0x6600580b10dfe 0x19441cd88a70369 0x24c424846f14ba 0x740028517014e)) (q (w 0x14c42884750eae 0x27fc56e86d6803f 0x7c424809307aa 0x6400b80c30346) (w 0x1c9c37f89ef10a2 0x7400a87571096 0xbc085857f0022 0x47c00580b1053e))) (q (q (w 0x125400280070236 0x292008c09306d2 0x14007801101f2 0x5e418d400f800e) (w 0x44405481c10c9e 0x145c07f800b092a 0x1e22008c007000a 0x10140a6851716a6)) (q (w 0x14017800b0162 0x2c058820c802b 0x1c5c0088015000a 0x145c00789750f0e) (w 0x1c08d811f020e 0xc3c7400f800a 0x4600780050a2e 0xe5c0a680e310bd)))))))) (q (q (q (q (w 0x2204383884f0e5a 0x24c06d821103d6 0x41c00580b1005e 0x5600280070236) (w 0x47408f80030c39 0x7ac1774017800e 0x4400b80db002a 0x3c00580b1000e)) (q (w 0x2940d4878e8023 0x2a40c187430222 0x145c007801101f2 0x14003811d023e) (w 0x460348006801f 0x3c3c288f90346 0x1c28b811f023a 0xaa007c00b000a))) (q (q (w 0x23e200ac007000a 0x1c06780f5155e 0x1428b8785002a 0xa3c0bf82e6802f) (w 0x3c003801701b2 0x145c3c280150ff6 0x2a00ac0050016 0x14f411340118022)) (q (w 0x136c0ab84ef064a 0x2442e689cf0d8e 0x105451786410c7a 0x7340d98361005a) (w 0xba400981c7039e 0x2f40ce8473017e 0xa7c01780030556 0x10140e98015001e)))) (w 0x774004800b0162 0x1c0f48791009e 0x2600880050a2e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711491698),(1,1892467),(2,193),(3,186),(4,8523220014805007032408),(5,1507511),(6,11544100999),(7,1499291),(8,12282355878),(9,11544101003),(10,1499222),(13,103671808980831144155398186),(17,16107626608),(23,1572928),(26,36574175471421785630777366),(27,15637799084),(44,16107307089),(59,846779546028277914),(61,129205167055002),(68,886401642377635721902182555727),(70,1040437079254106287),(73,78),(83,1572919),(85,16912924726),(88,1515673),(94,842273745968218226),(96,255044967790932804960025493521),(107,139104396075234),(114,60148228926886007469064224),(122,842269348794122374),(125,1491030),(127,16912859182),(130,34155733468823776722993184),(133,15436898419),(134,13355924648408021327914),(150,1099002566443196530),(154,34760011924706101771714630),(167,103371643863014263818477614),(169,846779546498056307),(192,842273747041992818),(251,12214255649),(252,57128644878783260614418486),(260,1058472918575866017),(261,9334903784442218905754),(262,105564794454105),(263,96218610016391),(268,132506654728361),(347,1139514621251878958),(390,31133418919791602235080726),(392,103367400792108542871592982),(404,12215124022),(452,1040434330005201046),(478,279805582297415733729571758112),(495,8634112154473641828406),(514,105564794454040),(521,1049439330035351702),(568,126456723587174),(651,1572911),(807,15705358563),(820,6973711533059362496566),(1107,3383655),(1127,842273747377643670),(1138,1058470169796780186),(1147,105565331259408),(1158,12886327392),(1160,3383639),(1161,102816082665626),(1168,136351656386614),(1192,12886393006),(1195,12886392928),(1210,824254399454986286),(1219,9335169526511208620205),(1234,132506721845357),(1255,3481963),(1280,13872496542762007986201),(1287,284758853980834210783664201807),(1310,29319698144468883111936022),(1326,29319698112943136233275424),(1390,132502896558225),(1406,1630397080533745738),(1418,34760011924705551143452694),(1501,15637799081),(1515,1139543212648366256),(1522,128655746842730),(1527,105564794618024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2f435188a70111 0xd425680bf0b12 0x1c002802f0126 0x108c007800b053e) (w 0x11d400d4017802a 0x1c04980bd029e 0x145c3c78015001e 0x4343c34019800a)) (q (w 0x28042ac812d08ea 0x18f448889cf0d46 0xda400c80bf082a 0x108c004878f0c9e) (w 0x74c00a829f0126 0x1e4400580b1080a 0x1428b800703d2 0xafc00940098022))) (q (q (w 0x145c0ee80090f2e 0x440058007000a 0x8c06b87908013 0x1e3c08583bd0032) (w 0x5241f6890d041a 0x51c07f87870006 0x24c0048975017a 0x2c400280070a2e)) (q (w 0x74c00a800f0016 0x12b42c440098022 0x2f5c48880230d46 0x2c14f80ff029e) (w 0x1428b878f002a 0xafc0e387970846 0x10140c08bef0826 0x5400285170162)))) (q (q (q (w 0x3c00482e7051e 0x42c472800b000e 0x3c00380090302 0xb9418080fe8027) (w 0x3c00380050a2e 0x1e1c4d28a0e8033 0x1e5c21180170046 0x2fbc20982bf038e)) (q (w 0x60400a80930032 0x1014003800f0012 0x1e443c7800b0162 0x4e00285170026) (w 0x4a00ac2e7000d 0x60400a828f0006 0x1c005800f0012 0xa4446740098022))) (q (q (w 0x46003800b0012 0x1428b82b705c5 0xa340e0800f000e 0x3fc008800b0012) (w 0x2600285170022 0x255c49080591479 0x2e01a86f102ca 0x29c00481430651)) (q (w 0x2c3d9400f800a 0x1edc19481f7005e 0x1407d8369014e 0x14ea005c0930012) (w 0x23dc1e48247006e 0x255c49080c1061a 0x24c238800b130e 0x2ac4a880fb03ee))))) (q (q (q (q (w 0x2e00280a70012 0x50403b86690415 0xca400380ab12a2 0x4600280a70012) (w 0x2eec3d980e5094d 0xe241cb80110482 0x255c490808d17ca 0x7dc049800b0412)) (q (w 0x243d389510652 0x3c0038005014e 0x600080108017 0x2bf40a9400b8016) (w 0x2c5431e81f9139e 0x2f941b48311072e 0x255c03d847107be 0xca404981410006))) (q (q (w 0x243d3895101f6 0x2c0038005014e 0x2405389208017 0x83c006400f800a) (w 0xf5447b8add01ea 0xda40828a5d0f66 0x2fc07d81f708e2 0x244c4ab800f0016)) (q (w 0x50403d8be5072e 0x24c00389510652 0x2400280a70f4e 0x1641b08a5c801b) (w 0x2eec11f8219094e 0x34008808d0712 0x255c03d8be5072e 0x7dc049800f0282)))) (q (q (q (w 0x243d389510652 0x2fc0038005014e 0x7e42d9400b8016 0xda409a84ef0886) (w 0x2f942388397141e 0x44ab807b0006 0x3ec19480930282 0x2405587a712a2)) (q (w 0x2c0038005014e 0x2c401b85988003 0x255c48984210de2 0x2c00084190282) (w 0x244a8832901f6 0x280a7000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4085 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3579⟩,⟨⟨(R u7 Z359 7),Z4153,(R u7 Z359 7),(R u7 Z359 7)⟩,Z1341,Z2538,Z3813⟩,⟨Z615,Z1535,Z2773,(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z3086,Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4104 u103 103) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2230,Z3658⟩,⟨(R u65 Z434 65),Z1397,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R Z669 u109 109),Z1606,Z2859,Z3948⟩,⟨Z953,(R (R Z1899 u103 103) u109 109),(R (R Z3198 u61 61) u64 64),Z4037⟩⟩,⟨⟨⟨Z194,(R Z4120 u107 107),Z194,Z194⟩,Z1215,(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z515,Z1430,Z2678,Z3896⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 (R u65 Z1689 65) 98),Z2920,Z3985⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z3325,(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z262,(R Z4136 u112 112),Z262,Z262⟩,Z1235,(R (R Z2379 u109 109) u112 112),Z3773⟩,⟨Z569,(R (R Z1495 u95 95) u125 125),Z2732,Z3914⟩,⟨(R u79 Z805 79),Z1746,Z2972,Z4004⟩,⟨Z1059,(R (R Z2059 u103 103) u112 112),Z3458,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3610⟩,⟨⟨Z393,Z4157,Z393,Z393⟩,(R u31 Z1358 31),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z624,Z1542,Z2782,Z3935⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4108 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2241,Z3675⟩,⟨(R u65 Z447 65),Z1404,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z692,Z1644,(R (R Z2883 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z963,(R u34 Z1910 34),Z3221,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4124 u109 109) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1222,Z2332,Z3738⟩,⟨Z522,Z1440,Z2690,Z3901⟩,⟨Z777,(R u34 Z1724 34),(R (R Z2938 u59 59) u61 61),Z3990⟩,⟨(R u82 Z1008 82),Z2011,Z3335,Z4057⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4140 u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1274,(R Z2457 u47 47),Z3787⟩,⟨Z587,Z1500,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u79 Z811 79),Z1763,Z2989,Z4008⟩,⟨Z1069,Z2071,Z3493,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨⟨(R Z402 u71 71),Z4161,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1375,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z628,(R Z1552 u90 90),Z2789,Z3939⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z1854,(R (R Z3118 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨Z141,(R Z4112 u103 103),Z141,Z141⟩,Z1201,(R (R Z2270 u107 107) u112 112),Z3684⟩,⟨Z455,Z1414,Z2654,Z3873⟩,⟨Z713,(R (R Z1655 u95 95) u128 128),Z2901,Z3957⟩,⟨Z970,(R u34 Z1924 34),(R (R Z3226 u125 125) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4128 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1226,Z2342,Z3758⟩,⟨Z541,(R Z1446 u90 90),Z2697,Z3905⟩,⟨Z791,(R u98 Z1732 98),(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u82 Z1012 82),Z2017,Z3385,Z4061⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4144,(R u7 Z307 7),(R u7 Z307 7)⟩,(R Z1285 u90 90),(R Z2461 u64 64),Z3800⟩,⟨Z597,Z1510,Z2755,Z3923⟩,⟨(R Z829 u112 112),(R (R Z1794 u103 103) u107 107),Z2997,Z4013⟩,⟨Z1076,Z2083,Z3505,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1156,Z2223,Z3641⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u79 Z646 79),(R u63 (R u31 Z1566 31) 63),Z2799,Z3944⟩,⟨Z949,Z1867,(R (R Z3122 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨Z175,(R Z4116 u107 107),Z175,Z175⟩,Z1211,Z2281,Z3718⟩,⟨Z498,Z1426,Z2665,Z3877⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3318,Z4049⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4132 u109 109),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1231,Z2375,Z3762⟩,⟨(R u79 Z550 79),Z1478,(R (R Z2721 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨Z795,(R u98 Z1739 98),Z2965,(R Z3998 u109 109)⟩,⟨Z1052,Z2028,Z3436,Z4065⟩⟩,⟨⟨⟨(R (R u7 Z321 7) u15 15),Z4148,(R (R u7 Z321 7) u15 15),(R (R u7 Z321 7) u15 15)⟩,(R u18 Z1299 18),Z2512,Z3806⟩,⟨Z608,Z1528,Z2762,Z3927⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),(R Z3016 u90 90),Z4017⟩,⟨(R u18 Z1087 18),Z2140,Z3553,(R Z4081 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4086 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3582⟩,⟨⟨(R u7 Z361 7),Z4154,(R u7 Z361 7),(R u7 Z361 7)⟩,(R u31 Z1342 31),Z2539,Z3816⟩,⟨Z616,Z1536,Z2776,Z3932⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4105 u103 103) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2233,Z3670⟩,⟨(R u65 Z440 65),Z1400,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z671,(R u31 Z1614 31),Z2872,(R Z3949 u103 103)⟩,⟨Z960,(R (R Z1900 u103 103) u109 109),(R (R Z3199 u61 61) u64 64),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4121 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1216,Z2329,Z3733⟩,⟨Z516,Z1437,Z2680,Z3898⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 (R u65 Z1692 65) 98),(R (R Z2933 u59 59) u61 61),Z3986⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z3327,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z275,(R Z4137 u112 112),Z275,Z275⟩,Z1242,Z2446,Z3774⟩,⟨Z571,(R (R Z1496 u95 95) u125 125),Z2733,Z3915⟩,⟨(R u79 Z806 79),Z1751,Z2977,Z4005⟩,⟨Z1063,Z2064,Z3488,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3613⟩,⟨⟨Z398,Z4158,Z398,Z398⟩,(R Z1365 u59 59),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z625,Z1546,Z2783,Z3936⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z3112,Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4109 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2242,Z3680⟩,⟨(R u65 Z449 65),Z1410,Z2647,Z3863⟩,⟨Z693,Z1646,(R (R Z2884 u55 55) u64 64),Z3954⟩,⟨Z964,(R u34 Z1911 34),Z3223,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4125 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1223,Z2333,Z3739⟩,⟨Z528,(R Z1441 u90 90),Z2691,Z3902⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2947,Z3991⟩,⟨(R u82 Z1009 82),Z2013,Z3337,Z4058⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4141,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1277,(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨Z588,Z1503,(R Z2751 u125 125),Z3920⟩,⟨Z815,Z1764,Z2991,Z4009⟩,⟨Z1070,Z2074,Z3495,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨⟨(R Z403 u71 71),Z4162,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1381,(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨Z638,(R u63 (R u31 Z1557 31) 63),Z2793,Z3941⟩,⟨Z917,Z1855,(R (R Z3119 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨Z146,(R Z4113 u103 103),Z146,Z146⟩,Z1202,(R (R Z2271 u107 107) u112 112),Z3686⟩,⟨Z460,Z1415,Z2655,Z3874⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z3958⟩,⟨(R u18 Z972 18),Z1929,(R (R Z3227 u125 125) u128 128),Z4046⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4129 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,Z2344,Z3759⟩,⟨(R u79 Z543 79),Z1447,Z2699,(R Z3906 u103 103)⟩,⟨Z792,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z1023,Z2019,Z3390,Z4062⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4145,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1286 u90 90),Z2488,Z3801⟩,⟨Z599,Z1516,Z2756,Z3924⟩,⟨Z830,Z1799,Z3003,Z4014⟩,⟨(R u18 Z1077 18),(R (R Z2112 u107 107) u109 109),Z3517,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4101,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1176 u71 71) u95 95),Z2224,Z3652⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u79 Z647 79),(R u63 (R u31 Z1568 31) 63),Z2802,Z3945⟩,⟨Z950,Z1868,(R Z3123 u128 128),Z4034⟩⟩,⟨⟨⟨Z184,(R Z4117 u107 107),Z184,Z184⟩,Z1212,(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨(R (R Z509 u66 66) u90 90),Z1427,Z2666,Z3878⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),Z3982⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3319,Z4050⟩⟩,⟨⟨⟨Z249,(R Z4133 u112 112),Z249,Z249⟩,Z1232,(R (R Z2376 u109 109) u112 112),Z3763⟩,⟨(R u79 Z555 79),Z1479,(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z796,(R u98 Z1740 98),Z2966,(R Z3999 u112 112)⟩,⟨Z1053,Z2029,Z3439,Z4066⟩⟩,⟨⟨⟨Z353,Z4150,Z353,Z353⟩,(R u18 Z1302 18),Z2513,Z3808⟩,⟨Z610,Z1529,Z2763,(R Z3928 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,(R Z3017 u90 90),Z4018⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),Z3559,(R Z4082 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4089,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3606⟩,⟨⟨Z365,Z4155,Z365,Z365⟩,Z1344,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z617,Z1540,Z2778,Z3933⟩,⟨(R u18 Z885 18),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4106 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2235,Z3672⟩,⟨(R u65 Z443 65),Z1401,(R Z2644 u123 123),Z3859⟩,⟨Z674,(R Z1632 u64 64),Z2878,(R Z3950 u107 107)⟩,⟨Z961,Z1905,(R (R Z3200 u61 61) u64 64),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4122 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1217,Z2330,Z3735⟩,⟨Z520,Z1438,Z2681,Z3899⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 (R u65 Z1694 65) 98),(R (R Z2934 u59 59) u61 61),Z3987⟩,⟨(R u82 Z1000 82),Z1959,Z3328,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z276,(R Z4138 u112 112),Z276,Z276⟩,Z1256,Z2450,Z3784⟩,⟨Z573,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨(R u79 Z808 79),Z1752,Z2978,Z4006⟩,⟨Z1064,Z2065,Z3489,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1119 82),(R u98 Z2163 98),Z3619⟩,⟨⟨(R Z400 u71 71),Z4159,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1369,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z626,(R Z1548 u90 90),Z2787,Z3937⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z3113,Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2265,Z3682⟩,⟨(R u65 Z450 65),Z1412,Z2652,Z3866⟩,⟨Z694,Z1649,Z2897,Z3955⟩,⟨Z966,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4126 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,Z2339,Z3741⟩,⟨Z532,(R Z1442 u90 90),Z2693,Z3903⟩,⟨Z789,(R u98 Z1730 98),Z2958,Z3992⟩,⟨(R u82 Z1010 82),Z2014,Z3339,Z4059⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4142,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,(R (R Z2459 u47 47) u64 64),Z3791⟩,⟨Z590,Z1504,(R (R Z2752 u119 119) u125 125),Z3921⟩,⟨Z817,Z1766,Z2992,Z4010⟩,⟨Z1072,Z2076,Z3496,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1132 7),(R (R Z2195 u47 47) u59 59),Z3637⟩,⟨⟨(R Z404 u71 71),Z4163,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1388 u95 95),Z2594,Z3835⟩,⟨(R Z639 u15 15),(R u63 (R u31 Z1560 31) 63),Z2794,Z3942⟩,⟨Z938,Z1862,(R (R Z3120 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨Z158,(R (R Z4114 u107 107) u109 109),Z158,Z158⟩,Z1203,(R (R Z2272 u107 107) u112 112),Z3710⟩,⟨Z471,Z1418,Z2657,Z3875⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z3959⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R Z3229 u128 128),Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4130 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1228,Z2345,Z3760⟩,⟨(R u79 Z544 79),(R u31 Z1448 31),Z2700,(R Z3907 u107 107)⟩,⟨Z793,(R u98 Z1736 98),(R Z2962 u123 123),(R Z3996 u107 107)⟩,⟨Z1044,Z2020,Z3399,Z4063⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1290 18),Z2499,Z3803⟩,⟨Z603,Z1519,Z2757,Z3925⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R Z3013 u90 90),Z4015⟩,⟨(R u18 Z1081 18),Z2117,Z3524,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2228,Z3654⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R u79 Z656 79),(R u63 (R u31 Z1571 31) 63),Z2804,Z3946⟩,⟨Z951,Z1875,Z3177,Z4035⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4118 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1213,(R (R Z2299 u47 47) u61 61),Z3721⟩,⟨(R (R Z510 u66 66) u90 90),Z1428,Z2671,Z3881⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),Z3983⟩,⟨(R u18 Z986 18),(R u98 Z1942 98),Z3321,Z4051⟩⟩,⟨⟨⟨Z255,(R Z4134 u112 112),Z255,Z255⟩,Z1233,(R (R Z2377 u109 109) u112 112),Z3764⟩,⟨(R Z562 u107 107),Z1481,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨Z797,(R u98 Z1742 98),Z2968,(R Z4000 u112 112)⟩,⟨Z1057,Z2031,Z3445,(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4151,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u18 Z1303 18),Z2525,Z3809⟩,⟨Z612,Z1530,Z2767,(R Z3929 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z3071,Z4019⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3560,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4090,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3608⟩,⟨⟨Z379,Z4156,Z379,Z379⟩,(R u31 Z1347 31),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z618,Z1541,Z2781,Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4107 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,Z2240,Z3674⟩,⟨(R u65 Z446 65),Z1402,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z677,Z1643,(R (R Z2880 u55 55) u64 64),(R Z3951 u109 109)⟩,⟨Z962,(R u34 Z1906 34),(R (R Z3201 u61 61) u64 64),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1218,Z2331,Z3737⟩,⟨Z521,Z1439,Z2682,Z3900⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 (R u65 Z1695 65) 98),(R (R Z2935 u59 59) u61 61),Z3988⟩,⟨(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),Z3333,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z4139 u112 112),Z287,Z287⟩,Z1273,(R (R Z2456 u47 47) u64 64),Z3786⟩,⟨Z586,(R (R Z1499 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3917⟩,⟨(R u79 Z809 79),Z1754,Z2984,Z4007⟩,⟨Z1065,Z2067,Z3491,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),Z2185,Z3620⟩,⟨⟨(R Z401 u71 71),Z4160,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1370,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z627,(R Z1551 u90 90),Z2788,Z3938⟩,⟨(R u82 Z912 82),Z1852,Z3117,Z4028⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4111 u103 103),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1199,Z2269,Z3683⟩,⟨(R u65 Z452 65),Z1413,Z2653,Z3868⟩,⟨Z697,(R (R Z1654 u95 95) u128 128),Z2898,Z3956⟩,⟨Z967,(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4127 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1225,Z2341,Z3756⟩,⟨(R u79 Z539 79),(R Z1444 u90 90),Z2696,Z3904⟩,⟨Z790,(R u98 Z1731 98),(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨(R u82 Z1011 82),Z2016,Z3341,Z4060⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4143,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1282 u90 90),(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z591,Z1506,Z2753,Z3922⟩,⟨Z820,(R (R Z1793 u103 103) u107 107),Z2994,Z4012⟩,⟨Z1074,Z2077,Z3500,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u31 (R u7 Z1146 7) 31),(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u79 Z645 79),(R u63 (R u31 Z1562 31) 63),Z2795,Z3943⟩,⟨Z948,Z1866,(R Z3121 u123 123),Z4032⟩⟩,⟨⟨⟨Z159,(R (R Z4115 u107 107) u112 112),Z159,Z159⟩,Z1210,(R (R Z2274 u107 107) u112 112),Z3716⟩,⟨Z472,Z1425,Z2664,Z3876⟩,⟨Z720,Z1659,(R Z2908 u119 119),Z3960⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3317,Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4131 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1229,Z2374,Z3761⟩,⟨Z546,(R u31 Z1450 31),Z2706,(R Z3908 u109 109)⟩,⟨Z794,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨Z1051,Z2021,Z3432,Z4064⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4147,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u18 Z1297 18),Z2511,Z3805⟩,⟨Z607,Z1520,Z2761,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),(R Z3015 u90 90),Z4016⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3546,(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4103 u103 103) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2229,Z3656⟩,⟨(R u1 Z424 1),Z1394,Z2624,Z3849⟩,⟨(R u79 Z658 79),(R u31 (R Z1574 u15 15) 31),Z2805,Z3947⟩,⟨Z952,Z1888,Z3194,Z4036⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4119 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z512,Z1429,Z2673,Z3895⟩,⟨(R u79 Z751 79),(R u34 (R u1 Z1669 1) 34),Z2912,Z3984⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3323,Z4052⟩⟩,⟨⟨⟨Z261,(R Z4135 u112 112),Z261,Z261⟩,Z1234,(R (R Z2378 u109 109) u112 112),Z3765⟩,⟨Z565,Z1490,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u79 Z804 79),(R u98 (R Z1745 u66 66) 98),Z2971,Z4003⟩,⟨Z1058,(R (R Z2058 u103 103) u112 112),Z3449,(R Z4068 u107 107)⟩⟩,⟨⟨⟨(R u7 Z358 7),Z4152,(R u7 Z358 7),(R u7 Z358 7)⟩,Z1311,Z2537,Z3810⟩,⟨Z614,Z1534,Z2768,(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z3085,Z4020⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3569,(R Z4084 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
