import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2045948 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564270279) (lf 3424627) (lf 141838208024582)) (node (lf 5973155873) (lf 190221686226970) (lf 5973155873) (lf 5973155873)) (node (lf 11142112670088899674126) (lf 132506990543024) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 12953526455) (lf 3473689) (lf 12953526455) (lf 12953526455))) (node (node (lf 11476787339) (lf 7315529805) (lf 3506559) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 1892455) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 62126769446929) (lf 139104933028083) (lf 62126769446929) (lf 62126769446929)) (node (lf 102816283967642) (lf 3391803) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11745239183) (lf 132505178546321) (lf 1490998) (lf 11745239183)) (node (lf 105563922071696) (lf 131957033582792) (lf 105563922071696) (lf 105563922071696)) (node (lf 16308953267) (lf 136905573990584) (lf 16308953267) (lf 16308953267)) (node (lf 16980091037) (lf 3473751) (lf 16980091037) (lf 16980091037))) (node (node (lf 14161240211) (lf 16443482325) (lf 2064508) (lf 14161240211)) (node (lf 32438747488267) (lf 132507057873101) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835947558) (lf 8658067521) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 106115490054304) (lf 3342697) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1543626759) (lf 15638077641) (lf 3424633) (lf 1543626759)) (node (lf 1946378251) (lf 139103053717661) (lf 1946378251) (lf 1946378251)) (node (lf 97318524510351) (lf 1666395641519816786) (lf 97318524510351) (lf 97318524510351)) (node (lf 136352328261814) (lf 3309861) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 112710479126669) (lf 15906480331) (lf 105562780467216) (lf 112710479126669)) (node (lf 1319063) (lf 128108608643239) (lf 1319063) (lf 1319063)) (node (lf 132504104607889) (lf 16712114389) (lf 132504104607889) (lf 132504104607889)) (node (lf 68723570860061) (lf 3522875) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7674566190327676371080) (lf 696403) (lf 105565599039546) (lf 7674566190327676371080)) (node (lf 30239724199943) (lf 1630362445917470762) (lf 30239724199943) (lf 30239724199943)) (node (lf 133603213631667) (lf 14020102025498824900668) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228341815) (lf 3391835) (lf 4228341815) (lf 4228341815))) (node (node (lf 1237015) (lf 188022394503190) (lf 1237015) (lf 1237015)) (node (lf 102816082649227) (lf 138554371817676) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107859607) (lf 14167680481138641338432) (lf 101717107859607) (lf 101717107859607)) (node (lf 1679561) (lf 3506539) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 876619) (lf 3391869) (lf 11208351879)) (node (lf 10537361555) (lf 138553297830044) (lf 10537361555) (lf 10537361555)) (node (lf 96218677297294) (lf 134156727894194) (lf 96218677297294) (lf 96218677297294)) (node (lf 11584834534455803985946) (lf 3440943) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1140973575) (lf 15906611405) (lf 136349911810076) (lf 1140973575)) (node (lf 87971266216078) (lf 127008761233574) (lf 87971266216078) (lf 87971266216078)) (node (lf 1080969475564880016) (lf 13872528070710125199448) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 106115557187741) (lf 3178821) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 82814444134824463330082835) (lf 7852433491) (lf 131954281152576) (lf 82814444134824463330082835)) (node (lf 127005338427527) (lf 129758144512202) (lf 127005338427527) (lf 127005338427527)) (node (lf 1466517) (lf 139104597410012) (lf 1466517) (lf 1466517)) (node (lf 35738222010417) (lf 3318163) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 450583) (lf 729161) (lf 450583) (lf 450583)) (node (lf 102266259726474) (lf 13577380161132188991536) (lf 102266259726474) (lf 102266259726474)) (node (lf 101167352037526) (lf 3350935) (lf 101167352037526) (lf 101167352037526)) (node (lf 1630279) (lf 3375473) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1140924423) (lf 5436448843) (lf 3383707) (lf 1140924423)) (node (lf 12550627467) (lf 133606435250403) (lf 12550627467) (lf 12550627467)) (node (lf 35737416622097) (lf 2007157) (lf 35737416622097) (lf 35737416622097)) (node (lf 846779546229620890) (lf 3408183) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 9731956875) (lf 183623408467982) (lf 1425454) (lf 9731956875)) (node (lf 10805813393) (lf 136905372803303) (lf 10805813393) (lf 10805813393)) (node (lf 63225878470707) (lf 136905641238745) (lf 63225878470707) (lf 63225878470707)) (node (lf 139100906021021) (lf 3490127) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403111059) (lf 16443416787) (lf 1917034) (lf 10403111059)) (node (lf 3288670247) (lf 68727060930667) (lf 3288670247) (lf 3288670247)) (node (lf 2007229) (lf 1056831) (lf 2007229) (lf 2007229)) (node (lf 96718788228421268019740704) (lf 3424615) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 3825475607) (lf 16644776148) (lf 3825475607) (lf 3825475607)) (node (lf 4094042157) (lf 132507057856689) (lf 4094042157) (lf 4094042157)) (node (lf 4362543159) (lf 3547567) (lf 4362543159) (lf 4362543159)) (node (lf 13423403142) (lf 3482023) (lf 13423403142) (lf 13423403142))))) (node (node (node (node (lf 1138823) (lf 15638012103) (lf 3506547) (lf 1138823)) (node (lf 10330428900450144256008) (lf 190221015138330) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 11142112670088899641358) (lf 132506722107568) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711622839) (lf 3490073) (lf 16711622839) (lf 16711622839))) (node (node (lf 11476885643) (lf 7315628109) (lf 3539327) (lf 11476885643)) (node (lf 10805797007) (lf 1612345848116297798) (lf 10805797007) (lf 10805797007)) (node (lf 106114751783057) (lf 16712114419) (lf 106114751783057) (lf 106114751783057)) (node (lf 1548349) (lf 3440955) (lf 1548349) (lf 1548349))) (node (node (lf 11745222795) (lf 131955422757064) (lf 128655075131446) (lf 11745222795)) (node (lf 19596148776) (lf 136355549880520) (lf 19596148776) (lf 19596148776)) (node (lf 12550824083) (lf 136904768684216) (lf 12550824083) (lf 12550824083)) (node (lf 4362592315) (lf 3490135) (lf 4362592315) (lf 4362592315))) (node (node (lf 14161436819) (lf 14832803989) (lf 14161436819) (lf 14161436819)) (node (lf 58827831894059) (lf 139104127639757) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579666835947542) (lf 8658034801) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 106115489988768) (lf 3359083) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 11208302727) (lf 14027399305) (lf 3449251) (lf 11208302727)) (node (lf 3959660571) (lf 139103053652125) (lf 3959660571) (lf 3959660571)) (node (lf 96768768688294) (lf 1666395641519816754) (lf 96768768688294) (lf 96768768688294)) (node (lf 33539064487963) (lf 3326245) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 112160656171146) (lf 14832771277) (lf 1179664) (lf 112160656171146)) (node (lf 1319055) (lf 127558852821190) (lf 1319055) (lf 1319055)) (node (lf 105564995960976) (lf 16980549845) (lf 105564995960976) (lf 105564995960976)) (node (lf 68723839311901) (lf 3375425) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7674638256168252850316) (lf 942163) (lf 1523770) (lf 7674638256168252850316)) (node (lf 56628540203047) (lf 1630362445917274154) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213598867) (lf 14020102025498824769596) (lf 133603213598867) (lf 133603213598867)) (node (lf 4228341807) (lf 3473755) (lf 4228341807) (lf 4228341807))) (node (node (lf 188435) (lf 188021991850006) (lf 188435) (lf 188435)) (node (lf 129205167055019) (lf 138554573168844) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617327796375) (lf 3162371) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745097) (lf 3539307) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208417415) (lf 614411) (lf 3416479) (lf 11208417415)) (node (lf 10537361547) (lf 1859683) (lf 10537361547) (lf 10537361547)) (node (lf 1450033) (lf 134156727763122) (lf 1450033) (lf 1450033)) (node (lf 11584834533905444192282) (lf 3457327) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 3154255887) (lf 14832738445) (lf 100067235512366) (lf 3154255887)) (node (lf 1318945) (lf 1908841) (lf 1318945) (lf 1318945)) (node (lf 131954281685136) (lf 13872528070710125199416) (lf 131954281685136) (lf 131954281685136)) (node (lf 139101174472891) (lf 3490121) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10134659219) (lf 7852499029) (lf 136352327729216) (lf 10134659219)) (node (lf 127005875298439) (lf 129758144512170) (lf 127005875298439) (lf 127005875298439)) (node (lf 2007219) (lf 139104597409980) (lf 2007219) (lf 2007219)) (node (lf 96718788228421268288241712) (lf 3514795) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 12282159251) (lf 991321) (lf 12282159251) (lf 12282159251)) (node (lf 128654538793098) (lf 13577380161132188794928) (lf 128654538793098) (lf 128654538793098)) (node (lf 100617260679318) (lf 3449251) (lf 100617260679318) (lf 100617260679318)) (node (lf 598087) (lf 3408241) (lf 598087) (lf 598087)))) (node (node (node (lf 13422895238) (lf 6241755211) (lf 3408255) (lf 13422895238)) (node (lf 1286173) (lf 15705358563) (lf 1286173) (lf 1286173)) (node (lf 62126769446959) (lf 68727597867123) (lf 62126769446959) (lf 62126769446959)) (node (lf 103366643826858) (lf 3424567) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 96216999387275) (lf 1712209) (lf 131953073193006) (lf 96216999387275)) (node (lf 12953329821) (lf 132506789404873) (lf 12953329821) (lf 12953329821)) (node (lf 63225610002451) (lf 136905641107641) (lf 63225610002451) (lf 63225610002451)) (node (lf 12953559197) (lf 3359063) (lf 12953559197) (lf 12953559197))) (node (node (lf 12013723795) (lf 14832836821) (lf 1966192) (lf 12013723795)) (node (lf 7046832169) (lf 68727060930605) (lf 7046832169) (lf 7046832169)) (node (lf 2007189) (lf 25636634686) (lf 2007189) (lf 2007189)) (node (lf 106115557171377) (lf 3457383) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 5972959255) (lf 16644776136) (lf 5972959255) (lf 5972959255)) (node (lf 1433647) (lf 132506789224625) (lf 1433647) (lf 1433647)) (node (lf 66524816023607) (lf 3383707) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047094345) (lf 3506545) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 1204363) (lf 13490512009) (lf 3342709) (lf 1204363)) (node (lf 10330573028833030750228) (lf 1810525) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 11142112669538808283150) (lf 1990771) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136902151184567) (lf 3178789) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624369291) (lf 14027432139) (lf 3277185) (lf 13624369291)) (node (lf 1319067) (lf 1612345848116297766) (lf 1319067) (lf 1319067)) (node (lf 132504104607919) (lf 16980549875) (lf 132504104607919) (lf 132504104607919)) (node (lf 35738222026781) (lf 3473723) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11745222791) (lf 114912656949392) (lf 131953610063926) (lf 11745222791)) (node (lf 1368103) (lf 1925227) (lf 1368103) (lf 1368103)) (node (lf 16308986035) (lf 2072701) (lf 16308986035) (lf 16308986035)) (node (lf 4362592311) (lf 3539287) (lf 4362592311) (lf 4362592311))) (node (node (lf 1946329107) (lf 188022394601542) (lf 1946329107) (lf 1946329107)) (node (lf 58827831861259) (lf 139104396091597) (lf 58827831861259) (lf 58827831861259)) (node (lf 11437260579666835849238) (lf 8658034753) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 106115221553312) (lf 3391851) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 13355786375) (lf 15638143177) (lf 3187075) (lf 13355786375)) (node (lf 3959644179) (lf 121510263619740) (lf 3959644179) (lf 3959644179)) (node (lf 96768768688270) (lf 1666395090623021106) (lf 96768768688270) (lf 96768768688270)) (node (lf 11584834534455804051498) (lf 3309867) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 1171471) (lf 15906513101) (lf 131951059927056) (lf 1171471)) (node (lf 1269911) (lf 127558852821158) (lf 1269911) (lf 1269911)) (node (lf 131954281685166) (lf 2039929) (lf 131954281685166) (lf 131954281685166)) (node (lf 68723570745373) (lf 3522881) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 7674638256168252850312) (lf 679955) (lf 1572928) (lf 7674638256168252850312)) (node (lf 100617059360903) (lf 1630361895557480490) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515699) (lf 14020102025498287898684) (lf 1515699) (lf 1515699)) (node (lf 4228309039) (lf 3490139) (lf 4228309039) (lf 4228309039))) (node (node (lf 3691175943) (lf 1777753) (lf 3691175943) (lf 3691175943)) (node (lf 129204361715851) (lf 1974385) (lf 129204361715851) (lf 129204361715851)) (node (lf 101167352135846) (lf 3187075) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 3342701) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13355901063) (lf 7181262859) (lf 3473789) (lf 13355901063)) (node (lf 12550643867) (lf 63229100089443) (lf 12550643867) (lf 12550643867)) (node (lf 35737416622125) (lf 1099011914909499570) (lf 35737416622125) (lf 35737416622125)) (node (lf 103916399583387) (lf 3522863) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 3154239499) (lf 183623811153990) (lf 102266258800686) (lf 3154239499)) (node (lf 4362346525) (lf 66528037642343) (lf 4362346525) (lf 4362346525)) (node (lf 1466419) (lf 13872528070710125068344) (lf 1466419) (lf 1466419)) (node (lf 12685107357) (lf 3359055) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403094675) (lf 14564368595) (lf 138551351017536) (lf 10403094675)) (node (lf 100067236438150) (lf 129207784521898) (lf 100067236438150) (lf 100067236438150)) (node (lf 1548473) (lf 139104597278908) (lf 1548473) (lf 1548473)) (node (lf 96718788228421268288241696) (lf 3342691) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 12282159239) (lf 136354006204616) (lf 12282159239) (lf 12282159239)) (node (lf 128655344099466) (lf 13577380161131920359472) (lf 128655344099466) (lf 128655344099466)) (node (lf 1515577) (lf 3482023) (lf 1515577) (lf 1515577)) (node (lf 843847) (lf 3441009) (lf 843847) (lf 843847)))) (node (node (node (lf 1138699) (lf 7315497035) (lf 3441023) (lf 1138699)) (node (lf 33537051025429) (lf 16242229475) (lf 33537051025429) (lf 33537051025429)) (node (lf 62125695688721) (lf 66528306159701) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366643826842) (lf 3506487) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 9731956871) (lf 7583965261) (lf 102266795671606) (lf 9731956871)) (node (lf 12953329809) (lf 136904835915977) (lf 12953329809) (lf 12953329809)) (node (lf 12550856883) (lf 136905574121688) (lf 12550856883) (lf 12550856883)) (node (lf 16980123837) (lf 3408215) (lf 16980123837) (lf 16980123837))) (node (node (lf 14161207443) (lf 16443449557) (lf 1982578) (lf 14161207443)) (node (lf 1400875) (lf 13429734148749316948012) (lf 1400875) (lf 1400875)) (node (lf 1098981675520901268) (lf 8658067577) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 106115557105825) (lf 3506535) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 3825393673) (lf 190221686292554) (lf 3825393673) (lf 3825393673)) (node (lf 26941189316623) (lf 132506990739664) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120639543) (lf 3391763) (lf 8120639543) (lf 8120639543)) (node (lf 7047159881) (lf 3539313) (lf 7047159881) (lf 7047159881))))) (node (node (node (node (lf 9799024774) (lf 14564335817) (lf 3375481) (lf 9799024774)) (node (lf 1269787) (lf 8389369885) (lf 1269787) (lf 1269787)) (node (lf 97318524510375) (lf 64329148424243) (lf 97318524510375) (lf 97318524510375)) (node (lf 16711688377) (lf 3260709) (lf 16711688377) (lf 16711688377))) (node (node (lf 13624500363) (lf 14832738507) (lf 95667175669776) (lf 13624500363)) (node (lf 10805764239) (lf 1612345848116068390) (lf 10805764239) (lf 10805764239)) (node (lf 132503030849681) (lf 16980582645) (lf 132503030849681) (lf 132503030849681)) (node (lf 68723839311931) (lf 3506491) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 6493974569610265067656) (lf 1728595) (lf 138550679928886) (lf 6493974569610265067656)) (node (lf 30239724216359) (lf 1630362445917470794) (lf 30239724216359) (lf 30239724216359)) (node (lf 102816619585683) (lf 68727329366109) (lf 102816619585683) (lf 102816619585683)) (node (lf 4362592303) (lf 3359067) (lf 4362592303) (lf 4362592303))) (node (node (lf 116558702747794) (lf 188022394601494) (lf 116558702747794) (lf 116558702747794)) (node (lf 10994520702001000833034) (lf 131957302051020) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 11437260579116744491030) (lf 8657969217) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 178126521466952) (lf 3457387) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 10134610055) (lf 630859) (lf 3375485) (lf 10134610055)) (node (lf 3959644171) (lf 138553297895580) (lf 3959644171) (lf 3959644171)) (node (lf 96768768655502) (lf 134156727894226) (lf 96768768655502) (lf 96768768655502)) (node (lf 11584834534455804051482) (lf 3408175) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1140973579) (lf 14027432077) (lf 1277980) (lf 1140973579)) (node (lf 1269903) (lf 127558852591782) (lf 1269903) (lf 1269903)) (node (lf 131953275027600) (lf 70926620893241) (lf 131953275027600) (lf 131953275027600)) (node (lf 12953559227) (lf 3547567) (lf 12953559227) (lf 12953559227))) (node (node (lf 5570256915) (lf 14228807826) (lf 126456722931776) (lf 5570256915)) (node (lf 127005875364007) (lf 130307900334251) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548467) (lf 139104664527069) (lf 1548467) (lf 1548467)) (node (lf 1581121) (lf 3539291) (lf 1581121) (lf 1581121))) (node (node (lf 188423) (lf 729173) (lf 188423) (lf 188423)) (node (lf 129205167022219) (lf 13577380161132188991568) (lf 129205167022219) (lf 129205167022219)) (node (lf 101167352135830) (lf 3293443) (lf 101167352135830) (lf 101167352135830)) (node (lf 14228750536) (lf 3285391) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13356032135) (lf 13691871370) (lf 3359103) (lf 13356032135)) (node (lf 12550627475) (lf 194620672491619) (lf 12550627475) (lf 12550627475)) (node (lf 35737416622121) (lf 133605831098546) (lf 35737416622121) (lf 35737416622121)) (node (lf 102816351084699) (lf 3359031) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 3154239495) (lf 183623811153934) (lf 105564793733166) (lf 3154239495)) (node (lf 4362346513) (lf 13282160193960348811304) (lf 4362346513) (lf 4362346513)) (node (lf 32439284424723) (lf 13872528070709319761976) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980091067) (lf 3457359) (lf 16980091067) (lf 16980091067))) (node (node (lf 14161191059) (lf 14832804051) (lf 1884262) (lf 14161191059)) (node (lf 126455515504774) (lf 1941613) (lf 126455515504774) (lf 126455515504774)) (node (lf 2007225) (lf 139104060407996) (lf 2007225) (lf 2007225)) (node (lf 96718788228421268288176160) (lf 3359079) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 100065692762246) (lf 14564360392) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094009387) (lf 132507057856721) (lf 4094009387) (lf 4094009387)) (node (lf 35737953558569) (lf 3514795) (lf 35737953558569) (lf 35737953558569)) (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)))) (node (node (node (lf 10403045515) (lf 6241787981) (lf 3473791) (lf 10403045515)) (node (lf 6936696433977169445004) (lf 16242262243) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 62125695639569) (lf 1675407238955417684) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366643761306) (lf 3522871) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96216999387271) (lf 7583965201) (lf 105565330604086) (lf 96216999387271)) (node (lf 106113677893777) (lf 136905372803273) (lf 106113677893777) (lf 106113677893777)) (node (lf 12282388627) (lf 136905574121656) (lf 12282388627) (lf 12282388627)) (node (lf 139101174472861) (lf 3424599) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013756563) (lf 14564368533) (lf 2031736) (lf 12013756563)) (node (lf 32438747504683) (lf 139104396091627) (lf 32438747504683) (lf 32438747504683)) (node (lf 31339772796967) (lf 8658067569) (lf 31339772796967) (lf 31339772796967)) (node (lf 106115490054320) (lf 3539303) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 5973155863) (lf 190221686292506) (lf 5973155863) (lf 5973155863)) (node (lf 11142112670088899674150) (lf 132506990739632) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8120705081) (lf 3490067) (lf 8120705081) (lf 8120705081)) (node (lf 99135754527527676485877768) (lf 3391859) (lf 99135754527527676485877768) (lf 99135754527527676485877768))))))
set_option maxRecDepth 65536 in
private def p2045948 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118e215811d0871 0x47608e8121086d 0x474213811b0851 0x109e10381ee823b) (w 0xe421ebc41907ad 0x117a1ecc3d90816 0xeaa214c457056a 0xde41d644658832)) (q (w 0x119e2058408875b 0xfd6204840b07e9 0x10ca204c2990555 0xd6a219c1c7038a) (w 0x101a1bdc37b082e 0x106420b44698832 0x11b61eb840688d7 0x101a1edc37507b5))) (q (q (w 0x11be1ad846b88d6 0xfc21cbc469072d 0x3ac08844698832 0x11ce06580fe88e3) (w 0x76223ac1490335 0x10841ad44778236 0x70c0e2843c88f3 0x11f60d381d288f7)) (q (w 0xc4a005c00b0035 0xfe41db447f8642 0xee61e983b88903 0xf1a1b9c3730735) (w 0xddc1d3439b8832 0x120e20983a0878f 0x11821e3c3c70799 0xe6c207448586c2)))) (q (q (q (w 0x2440498006890f 0x107620e835a8913 0xe721c9c3750725 0x102c1df437786ee) (w 0x122e20c83ba877f 0xde41fe448d880e 0xde41ca43fd85ea 0x12460678172891f)) (q (w 0x117a249c4130821 0x5ee220844d02f6 0xe2a24ac3b103cd 0x9a21b8c0c306e2) (w 0x25c003438b8776 0x73421b43bb8132 0x11340e28440886f 0x126609281de892f))) (q (q (w 0xef41e4c4130791 0x12761ae845e8937 0x117a24fc36308bd 0xf02250c44d06ca) (w 0x9a415383db87b6 0x33c0a7816c8947 0x129e06782ae894b 0x105a254c0cf0221)) (q (w 0x6ac1ad81d708ca 0x105e15a82a683af 0x432232c29508b1 0xf4c21044ab81d2) (w 0x12b624f845a8843 0xc0a257c14702dd 0xfda103c207041a 0xa1c230437586ea))))) (q (q (q (q (w 0x8b417543f7885e 0xfd61fa83368963 0x1002259c11903b1 0x11a41f144018816) (w 0x6721f1c2f30596 0xdaa205c14d02aa 0xc7419a440d881a 0x12d60be845e863b)) (q (w 0xdae1b6836b0001 0xdb603a8073000d 0xcda1f9c49307e5 0xe3a1cbc165072e) (w 0x12e61d084b78826 0xea225dc0bb03c1 0xc6c1a5437986f2 0x8c01282d48753))) (q (q (w 0xed623483b4804b 0x11a618c81a306a9 0xd421fac3f505e9 0x12dc1ff44bd85be) (w 0xf9e1fc83e687ff 0xd461ab815906a1 0xf9225fc139031d 0xde40c644c18826)) (q (w 0xf9625b83e48987 0x10b225bc1b306a9 0x46608e843b0232 0xbca08ec2d90699) (w 0x96c0f7442d85b2 0x131610081ee8877 0x131e19e81570685 0x132618d82730669)))) (q (q (q (w 0xb2a265c0ed0221 0xff41ca44cd87ce 0x7940aa81e2872b 0x420683b087fb) (w 0x8040fc41e783ce 0xa3c0f682908403 0xa46130830e851f 0x5ba1d8c149062d)) (q (w 0x11ac19a413f827e 0xf2420d440d86b6 0x133e1ad827d08d7 0x83e107821303cd) (w 0x3600682050035 0x79a102c2b90605 0x66a109c24d0492 0xc42268c15302b2))) (q (q (w 0xddc1e144d38282 0x5341a0437782c6 0xd6c21083c289ab 0xd6a210c1f504d2) (w 0x10641c544d78836 0x1044209841a8717 0x504189441186b6 0xf0e1e983c28833)) (q (w 0xd6c0c983790845 0xe7e1d7839e86f3 0xebe1ad81630846 0x79220dc1a9031d) (w 0x107c1ad44d982ea 0x59a1fcc3f9083f 0x540b844db873e 0x4c06b44dd802e)))))) (q (q (q (q (q (w 0xd0206bc16d02de 0x1740b744df830e 0x138e07882d489c3 0x7e2269c32309a5) (w 0xaac272c2ad002e 0xe8420984d689cf 0x13a615c833c8743 0xf3220cc3230831)) (q (w 0x72421a43cd87a6 0xb440138216886b 0xe840c744eb85a6 0xe860d181de831f) (w 0x9fa1dbc3f9076d 0x7621fcc35b08d6 0x6141a0446b82f2 0x4660e7811889db))) (q (q (w 0x11f2265c0430995 0x76c252447d8386 0x75e1b081d683b7 0x142000c36f0001) (w 0xdf4028436f86fe 0xdf61c280c280a3 0x30a1bfc3870185 0xecc0ff40c38712)) (q (w 0xd6e211835a83ff 0x1421b4c42506d1 0xf4c1c140518826 0xdbe1e9836e8707) (w 0xdfa0ffc3d303fd 0xf44000437f87de 0xe161b0847c8003 0xc421c3c08b0835)))) (q (q (q (w 0xe26187824f00c6 0x133a1d9c3c909ad 0x8c07943d18422 0xfbe1bd83aa87a7) (w 0x104e19a848d04cd 0xc5a148c2570521 0x67212cc31104b2 0xfbc0ec441b812a)) (q (w 0x109612383128847 0xd5a23ec0c5055d 0x121c13f448d8366 0x104e0388412890f) (w 0xf721fdc3cd07f5 0x7d4151827d079a 0xfbc0ea44a58422 0x136608984d8899f))) (q (q (w 0x6a404584870695 0xe1c183827e890f 0x4400343078696 0x104e0be84128023) (w 0xf020f9c1f3041d 0xa5413282c707ce 0xf06125821103ea 0xc1a243c287090d)) (q (w 0x7ba183c2870116 0x8e2144c2890516 0x260fb82690012 0x8d2145c3250621) (w 0x12ea10dc21f0436 0x80c15641bf837e 0x53c0cf42038562 0x7d4132421f8342))))) (q (q (q (q (w 0xf4e1e9819c8977 0x7520fbc1f7041d 0x77a277c40d08d2 0x5c06a44f1830a) (w 0x5c200bc2ad0556 0x1d40698173029a 0x356136834081a7 0x109e12d822b084d)) (q (w 0xcfa279c2bf098d 0x6dc1aa44f58306 0x100418444f7864e 0x60c1a04309883a) (w 0x6d409e819c89f3 0x13f6154817089f7 0x80227fc147000d 0x92c25d4201802a))) (q (q (w 0x13e2280c4790786 0x7b413b44f98646 0x5240ce450383d2 0xc8c0a283128a0b) (w 0x14260aa83528a0f 0xc1a285c15506a9 0xb840f743078352 0x143e19483408a1b)) (q (w 0x782288c1eb0519 0x2ec0f14513830a 0x11be23783368a2b 0x100a072c0e50599) (w 0x92c13344038786 0x146612582648a2f 0x146e18d824b0825 0x147613e849b04d5)))) (q (q (q (w 0xd0228fc3c70321 0xc9c1aa4521864e 0x149619383528a47 0xfa2293c32506a5) (w 0x8c417e45298772 0x2f409742fd83de 0x14b60ac833e8a57 0xd02295c52b03c1)) (q (w 0x14c60f0852f82b2 0xa6a299c08b04fd 0x14d6075810f01a2 0x68229bc0e9033d) (w 0x45c1be453981de 0x45c061453b822a 0x9541874117822a 0xfc087453d84ba))) (q (q (w 0x1506075819e8a7f 0xbee15482fb021d 0xd522a1c255049d 0x49c0874545829e) (w 0x15260a2819a8a8f 0xb541698229042d 0x9e40f5827a8a97 0x9ee0a5819c84f3)) (q (w 0x1222a6c1bb03c1 0x11b4153400d801a 0xc8c1884049866e 0x67c02f819a854f) (w 0xcde002807680bf 0x8f411a821d05dd 0xf5c1f883dd0772 0x8f61ca8102843b))))))) (q (q (q (q (q (q (w 0x3021cac05b000d 0x3a410f40c1824a 0x153e067817088db 0x154622580e308b1) (w 0x58225cc4b90319 0x46c23541618272 0x12e625c810488d7 0xe5219bc003066d)) (q (w 0x154e0b8816d00ea 0x14322aac31308b9 0xc841c4450d840e 0xc8418884d50a7a) (w 0xb4c11482d48aaf 0x14f629e83888453 0x10fa2acc23f05e9 0x10ba219c433086e))) (q (q (w 0x135418844378356 0xd6a29ec53d09ab 0xe32261c1a70986 0x10d2073c0e70002) (w 0x7c008438d839a 0x67a008c10d0216 0x17c008401f8132 0xed411b4435833e)) (q (w 0xd6411f8211085a 0x156e0228006876b 0xbfc181822d05d1 0x156e021855a8abb) (w 0x66a0fcc20303f1 0x7c4158455f82aa 0x158e12b824e8ac3 0x112a2afc14d0abd)))) (q (q (q (w 0x72421f45658776 0xbfa21fc47b0892 0x84411a444985be 0x11ee1088236846b) (w 0x159e21c81cd0881 0x146e13983590a35 0x11c026822f0055 0x61c0d781e0845f)) (q (w 0x15ae0c381e48ad3 0x8fc14083fb05e5 0xb9a179c21105b2 0xd4c07582318462) (w 0x55c2af82e786aa 0x7840a6819a87f7 0x6722b6c1b30abf 0x11b22b7c1e1029a))) (q (q (w 0x50c0cc45718132 0x672084c109035e 0x25c058805b035e 0x1c08481e28333) (w 0x15ba084c0450086 0x6c604a84970362 0x15be24b81af0add 0xb522afc1af0abd)) (q (w 0x3ac2af42d581d6 0xc64212457388b2 0x125c2b98566884b 0x11841fb82f28ae7) (w 0xbce1ac845b0856 0xd64108823f07c5 0xbcc1a982d707c7 0x157c06e845b0856))))) (q (q (q (q (w 0x6c40d781e102ae 0x44c2b9856f010e 0x159c24b81250246 0x440ca81e28363) (w 0x159c24b856f0362 0x65624b81990023 0x66622a81c5088d 0x159c0d780970211)) (q (w 0x4624b81950022 0x42613d80610625 0x6561a9823106a9 0x6c60d783fb03c1) (w 0x8b410482f70485 0x3c009810e8413 0x8ac1464231872a 0xb02115c2610512))) (q (q (w 0xcfc1a08243841a 0x9160f6824484f7 0x56426880230339 0xad4178428d82a6) (w 0xbce0d981de8583 0x8ae1a9822b06ad 0xd4a17bc2b905fd 0x84414043fb85be)) (q (w 0x104e139841288ab 0x113224ec49d08c1 0x7242204485890a 0x157e0c283428393) (w 0x117a298c1850a61 0x9b4298856f84e6 0x15ce0e1844d0392 0x15ba2bac1c30899)))) (q (q (q (w 0x54c0b64577830a 0x15ee0a9816e8af3 0x15bc276857d8152 0x15cc0e4826d0aee) (w 0x8408544ed8aea 0x9742864021821e 0x42e1a1855d067e 0x92c28b84030619)) (q (w 0x12be03984ae8807 0x50e04b81430339 0x50c00380990a6d 0xd0c2b7450d835e) (w 0x294205457384da 0x15fe1dd80b08aef 0x143400384af092d 0x102c2bf80a508da))) (q (q (w 0xd7c216446d8776 0xea61ae83a8885b 0x11aa08ec35f0239 0x70c261446b838a) (w 0x4260a58108895f 0x12ba0a5c36708d5 0xa64272436186c2 0xa5415244098812)) (q (w 0x72e0e5843888d7 0x12be0c081bd03bd 0x2a261c18103bd 0x1cc09f44e583d2) (w 0x5a405481e4827f 0x5a60e4810f0aea 0x77c286c14f02dd 0x15d40e481690302)))))) (q (q (q (q (q (w 0x29c28641698396 0x7240c083fd03be 0x9ea053c57502d2 0x15fe0b88169819e) (w 0xb0e15682030585 0x10aa024c3590091 0x94424a423f847e 0xdac0ff82650662)) (q (w 0x1bc03e83c3080e 0xf741eb821d00d6 0x7420b84a30092 0x10a422b800703ea) (w 0xa441c4401d86b2 0x76276801c8093 0xb4c168802701e1 0x1f60c081e0804f))) (q (q (w 0x7fe05e80f1837a 0x35a10ec0bb0a99 0x3340034251829e 0x4fe09f82918aa6) (w 0x70c11f81230899 0xcfa091c1cb014e 0x5040b643318af6 0xc8c0b4816c87bb)) (q (w 0x8a417544078282 0xd641fa422985a6 0x48c053811309da 0xfd60c0844e85a7) (w 0x114a0fcc1f90561 0x7240e181810306 0xcfc12e827688a7 0x145c22e44958abe)))) (q (q (q (w 0xbd41f8848b0947 0x13b41ac84950566 0x101c03481230226 0xbb42ba8453014e) (w 0x14b2203c1c90396 0x2a429881e1041a 0x15d422981c9080e 0x54c0b4440788be)) (q (w 0x101c0b8816f08be 0xbb40e581c908a6 0xcb4091801c82d3 0x153c0b880c502d2) (w 0x1400181c90302 0x60409f40058396 0x160e581c9000a 0xfc41eb81f5082d))) (q (q (w 0x113c06282b505ea 0x70c1ac854f02e2 0x72c05381130392 0x760b480050246) (w 0xad40b980cf089d 0x740ba82d3029a 0x72c0e481c3000a 0xe2c1f8400582d2)) (q (w 0x7d4134401d83ea 0x14034801c827f 0x72c067845709da 0x2a40f0401d8392) (w 0x7421482f484d3 0xcb4091811306b2 0x72c05380cf02d2 0x53c134401d8392))))) (q (q (q (q (w 0x5b42ba80050247 0x7240b482d302ea 0x48c2ba42d3803a 0x740e183f502da) (w 0xb4c15a81c9000a 0xf7414f412382d2 0xb0c00384cb0302 0x1d42ba801d0246)) (q (w 0x5a4196800500e6 0x160e581c905da 0x116a00ec2110599 0x29c0e58575024a) (w 0x1640ce4005800a 0x29e16f848c80b3 0x10b2091c2cf05fd 0x44208ec11d07e6))) (q (q (w 0x4f40b7403f807e 0x70e12584a482d3 0xea20e4c0cf02d9 0xd2a0e5c35d0822) (w 0xf34207827f084a 0xe5a15ac47906f6 0x9ce0be827300e2 0x8e2166c13902c5)) (q (w 0x5540b742d38772 0x70e14a81c285eb 0x77c1a982f9067d 0xe2e15c8016865b) (w 0xe5e18583ff01fd 0xcb60de83270659 0xcb21d4c321067d 0x140b0432d830e)))) (q (q (q (w 0x141af841e82c3 0xf7605e81e287af 0x4420c7c005031d 0xc9c2504045808a) (w 0x1cc14843f3890a 0x112c21c816f051a 0x54c00281c7092e 0x1172148c44d02ae)) (q (w 0xffe23083f5864a 0xa4614883f308f1 0x5641468059000d 0x55c0b6816f0026) (w 0xc8c22e401382a6 0xd7c1938460880f 0xa42208c45b095a 0x54c0b7815904d2))) (q (q (w 0x5fc226426982ae 0x2a42b781e1081a 0xc64192849d08be 0x55c0a9816f02b2) (w 0x15bc2514291800a 0x54c0b780690522 0x8cc050429182ae 0xaf421781ef013e)) (q (w 0xfcc1258573090e 0x2a405681e10946 0xc8c194846108ba 0x9a41e18291064e) (w 0x35c03480130896 0x5640a9831902de 0xeba009c15702b6 0x27e22083f302f6)))))))) (q (q (q (q (q (q (q (w 0x4dc126806500a1 0x31c06480c30002 0x40408180e101be 0x22c1ad84d7091e) (w 0x10bc225803300e2 0x2f410e819d0856 0x159c21c8153014a 0x44c0f080130882)) (q (w 0x56e0ac815703be 0x99c1c3832f06d1 0xe641de83a702c6 0x934032805106de) (w 0x30c1bf8001026e 0x22c03880c70192 0x101a028c0df01c2 0x59c25a80658272))) (q (q (w 0x40c1c8837302ca 0x6a409c83fe8467 0xe3c24181910326 0x22c11980510202) (w 0x10bc019844b00e2 0x10ac052821d033a 0x56c20882ed0252 0x73c0f081df0226)) (q (w 0x10e40ab815902a6 0x14600984410ace 0xcd419981fd056d 0x42a0adc45f02f6) (w 0x64619382f70572 0x116c22b83e102b6 0x45408d80cb06e2 0x404082811301b2)))) (q (q (q (w 0x113421c81570632 0x1074233835b091e 0x11042b3805107e6 0x1940bd40d98026) (w 0x196220816502ce 0xa5c04f830b080d 0xdc400083d5026e 0x38407180df0186)) (q (w 0x31c20e84010632 0xe7c03280cb0192 0x27e22083f306b6 0x1174063c13906c1) (w 0x37e193832308c2 0x5ec166838507fd 0x27c06c80fd01be 0xd6c1d6839f00ca))) (q (q (w 0x4c22085670872 0x19602883f3089a 0x117c0bd856f0819 0xfcc00985670632) (w 0x254217409f80a2 0x59407e81d30356 0x37e1ad839f075a 0xacc1b882db05e1)) (q (w 0xe2c15683d508b6 0x115c1858293052e 0x3fc06280cb02be 0xd6c24784410872) (w 0x1074200841f06ea 0x88c16e40e18ace 0xdc41a5834907da 0x38408a811b03a2))))) (q (q (q (q (w 0x36420780df02ee 0xc8c230845d06f6 0x3cc162809f064e 0xa34268819d01ba) (w 0x54c18c80650896 0x11042b3843902b2 0x1441f9844d0026 0x1961e184a280a3)) (q (w 0x4c220807100a1 0x14628f82808027 0xdea01dc03b0955 0xae419f409f800a) (w 0x37e090855881b3 0x38618b8259049d 0x87207ec32309bd 0x53424c40ff830e))) (q (q (w 0x1425f4115829e 0x56e1908354826f 0x155a0afc139031d 0x5d40df41778532) (w 0x73e071818c8357 0x153c0b680210461 0x54c13d41d1819e 0x88e0ab850883fb)) (q (w 0xc0a118c3ef08ed 0x652119c2bb0482 0x5540b64241864e 0x42c17f416d829e) (w 0xfe075803e8217 0x9da126c35f08b5 0xd0419f825b041a 0x66e1e9819a84b3)))) (q (q (q (w 0x9a622681c70871 0x5c20c7c135031d 0x40c0ec80c502ea 0xa4615c8342851b) (w 0xa5e09c824b0619 0x6046808f0001 0x1582156c323067d 0x32c23542b7818a)) (q (w 0xb760ac831085b7 0xae423e42ff829e 0xc5e07184b88617 0xc9c194c25906a9) (w 0xcce0c18520865f 0x35a19ac09509f5 0x35e26981410532 0x5a21a1c0a50339))) (q (q (w 0x2540cf41698152 0x6040b481e0833f 0x1f60dd807c82d3 0x15320b4c1af02d1) (w 0x5642784349817e 0x82c00d434b825e 0x64a00dc0470096 0x140c64047800a)) (q (w 0x37e1b380de8097 0x1620c6c1830661 0xd8c160405980b6 0x82e0e384b28327) (w 0x142160c1550a19 0x141bc4051800a 0xc1e00283068663 0x73a166c0050599)))))) (q (q (q (q (q (w 0x7ac12241cf800a 0x6f409784c2848b 0xd8616c845886bf 0x117423083f70395) (w 0x4941fe41cb88be 0x98418943638872 0xda627f819c84c3 0xfbc105436f8372)) (q (w 0xeac277420b838e 0x14dc1b4437986f6 0x18e03184e086d3 0x6821bfc1530a89) (w 0x46c178438581d2 0xece1d98454870f 0x84404581a900a1 0x140c782b480a3))) (q (q (w 0x1460718050831f 0x10aa15ac32309d1 0xecc22c40b7816e 0x6a4045818e8767) (w 0xd861b0845a831f 0x1442119c1270465 0x46c0e943d383d2 0xf5605b844c8237)) (q (w 0x672130c25704c1 0x34429f43e1828a 0xfbe1b0846087db 0x10d21f9c0e9000d) (w 0x7560ea81130346 0x762126c24d08c1 0x8c23a41d583aa 0x3c08840238a0a)))) (q (q (q (w 0x3e0a3816b000e 0x99a0a3c1870a1d 0xd020ecc35906ee 0xa321bbc1830af2) (w 0x14e2146c3ad091e 0xd941bc43fd8132 0xde6051847086cb 0xac21ffc0a5043d)) (q (w 0x3442364411819e 0x109617a819c882f 0x9aa1fcc24b07f1 0xdcc1df8167056e) (w 0x121429284a0856f 0x55412c8350889f 0x1214250844f02b2 0x91c125855486a3))) (q (q (w 0x114e1e08456889f 0xe7c22b830b02c9 0x14741e781f103ea 0x1104142807104fa) (w 0x5340c18355089e 0xc2e1ac817502aa 0xd541e082ff08b9 0x96413684570536)) (q (w 0xc9c185834101b2 0x1164108836708b6 0xd9c22d82df05ae 0x12842428351089a) (w 0xa0e125828285ff 0x88e19382230681 0xe5a113c227042d 0xc2e1ac80cb0272))))) (q (q (q (q (w 0x59a0ecc13903b1 0x92c13543518272 0xb4411284ea86cf 0x63e143818e844b) (w 0x9fa143c3c304d5 0x53c1894397850a 0x133420f43c182b2 0x11ae0aa852c879f)) (q (w 0x93a156c1870559 0x3ac0ea447780c2 0x11f60a1800683ab 0x158a242c417021d) (w 0x42625b83130212 0x5160d98145064a 0x11da1e7c211079d 0x4421e447784ae))) (q (q (w 0x4bc0ef443d800a 0x6b60d6837c890f 0xda217ac13d05e9 0x3341dd82f5019a) (w 0x4f609e817285eb 0xeec1c242f585ea 0xbd40398075000e 0x444021800e86d3)) (q (w 0x3e17a836902d6 0x3e00780e906d9 0xcc217ac3610325 0x102c0df43318272) (w 0x6e40cf41bf812a 0xda60dc841a833f 0x89200fc0ef003d 0x119422b40ef8962)))) (q (q (q (w 0xd9e0fa8366844b 0x11e41bec1c70899 0xfbc1c3438585fe 0xe1e17f844d08b6) (w 0x116a20dc4370899 0xfe422e4437847e 0x1196054816e87f3 0x3ec13d80a906c5)) (q (w 0x63c00281ca8917 0x7240b7848b093a 0x53c0ac8461085e 0x112c0d181bd0376) (w 0x11920e4c1690302 0x15f41a941cb8282 0x8a417a845e88cb 0x5c40b7810703fa))) (q (q (w 0x11841eb83750152 0x116c22b829d08ca 0x153a0b8c1130396 0x130c0f081710152) (w 0x112c0c081c90932 0xdd41eb417182d2 0x9ec22b845f0326 0x116c089815903b6)) (q (w 0xd8c0f281e108c2 0x5a422580fb01e2 0x7260c0817105ae 0x44c04f83f10325) (w 0x15fc261845f093e 0x54c0a7845708b6 0x2a40b7854f022a 0x5c416b81810392))))))) (q (q (q (q (q (q (w 0xfe20b8c1690896 0x10bc002808b031e 0x12741fb844b08c2 0x144217419382d2) (w 0xfdc225845908c2 0x5c421c8181043a 0x114c22e405182d2 0xb5c17c84e708b2)) (q (w 0xdfc1a9829f07a6 0x5bc2b781530282 0x12bc19680a90176 0x60402880f1037a) (w 0x6f42be83fa80a3 0x130a078c18101e2 0xa74128802705f2 0x60406b80d9067e))) (q (q (w 0x5bc054851281af 0x64c06b815302b2 0x5a402880f1043a 0xcba028c18102e2) (w 0x12b412680d7837a 0x362078c0510302 0x105c23841918322 0x2f40b685128393)) (q (w 0x3f412182ac8397 0x79609a844e83b7 0x6ec03e80bf090d 0x554282407d8302) (w 0xbfa05fc14902de 0x73423940f181e2 0x6ee00283168303 0xa320fec35d0991)))) (q (q (q (w 0x3ac08641c7838e 0x4260d981088487 0x41616583e50209 0xd52128c08b085d) (w 0x1f40c9427b8026 0x9ea0c9c05102e2 0x64e0c98171037a 0x7fe0b881ff06bd)) (q (w 0x64c0b8807d051e 0xf24183407d80a2 0x27c26b840f0906 0x112c22e842f000a) (w 0x3fc0ff80f108c2 0x63c217419380fa 0x64a0c7c4610896 0x64e0b4807d03b6))) (q (q (w 0x4be09781cb00f9 0x1f4097816d09e1 0xd2c19f412f82e2 0x8fc019823d0566) (w 0x1f40c284630856 0x112c002845b018a 0x64c09780cf0872 0x2f4289416d81e2)) (q (w 0x1f40c2833f02b2 0xfdc04583f882e3 0xd24217800509a6 0x3c4225816d030a) (w 0x5c4154807d03fe 0x5a40c9812f02da 0x3c6174830080fb 0x13aa028c05100f9))))) (q (q (q (q (w 0xfbc1e7407d85d6 0x8da097c24d08b2 0x38c00e41698a52 0x96c21382fc803b) (w 0x5b61ed826a81c7 0x4da0b8c3230a79 0x9aa09bc533078e 0x1fe125851900fe)) (q (w 0x14ca0c2c1570a15 0x64e12585170936 0x72e10c8221058d 0x76e17b822d0409) (w 0x152205ac0b5085d 0x19423c41ff835e 0x8661e1826680cb 0x384030805d017d))) (q (q (w 0xb0a02ec1490762 0x92c0ec406181a2 0xfbc177845a81c3 0x146c22f82b9086e) (w 0x11041598359068a 0x9f41e5837508ae 0xd1405d80bd07ee 0x53424841d98496)) (q (w 0x10440fc84dd002a 0x540fc4221819e 0x80426340158562 0xa7c11042018556) (w 0x8b6002844a8443 0x684088816b08d9 0x3a607480430006 0x5ae0b980cd0775)))) (q (q (q (w 0x5aa0d0c4ff0849 0x5ae00781a109fe 0x3c0b580cd0279 0x3c04c80e8801f) (w 0x9a4002844b092e 0x441c6843c801f 0x3c0288566819b 0x8a40ff829c81d3)) (q (w 0x4f60758243024a 0x28e05181af0a81 0x34400f805f000d 0x90c238813d03ba) (w 0x14400880eb0146 0x3c1a280050896 0x4942ae40a381d2 0x9f40278280827b))) (q (q (w 0xc4017839b01ce 0xed41f180f707e2 0x10ac108811d085a 0x3ec002845906c2) (w 0x2ec1fb80a301d2 0x4405e82ed086e 0x3c1a28051045a 0x432018c113005f)) (q (w 0x11ec165802d01ba 0x10dc074848107ce 0x84401880bd05da 0x144116801105b2) (w 0x64041402d801e 0x2740d6836b00da 0x9f41a6804f0112 0xe041e5841508aa)))))) (q (q (q (q (q (w 0x1104017811f005a 0x84416c842b085e 0x2cc051835908b2 0x4405d83f7017a) (w 0x3c1a28051045a 0x10541d0834c8033 0x11640ba82d9005a 0xfdc05183590032)) (q (w 0x14411680110176 0x66018800f068a 0xfdc05181c303b1 0x14411680110176) (w 0xb6108800f068a 0x55c04b824f0625 0x6bc24c83e1022a 0x7b412280f0805f))) (q (q (w 0x14400880bd005e 0xb42ae402f824a 0x28c22c802f08ba 0xd14116845b024a) (w 0xb600780e90032 0xb4159813d08b5 0x3c07480a30032 0x9cc22f4019868a)) (q (w 0x344022402d8882 0xc61b68172805f 0x11608785470181 0x1502027c22b0601) (w 0xfa036c1b5012a 0x156c254403f81a2 0xdb2039c49100e6 0x1ce248807301da)))) (q (q (q (w 0x33c265814d0aa5 0x144226407380e6 0x2261db82348107 0x25e10482fb09d5) (w 0x25e04b812309cd 0x162005c00b009a 0x131c2b7404d836a 0x1224058405984da)) (q (w 0x65c19281088147 0x6cc0ef84350816 0x7fc19282e68183 0x3060d980c1024a) (w 0x1504012822705a9 0x1502012c4b70366 0xde204cc1b30132 0xa7404c800701a2))) (q (q (w 0x1504075805f004a 0x6c406081b3032a 0x2940d84025824a 0x4940d98153033a) (w 0x15dc0f14025804a 0x960d9802503be 0x156131805500cd 0x15402fc18702b9)) (q (w 0x1560d981bf033a 0x1540a6852b05e5 0x94193832d0366 0x144220405589ee) (w 0x21c1cb80a68133 0x58c09a819d0336 0xef4125839f0792 0x159c25a84a3078a))))) (q (q (q (q (w 0x26402880250366 0x51422e80550ade 0x128a053c09900e2 0x3461e180c180e2) (w 0x34421c81cd08f1 0x12b42b78099004a 0x960a280a700aa 0x127202ac56905fd)) (q (w 0x154417f80550ada 0x3741ff405581ba 0xbfa02ac0550aa2 0xf6416d40a7835e) (w 0x26417f40d18302 0x59c073c0710133 0x604065839106e6 0x54c06c84570132))) (q (q (w 0x4d41ac849d030e 0x11a074c2ff0226 0x120c04281cf013a 0x58c1ce83990706) (w 0x87425a842f0ade 0x9422581e10166 0x144220813506b2 0x1164074832d029a)) (q (w 0x11e07382ff00aa 0x9042564085849a 0x13a023c085008e 0x77a027c1e905ca) (w 0x53c02382ff029a 0xa8414d82a7008f 0xcc0dd4085893a 0x10ac042845d0272)))) (q (q (q (w 0x68c22c82ff017a 0x29c22580990196 0x60426c8160810b 0xe941d1839306e6) (w 0x32c17f81390096 0x27416e845c813b 0x2640238055010a 0x112c150829b0346)) (q (w 0xae42354085814e 0x21624e808508ae 0xae41c582ad053d 0x66c225409d80a2) (w 0x11c19f83190616 0x1164156845d052a 0x44c07d809d08ae 0x21424e818703be))) (q (q (w 0x2f602a809905fe 0xc5412a805700cd 0x117419180fd00be 0x115c05e82b301a2) (w 0x77c089809d0536 0x15407d8187043a 0x26424e8459008e 0xd5202bc08505fe)) (q (w 0xb940f781bd0656 0x5f4070406785fe 0x144220856f00e2 0x6f417f408585fe) (w 0x3840d58430813b 0x1c42b780850326 0x21617f80510882 0xbfc01983dd0855))))))))) (q (q (q (q (q (q (q (q (w 0x3461088104817b 0x8ec10881690595 0x342073c45900aa 0x1541ac84570196) (w 0xbfc028844108b2 0xb24149801681a3 0x44c080838f0982 0x3ec1ac82bb0606)) (q (w 0xbfc028845900aa 0x8e200bc0d101ce 0xfa406283b90ac2 0xd6410882cb020a) (w 0x116402a8305053e 0x9840f740d181a2 0x44c180804f00ce 0xb241f5848f0202))) (q (q (w 0x34422e828b0526 0x1541ac80e7002e 0x15c04e8459008e 0x2f4094842a802f) (w 0xd4a023c2ff0066 0xb5c07d809d0026 0x15c04e8047002e 0x6f41938195002f)) (q (w 0x93400b84ad05fe 0x6a409b4017802e 0x91c10c40478116 0x51c27981ee809f) (w 0x834171843a80ab 0xc9c19f835306aa 0x15e17f8187037a 0xaba033c47f08b9)))) (q (q (q (w 0x32c22b8291098a 0x112a045c099018a 0xdcc0b381390686 0xc8c22e809906b2) (w 0xbfc0c3815903c2 0xe440198102817b 0xbfa05ec359017a 0x61c17f405580aa)) (q (w 0x54c04580bc81a3 0x44c09480710856 0xcec12e83390216 0xbfc196809900aa) (w 0x9a045c50300ab 0x5c02a82e101f6 0xbfc06881e10686 0xc8c0458291053a))) (q (q (w 0x9e0a980d102b2 0x15601380d1067d 0x29c02f825f04ed 0x59c09a81390896) (w 0xd6428b83c5073e 0x34406c84570196 0xbfc15f8099004e 0x136a02fc05504da)) (q (w 0xa9418983df026a 0x14f413b829304aa 0x36422b80cb06b2 0xacc04c802701a2) (w 0x117202ac055057e 0x264038805500be 0x9e01380d10682 0x15c06885210499))))) (q (q (q (q (w 0x9e013824d002e 0xa1401280850895 0x156293845d06ae 0x5c256809d05be) (w 0x5e013849d05fe 0x1172013c05505fd 0xc4c038844b01c2 0x14422080250ade)) (q (w 0x5d40f7825705fe 0x12640ab811505ca 0x12b400b843905fe 0x14541e94027804e) (w 0x5c21c82ff024a 0x55c1aa8027095a 0x5c21c82ff0932 0x1560688027895a))) (q (q (w 0x9c1938329004d 0x9e17f81bd00aa 0x4941264055893a 0xbfc00b843900af) (w 0x9c126405f804e 0x1542b582fe810b 0x17c08680ab00be 0x1172045c0170872)) (q (w 0x14bc0ef409d89aa 0x214092805501a2 0x21617f80170872 0x95406883c103bd) (w 0x21417f820704ee 0x17c013824d00aa 0x1c409f845680bf 0x12c1d383c30322)))) (q (q (q (w 0x68c053844b0272 0xbfc068809903be 0x9b404580dd00aa 0x93402f845d010a) (w 0x10e40138057004e 0xd6c00bc2ff002e 0xc22025c39f004f 0xf9c16383d1068e)) (q (w 0x5c1088019083e 0x15e00b811a80ab 0x5c202fc01708f1 0x50422e40858532) (w 0x266188845c8117 0x1172053c30f08b9 0xc1414f40bd8532 0x34600b81d28197))) (q (q (w 0xbc206cc32108b9 0x52422e40e1802e 0x3a600b831c81cf 0x1172078c017075d) (w 0x5c1bd40f78832 0x40600b840c81fb 0x135a081c0170839 0x5c20f4105802e)) (q (w 0x42e00b83d08213 0xc1a08ac0170825 0xe2422e411b802e 0x47e27c845c823b) (w 0x27a091c0170a01 0x102422e409f802e 0x4a623a845c824b 0x117209bc3a908b9)))))) (q (q (q (q (q (w 0x56c22e413d8a0e 0x5060bb845c827f 0x11ba0a2c01702bd 0x5c1054147802e) (w 0x8e011845c8293 0x108a0a7c2b508b9 0x5c0e34157802e 0x56e00b833082b3)) (q (w 0x11720afc0170841 0x5c0ea41638a0a 0x126024845c82cf 0xfe205fc0bf08b9) (w 0x11720b4c305002e 0x11720b5c017031e 0x5c267417182e2 0x5de182822082e7))) (q (q (w 0xeca016c0170059 0x5c1184181802e 0x17602e845c831f 0x19600b830500c9) (w 0x30200bc0170111 0x21422e4089860a 0x26c08d816a810b 0x124c1e484830896)) (q (w 0x10bc2308019020a 0x30600c81988137 0x113208dc01908c1 0x64223416b838a) (w 0x64e0bc80f08033 0x156162822500a9 0x3c20b0c04b02c1 0x32c0fc41958272)))) (q (q (q (w 0xc25480cf01da 0x5e40ca40038086 0x40a021c451088a 0x4d42aa40ed877e) (w 0x65e0ba8156832b 0xb6407e83f101c1 0x512070c4470886 0xb342254145834a)) (q (w 0x8b4013839f0356 0x144012844100e2 0xb3404080648333 0x14038804b000a) (w 0x9f404681f68097 0xf0c1e6826b04fe 0x9c4137824b00be 0x140328285000a))) (q (q (w 0x62c08b80d08103 0x41d58401061a 0x5a4149809f0206 0x2c4020843909c6) (w 0xa1400382270122 0x24c058408d800a 0x1164069808d0072 0x2dc091810b08ae)) (q (w 0x1bc03d844d0496 0x1104040806900f2 0x2cc22580050096 0x64a025c199050a) (w 0xdbc066844100e2 0x2cc01e80390082 0x2dc1b48135012a 0x7c08584588073))))) (q (q (q (q (w 0x16c1f9839504d2 0x9642b78516803f 0x44205815301da 0x2c4034801f00ea) (w 0x2541b480b30072 0x664125819f0372 0x66422682850096 0xe605a844c803f)) (q (w 0x5d4078401f803e 0x1409c81bd03c2 0x2cc01280710896 0x7e00f80510882) (w 0x76a01ec3190329 0x544050404b824e 0x3540324075833a 0x6bc0ce807102a6))) (q (q (w 0x29402884410136 0x35c08d80bb030e 0x2242204079830e 0x144040c103077e) (w 0x9403c822d0ade 0x14411680808113 0x32c02282c2811b 0x2a405581c9082e)) (q (w 0x1440468081008b 0x15ba046c0790176 0x62046c08d00f2 0x15bc0404019839a) (w 0x10e400c8079013f 0x660288089011a 0xc6c08a40798ad2 0x1e4023844a8113)))) (q (q (q (w 0x1184125808908be 0xfdc0288441085e 0x1e6008822c808f 0x1e402380ff013d) (w 0xb32023c01900a2 0x5d4220844b00e2 0x40c1b981bd03c2 0x11c012801900a2)) (q (w 0x660238025045a 0x112c2208145085d 0x7ba023c251089a 0x112a03cc27503b6) (w 0xae402c4047808e 0x60c14840898ade 0xacc0ba8572811b 0xfc409080df02ae))) (q (q (w 0x33c1bb40a581fa 0x116c21580a504d2 0x20c1ea856f011a 0x840a68030816b) (w 0x10e4010c0cf03a2 0x117c0bf81488063 0xcc0ac40b78856 0x9c032842b00d2)) (q (w 0x2da05dc0fb0232 0xf541be80bb011a 0x6401880b50106 0x2ac05484848063) (w 0x116a008c43f0022 0x10ac0408089014a 0x641ea8011089a 0x5e40a4408d8062))))))) (q (q (q (q (q (q (w 0xf5422684410856 0x64018808d0872 0x11040b580808063 0x236018826d0032) (w 0x81c102824500f1 0x10e413480ba80f3 0x23404180790042 0xf54018826d04f2)) (q (w 0x1a40ac40218032 0x204019802700ca 0xc61ea844d0856 0xc2019c2b9098d) (w 0x6407d81310112 0x4ca018c0210226 0x64136856f0066 0xc2a940338042))) (q (q (w 0x2040418197019e 0xcc089801907aa 0xe01080310872 0x4ac018c07302ed) (w 0x5ac22080190042 0x112001c0190006 0x2e409381b70482 0x30421e80110392)) (q (w 0x10400c816b087e 0xfc00340118006 0x90403080068043 0x6dc0a180210196) (w 0x8600181270ae2 0xba019c0b9008d 0xa2201fc007059e 0xfc2a581070406)))) (q (q (q (w 0x904193852306a6 0x7040498091013e 0x8401980b1008e 0x49c02080110032) (w 0x3415840218006 0x3bc03e81070052 0x1102006c1270452 0x1c01780dd02b6)) (q (w 0x25404980910896 0x10405c80b1010e 0x75c21740078006 0x1c01c844d08c2) (w 0x4400c81130042 0x4bc0db847c800f 0x374023803b0486 0x28a010c041021a))) (q (q (w 0x112a017c0410172 0x131a019c17b02c2 0x25c174818501c6 0x81417b81910572) (w 0xee119810d0096 0x43c06280330881 0xc00880070082 0xacc01640338032)) (q (w 0xcc12180cb09ce 0xbc01082330076 0x1c1f6810f018a 0xc02080190022) (w 0x8bc272802a800f 0x461f6810f0036 0x3ac00ac0cb0029 0x44023821f020e))))) (q (q (q (q (w 0x2a400180410032 0x460038337015a 0x100a00ac06d0029 0x9b4010c4410272) (w 0x112c2b780208057 0x110406384608043 0xac0108223089a 0x112c06e8293059e)) (q (w 0xb614485228043 0xb0c00682030382 0x44400a80f50042 0xcdc05480690032) (w 0x49c0208011000e 0xac26340158006 0x152c15e82930057 0xc9c1aa82410512))) (q (q (w 0xaa4015402f8382 0xd44070402b8526 0xacc081804306e6 0xbc015800d0402) (w 0x49c089833700d2 0x112c04f8107018a 0x54083821f087e 0x2a400180410032)) (q (w 0x360088007015a 0x704050834f02b9 0x1a4010807d05a2 0x85c02d8053015a) (w 0x13407a801b0052 0x2a41f680770022 0xc020800d021a 0x640c48007066e)))) (q (q (q (w 0x434119800a802b 0xaf4016400b821e 0x5403e82010382 0x13407a800b0042) (w 0x43403b801b0052 0xcdc008800d07da 0x10400380690152 0xada001c0030032)) (q (w 0x92c14b829300e2 0x110409c81030802 0x6400184330896 0x2e0bc844c800f) (w 0x68c043828500e9 0xa0c13e80b30072 0x116c107814b00ae 0x92c032827104de))) (q (q (w 0x9c1d68385079a 0x59406480f10276 0x1104081837300e2 0x1104003800b089a) (w 0x6400184330872 0x1c402c8064800f 0x6400182b90866 0x10cc04f8441000e)) (q (w 0xaaa001c0190006 0xc6415984bd0196 0x1e22f8101028e 0x9f422f80e903e5) (w 0x1ac0f88007050a 0x92c032851900de 0x402003c10308ce 0x116c22f805708d2)))))) (q (q (q (q (q (w 0x116a005c027075a 0x1c005801f031e 0x1e1c283cd0786 0x15bc003817f08bd) (w 0x5fc0fe8460800f 0x1c22f810308ce 0xae400984f4800f 0x20c00380fb025a)) (q (w 0x642005c0190006 0x4c1a0400d8306 0x1f41c3401184da 0xd04194827703da) (w 0xb0415982bd02a6 0x145c034818d02de 0xe141e180fb0022 0x2c006810906ea))) (q (q (w 0x6404180070306 0x13f40c6400b8006 0x2c008851700d2 0x1c1c283c30306) (w 0x64001808301f6 0xe0188002800f 0x9a400180070871 0x17a001c0190006)) (q (w 0xfbc1634007850e 0x91c033400b8526 0x3c41e1813504ce 0x1102006c07100be) (w 0x5d4136800d0306 0x1406c8137067a 0xa241288180801b 0x112c002800d057a)))) (q (q (q (w 0xdaa002c13f050a 0x8b2006c037006a 0x612008c11b004a 0x22c0b7855508ee) (w 0x44007401387ea 0xa8c227816c801f 0xd041598071029a 0x5c420384c70526)) (q (w 0x21422b81f50882 0xa6c203809c8023 0x264120800a802b 0x53c1a0814d02aa) (w 0x130400a8459080e 0x4422c81050422 0x2e136856f001e 0x115c0fa8071000d))) (q (q (w 0x1104005824b0006 0x9b408f400b801e 0x56007805e8023 0x3c200cc00f01f9) (w 0x3c080401b801e 0x860078102803f 0x48a013c00f0209 0x3c0a34029801e)) (q (w 0xb600783648057 0x57a017c00f02ad 0x3c0b34031801e 0xd600781728067) (w 0x1a00bc00f002d 0xf400d4007801e 0x18c2a1400f803e 0xde08f80f70306))))) (q (q (q (q (w 0x5201dc21501c9 0x79a01ec1f505a6 0xa0c13e808f0436 0xd9c035806f041e) (w 0x9c4001845703ea 0xf0c1dc824b04de 0xcca01fc015079a 0x14ea020c56f04da)) (q (w 0x83c21c803d001a 0x1ac0378033005e 0x7d41b3845900fe 0x9c4001845700aa) (w 0x541e1824b04de 0xfc22580190756 0x144226804108c2 0x7d40018456801b))) (q (q (w 0x1c4003c24b000e 0x1a006c00d0882 0x15bc008800d00f6 0xa422b40078016) (w 0x2fa005c0070006 0x39c1fe836d0026 0x116c05e8428801b 0x118401684490092)) (q (w 0xacc18c8113034e 0xac00f802f006a 0x106a008c45f0896 0xdb405f8035012a) (w 0x39c00683fd08c2 0x5fc00580070022 0x36028844d08be 0x99c13f806f0001)))) (q (q (q (w 0x69c18f824904a6 0x2bc29a80f28003 0x8c0b181290aca 0x1014000844b00ba) (w 0x3e40d183710186 0xf0c1e680db0226 0xac00f802f006a 0x2c003800d002a)) (q (w 0x144226845f02fe 0x4940f5811c8003 0x22c227400d817a 0x541e184570976) (w 0x10e4149801c8023 0x84a009c4a70556 0x29c149803b0396 0x99400b824703f6))) (q (q (w 0x844004801303e2 0xc64008800d08b2 0xee41e184c10566 0x54013802b003e) (w 0x5fc003844b08be 0xcd4005808308be 0x602880010072 0x1c400a804f001d)) (q (w 0x1c22f844102fa 0xdc000c0010016 0x99c0f2801a8013 0x1134220807102f2) (w 0x22006c0150786 0x1c401840098016 0x1c203800c801f 0x2600480010016)))))))) (q (w 0x2e22b800f0881 0x940a081bd0009 0x3fc09e809a800b 0x1c41338247000a) (w 0xc01083bf0882 0x240288001000e 0x144003800a8003 0x10012))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2045948 : (runProg 5 (evenMask 217) (s2045948,get4 s2045948 0) p2045948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h48 h55 h59 h61 h76 h79 h90 h95 h97 h111 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2045948 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1827 98),Z3837,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u12 Z584 12),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R Z1153 u55 55),(R (R Z2909 u119 119) u128 128),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u90 Z1421 90),Z3436,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1917 34),Z3885,(R u65 Z232 65)⟩,⟨Z720,Z2594,Z720,Z720⟩,⟨Z1202,Z2992,Z1202,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),Z3591,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z334 79),Z2056,(R (R Z4041 u48 48) u112 112),(R u79 Z334 79)⟩,⟨(R (R Z829 u76 76) u112 112),(R (R Z2696 u84 84) u114 114),(R (R Z829 u76 76) u112 112),(R (R Z829 u76 76) u112 112)⟩,⟨(R u90 Z1265 90),(R (R Z3120 u123 123) u128 128),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u90 Z1545 90),Z3721,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2160 98),(R (R Z4140 u48 48) u112 112),(R u65 Z450 65)⟩,⟨Z1037,Z2782,Z1037,Z1037⟩,⟨(R Z1363 u59 59),(R u63 Z3268 63),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3800,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1837 98),Z3860,(R u1 Z99 1)⟩,⟨(R u45 Z627 45),Z2374,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1158,(R (R Z2933 u59 59) u61 61),Z1158,Z1158⟩,⟨(R (R Z1445 u76 76) u84 84),Z3495,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨Z288,(R u98 Z1937 98),Z3903,Z288⟩,⟨(R u111 (R u79 Z757 79) 111),Z2624,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1228,(R u90 Z3007 90),Z1228,Z1228⟩,⟨Z1510,Z3596,Z1510,Z1510⟩⟩,⟨⟨Z401,(R u45 (R u43 Z2065 43) 45),Z4050,Z401⟩,⟨Z934,(R (R Z2722 u55 55) u61 61),Z934,Z934⟩,⟨Z1274,(R Z3199 u61 61),Z1274,Z1274⟩,⟨(R u63 Z1566 63),Z3735,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z512,(R (R (R u43 Z2195 43) u47 47) u59 59),Z512,Z512⟩,⟨Z1063,(R (R Z2804 u86 86) u114 114),Z1063,Z1063⟩,⟨Z1375,(R Z3290 u48 48),Z1375,Z1375⟩,⟨(R u98 Z1735 98),Z3808,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 (R u39 Z1866 39) 45),Z3874,(R u65 Z126 65)⟩,⟨(R u79 Z645 79),(R (R Z2379 u109 109) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1471 u61 61),Z3539,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1948 98),Z3959,(R u39 Z307 39)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2646 u119 119) u123 123),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1233 u84 84),(R Z3092 u59 59),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z1529,Z3632,Z1529,Z1529⟩⟩,⟨⟨Z429,(R u34 Z2125 34),Z4075,Z429⟩,⟨Z962,(R (R Z2747 u119 119) u125 125),Z962,Z962⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z3224 u125 125) u128 128),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1617,Z3756,Z1617,Z1617⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z2232 12) 43),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2881 u55 55),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3328,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z3826,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R u34 Z1906 34),Z3881,(R u12 Z146 12)⟩,⟨(R u79 Z658 79),Z2525,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1190,Z2965,Z1190,Z1190⟩,⟨(R Z1494 u95 95),Z3574,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z4025 u48 48) u112 112),(R u79 Z328 79)⟩,⟨(R u79 Z805 79),Z2678,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1248,Z3111,Z1248,Z1248⟩,⟨Z1536,Z3686,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2151 98),(R (R Z4136 u48 48) u112 112),(R u65 Z443 65)⟩,⟨(R u18 Z971 18),Z2755,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u63 Z3236 63),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1631,Z3787,Z1631,Z1631⟩⟩,⟨⟨(R u12 Z571 12),(R (R (R Z2272 u76 76) u107 107) u112 112),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u18 Z1087 18),Z2898,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u12 Z1400 12),Z3339,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3830,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z3840,(R u65 Z24 65)⟩,⟨(R u12 Z586 12),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1154 u55 55),(R (R Z2910 u119 119) u128 128),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u90 Z1424 90),Z3437,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1922 34),Z3886,(R u65 Z237 65)⟩,⟨(R u79 Z752 79),(R (R Z2615 u55 55) u59 59),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1216,(R u90 Z2995 90),Z1216,Z1216⟩,⟨Z1500,Z3593,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2058 u103 103) u112 112),Z4045,(R u79 Z340 79)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R Z2699 u84 84) u114 114),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 Z1267 90),(R (R Z3122 u123 123) u128 128),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 Z1557 63),Z3722,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2161 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1038,Z2787,Z1038,Z1038⟩,⟨(R Z1364 u59 59),(R u63 Z3269 63),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3801,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1838 98),Z3861,(R u65 Z117 65)⟩,⟨(R u45 Z628 45),Z2375,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1453,Z3496,Z1453,Z1453⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1942 98),(R (R Z3909 u48 48) u112 112),(R (R Z298 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2641 u119 119) u123 123),(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u90 Z3010 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1516,Z3614,Z1516,Z1516⟩⟩,⟨⟨Z403,(R u45 (R u43 Z2076 43) 45),(R (R Z4056 u48 48) u112 112),Z403⟩,⟨Z935,(R (R Z2724 u55 55) u61 61),Z935,Z935⟩,⟨Z1280,(R Z3200 u61 61),Z1280,Z1280⟩,⟨(R u63 Z1568 63),Z3738,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R (R u43 Z2196 43) u47 47) u59 59),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1064,(R (R Z2805 u86 86) u114 114),Z1064,Z1064⟩,⟨Z1381,Z3317,Z1381,Z1381⟩,⟨(R u98 Z1736 98),Z3809,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 (R u39 Z1867 39) 45),Z3875,(R u65 Z128 65)⟩,⟨(R u79 Z646 79),Z2488,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1182,(R (R Z2961 u123 123) u125 125),Z1182,Z1182⟩,⟨(R Z1473 u61 61),Z3540,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1949 98),Z4017,(R u39 Z310 39)⟩,⟨Z777,Z2647,Z777,Z777⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z3093 u59 59),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z1530,Z3658,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z2134 34),Z4077,(R u65 Z434 65)⟩,⟨Z963,(R (R Z2748 u119 119) u125 125),Z963,Z963⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z3225 u125 125) u128 128),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1628,Z3763,Z1628,Z1628⟩⟩,⟨⟨(R u79 Z550 79),(R u43 (R u12 Z2233 12) 43),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2883 u55 55),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3333,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3827,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R u34 Z1910 34),Z3882,(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z671,(R (R (R Z2537 u81 81) u97 97) u114 114),Z671,Z671⟩,⟨Z1191,Z2966,Z1191,Z1191⟩,⟨(R (R Z1495 u95 95) u125 125),Z3575,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z329,Z2011,Z4030,Z329⟩,⟨(R u79 Z806 79),Z2679,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1251,Z3113,Z1251,Z1251⟩,⟨(R u90 Z1538 90),Z3716,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2154 98),(R (R Z4137 u48 48) u112 112),(R u65 Z446 65)⟩,⟨(R u18 Z983 18),Z2768,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z1643,Z3789,Z1643,Z1643⟩⟩,⟨⟨(R u12 Z572 12),(R (R (R Z2274 u76 76) u107 107) u112 112),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1129,Z2904,Z1129,Z1129⟩,⟨Z1401,Z3341,Z1401,Z1401⟩,⟨(R u34 Z1811 34),Z3831,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1829 98),Z3849,(R u65 Z28 65)⟩,⟨(R u12 Z588 12),Z2329,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1155 u55 55),Z2912,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1427,Z3488,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1932 98),Z3890,(R u65 Z238 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2616 u55 55) u59 59),(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1217,(R u90 Z2998 90),Z1217,Z1217⟩,⟨Z1503,Z3594,Z1503,Z1503⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2059 u103 103) u112 112),Z4046,(R u79 Z343 79)⟩,⟨Z917,Z2700,Z917,Z917⟩,⟨(R u90 Z1268 90),Z3177,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 Z1560 63),Z3724,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1043,Z2793,Z1043,Z1043⟩,⟨(R Z1366 u59 59),(R u63 Z3271 63),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3803,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1839 98),Z3866,(R u65 Z118 65)⟩,⟨(R u45 Z637 45),(R (R Z2377 u109 109) u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2938 u59 59) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1469 u61 61),Z3524,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z3914,Z300⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2642 u119 119) u123 123),(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R (R Z1230 u84 84) u86 86),Z3071,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z1520,Z3619,Z1520,Z1520⟩⟩,⟨⟨Z404,(R u45 (R u43 Z2077 43) 45),(R (R Z4070 u48 48) u112 112),Z404⟩,⟨Z960,(R (R Z2726 u55 55) u61 61),Z960,Z960⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z3201 u61 61),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u63 Z1571 63),Z3739,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u12 Z520 12),Z2223,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1065,Z2859,Z1065,Z1065⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3817,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u39 Z1868 39),Z3877,(R u65 Z129 65)⟩,⟨(R u79 Z647 79),Z2499,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1184,(R Z2962 u123 123),Z1184,Z1184⟩,⟨Z1481,Z3543,Z1481,Z1481⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R u39 Z1979 39) u47 47) u55 55),Z4018,(R u39 Z316 39)⟩,⟨(R u12 Z789 12),Z2652,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨Z1235,(R Z3094 u59 59),Z1235,Z1235⟩,⟨(R u90 Z1532 90),Z3680,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2145 98),Z4078,(R u65 Z437 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2752 u119 119) u125 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3226 u125 125) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1629,Z3774,Z1629,Z1629⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2270 u107 107) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2884 u55 55),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1394,Z3335,Z1394,Z1394⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3828,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩⟩,⟨⟨⟨Z194,(R u34 Z1911 34),Z3883,Z194⟩,⟨Z677,(R (R (R Z2538 u81 81) u97 97) u114 114),Z677,Z677⟩,⟨Z1192,Z2968,Z1192,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),Z3578,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z2014 39),Z4034,(R u79 Z331 79)⟩,⟨(R u79 Z811 79),Z2681,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u90 Z1262 90),(R (R Z3118 u123 123) u128 128),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u90 Z1539 90),Z3718,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2157 98),(R (R Z4138 u48 48) u112 112),(R u65 Z447 65)⟩,⟨Z1023,(R Z2776 u50 50),Z1023,Z1023⟩,⟨(R u90 Z1337 90),(R u63 Z3265 63),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1646,Z3791,Z1646,Z1646⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1135,(R (R Z2906 u119 119) u128 128),Z1135,Z1135⟩,⟨(R u12 Z1404 12),Z3403,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u34 Z1813 34),Z3832,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1836 98),Z3858,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z618,(R u45 Z2339 45),Z618,Z618⟩,⟨Z1156,Z2922,Z1156,Z1156⟩,⟨(R u90 Z1433 90),Z3493,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1936 98),Z3900,(R u65 Z239 65)⟩,⟨(R u79 Z755 79),(R (R Z2619 u55 55) u59 59),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1218,(R u90 Z3004 90),Z1218,Z1218⟩,⟨Z1504,Z3595,Z1504,Z1504⟩⟩,⟨⟨Z400,Z2064,Z4049,Z400⟩,⟨Z922,(R (R Z2721 u55 55) u61 61),Z922,Z922⟩,⟨Z1273,Z3194,Z1273,Z1273⟩,⟨(R u63 Z1562 63),Z3733,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R Z1044 u17 17),(R (R Z2802 u86 86) u114 114),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1367 u59 59),(R u63 Z3273 63),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3806,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 (R u39 Z1854 39) 45),Z3873,(R u65 Z125 65)⟩,⟨(R u45 Z638 45),(R (R Z2378 u109 109) u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1470 u61 61),Z3538,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 Z1944 98),(R (R Z3952 u48 48) u112 112),(R u39 Z304 39)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2645 u119 119) u123 123),(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R (R Z1231 u84 84) u86 86),Z3090,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1527 90),Z3620,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z2112 u97 97) u107 107) u109 109),Z4073,(R u1 Z424 1)⟩,⟨Z961,Z2733,Z961,Z961⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3220,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1606,Z3741,Z1606,Z1606⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z2227 12) 43),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1069,(R Z2880 u55 55),Z1069,Z1069⟩,⟨(R (R Z1390 u95 95) u123 123),Z3325,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3823,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3880,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1187,(R (R Z2964 u123 123) u125 125),Z1187,Z1187⟩,⟨Z1490,Z3572,Z1490,Z1490⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R u39 Z1982 39) u47 47) u55 55),Z4019,(R u39 Z319 39)⟩,⟨(R u12 Z794 12),(R Z2670 u50 50),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1247,(R Z3096 u59 59),Z1247,Z1247⟩,⟨(R u90 Z1533 90),Z3684,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z2148 98),(R (R Z4135 u48 48) u112 112),(R u65 Z441 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2753,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z3227 u125 125) u128 128),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1630,Z3784,Z1630,Z1630⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z2271 u76 76) u107 107) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u18 Z1081 18),Z2897,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1399,Z3337,Z1399,Z1399⟩,⟨(R u43 (R u39 Z1764 39) 43),Z3829,(R u43 (R u39 Z1764 39) 43),(R u43 (R u39 Z1764 39) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u34 Z1916 34),Z3884,(R u65 Z231 65)⟩,⟨Z718,(R (R (R Z2539 u81 81) u97 97) u114 114),Z718,Z718⟩,⟨Z1201,(R (R Z2990 u26 26) u50 50),Z1201,Z1201⟩,⟨(R (R Z1497 u95 95) u125 125),Z3579,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z332,(R u39 Z2021 39),Z4035,Z332⟩,⟨Z817,Z2690,Z817,Z817⟩,⟨(R u90 Z1264 90),(R (R Z3119 u123 123) u128 128),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z1542,Z3719,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2158 98),(R (R Z4139 u48 48) u112 112),(R u65 Z449 65)⟩,⟨Z1025,Z2781,Z1025,Z1025⟩,⟨Z1343,(R u63 Z3266 63),Z1343,Z1343⟩,⟨(R (R Z1654 u95 95) u128 128),Z3792,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1151 u55 55),(R (R Z2907 u119 119) u128 128),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u12 Z1413 12),Z3408,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z1824,Z3835,Z1824,Z1824⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2045948 ok2045948)
