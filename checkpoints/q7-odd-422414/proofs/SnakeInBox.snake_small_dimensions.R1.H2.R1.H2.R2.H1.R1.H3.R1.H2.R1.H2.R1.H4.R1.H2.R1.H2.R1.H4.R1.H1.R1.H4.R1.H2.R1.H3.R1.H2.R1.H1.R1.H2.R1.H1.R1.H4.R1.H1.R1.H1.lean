import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2546760 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 1679561) (lf 85771570872336) (lf 17314168838)) (node (lf 50031738724379) (lf 50033618231379) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879653543) (lf 133606435250403) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 3309867) (lf 12685058227) (lf 12685058227))) (node (node (lf 43431850270727) (lf 14027399367) (lf 113260301500446) (lf 43431850270727)) (node (lf 85837127663781805736280076) (lf 1761367) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128654538801323) (lf 1630361895557480490) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352037526) (lf 3342667) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7674566190327676371080) (lf 129207314800843) (lf 113262180548666) (lf 7674566190327676371080)) (node (lf 87421510402190) (lf 120960977551514) (lf 87421510402190) (lf 87421510402190)) (node (lf 11142112669538808283150) (lf 133605831098546) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366643826842) (lf 3539297) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 3691175943) (lf 12322848423588720590862) (lf 3691175943) (lf 3691175943)) (node (lf 1417385) (lf 778319) (lf 1417385) (lf 1417385)) (node (lf 11879653521) (lf 3326211) (lf 11879653521) (lf 11879653521)) (node (lf 12684992669) (lf 3424633) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 13423149193) (lf 1630279) (lf 119856431841296) (lf 13423149193)) (node (lf 50031738707979) (lf 14698586323) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416524425) (lf 1892455) (lf 12416524425) (lf 12416524425)) (node (lf 16443154581) (lf 3359031) (lf 16443154581) (lf 16443154581))) (node (node (lf 25840603750411) (lf 14564335817) (lf 1294366) (lf 25840603750411)) (node (lf 1302559) (lf 12617996332616565440534) (lf 1302559) (lf 1302559)) (node (lf 4094042157) (lf 129758144315562) (lf 4094042157) (lf 4094042157)) (node (lf 3825655849) (lf 3424599) (lf 3825655849) (lf 3825655849))) (node (node (lf 1728661) (lf 6241787981) (lf 119860592590926) (lf 1728661)) (node (lf 2214846481) (lf 6241869901) (lf 2214846481) (lf 2214846481)) (node (lf 96218744414351) (lf 25233883192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1548349) (lf 3424615) (lf 1548349) (lf 1548349))) (node (node (lf 12282224791) (lf 114363102445710) (lf 12282224791) (lf 12282224791)) (node (lf 1368103) (lf 6376087583) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228309039) (lf 3375485) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 5033287691) (lf 12027664488512367419398) (lf 100066027552796) (lf 5033287691)) (node (lf 120407194837147) (lf 16309215443) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438747488267) (lf 127558852821190) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835849238) (lf 3506491) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 96217938927759) (lf 1663051) (lf 1425454) (lf 96217938927759)) (node (lf 86441664369572614550765582) (lf 118211594469526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15906218155) (lf 1990771) (lf 15906218155) (lf 15906218155)) (node (lf 12416639145) (lf 3391835) (lf 12416639145) (lf 12416639145))) (node (node (lf 1466523) (lf 14832771277) (lf 1753174) (lf 1466523)) (node (lf 270365) (lf 761941) (lf 270365) (lf 270365)) (node (lf 96218677297294) (lf 778303) (lf 96218677297294) (lf 96218677297294)) (node (lf 4094124077) (lf 3285391) (lf 4094124077) (lf 4094124077))) (node (node (lf 1261038684136980500) (lf 5436465225) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 10847144907794660253702) (lf 193520355475488) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 133603213615283) (lf 3391773) (lf 133603213615283) (lf 133603213615283)) (node (lf 1548473) (lf 3506557) (lf 1548473) (lf 1548473)))) (node (node (node (lf 112710479126669) (lf 117661570236615) (lf 1277980) (lf 112710479126669)) (node (lf 12550660251) (lf 16443416787) (lf 12550660251) (lf 12550660251)) (node (lf 129204361732267) (lf 15638003880) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107859607) (lf 3547567) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 95668115996815) (lf 58829979607051) (lf 117659958689846) (lf 95668115996815)) (node (lf 88521357582479) (lf 12765570287955624935450) (lf 88521357582479) (lf 88521357582479)) (node (lf 1433647) (lf 1666395090623021106) (lf 1433647) (lf 1433647)) (node (lf 11584834534455803985946) (lf 3408225) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1237015) (lf 44535523139599) (lf 1917034) (lf 1237015)) (node (lf 10805829789) (lf 121510733389981) (lf 10805829789) (lf 10805829789)) (node (lf 11879702697) (lf 3195139) (lf 11879702697) (lf 11879702697)) (node (lf 12685107381) (lf 3424627) (lf 12685107381) (lf 12685107381))) (node (node (lf 32437673631771) (lf 114912858284177) (lf 32437673631771) (lf 32437673631771)) (node (lf 127005875364007) (lf 1859683) (lf 127005875364007) (lf 127005875364007)) (node (lf 16308953267) (lf 3490079) (lf 16308953267) (lf 16308953267)) (node (lf 1515681) (lf 3441023) (lf 1515681) (lf 1515681))))) (node (node (node (node (lf 1543626759) (lf 1745097) (lf 86871082516496) (lf 1543626759)) (node (lf 32437673615371) (lf 63228026216531) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524455) (lf 15705358563) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 3326251) (lf 16443154611) (lf 16443154611))) (node (node (lf 25840603766799) (lf 14564270279) (lf 117658348077086) (lf 25840603766799)) (node (lf 6936696433977169445004) (lf 1540282755446358086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128655344107691) (lf 129207851638955) (lf 128655344107691) (lf 128655344107691)) (node (lf 100617260679318) (lf 3359055) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674638256168252850312) (lf 128656686547147) (lf 119859250413626) (lf 7674638256168252850312)) (node (lf 1318945) (lf 120410617757850) (lf 1318945) (lf 1318945)) (node (lf 97318524510375) (lf 2007157) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366643761306) (lf 3162467) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5838921751) (lf 113813078204559) (lf 5838921751) (lf 5838921751)) (node (lf 1482921) (lf 778271) (lf 1482921) (lf 1482921)) (node (lf 1466419) (lf 3449251) (lf 1466419) (lf 1466419)) (node (lf 4228341815) (lf 3449251) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 2885787659) (lf 47834058006599) (lf 1179664) (lf 2885787659)) (node (lf 10404224882845128286218) (lf 16309199059) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 15637881001) (lf 1612345848116297766) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 3424567) (lf 1499191) (lf 1499191))) (node (node (lf 43432789794827) (lf 15638077641) (lf 100067235512366) (lf 43432789794827)) (node (lf 17044242358287) (lf 118761685926086) (lf 17044242358287) (lf 17044242358287)) (node (lf 11879686315) (lf 129207784521898) (lf 11879686315) (lf 11879686315)) (node (lf 3825655849) (lf 3490135) (lf 3825655849) (lf 3825655849))) (node (node (lf 1269911) (lf 14027432139) (lf 126457662455886) (lf 1269911)) (node (lf 270367) (lf 761947) (lf 270367) (lf 270367)) (node (lf 96768768688294) (lf 7852630077) (lf 96768768688294) (lf 96768768688294)) (node (lf 33539064504349) (lf 3457383) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 14429708439) (lf 113813011087502) (lf 14429708439) (lf 14429708439)) (node (lf 30239724216359) (lf 6376054815) (lf 30239724216359) (lf 30239724216359)) (node (lf 102816619602099) (lf 3383707) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228309023) (lf 3391869) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 2885902347) (lf 127007486189767) (lf 102265050841116) (lf 2885902347)) (node (lf 12550643867) (lf 16309248211) (lf 12550643867) (lf 12550643867)) (node (lf 58827831894059) (lf 127558852821158) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 3522875) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 113810124972175) (lf 50033081294923) (lf 133052584837166) (lf 113810124972175)) (node (lf 86441664369572064459407374) (lf 14564360392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15906250925) (lf 1666395641519816786) (lf 15906250925) (lf 15906250925)) (node (lf 101717040857256) (lf 3490139) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 1728667) (lf 15906611405) (lf 126458467762266) (lf 1728667)) (node (lf 2214830097) (lf 761933) (lf 2214830097) (lf 2214830097)) (node (lf 1450033) (lf 25636356158) (lf 1450033) (lf 1450033)) (node (lf 4094124061) (lf 3482023) (lf 4094124061) (lf 4094124061))) (node (node (lf 1261038684136980488) (lf 5436465169) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 100617059377319) (lf 1585318752055590944) (lf 100617059377319) (lf 100617059377319)) (node (lf 16308936883) (lf 3359007) (lf 16308936883) (lf 16308936883)) (node (lf 1548465) (lf 3359103) (lf 1548465) (lf 1548465)))) (node (node (node (lf 112161729937549) (lf 126457663258823) (lf 95668115193886) (lf 112161729937549)) (node (lf 14698143899) (lf 14832836821) (lf 14698143899) (lf 14698143899)) (node (lf 129205167038635) (lf 1925227) (lf 129205167038635) (lf 129205167038635)) (node (lf 100617327796375) (lf 3178821) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 113260302041231) (lf 12175328513094859710474) (lf 119858981978166) (lf 113260302041231)) (node (lf 87971601793174) (lf 121510733439179) (lf 87971601793174) (lf 87971601793174)) (node (lf 25841409253391) (lf 134156727894226) (lf 25841409253391) (lf 25841409253391)) (node (lf 11584834533905444192282) (lf 3440993) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 2080563207) (lf 44535523106831) (lf 133056611369066) (lf 2080563207)) (node (lf 10805829777) (lf 121510666338508) (lf 10805829777) (lf 10805829777)) (node (lf 97318524493969) (lf 3227907) (lf 97318524493969) (lf 97318524493969)) (node (lf 12685107373) (lf 3539315) (lf 12685107373) (lf 12685107373))) (node (node (lf 50029859676187) (lf 114912791199888) (lf 50029859676187) (lf 50029859676187)) (node (lf 100067236446375) (lf 63229100089443) (lf 100067236446375) (lf 100067236446375)) (node (lf 16308986035) (lf 3522847) (lf 16308986035) (lf 16308986035)) (node (lf 1450145) (lf 3473791) (lf 1450145) (lf 1450145))))) (node (node (node (node (lf 4764852231) (lf 1745101) (lf 102264245534736) (lf 4764852231)) (node (lf 50029859659787) (lf 133605092925651) (lf 50029859659787) (lf 50029859659787)) (node (lf 15637749927) (lf 16242229475) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 3457327) (lf 16443187381) (lf 16443187381))) (node (node (lf 43432789811215) (lf 15638012103) (lf 119857371365406) (lf 43432789811215)) (node (lf 8117288054694580748428) (lf 1540282755446358038) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094009387) (lf 129758144512202) (lf 4094009387) (lf 4094009387)) (node (lf 1515577) (lf 3359063) (lf 1515577) (lf 1515577))) (node (node (lf 1237141) (lf 128657491853515) (lf 1523770) (lf 1237141)) (node (lf 2214846493) (lf 1810525) (lf 2214846493) (lf 2214846493)) (node (lf 97318524510351) (lf 958579) (lf 97318524510351) (lf 97318524510351)) (node (lf 846779546229620890) (lf 3342691) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 30238650327047) (lf 114363102478534) (lf 30238650327047) (lf 30238650327047)) (node (lf 1482925) (lf 6376087639) (lf 1482925) (lf 1482925)) (node (lf 32439284441139) (lf 3482023) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341807) (lf 3187075) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1812062219) (lf 56630687948871) (lf 86871887822876) (lf 1812062219)) (node (lf 10671595675) (lf 133605361377491) (lf 10671595675) (lf 10671595675)) (node (lf 1400875) (lf 1612345298024710182) (lf 1400875) (lf 1400875)) (node (lf 11437260579666835947558) (lf 3522871) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 43432789794823) (lf 15638143177) (lf 117659421818926) (lf 43432789794823)) (node (lf 86441664369572614550798358) (lf 118761685926038) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992683) (lf 7315742765) (lf 12684992683) (lf 12684992683)) (node (lf 466999) (lf 3539287) (lf 466999) (lf 466999))) (node (node (lf 1466519) (lf 14832738507) (lf 1687630) (lf 1466519)) (node (lf 2214846481) (lf 6241869853) (lf 2214846481) (lf 2214846481)) (node (lf 96768768688270) (lf 208914994659388) (lf 96768768688270) (lf 96768768688270)) (node (lf 4094124085) (lf 3391851) (lf 4094124085) (lf 4094124085))) (node (node (lf 14429905047) (lf 1712209) (lf 14429905047) (lf 14429905047)) (node (lf 30239724199943) (lf 6375989279) (lf 30239724199943) (lf 30239724199943)) (node (lf 133602945179827) (lf 3522841) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228243487) (lf 3416479) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 5033385995) (lf 127008023060679) (lf 119857237147676) (lf 5033385995)) (node (lf 14698127515) (lf 14564368595) (lf 14698127515) (lf 14698127515)) (node (lf 10994736874783114616842) (lf 1044962122311188646) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 101717107957927) (lf 3277119) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 113811198713999) (lf 58829979639883) (lf 102266795671606) (lf 113811198713999)) (node (lf 88521357615255) (lf 1794139) (lf 88521357615255) (lf 88521357615255)) (node (lf 12684992653) (lf 1666395641519816754) (lf 12684992653) (lf 12684992653)) (node (lf 11584834534455804051498) (lf 3318163) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 1728691) (lf 15906480269) (lf 1785946) (lf 1728691)) (node (lf 270353) (lf 761885) (lf 270353) (lf 270353)) (node (lf 26941189365777) (lf 3162371) (lf 26941189365777) (lf 26941189365777)) (node (lf 4094074909) (lf 3359091) (lf 4094074909) (lf 4094074909))) (node (node (lf 1269787) (lf 5436416017) (lf 1269787) (lf 1269787)) (node (lf 127005338443943) (lf 193520355377184) (lf 127005338443943) (lf 127005338443943)) (node (lf 12550856883) (lf 3440927) (lf 12550856883) (lf 12550856883)) (node (lf 1548449) (lf 3383707) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1171471) (lf 126458200129735) (lf 100066161770526) (lf 1171471)) (node (lf 120409073901723) (lf 16443449557) (lf 120409073901723) (lf 120409073901723)) (node (lf 129205167055019) (lf 59930564976683) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135846) (lf 3342661) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 113261375783055) (lf 120410416455883) (lf 126456051843126) (lf 113261375783055)) (node (lf 87971601793166) (lf 120960977617098) (lf 87971601793166) (lf 87971601793166)) (node (lf 11142112670088899674126) (lf 134156727894194) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 103916399648939) (lf 3490145) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3691241495) (lf 12322848423588720623686) (lf 1982578) (lf 3691241495)) (node (lf 10805813393) (lf 778331) (lf 10805813393) (lf 10805813393)) (node (lf 11879702673) (lf 3260675) (lf 11879702673) (lf 11879702673)) (node (lf 12685107357) (lf 3252619) (lf 12685107357) (lf 12685107357))) (node (node (lf 32437539397643) (lf 114912791167120) (lf 32437539397643) (lf 32437539397643)) (node (lf 126455515512999) (lf 194621209362531) (lf 126455515512999) (lf 126455515512999)) (node (lf 4094107701) (lf 3178789) (lf 4094107701) (lf 4094107701)) (node (lf 103366442483872) (lf 3506559) (lf 103366442483872) (lf 103366442483872))))) (node (node (node (node (lf 2751602697) (lf 14228750536) (lf 113259361976336) (lf 2751602697)) (node (lf 50031738740763) (lf 133605361361107) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637815465) (lf 16242262243) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 3522863) (lf 16443220149) (lf 16443220149))) (node (node (lf 43433863553039) (lf 13490512009) (lf 126454441230366) (lf 43433863553039)) (node (lf 8117414157133615939732) (lf 1540282755446259734) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3020251149) (lf 129758144512170) (lf 3020251149) (lf 3020251149)) (node (lf 3825655861) (lf 3408215) (lf 3825655861) (lf 3825655861))) (node (node (lf 1466517) (lf 128657491869899) (lf 133053390143546) (lf 1466517)) (node (lf 2214846493) (lf 6241869909) (lf 2214846493) (lf 2214846493)) (node (lf 97318524477583) (lf 16443408564) (lf 97318524477583) (lf 97318524477583)) (node (lf 102816283967642) (lf 3359079) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447049751) (lf 114363102478478) (lf 47832447049751) (lf 47832447049751)) (node (lf 12081004712) (lf 6376087631) (lf 12081004712) (lf 12081004712)) (node (lf 63225878454323) (lf 3514795) (lf 63225878454323) (lf 63225878454323)) (node (lf 4228341791) (lf 3219847) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 2885804043) (lf 47834057990151) (lf 95667980976156) (lf 2885804043)) (node (lf 102815008792731) (lf 14698602707) (lf 102815008792731) (lf 102815008792731)) (node (lf 32438747504683) (lf 127008828350631) (lf 32438747504683) (lf 32438747504683)) (node (lf 11437260579666835947542) (lf 3391803) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 43433863667727) (lf 14564270217) (lf 119858445107246) (lf 43433863667727)) (node (lf 86441664369572614550798350) (lf 118761685827734) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11611234445) (lf 15906472108) (lf 11611234445) (lf 11611234445)) (node (lf 12416639157) (lf 3359067) (lf 12416639157) (lf 12416639157))) (node (node (lf 1728663) (lf 15906480331) (lf 119861129461846) (lf 1728663)) (node (lf 2214830097) (lf 6241869853) (lf 2214830097) (lf 2214830097)) (node (lf 96768768655502) (lf 208914457788476) (lf 96768768655502) (lf 96768768655502)) (node (lf 33539064438813) (lf 3457387) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 118209782210711) (lf 5436465229) (lf 118209782210711) (lf 118209782210711)) (node (lf 56628540203047) (lf 193520355475536) (lf 56628540203047) (lf 56628540203047)) (node (lf 12550840499) (lf 3244315) (lf 12550840499) (lf 12550840499)) (node (lf 11732412989545260630046) (lf 3441021) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 42333143965709) (lf 127008023109831) (lf 128653330300956) (lf 42333143965709)) (node (lf 120409073885339) (lf 14832804051) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816082665643) (lf 127008761233574) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107957911) (lf 3350935) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 113811198828687) (lf 50033081278475) (lf 113261912113206) (lf 113811198828687)) (node (lf 88521357615247) (lf 12765570287955625000986) (lf 88521357615247) (lf 88521357615247)) (node (lf 15906349229) (lf 1666395641519685682) (lf 15906349229) (lf 15906349229)) (node (lf 11584834534455804051482) (lf 3375457) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 3557007381) (lf 1695823) (lf 1884262) (lf 3557007381)) (node (lf 88521357631633) (lf 121510733455517) (lf 88521357631633) (lf 88521357631633)) (node (lf 11879702701) (lf 3187075) (lf 11879702701) (lf 11879702701)) (node (lf 4094009373) (lf 3391859) (lf 4094009373) (lf 4094009373))) (node (node (lf 17044376608779) (lf 114912858316945) (lf 17044376608779) (lf 17044376608779)) (node (lf 127005875314855) (lf 193520221159456) (lf 127005875314855) (lf 127005875314855)) (node (lf 133603213631667) (lf 3473695) (lf 133603213631667) (lf 133603213631667)) (node (lf 1515697) (lf 3408255) (lf 1515697) (lf 1515697)))) (node (node (node (lf 17043571204103) (lf 7047028807) (lf 102265185058846) (lf 17043571204103)) (node (lf 14698373275) (lf 16443482325) (lf 14698373275) (lf 14698373275)) (node (lf 102266259734699) (lf 1630362445917274154) (lf 102266259734699) (lf 102266259734699)) (node (lf 101167352135830) (lf 3342663) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 113261375897743) (lf 129206509478091) (lf 1490998) (lf 113261375897743)) (node (lf 87971601760398) (lf 120960977617050) (lf 87971601760398) (lf 87971601760398)) (node (lf 11142112670088899641358) (lf 134156727763122) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 103366643826858) (lf 3514795) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5838725143) (lf 12322848423588720623630) (lf 5838725143) (lf 5838725143)) (node (lf 160532187676712) (lf 778327) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879686289) (lf 3293443) (lf 11879686289) (lf 11879686289)) (node (lf 12685058205) (lf 3375481) (lf 12685058205) (lf 12685058205))) (node (node (lf 50029725442059) (lf 1728595) (lf 50029725442059) (lf 50029725442059)) (node (lf 126456052383911) (lf 194621209395299) (lf 126456052383911) (lf 126456052383911)) (node (lf 7852236853) (lf 3211559) (lf 7852236853) (lf 7852236853)) (node (lf 178126521466952) (lf 3539327) (lf 178126521466952) (lf 178126521466952))))))
set_option maxRecDepth 65536 in
private def p2546760 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a22fc229040d 0xf1a230c26b0442 0xfd41b943c787ea 0x118e02581c086e7) (w 0xeea114c2290565 0x119e1f0846587c6 0x2c4234c373076d 0x11b61fe835288d7)) (q (w 0x2c4237c37906ce 0xdac1f9835288e3 0xf7a239c3df06d7 0xfd41f943df87ea) (w 0xbd41f9c353076e 0xc341b283ca88eb 0x11de081819e8797 0xaf21c4c3df0711))) (q (q (w 0x41418c43df8482 0x117e125845e88f3 0x9de13b8279040d 0xdea23dc4610439) (w 0x5dc0cf437b86d2 0x11fe0bb81be88fb 0x120622a82cd0831 0xdda239c4730691)) (q (w 0x9a21bbc38507a6 0x12c05e44838412 0x21c0574485817e 0x1226089813c890f) (w 0xa14156829d0675 0x6160c28346850b 0x7ac065805d0161 0x12360fc80be8917)))) (q (q (q (w 0xee222fc29508bd 0x2f2247c3eb07da 0xefc1de4491806e 0xe2e1b1838a8927) (w 0xedc1d7c3f5075d 0x125e1f6838e892b 0xe121fcc3f906a5 0xf8c1d4436586ca)) (q (w 0xe921bac3750933 0xf4c1fd43a587ea 0xe1a1c2c353070a 0xe941db438786d2) (w 0x12761f683ea8937 0x7fa1b3c36706f1 0xdc06043798736 0x12860fc80ba893f))) (q (q (w 0x1a4251c09b0175 0x129e16f82f2894b 0xedc1d1c3f50745 0xec2255c2610953) (w 0xadc1d383b187da 0x12b61808340874f 0x7b409f83770161 0xdde1df83fc827f)) (q (w 0xff60ec816b037d 0x6ca257c175033d 0xf62070c0e101ca 0x92c12241b387c6) (w 0xf561fa83d48497 0xafc161824d0485 0x114a1fac03707b3 0xbda258c43b01de))))) (q (q (q (q (w 0xd8c1f742f788ce 0x9a21b1c3e1069a 0x36405d43e184da 0x12ce1f2835487df) (w 0x12d606f800106fa 0x5021ebc3ed07ad 0xd5400044b78226 0x4ac091435586ae)) (q (w 0xb7417084488247 0xb861b483928257 0xbdc1abc1ad0691 0xda602c80c085ef) (w 0xafa1c9c04f0175 0xf4c1e744b9813e 0x406080814c879f 0x6d21e6c3ed0799))) (q (q (w 0x3bc0c643d385c2 0x12f612082c28977 0xac415682230435 0xf261f183c8897f) (w 0x9aa1f1c47701f9 0xdc1334477842e 0x93612682be8983 0xaba261c09b0181)) (q (w 0xdc135445f88be 0xf8e1f181a2898b 0x7fc00084b30735 0x12ce0b284b48737) (w 0x68a263c187068d 0xa7c19d44c982ee 0x992143c287057e 0x11a417844cb8482)))) (q (q (q (w 0x93612682c288d3 0x1336175805f0159 0xbc2267c34508e5 0x8dc1cd44d187e6) (w 0x90c15e42338466 0xb0c19181c689a7 0x89c0044323813a 0xbd2084c109044f)) (q (w 0x2b226ac2a70936 0x2b226bc08703ce 0xac226cc1e700f2 0xb2c15c44db842e) (w 0x406080815089bb 0x137e15b849505e1 0xbc2048c0910179 0x2c21d4c3a908ca))) (q (q (w 0xeaa232c2a506ea 0xa9c1bbc35306ee 0x138e23784d689c3 0x1342272c3f706a5) (w 0xb2c26844e785aa 0xfac1f683f689d3 0xe740ff43eb86a6 0xe760f5842a83ff)) (q (w 0x2ea1fbc3fb06a5 0xefc1d543fb8186 0x19c0f584e08757 0x6ec17083fe89c3) (w 0xe641c641bb86a6 0xd4c0c783ff071b 0x13b603181ad09d7 0xef41df83f1069d)))))) (q (q (q (q (q (w 0xe340c943bd85e2 0x86e10d82aa87e3 0xcec1a08183068d 0x13be07e819c8307) (w 0xbca278c3010305 0x126415244f3892a 0x11e418b43bb8776 0xfb427244798622)) (q (w 0x13d60dc838f871e 0x126e153849b05dd 0x13de12f84a905e5 0x12ac17a44f9804a) (w 0xece1df83b28957 0x6da1dfc067031d 0xe7420d438f871e 0x106e0ee81c0873b))) (q (q (w 0x13405d44fb811e 0xaae10b82aa89fb 0x122a27fc29f098d 0xba426b448b85c6) (w 0x137616e84dc89af 0x13a226ac2df09a9 0xb7c24d44e985ba 0x137e16e84de8937)) (q (w 0x21afc35f0001 0xd64000436186c2 0xd6e1ad800086b3 0x37a000c35d0001) (w 0xe540f740df86fa 0xd4e1ff835283df 0xdb21aec3ed06e1 0xf941e1436d8732)))) (q (q (q (w 0xd661f3835886e3 0x21adc3dd06b5 0xed41af400187a2 0xdf61cb838286bf) (w 0x13821b0c39706c1 0x13c1f1438385d6 0x7040968120872b 0xe5e029812d838e)) (q (w 0xe6619e82990681 0xed6107820b0735 0x67a1e1c46f0159 0xafa1e8c17900d2) (w 0xf76152807504fe 0xa921f2c131065d 0xd8c1a443e780c6 0x17c064846486c7))) (q (q (w 0xa9c00e84828193 0xe5602a839487db 0xd821ffc2f90671 0x98412e80110006) (w 0x119611182b28023 0x1b419f82b1053a 0xd3424782f08907 0x1386068840e891f)) (q (w 0x89618b82250625 0xb021ddc3bb05e1 0x1440cf450180a6 0x141610682a28a07) (w 0xd321cbc055072d 0x46c0e145078392 0xb5c103450983b6 0x94c1f242d785b2))))) (q (q (q (q (w 0xbca16cc3250656 0x140415e43e587e6 0x6fc02881c2857b 0x141614185048a03) (w 0x174056437786ee 0x94612882068a17 0x2f215bc0ab056d 0xaf206bc03301ae)) (q (w 0x8f415e450d85b2 0x4c6098811e8a1f 0xa6614f829907bd 0xb02286c2410a19) (w 0xd141a6451185ae 0x8b611684788a27 0x2c2233c46705e1 0x14415f447980ce))) (q (q (w 0xa4403682ac8a2b 0xa4c04f82c28a2f 0x141e1a185068a33 0xab211fc23f04c9) (w 0xd0c19f42658522 0x14760bd81c68a37 0x141e0e08507067d 0x136a155c04f0555)) (q (w 0xc4228fc0530096 0xa0c152422d845a 0x148e14182a28a43 0x2ea292c17b0381) (w 0xb541de452780d2 0x14a616a848e877b 0x2fa295c34506c5 0xc8c1a040338066)))) (q (q (q (w 0xac413182c28647 0x4740e3452d851e 0x14c604183608a5f 0x71a299c09d0585) (w 0x137a0c0c1c30302 0xa5419d4535859a 0x3fc0a8433b853a 0xa0c1d340ff8202)) (q (w 0x48c0a841018a46 0xdc1344123829e 0xe9e07a814a82a3 0x14de0ed81d901cd) (w 0x29405381350035 0x1ec17480ae8037 0x296109820680f7 0xafa09ac0d30819))) (q (q (w 0x10a229cc2070536 0x93429c453b85c6 0xac415682230a73 0x130e03584c28447) (w 0xb0c160829704a1 0x92c13442218442 0x94622f82688497 0x12fa14bc06b0945)) (q (w 0xa341a0445f851e 0x5ec19182428a7b 0x682191c09d049a 0xb7c228453f81f2) (w 0xc5c08280fa8a83 0xb7422a40fb8622 0xcac098832485bb 0xc4603580ba8263))))))) (q (q (q (q (q (q (w 0x14ec16f806b08a1 0x14ec25182dc864b 0x8841334325864a 0x85c07d422184d6) (w 0xcde1eb83368947 0x136a2a1c1690319 0x94610b847704a2 0x11de29d84c305b9)) (q (w 0xb022a2c1d30831 0x2e422f42d985b2 0x4ac23b83250a76 0xab410a85388a8f) (w 0x2dc14785398562 0x11dc05c85470256 0x14b2095c3250a76 0x4ac19280b9016e))) (q (q (w 0x2de16e853b08ee 0x2e604d804f0181 0x672095c263062d 0xc960d082dd809a) (w 0xcfa05bc0b70a81 0x7340da4477809e 0xcd20e6c1e302ca 0x93c195433585f6)) (q (w 0xbc201432b864e 0x8c2034027804e 0x982013c0270842 0x7a420e4261841a) (w 0xbc238440783da 0x14ee03382a48a5b 0x106225dc4bb0861 0x1506222842900f2)))) (q (q (q (w 0xd4a2a3c2d505e1 0x13cc15c43d387a6 0x71a279c351059a 0xa0c26f4549813a) (w 0xe76203839c89bf 0x101e19e83990309 0x20411a827309e5 0xd2623383488a97)) (q (w 0x2fc233c03701f9 0x9cc11a84f68a9b 0x89410c44f786a2 0x153e02881a28433) (w 0x12322a8c2730899 0x136c233448d80de 0x154e0f2843088cf 0x3442094555888a))) (q (q (w 0x12fc07c85548aaf 0x68c246810308ce 0x40e037805300a2 0x1bc07c84c1097d) (w 0x40c03784a088cf 0xd4413984aa8207 0x78e0f1843e891b 0x972081c4450206)) (q (w 0x234188425d846a 0xc4604c83108943 0x27414783f50985 0xd1417b43f5823a) (w 0x13401e80c085ef 0x10bc0f4843a8957 0x13061a88348885f 0x40e08181f90621))))) (q (q (q (q (w 0x10fc261c1e90861 0x10e40f4842c8aab 0x15660f4843e885b 0x10da2adc04d0381) (w 0xea4290455d841a 0x14aa1d4c3510866 0x12e4162852b835a 0xe7405d8433009e)) (q (w 0xc8a215c1c90856 0x5ec28c812d0482 0xe7421580bb009e 0xe7405d855b0ab2) (w 0xea428d8362825b 0x103c16781ad09c2 0x13ec0e4843f03d2 0x10b4096842f0ab6))) (q (q (w 0x13c02680590622 0x2641ce80bb073a 0x13f40e0412d873a 0xd8e04c80bc8647) (w 0xc8a1c9c39307b1 0x141c22d439d8132 0xbcc1dc852b093a 0xd4406a855109ee)) (q (w 0x120400e844d0816 0x10fc05d804f08aa 0x6f40ee81c90062 0xdc08e8393073a) (w 0x4b604c812d06c6 0x26409684fd038d 0xe4e0f58428825b 0x4b6096839d887e)))) (q (q (q (w 0x9ee13d820104f9 0x103213ec2350571 0x101c0cf43a981a2 0xcf41cc83468773) (w 0xbec1e583f6881b 0x1a42a785268797 0x41c082814e881f 0x8041228460820b)) (q (w 0xae424a84a6820f 0x1314134823104da 0x142a100c2e5006e 0x26406040c5818a) (w 0xb1415f8480848b 0xdf61be83a08857 0x14ea1d0c05f0871 0xb94290442d85d6))) (q (q (w 0xba61748486885f 0x11e2219c2e70a09 0xb9c1bb443985d6 0x34e069854a86ef) (w 0xf9a064c2eb0191 0x79c17442df85be 0xbae172852285d3 0x4021f3c1eb0871)) (q (w 0x741b4410185ca 0x10e624684d505cb 0x137a22dc2c5057d 0x90411044618102) (w 0xef61a883bc88f3 0x6c4243c1af01cd 0xc341e282fe892b 0xe941e380110866)))))) (q (q (q (q (q (w 0xbbc24d83b70746 0x15425f401186a2 0x14a217fc103033e 0x234293430d86a2) (w 0xf1e1068438878b 0x1182219c1070439 0x40c2814439859a 0xc4c112831888c3)) (q (w 0x4640bc8306844b 0x68c0d88225092a 0xc660a581e30342 0x1a424dc1e70851) (w 0x123218cc1e30632 0x68c02880bb0186 0x114422b8069041a 0xdc081840b089a))) (q (q (w 0xc640f1849b0062 0x78c192814f003a 0x1bc1e384508633 0x9cc06181e3016a) (w 0x1a4281852680df 0xf1e0f1849b016b 0xd44226826108a1 0xedc1d1845704c3)) (q (w 0x23400e848105de 0x153405d80bf0136 0xd441e381990206 0x78c18c80f901e6) (w 0xc424241038936 0x153422682730816 0x2d40cc80f901e6 0x126c08181e30632)))) (q (q (q (w 0x117424a83d08207 0x115408384390232 0x118404d821d08a2 0x5440a68069093e) (w 0x10642058551006e 0x78c18c80f904da 0x40c06d80d90186 0x804118847a820f)) (q (w 0x114422a82cd09e6 0x127c03a84610136 0x420a8c069006e 0x8c42338451041a) (w 0x14d416684f304fe 0x115c07480d30102 0x982008c1e301f2 0x26c06082ff003a))) (q (q (w 0x9ec226801108aa 0x3e422b806902a2 0x36420c81e30632 0xedc1d180db0816) (w 0xd4408180c305ea 0x1a417f4011820e 0x79c008842881a7 0x40e08f83268023)) (q (w 0x460f280110861 0x41e193832b065d 0x47e0ab815901cd 0x140a0a8c219062d) (w 0x666034849f00d2 0x5640f2c4870649 0x440f180f902ae 0x6bc0cc42018aa6))))) (q (q (q (q (w 0x78c0088553023e 0x30403780bc8333 0x80422b815d0816 0x442a98199089a) (w 0x1bc0a381e480df 0x154c0ac815703c6 0xb34080406f8022 0x115420c845d041a)) (q (w 0x26c04683d108a2 0x1134100845701a6 0x47c0d780750332 0x78c008855300de) (w 0xff2008c1e70852 0x1302037c0e50242 0x5ac07340d385aa 0x47e1a2845c8203))) (q (q (w 0xd8203bc07706c1 0x76c280416b80b6 0x41c09983268333 0x78e036819e8267) (w 0x144a0f2c27f08b5 0xe9a0f3c0b707d6 0x834210420182b2 0x87608e82008433)) (q (w 0x39a130c169031d 0x3bc21b427b8362 0x1e420a42ff8896 0x134218bc0af05d2) (w 0x442a14319816e 0xd4602e83a08657 0xe3a1d0c28d0445 0x46c23f438f8022)))) (q (q (q (w 0x7c40d7827b0237 0xe9e14e818484f7 0xf1e0bc8477033d 0xcba1f5c04d08ed) (w 0xbc09f425584aa 0x28c00c82da827f 0x7b42144019814e 0x6fc0ca814a87fb)) (q (w 0x10e605b836a832b 0xc9c08381370a01 0xb440ff4137823a 0x41411242d385a6) (w 0xd4421141058626 0x3e416e853e8897 0x116e14984b885bb 0x1402230c0310179))) (q (q (w 0x119e08e821d0a6e 0x140223bc2410579 0x12c23e447b83ea 0x9ee0bb827b0a5e) (w 0x4b413d84670609 0x9ee08e813708f6 0x77404780d90645 0xef606883bc8647)) (q (w 0xae2233c08306a9 0xd5218ec34f063a 0x124c178434f80ca 0x1e416a81b70722) (w 0x1e6171801103a6 0x6320dbc1cf01bd 0x64a0c6c1ab01d6 0x37a055c1410156)))))))) (q (q (q (q (q (q (q (w 0x74407680eb08ce 0x6ec0da81cd0156 0xd4c170838d070e 0x3ac25940ab8022) (w 0x736087811101da 0x73e008811307a5 0xc820e8c1130369 0xb8e17d84e5079a)) (q (w 0xdaa1c8c02f05d1 0x3cc192436b8022 0xd36165834c879b 0x102a1e9c01d07cd) (w 0x9423844678aa2 0xb2c139844888f7 0x102223ec2f105ea 0x3dc19244098596))) (q (q (w 0x113c033843a81ef 0x11fe1b3807a889f 0x22a242c169071d 0x702045c35b06de) (w 0x31c18b417182e2 0x11242128415005e 0x334200435b8886 0x1ec1ad436f818e)) (q (w 0x1114089845880f7 0xdbc09a8402882b 0x1104017841e826b 0x1ee03d841286df) (w 0x32c1d44317862e 0x121e10684568753 0x115218bc3fd062d 0x10021c8c4450722)))) (q (q (q (w 0x1ea246c0d101aa 0x106203dc41f06de 0x32c201436f85aa 0x1204268440381aa) (w 0x126e0688418883f 0x11a6165846909ad 0x57e06e815f03f9 0xfe41e1849907b9)) (q (w 0x12641f643dd80be 0x4c21f6c3f908e2 0xb141ee41318482 0x11d413683ec87bb) (w 0x1104234844887db 0x1276165845488d3 0xf7606583dd09a1 0xf7208dc1db0235))) (q (q (w 0x14b422443dd87fa 0xfb402f80cb09d2 0x17c06583fd07ba 0xa140cd853c87bb) (w 0xa34180822509e2 0x129e0bc81e28337 0x80e101829d0435 0x61210dc33b0565)) (q (w 0x65c25f42038406 0xa340cbc203067e 0x81414f84d28407 0x129c2284205830a) (w 0x66c101429f87ba 0xace0bc833e8407 0x11441468203040a 0x1142101c3dd053e))))) (q (q (q (q (w 0x1340d0420587ba 0xcee0d880f6853f 0xa3419d806d097d 0x13ba101c203040a) (w 0x612102c0fd053e 0x66c10282b30532 0x1b426d419b851a 0xa14026853c840b)) (q (w 0x814142c3030306 0xd1a0cdc28d0336 0x81414283c70532 0xa340cd80e30362) (w 0xf7409c820308a2 0x1ec26b835a81c7 0x120417883c106f6 0xdec1c8407b87fa))) (q (q (w 0x119c22682f50782 0xc5c15b835a8337 0xf041db837b075e 0xff4240807b05e2) (w 0xbc423e84088407 0x9e1fe802708d6 0x77e0f081df01cd 0x11a409f815303fa)) (q (w 0x164074802701ba 0x114209fc19f033a 0x1ea102c3dd0522 0x4fe0cf8059027e) (w 0xac20afc1e102bd 0x9a142c1a1061e 0x86a013c07b02be 0xac41568285042a)))) (q (q (q (w 0x5b4073802700b2 0xa7428b407b827e 0x1ec0bc833f030a 0xf740718451040a) (w 0x21c222407b8196 0x39c0af819a827f 0x9a0c2c0cb0406 0x9fc25f80e700b2)) (q (w 0x4e4277816d030a 0x32c1ee80e308a2 0x8140cb402780f6 0xf74228807b004e) (w 0x9c0d884a6804f 0xbc2013c3dd08a2 0x1b4228407b893a 0x8b415740e387ba))) (q (q (w 0x42411782ae830b 0xc041f140098012 0xa4426d41098772 0x5e41dc81090606) (w 0xf7409c845100da 0x78c2284027804e 0x4260bb811b092a 0x132418782910561)) (q (w 0x1144206830300da 0x9c0bb810900de 0x1152013c3dd0272 0x8c222806f85d2) (w 0x11bc1f982f10812 0x46e267845c8213 0x11320bbc2170309 0xaaa0c2c3fd0a5a)))))) (q (q (q (q (q (w 0xde20cbc217045a 0x1134168835504e2 0xfcc17882f50492 0x7dc00480428337) (w 0x954081400983f2 0x89c06e815f0082 0x14414282b10856 0x119c004819f00aa)) (q (w 0xfcc17882f504da 0x38c0658139007e 0x1061fe83dd08a2 0x7e40f880a7083d) (w 0x147c02a8049033e 0x8a4265823f05b6 0x136c10b82af052a 0xff422880cb0082))) (q (q (w 0x10a020c0e307ba 0x89c06e80a703e6 0x14402382b10856 0x119c004819f00aa) (w 0xbc417a82c504da 0x50400980ae8013 0x241e0838706f6 0x16c0cd8029007e)) (q (w 0x114407180cb030a 0x3a409c83dd07fa 0x9c0208307044a 0x9c020830702ee) (w 0x2607183dd08a2 0x11c0d081f1014d 0x3741f180fd00a2 0x134416281090902)))) (q (q (q (w 0x14541f140138272 0x13441628013072a 0x2407183fd0196 0xafc03d40098272) (w 0x1b40cf8051072a 0x11b42688493058a 0xf7406583fd08a2 0x4e400481b101ee)) (q (w 0x12bc0d2811a8013 0x241fe845100da 0x7f2004c3dd004e 0xac2009c1dd01ba) (w 0x29a013c2ad08ca 0x24214402981ba 0x111403c84188013 0x1060a981fc807f))) (q (q (w 0x117422c811f0669 0x16e1b784d08087 0x1e6136826908cd 0xf1203dc48d00b5) (w 0x1ee03d800901b2 0x1ec071c0110889 0x120424d84d080f7 0x3f606d83c481ef)) (q (w 0x1ec00480db0169 0x42606d84a48207 0x4420980d10981 0x14c19f834301ee) (w 0x36c0d281790a4e 0x1ec07e81090902 0x34a084c1030012 0x442238413068a))))) (q (q (q (q (w 0x3da069c0110aae 0x34c06d85270136 0x694004807b01fa 0x6e203dc1090206) (w 0x440da40d38022 0x40e00881ee81ef 0x972084c0110911 0x134231415385ce)) (q (w 0x3160f580c4830b 0x14b20cdc0110375 0x4427a41b585da 0x24606c80908373) (w 0x6320ddc01104c1 0x7ac1df418d83d2 0x7ce173827c83df 0x6d20e8c01103a1))) (q (q (w 0x10c22b41b583da 0x7d40ba81c083db 0x2403d809900f6 0x81604c85268407) (w 0x2603d80090406 0x109a03dc0970835 0x17c26c40978432 0x10bc10684528407)) (q (w 0x3e41124215854e 0x86e24e84d08433 0x89e061846708e9 0x11442a084cd0851) (w 0x1114008846d06ce 0x104c1a2830c8453 0x7240088537088e 0x10a41018418845b)))) (q (q (q (w 0x8a629b82288407 0x80e22882030889 0xc2c10f839f0421 0xf2c23d801f0a62) (w 0x115c205844505f6 0xfe41e4845d08b2 0x5da00fc3c308e2 0x3cc0ce4177832e)) (q (w 0x8460d883cc832f 0x10c207bc10d01ed 0x1b425740098012 0x7d40c284ae843f) (w 0x816102822f83f2 0x6141148175032d 0x65e0048205026a 0x7f419280f30a6d))) (q (q (w 0x24117819702ba 0x50c0df4197895e 0x55c0ac8101033a 0x8bc0cb81dd03fa) (w 0x45c07341018012 0x7dc0d881f1032a 0x240808195835e 0x4060048195043e)) (q (w 0x38c27283d703d9 0x6840a18107032b 0xc14080800902ae 0x11d20cbc163009a) (w 0x102c10480cd00f2 0x68623683ab054e 0x38c0d080690851 0x67c0ce8059028e))))))) (q (q (q (q (q (q (w 0x240ae8451032e 0x50c14f41978202 0xc140b181950266 0x41c071801e8267) (w 0x10a406580e90286 0x4cc0cf819d00b2 0xc140cb82a1016a 0x5740ab81fb0202)) (q (w 0x5b4073401f8012 0x29a083c15902ae 0xb1403481350096 0x1e40c4847505de) (w 0xa9c13f8209067e 0x11b41d58493054a 0x5740fd80e300b2 0x6740738147033e))) (q (q (w 0x55c080801f020e 0x1e6228800902b2 0x7c03c810703c5 0x1434021401f8012) (w 0x30c113821b08ae 0x38c27283d7060a 0x40400f81fd02c6 0x36c01f84288087)) (q (w 0x30c0b1804301ba 0xfe080801f03fa 0x89c06c83ed0851 0x114407180c300b6) (w 0x40400f81fd03c6 0xfc021c19f00b2 0xf041bd820280f3 0x13c025842b05e2)))) (q (q (q (w 0x37406d81e3014f 0x40401f819f00f2 0xfe00f81fd0186 0x67a021c04302f2) (w 0x37406d8179014e 0x7f4061803f0086 0x5e40f18101003e 0x77c116401f807e)) (q (w 0xfc0ef805a807f 0x784073403f8422 0x2401f801e8087 0x39c0f08412807f) (w 0xf1c1a18187061a 0xc9407981c90022 0x61c021805a80f3 0x1e419280f3078e))) (q (q (w 0x24080801f007e 0x10e0658428807f 0xfc00f81f5016a 0x7c16e8008803f) (w 0x46c08080e2803f 0x10a201fc01f034a 0x14c293840300de 0xd0c1b3833f0526)) (q (w 0x7e40d2847308da 0x742228179003e 0xc0c08c814d01c6 0x7dc0bc8495080e) (w 0x16e0048101003e 0x12400c83a90405 0xcfc145829300a6 0x11cc236834306ce))))) (q (q (q (q (w 0x534071805b0062 0x101c24a83030232 0x404004803f02f2 0x7c40fc81f7034a) (w 0x5e42414019803e 0x6401f82910a2e 0xea421583488033 0x1141f580a30686)) (q (w 0x103c0d1804f0096 0x7c40fc81a502f2 0x125408c8307025e 0x8640fb80f90296) (w 0x7c0d880090032 0x9fc16283ba8013 0x123a00cc2c30582 0x14c1a0401f868a))) (q (q (w 0x93c15e403f80a2 0x14e036845e808b 0x6ea02dc0630895 0x1ac132406f8712) (w 0x15e02b807080f3 0x2dc07783850281 0x28e05b83e480e3 0x13e2053c0b705e1)) (q (w 0x8404540b584e6 0xebc12f81f3001a 0x9cc17983b70746 0x2d2006c0b7046a) (w 0x10fa010c0cd016e 0xd22045c45701de 0x2dc05640b5816e 0x2c605b80b0815b)))) (q (q (q (w 0xbd2066c0b70545 0x2dc05740dd816e 0x2ce05b80b2815f 0xbca079c0b70571) (w 0x2dc1774101816e 0x46605b82a6820f 0xa9208dc0b70551 0x2dc12f412f816e)) (q (w 0x50605b84708267 0x13aa0a1c0b7099d 0x2dc2764147816e 0x53605b84728297) (w 0xfe20abc0b706a5 0x2dc272416d816e 0x62605b846c830f 0x66a0cac0b707ed))) (q (q (w 0x2dc1e14197816e 0x67605b836a8337 0x3120cfc0b708e9 0x2dc1c740c5816e) (w 0x6be05b831c8343 0x2aa0d8c0b7039d 0x2dc17140ab816e 0x6e605b81b8839f)) (q (w 0x8520efc0b70909 0x2dc2a341e1816e 0x7c605b84e683c7 0x7a004c0b70011) (w 0x2dc271401f816e 0x6605b801883ef 0x46205bc47f0311 0x16c20e41f98756)))))) (q (q (q (q (q (w 0xdd408d405b86a2 0x9bc16481008407 0x84614784da840b 0x41a10ac4a90201) (w 0x55a10cc1890926 0x87e059821b86f6 0xce2113c113032d 0x92c135422987aa)) (q (w 0x8a611483b6845b 0x452117c1b302d9 0x62211dc23b06fa 0xcdc0c3423f8756) (w 0x93e16580a68497 0x70a010c2350041 0x45c0cc41c383ba 0x9561e781948333))) (q (q (w 0x99c134823d0149 0x19403b40a584ee 0x6fa03bc0af0162 0xb5405141bf8242) (w 0x7e60fc81888147 0x37a12ec2fb08ad 0xc820eac1d503ae 0x113c21241d784aa)) (q (w 0x115212ac2eb0232 0xfc40ab413f827e 0x65e0b4819684bf 0xf9a130c1850181) (w 0x109a101c0670406 0x79409742658196 0x7960b684990632 0x7da133c21b05d1)))) (q (q (q (w 0xe4c10f41f78022 0x1ac24f421f8152 0x124402580be84d7 0x18c08c40bf806e) (w 0x4b40fa818484fb 0x111401b82450316 0x130c22684290022 0x916004843e830b)) (q (w 0x241ce4185830a 0x6160c280a9050b 0x67a019c0db0065 0x94c02240d581aa) (w 0x1de0f58076808b 0x1c20f5c2a104a9 0x84006407183d2 0xb54068801e801b))) (q (q (w 0x861a1814c803f 0x532129c05d0875 0x5ec1a0414d835a 0xbc22642558522) (w 0x121c226402f8852 0x10f403384268517 0x4bc066842d0aba 0xb4a04bc0cd012e)) (q (w 0x33605380dd04e2 0x12d2097c2350265 0x8fc08d406180c2 0x8d60bd852e8237) (w 0x5c212fc0e904bd 0x7340dc417183b2 0x9cc06a41a18342 0x6e6117833881ab))))) (q (q (q (q (w 0x8e20580230851 0x80e104801d0405 0xfc14982870305 0xc4c08582248307) (w 0xb1415e84808217 0x10c40048558844b 0xcc418380fa845f 0x38c13d822e81f7)) (q (w 0xa1e06c84a084f7 0x61411b807f09e5 0xda40d3805680ff 0x7541de832d01be) (w 0x74002807506aa 0x11640a9812f03e6 0x120413d818500fe 0xdb415a828501b2))) (q (q (w 0xedc1d783a30782 0x38c09680c3049e 0x36c20540578012 0xa1400480e3025a) (w 0x9cc02b843e83ab 0x15e004818503aa 0x36200800d082d 0x40c1b481a900e5)) (q (w 0x7400280750002 0x6140a9812f03e6 0x1c09c84590152 0x4406d800d00fe) (w 0xebc1d183c106da 0x6141398101076e 0xad414280d90902 0x15c004812d0186)))) (q (q (q (w 0x614008800d03aa 0x36c061827b045e 0x38c09680d90902 0x615a82850012) (w 0x36c05d4005833e 0xb1c13881fe800f 0x124c1028319033e 0x83408c400d8312)) (q (w 0xb1410a813280af 0x1ce16182bf0462 0x8ea03fc1ad0321 0x3cc093800b002e) (w 0x125c1d880a101a6 0xdc0a8400b86ba 0xb1c1648378802f 0xb2413781068143))) (q (q (w 0x2ae08980aa8153 0x12aa079c53d08b9 0x18c21f4103897a 0xf6402a8548820f) (w 0x46628e845c8227 0xcf41cc84c70a49 0x1172093c17b007e 0x5cc22e412f851a)) (q (w 0x54e19f845c8267 0x11720b9c30108b9 0xcc4183417b82f6 0x7ce149845c83ab) (w 0x11720ffc29108b9 0xcc4182417982f2 0x8361e8845c840b 0x47a10ac52508b9))))))))) (q (q (q (q (q (q (q (q (w 0xe8422e411f8662 0x8de22d845c845f 0x11720f6c33103d9 0x1e422e403f807e) (w 0x8ee256845c80f3 0x117212ac25508b9 0x8d422e417182e2 0x60e0c1845c846b)) (q (w 0x942093c12708b9 0x81411a426f806e 0x6040cc80e7043a 0x4dc139c11d0132) (w 0x6000843a84f7 0x44a146c1f50429 0x2089c27b07ea 0x44c240831905ee))) (q (q (w 0x30c004826b08ce 0xc4414680db01b2 0x6bc06940018132 0x34e04082cf03a6) (w 0x51a089c28f07b1 0x5fc12541af82d2 0x55c170816703a2 0x5fe00e83e082cf)) (q (w 0x54a0e8c169044d 0x3440f840218042 0x7c608681d681a3 0x53a113c23f085d) (w 0xc607a815b0062 0x75a0adc173026d 0x134117423f85fa 0x50a01fc0f3007e)))) (q (q (q (w 0x5c08240f3835a 0x14040a48260802f 0x7d4130426b8132 0x7d601b80bf0132) (w 0x53a0fdc1fb06c5 0x53c07a853704d6 0x75400b41fb83f6 0x764073821d01ea)) (q (w 0x98613981d4802f 0x9840a881490a01 0x5e0fa81fb002e 0x6c09a41498862) (w 0x74116401b8186 0xd540e581b682a3 0x7440b4807d0362 0x1fa03ec0eb01da))) (q (q (w 0x7cc1ec406380c6 0x6de27f815280ff 0x72e0158085015d 0x9a0fac0f30489) (w 0x1142013c2ad0536 0x7ee10482170706 0x85e18c82cd08a9 0x9340a4815b0485)) (q (w 0x9fc04e85330332 0x9f416f84550516 0x36c2288467000a 0x4b40f480010186) (w 0x44222843f0aaa 0xe940c28257050a 0x119c06180dd076e 0x4b406d818504ae))))) (q (q (q (q (w 0x38c004839d0012 0x622008c19f000b 0x140ab409d800a 0x4b6002821a81c7) (w 0x9c40e5834f0141 0x6240cf831906ce 0xbec0f840a1800a 0x52600282150a02)) (q (w 0x31200cc1070031 0x10a403a818906ce 0x10fc04a84190136 0x2d204ac0050012) (w 0xd0c02181ad058a 0x8bc035804d02a6 0x1ae0f98095057e 0x114404a810703c9))) (q (q (w 0x26e002843f00d6 0x10a4033804303c9 0x114404a80b5800a 0x7cc010406b80d6) (w 0x2ec02681ad000a 0x26c061806b012a 0x86004843f0316 0x140fc825b033d)) (q (w 0x26e0a5845080d7 0x58c21f80bb800a 0x14e402940c58012 0x31429c84be80a7) (w 0x31602a804d012a 0x15404a804d0445 0x14fc07c810a8297 0x10a41f7841881f3)))) (q (q (q (w 0x11140d880ab03a6 0x2d4228415b88b2 0x10c424f8009087e 0x58c004843f02b6) (w 0x25406284bd009a 0x79a05ac14b00aa 0x48428080c58392 0x14e405d4121800a)) (q (w 0x4840ed814908ae 0x12f422c843f0042 0x4ac0a74121812a 0x115a095c15901ea) (w 0x1164118812b0292 0x4840cc80e7018a 0x12e4162804d02c6 0x5bc161823102ea))) (q (q (w 0x25425e81d5016a 0x316002802100aa 0x15402680070205 0x6940618040800f) (w 0xbc0f783e7027a 0xd941c580070852 0x6240ca816d06ce 0x4340de811d0862)) (q (w 0xf640ba843f02c6 0x106002809500aa 0xbc1d480670281 0x25421880070852) (w 0x8741024007800a 0x1040e18007064e 0x8428480e7065e 0x5d421f824d02de)))))) (q (q (q (q (q (w 0x31404a805507b2 0x1e0a58451016a 0xbe228827f0859 0xe5a020c26d0201) (w 0xe205ac04f093e 0x132c13c804107f6 0x3da020c0950426 0xf6c19481d305c2)) (q (w 0x81c19c8419008a 0x4c402082f90a22 0x9fc1628021088a 0xaec1108289009e) (w 0xd2c18f4041812a 0x3b425a8015008b 0x42425b812901d6 0x92c0b38365079e))) (q (q (w 0x10540e881b1032a 0x88400e804108b2 0x5a404a827f0576 0x142188021088a) (w 0x8425e80fa802b 0x2404a82c304c6 0x3ee16b854481ef 0x84c134826d0431)) (q (w 0xafc16280f701f6 0x3ee0028445012a 0x92c16082310089 0xf3c07d827f002a) (w 0x6c421c8195076e 0x5a404a8459082a 0x142188021088a 0x10417c8228802b)))) (q (q (q (w 0x11dc25e813104fe 0x11140b48095002a 0xc5422b40158042 0x1406484508083) (w 0x32615d8220808b 0xbec074822b0081 0x82419c819304d2 0x5b408d83d70716)) (q (w 0x114413f8067030e 0x13c24f8429051e 0x25423c81d508b2 0x6e2020c0050042) (w 0x10fc07c845705f6 0x1164027827f0082 0x8404a847903aa 0x14144823d040e))) (q (q (w 0xedc00d80dc8083 0xbc13483a504da 0x73c22b80a50426 0x5a422281c7021a) (w 0x81c0208009087e 0xa241478231047a 0x127c21480550092 0x11e422c80c9009e)) (q (w 0x140108095003a 0x25400e80c90582 0x32402082c081bb 0x6c1f34041812a) (w 0x29401783ad06f6 0x8c408681cf08ae 0x1114160850f038e 0x154024828902d2))))) (q (q (q (q (w 0x127c214828f08a2 0x116406480dd009e 0x104010809508f2 0x11200dc245000a) (w 0xd420580dd04fe 0x25424f84290036 0xe5a00dc28f009e 0x6c04a803908f2)) (q (w 0x9040048018805f 0x114404a802f016a 0x80c2144019851e 0xcc1d484790996) (w 0x2403d843f072e 0x25413b845104fe 0xa3c02a8289009e 0xfec00c40398036))) (q (q (w 0x13c04a8039005e 0x7405c80228033 0x812011c01b0862 0x6c0108131002a) (w 0x5422b402f8032 0x10fc017841500e2 0x6c21880230012 0x7425b40238032)) (q (w 0x68c1ca80e9014a 0x10c402a8289009e 0x111422c8023000a 0x6400d819506ca) (w 0x97419c4023800a 0x8c21f8169002a 0x9fc22c818707ae 0x8400c84450036)))) (q (q (q (w 0xbc1224015800a 0x2ac2144015802a 0x3dc0f64019888a 0x840c383d70122) (w 0x1404a8015097a 0x12dc17281928037 0x6400d841900fa 0xe2c004843f02d2)) (q (w 0x10c40ca816d06ca 0x5425e84590042 0x660028445012a 0xdc02c825f0245) (w 0x25400a84bd093e 0x8422281690032 0x6bc0104015800a 0x54214805d088a))) (q (q (w 0x5612281ad000a 0x6600a80c500f5 0x3140e081c9003d 0x25401080190832) (w 0x1c0e04015802a 0x140684007812a 0x1e00381dd0832 0x122a00cc2fb08b1)) (q (w 0x2421f812d00d6 0x10a4226805f0196 0x14a00dc01508a2 0xa3c00a809500da) (w 0x6b40a3401b8036 0x5a4214805d003f 0x111400d8005087e 0x2ea00dc021000e))))))) (q (q (q (q (q (q (w 0x5a406c8023852e 0x1c2228009087e 0x8a017c01b0042 0x1114004843f02d2) (w 0x8e00d8021000e 0xe600481ad087d 0x74233828f00e5 0x6ec083836908a2)) (q (w 0x5422680950072 0x1c0b6838b088a 0x6c004843f0042 0x6c01180db000a) (w 0x33c230840a8047 0xbc20c80230186 0x7a011c01b012a 0x5404a803d06d2))) (q (q (w 0x2421f81690036 0x8c0108007088a 0xa5c04d4015800a 0x10fc0b4801b01b6) (w 0x8400384450012 0x29a003c005002a 0xffa00ac4810936 0x6e26d84a304fe)) (q (w 0x6c04581ad0655 0x55c1c681690862 0x1421f818707ae 0x3fc08681968037) (w 0x127c01b826f00ea 0x6e004843f0036 0x8340bc83a702a5 0x18200fc1ff00f2)))) (q (q (q (w 0x1c40c9810f0222 0x7404581a9034e 0x127c06084310976 0x10fc22b816300a2) (w 0x136c00f8157071a 0x86002801b03fe 0x840a983430299 0x6c0ff801f087e)) (q (w 0x684005401b800a 0x64416781d301a6 0xe3421c83e9030e 0x6241d9815705c2) (w 0x33c0d680050102 0x41c12b80330816 0x115400d84510832 0x2e004843f000e))) (q (q (w 0x2e005808d07dd 0x12cc11c8371047d 0x8ec0aa845901be 0x3bc07680eb027a) (w 0x6440b281cd0116 0xe1c21f81bb031e 0x6b40028157071a 0x2fc05e8431003a)) (q (w 0x13c06b80d90816 0x10fc0038455009a 0x2c02c804b00d2 0x1c21c83b7002a) (w 0x22426e400b800a 0x82c10783b50466 0xb7c13e80a90502 0xeac21c83b7089a))))) (q (q (q (q (w 0x1422881890766 0x128400384550016 0x102c00280d48037 0x6e06c801a803f) (w 0x2c22680fd003d 0x85a005c01b087e 0xedc00a401b800a 0x126c00d401f8872)) (q (w 0x1c005801b8832 0xedc14380148017 0x5600280070872 0x89c0bd841b003d) (w 0x542288009020e 0x111404c800708aa 0x18a005c0050016 0x93a00ac00501de))) (q (q (w 0x140568373076e 0x7e003845500ba 0x2ba010c0050161 0x140594023800a) (w 0xce0028190805f 0x50201cc0050325 0x1418c403d800a 0x11600281428083)) (q (w 0x51a024c00509d1 0x1421c404b800a 0x146002816c809f 0xdda029c0050335) (w 0x1410c405f800a 0x18e00280b680c3 0x28a034c00503ad 0x140f2406b800a)))) (q (q (q (w 0x1c6002826680db 0x3ca006c0050019 0x140e54073800a 0x1f600281f480f3) (w 0x5a002c005044d 0x4bc15f40018002 0x2061c680e2802f 0x5ac01e802d06c1)) (q (w 0x2741b38079001a 0x1ce039843e801b 0x10c06184a10035 0x1e4061829680f3) (w 0x3840af40438086 0x44425a40798012 0xd42184089821e 0x23601685308117))) (q (q (w 0x10c2048c1990861 0x17c212409b822e 0x17e21184270842 0x1122051c2c50081) (w 0x87a002c00503c2 0xdfc1ac802b0106 0x6ec01c81ab01e2 0x296071838d02d2)) (q (w 0x10d2053c0490885 0xd7c1c040a18142 0x1d400b40a9822a 0x2ae0208053058a) (w 0x1b2056c22f08a1 0x19c057c05300ea 0xf404680528163 0x2340328360811b)))))) (q (q (q (q (q (w 0x2c605884508167 0x2b2015c02b0045 0x1152056c05900ce 0xedc06640b5849e) (w 0x7dc224804f011a 0x14c4015408d814e 0x13c1db80cd0166 0xae032809d06ce)) (q (w 0x23401580490891 0x110c05084408057 0xae004808d0056 0xac21d800d086d) (w 0xb4052400d8012 0xae184803d036a 0x53c07481ad0065 0x94218840502ba))) (q (q (w 0xf40da838b003a 0x9602e802b00a2 0x5a402e81ad0095 0x1142012c0250882) (w 0x9402e80af0156 0x94a006c245001a 0x94400e800900e2 0x9d41cd402580b2)) (q (w 0x110c2028085058e 0x9240328035004a 0xd9c01180110082 0x164128801d013a) (w 0x96006806708a2 0x128c17c83450665 0x2402881b3004a 0x19c22884db04fe)))) (q (q (q (w 0x1144108800d00b2 0x96006805900ce 0x7ec01e817f0021 0x94015c00d0023) (w 0x7fc26d4025848a 0x1144033802a805b 0x164016402b848a 0xac12280250022)) (q (w 0x1bc1ab400d801a 0x461298345035a 0x1b2006c0cb0019 0x12422a402580ce) (w 0x6cc0b481ec8057 0x1142016c00d00a2 0xc0c016803f004a 0x4fc03a800d048a))) (q (q (w 0x960658245003e 0x90422680b30199 0x20c03a802505b2 0x340ce83b7040a) (w 0xb40048010805b 0x46004843f010e 0x4fc05880a3002d 0x2421f801100ea)) (q (w 0x3c09280a88023 0x10fc00181df032e 0x14c04e83670046 0x9418d81390022) (w 0xf7c25f40038012 0xd440978041058a 0x24001805300b2 0xac0128011001a))))) (q (q (q (q (w 0x6d417f80388007 0x94004813100ba 0xc028838b0862 0x3e0b4800d040a) (w 0x21c25882530071 0x1441c584310012 0x222006c169001a 0x4ec195817d031a)) (q (w 0x8c0ef819700ca 0x5a4007800d00a6 0xe2c04e83670862 0x1132006c00300a2) (w 0xf40da801d08f2 0x3e00f8075015a 0x34007813f003d 0x9140018431004a))) (q (q (w 0xe21484450196 0x27424980070169 0x3608e8430800f 0x10c2007c14f0861) (w 0xdc218401182b2 0x7e0a28430802f 0x10c2011c0f50861 0x14bc218402588c2)) (q (w 0xce09c81be805b 0x10c201ac2350861 0x4142184037826e 0xc601884308073) (w 0x10c2000c0010861 0x10c228403f8402 0xe00580028093 0x8b2005c01908ad)))) (q (q (q (w 0xeac00240198866 0x81401b4005813a 0x27c01a40538006 0x7b201ac0530006) (w 0x6cc03d805382c6 0x106202cc00300a2 0x13c1db805903c6 0x196063842880bb)) (q (w 0x16602e80590751 0x1ac034825900ed 0x1134214800b019a 0xdec02783b7087e) (w 0xd402c400b81c6 0x1760b7800280b3 0xa034c1d90005 0x5ec001400d801a))) (q (q (w 0x1b6047800280d7 0xa037c0990005 0x24c001407183ba 0x1ee0e2800280ef) (w 0xa041c1c10005 0x26c0014085838e 0x2260de8002810f 0xa046c4fb0005)) (q (w 0x1404001408f8232 0x26611b80028127 0xa009c0130005 0xb4001409b8646) (w 0x27e20d8002805b 0xa019c0330005 0x95400140918122 0x28e0b880028143)))))))) (q (q (q (q (q (w 0xa01bc0370005 0x60400140a5824e 0x2a610a8002814f 0x1042000c0010005) (w 0xc0c0c1400383c6 0x16602c8035806a 0x1142045c08b0269 0x12040204097812e)) (q (w 0x20a055c0710083 0x14e02881b300a6 0x1640558205006e 0x7c03881fc815b) (w 0x7ac0d28209045a 0x1240328419008a 0x2741d580ad0186 0x7e102803700b2))) (q (q (w 0x2c20c807100a5 0x12005c205006e 0x25c141805f089e 0x116400580430092) (w 0x81401b809d0756 0x1602c810d003e 0xd340b181c900f5 0xdc22a811f03da)) (q (w 0x6cc02783e9040a 0x1602c800500a2 0x114400c83d30005 0x2a403884290142) (w 0x14006830300b2 0x13c1db80e306f6 0x64038808a8007 0xc021800d0152)))) (q (q (q (w 0x14047800500b2 0x1602c802a8007 0x99402d80570899 0xeac00280490086) (w 0xe001800b813a 0xe0c017820902a1 0xdec214800d00ce 0x10fc03a804901c6)) (q (w 0xe0018059000a 0x19420c80710125 0x240058003000a 0x1603980348007) (w 0x234246400b8056 0x30c039802500d6 0x6a005c0030016 0xc002800b00da))) (q (q (w 0x3408940038012 0x840318252800b 0x3a005c09d06ce 0xf9c0118011003a) (w 0x1a4214843f01ce 0xd9c0418019810e 0xb40ea817708a2 0x27c20c401b813a)) (q (w 0xc00d801f80ca 0x2640f981b68037 0x7c041809f0082 0x14055401b8036) (w 0x20c001801908a2 0x7c00d809d06ce 0xf9c2144005810a 0x39c0118039003a))))) (q (q (q (q (w 0x1144043800500ba 0xd9c0ea800302ee 0x6621f800d013a 0x2c01380290831) (w 0x7401d803d00b6 0x10a40118011001e 0x17402683d901ce 0x3400c8055008e)) (q (w 0xc0028089010e 0x7f2005c00500d6 0x39c01180110216 0x224043800300ba) (w 0x640ea806a8033 0x14006800b0186 0x29c04880e6800b 0x14005c003007e))) (q (q (w 0x10200cc095000b 0x6600c800500ee 0x1400c80770751 0x6604d80058012) (w 0x1fc123822500c1 0x44007801708ce 0x407380310046 0x14001800d010e)) (q (w 0x28a005c00b0032 0xc00580e50002 0x6002806f000a 0x292001c0810029) (w 0x12a002c07d02e6 0x39c0b08013034a 0x2e01981630266 0x4002800304c9)))) (q (w 0x1c004843f0092 0xea403880790016 0x10fc03e80010806 0x24003804300b6) (w 0x404d849a8003 0xe 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2546760 : (runProg 5 (evenMask 217) (s2546760,get4 s2546760 0) p2546760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h48 h55 h56 h59 h61 h67 h69 h76 h95 h96 h97 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2546760 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u98 Z1735 98),Z3896,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z628,Z2065,Z628,Z628⟩,⟨(R u82 Z997 82),Z2525,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z3524,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z307,(R u98 Z1826 98),Z3969,Z307⟩,⟨Z695,Z2170,Z695,Z695⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2726 u55 55) u61 61),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3670,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z401,Z1892,Z4053,Z401⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2326 u111 111) u125 125),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1155 u55 55),(R (R Z2964 u123 123) u125 125),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3764,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z520 12),(R Z1983 u55 55),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u82 Z906 82),(R u63 (R u48 Z2390 48) 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1225 96),Z3327,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1540 96),Z3860,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1746,Z3908,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z638,(R u73 Z2097 73),Z638,Z638⟩,⟨(R u82 Z1010 82),Z2594,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1334 82),Z3572,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z314,(R u98 Z1836 98),(R (R Z3977 u56 56) u120 120),Z314⟩,⟨Z724,(R Z2196 u59 59),Z724,Z724⟩,⟨(R u18 Z1087 18),(R (R Z2750 u119 119) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u12 Z1402 12),Z3719,(R u12 Z1402 12),(R u12 Z1402 12)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 Z1916 34),Z4104,(R u73 (R u65 Z441 65) 73)⟩,⟨(R u12 Z782 12),(R u48 Z2331 48),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨Z1167,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),Z1167,Z1167⟩,⟨Z1500,Z3787,Z1500,Z1500⟩⟩,⟨⟨(R u73 Z550 73),(R (R Z2009 u111 111) u119 119),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z917,(R u63 Z2398 63),Z917,Z917⟩,⟨Z1248,Z3339,Z1248,Z1248⟩,⟨(R u63 Z1571 63),Z3873,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1768 u33 33),Z3944,(R u1 Z207 1)⟩,⟨Z648,(R u73 Z2106 73),Z648,Z648⟩,⟨Z1037,(R (R Z2641 u119 119) u123 123),Z1037,Z1037⟩,⟨(R Z1366 u59 59),Z3595,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z334,Z1852,(R (R Z4030 u56 56) u120 120),Z334⟩,⟨Z749,(R (R Z2222 u111 111) u123 123),Z749,Z749⟩,⟨(R u82 Z1109 82),Z2912,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1425 96),Z3735,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1942 98),(R (R Z4120 u56 56) u120 120),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u48 (R u12 Z790 12) 48),(R u62 (R u48 Z2341 48) 62),(R u48 (R u12 Z790 12) 48),(R u48 (R u12 Z790 12) 48)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z3246 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u62 Z1509 62),Z3823,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R u48 Z2016 48),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R Z940 u17 17),(R (R u48 (R Z2458 u44 44) 48) u64 64),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1268,Z3452,Z1268,Z1268⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3878,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1794 u67 67) u97 97),(R (R Z3957 u56 56) u120 120),Z288⟩,⟨(R u73 Z656 73),(R u98 Z2151 98),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1053,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1053,Z1053⟩,⟨Z1375,Z3620,Z1375,Z1375⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1872,Z4039,(R (R Z347 u67 67) u69 69)⟩,⟨Z755,(R Z2300 u61 61),Z755,Z755⟩,⟨Z1129,(R (R Z2938 u59 59) u61 61),Z1129,Z1129⟩,⟨(R Z1471 u61 61),Z3759,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z512,Z1962,(R (R Z4158 u56 56) u120 120),Z512⟩,⟨(R u96 Z806 96),Z2364,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u96 Z1213 96),Z3319,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1527 96),Z3837,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z621,Z2044,Z621,Z621⟩,⟨Z961,Z2488,Z961,Z961⟩,⟨(R u73 Z1277 73),Z3465,(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3883,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),Z3897,(R u1 Z99 1)⟩,⟨Z632,Z2076,Z632,Z632⟩,⟨(R u82 Z998 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z3525,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z308,(R u98 Z1827 98),Z3970,Z308⟩,⟨Z718,(R (R Z2191 u44 44) u59 59),Z718,Z718⟩,⟨(R (R Z1074 u69 69) u81 81),Z2745,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3680,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R (R Z1901 u69 69) u97 97),Z4055,Z404⟩,⟨Z777,(R (R Z2328 u111 111) u125 125),Z777,Z777⟩,⟨Z1156,Z2965,Z1156,Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),Z3765,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z522 12),Z1997,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u82 Z907 82),(R u63 (R u48 Z2392 48) 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1235,Z3333,Z1235,Z1235⟩,⟨(R u63 Z1566 63),Z3861,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1751,(R (R Z3914 u56 56) u120 120),(R u1 Z200 1)⟩,⟨(R Z639 u9 9),(R u73 Z2100 73),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u82 Z1011 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,Z3575,Z1341,Z1341⟩⟩,⟨⟨Z315,(R u98 Z1837 98),Z4017,Z315⟩,⟨Z735,(R (R Z2217 u111 111) u123 123),Z735,Z735⟩,⟨(R u82 Z1103 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1403 60),Z3722,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1932 98),Z4108,(R u73 (R u65 Z443 65) 73)⟩,⟨(R u48 (R u12 Z784 12) 48),(R u62 (R u48 Z2332 48) 62),(R u48 (R u12 Z784 12) 48),(R u48 (R u12 Z784 12) 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z3195 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1506,Z3789,Z1506,Z1506⟩⟩,⟨⟨(R u73 Z551 73),(R (R Z2010 u111 111) u119 119),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨Z922,(R u63 Z2401 63),Z922,Z922⟩,⟨Z1262,Z3341,Z1262,Z1262⟩,⟨(R u63 Z1572 63),Z3874,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1778,Z3945,(R u1 Z211 1)⟩,⟨(R u73 Z650 73),(R u73 Z2109 73),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨Z1038,(R (R Z2642 u119 119) u123 123),Z1038,Z1038⟩,⟨(R Z1367 u59 59),Z3596,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z335,Z1854,Z4031,Z335⟩,⟨Z750,(R (R (R Z2275 u76 76) u112 112) u124 124),Z750,Z750⟩,⟨(R u82 Z1115 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1444 u76 76) u124 124),Z3739,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1948 98),Z4127,(R u73 (R u65 Z450 65) 73)⟩,⟨(R u48 Z792 48),(R u62 (R u48 Z2343 48) 62),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1182,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1182,Z1182⟩,⟨(R u62 Z1510 62),Z3830,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R u48 Z2020 48),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z948,(R (R u48 Z2459 48) u64 64),Z948,Z948⟩,⟨(R u73 Z1271 73),Z3460,(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3880,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1795 u67 67) u97 97),Z3963,(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z657 73),(R u98 Z2154 98),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1058,Z2700,Z1058,Z1058⟩,⟨Z1381,Z3632,Z1381,Z1381⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1875 u33 33),Z4040,(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z773 u95 95) u111 111),Z2307,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1141,(R (R Z2959 u123 123) u125 125),Z1141,Z1141⟩,⟨(R Z1473 u61 61),Z3760,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u12 Z517 12),Z1965,Z4159,(R u12 Z517 12)⟩,⟨(R u96 Z811 96),(R (R Z2376 u112 112) u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1214,Z3321,Z1214,Z1214⟩,⟨(R u96 Z1528 96),Z3841,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z622,(R (R Z2061 u112 112) u120 120),Z622,Z622⟩,⟨(R (R Z964 u67 67) u81 81),Z2499,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1280 73),Z3467,(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3884,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u98 Z1739 98),Z3902,(R u1 Z101 1)⟩,⟨Z633,Z2093,Z633,Z633⟩,⟨(R u82 Z1000 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z3540,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z309,(R u98 Z1828 98),Z3971,Z309⟩,⟨Z719,(R (R Z2193 u44 44) u59 59),Z719,Z719⟩,⟨(R u18 Z1081 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1394,Z3716,Z1394,Z1394⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1903 u69 69) u97 97),(R (R Z4061 u56 56) u120 120),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u12 Z778 12),Z2329,(R u12 Z778 12),(R u12 Z778 12)⟩,⟨Z1158,(R u62 (R u60 Z2966 60) 62),Z1158,Z1158⟩,⟨(R Z1498 u125 125),Z3774,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z529,(R (R Z2005 u111 111) u119 119),Z529,Z529⟩,⟨(R u82 Z910 82),(R u63 Z2394 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1236,Z3335,Z1236,Z1236⟩,⟨(R u63 Z1568 63),Z3866,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1763,Z3940,(R u1 Z205 1)⟩,⟨(R u73 Z645 73),Z2102,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),Z1023,Z1023⟩,⟨(R Z1363 u59 59),Z3579,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z318,(R u98 Z1839 98),Z4023,Z318⟩,⟨Z747,(R (R Z2219 u111 111) u123 123),Z747,Z747⟩,⟨(R u82 Z1107 82),(R u62 Z2762 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z3724,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1936 98),(R (R Z4110 u56 56) u120 120),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u48 Z786 48),(R u48 Z2333 48),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u62 Z1507 62),Z3803,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u73 Z554 73),Z2011,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨Z934,(R u63 Z2402 63),Z934,Z934⟩,⟨Z1265,Z3439,Z1265,Z1265⟩,⟨(R u63 Z1573 63),Z3875,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1780,Z3951,(R u1 Z212 1)⟩,⟨(R u73 Z651 73),(R u98 Z2145 98),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R Z1046 u17 17),(R Z2643 u119 119),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1369,Z3610,Z1369,Z1369⟩⟩,⟨⟨Z336,Z1866,Z4034,Z336⟩,⟨Z751,Z2276,Z751,Z751⟩,⟨(R u82 Z1119 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z1469 u61 61),Z3756,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1950 98),(R (R Z4129 u56 56) u120 120),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u48 (R u12 Z795 12) 48),(R u62 (R u48 Z2345 48) 62),(R u48 (R u12 Z795 12) 48),(R u48 (R u12 Z795 12) 48)⟩,⟨Z1185,Z3317,Z1185,Z1185⟩,⟨(R u62 Z1519 62),Z3833,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z618,(R u48 Z2029 48),Z618,Z618⟩,⟨Z950,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z950,Z950⟩,⟨(R u73 Z1273 73),Z3463,(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3881,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z1796 u67 67) u97 97),Z3964,Z300⟩,⟨Z660,(R u98 Z2157 98),Z660,Z660⟩,⟨Z1064,Z2710,Z1064,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z3641,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1880,Z4044,(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1153 u55 55),(R (R Z2960 u123 123) u125 125),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1478,Z3762,Z1478,Z1478⟩⟩,⟨⟨(R u12 Z518 12),(R Z1979 u55 55),(R (R Z4162 u56 56) u120 120),(R u12 Z518 12)⟩,⟨(R u96 Z817 96),(R u63 (R u48 Z2385 48) 63),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1216 96),Z3323,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1529 96),Z3854,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z626,(R (R Z2062 u112 112) u120 120),Z626,Z626⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1299 18),Z3488,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3885,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u12 Z158 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3906,(R u12 Z158 12)⟩,⟨Z634,Z2096,Z634,Z634⟩,⟨(R u82 Z1009 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z3543,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z310,(R u98 Z1829 98),Z3975,Z310⟩,⟨Z720,(R (R Z2195 u44 44) u59 59),Z720,Z720⟩,⟨(R u18 Z1082 18),(R (R Z2748 u119 119) u125 125),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u12 Z1397 12),Z3718,(R u12 Z1397 12),(R u12 Z1397 12)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1904 u69 69) u97 97),Z4062,(R u73 (R u65 Z440 65) 73)⟩,⟨(R u48 Z781 48),(R u48 Z2330 48),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1161,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1161,Z1161⟩,⟨(R (R Z1499 u95 95) u125 125),Z3784,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z531,(R (R Z2008 u111 111) u119 119),Z531,Z531⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2396 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1242,Z3337,Z1242,Z1242⟩,⟨(R u63 Z1569 63),Z3868,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1764,Z3943,(R u1 Z206 1)⟩,⟨Z647,(R u73 Z2103 73),Z647,Z647⟩,⟨Z1025,Z2636,Z1025,Z1025⟩,⟨(R Z1364 u59 59),Z3591,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z320,(R u98 Z1840 98),Z4024,Z320⟩,⟨Z748,(R (R Z2221 u111 111) u123 123),Z748,Z748⟩,⟨(R u82 Z1108 82),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u96 Z1421 96),Z3733,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1937 98),Z4114,(R u73 (R u65 Z447 65) 73)⟩,⟨(R u12 Z788 12),(R u62 Z2339 62),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1508,Z3806,Z1508,Z1508⟩⟩,⟨⟨Z557,(R u48 Z2013 48),Z557,Z557⟩,⟨Z935,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z935,Z935⟩,⟨(R u73 Z1267 73),Z3445,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨(R Z1574 u32 32),Z3876,(R Z1574 u32 32),(R Z1574 u32 32)⟩⟩⟩,⟨⟨⟨Z262,Z1789,Z3956,Z262⟩,⟨Z654,(R u98 Z2148 98),Z654,Z654⟩,⟨Z1051,(R (R Z2646 u119 119) u123 123),Z1051,Z1051⟩,⟨Z1370,Z3613,Z1370,Z1370⟩⟩,⟨⟨Z346,Z1867,Z4038,Z346⟩,⟨Z752,(R Z2299 u61 61),Z752,Z752⟩,⟨(R u82 Z1120 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1470 u61 61),Z3758,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u12 Z471 12),Z1958,(R (R Z4154 u56 56) u120 120),(R u12 Z471 12)⟩,⟨Z805,Z2362,Z805,Z805⟩,⟨(R u96 Z1210 96),Z3318,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u62 Z1520 62),Z3835,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨Z620,Z2041,Z620,Z620⟩,⟨Z952,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z952,Z952⟩,⟨Z1274,Z3464,Z1274,Z1274⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3882,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨Z305,(R u34 Z1802 34),Z3965,Z305⟩,⟨(R u73 Z663 73),(R u98 Z2160 98),(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2724 u55 55) u61 61),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3651,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1881,(R (R Z4046 u56 56) u120 120),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1154 u55 55),(R (R Z2961 u123 123) u125 125),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3763,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z519 12),(R Z1982 u55 55),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 (R u48 Z2388 48) 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1222 96),Z3325,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1538 96),Z3858,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z627,Z2064,Z627,Z627⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1306 18),Z3500,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3886,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2546760 ok2546760)
