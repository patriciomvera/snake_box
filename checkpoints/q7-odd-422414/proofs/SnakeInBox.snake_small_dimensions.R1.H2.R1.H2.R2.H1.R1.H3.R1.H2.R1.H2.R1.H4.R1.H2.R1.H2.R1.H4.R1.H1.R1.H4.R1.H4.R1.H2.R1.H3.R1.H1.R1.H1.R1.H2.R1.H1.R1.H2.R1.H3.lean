import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528744465) (lf 106115288670369) (lf 128108608430249)) (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (lf 8486322021408760414342) (lf 14027432139) (lf 1675403389523623988)) (node (lf 14161240211) (lf 62125695688749) (lf 7852499029) (lf 3178789)) (node (lf 2080595987) (lf 1396146674501828630) (lf 15101305037) (lf 3359079))) (node (node (node (lf 9597689991) (lf 95668115193886) (lf 9597689991) (lf 9597689991)) (lf 106113677893777) (lf 1646787) (lf 15235375275)) (node (node (lf 113809185431691) (lf 16644522104) (lf 113809185431691) (lf 113809185431691)) (lf 12416524425) (lf 1504245711217672206) (lf 1693419987324829752)) (node (lf 30238650327047) (lf 132504104607919) (lf 14967054535) (lf 3522863)) (node (lf 121506840682651) (lf 35737953558569) (lf 1585320401323032608) (lf 3277173))) (node (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (lf 1368227) (lf 13893165191) (lf 15906480301)) (node (node (lf 7600842271574581174410) (lf 16107044931) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1417261) (lf 53331750395921) (lf 1958111)) (node (lf 10671546503) (lf 1378130076700524562) (lf 53332287234073) (lf 3522881)) (node (lf 1288047087694561294) (lf 101717107875993) (lf 1089997568896155810) (lf 9663963152))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 30239724199943) (lf 14564270217) (lf 132507191877809)) (node (node (lf 7674638256168252850312) (lf 16107044965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189316623) (lf 132505178546321) (lf 3383707)) (node (lf 119309428007063) (lf 7852171315) (lf 123709622395033) (lf 3211609)) (node (lf 18144022470673) (lf 102816351084699) (lf 131407143297191) (lf 86871619387416)))) (node (node (node (node (lf 1597575) (lf 12483526684) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 12953452704) (lf 136904835670185)) (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 3825541159) (lf 14832771277) (lf 16443662549)) (node (lf 10182981059645553156114) (lf 62125695688721) (lf 14832804051) (lf 3309861)) (node (lf 102815008792731) (lf 101717107957911) (lf 14832738461) (lf 3539303))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (lf 123705863905425) (lf 1745097) (lf 129757540335786)) (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 131405532684431) (lf 136904835801273)) (node (lf 100615582834835) (lf 132503030833297) (lf 14161600663) (lf 3359031)) (node (lf 121506840682645) (lf 66524279136281) (lf 123710025212065) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 434221) (lf 5973286983) (lf 16175194287)) (node (node (lf 97316511015053) (lf 16643981379) (lf 97316511015053) (lf 97316511015053)) (lf 7315234859) (lf 132505178595533) (lf 3195139)) (node (lf 1253401) (lf 102816485367955) (lf 16711885013) (lf 3227973)) (node (lf 122606352326811) (lf 136902151184565) (lf 958565) (lf 12483428368))) (node (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218610196615) (lf 5302231115) (lf 1085498367919390896)) (node (node (lf 3422724115) (lf 16242229350) (lf 3422724115) (lf 3422724115)) (lf 1360113478899384334) (lf 8855378520966094717072) (lf 3522833)) (node (lf 119309428072601) (lf 7852171285) (lf 761931) (lf 3318163)) (node (lf 35736342749209) (lf 12550750362) (lf 1071984270166769830) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 614467) (lf 1117024664621220008)) (node (node (lf 43432789794827) (lf 1523779) (lf 43432789794827) (lf 43432789794827)) (lf 7046897705) (lf 14832738445) (lf 16712114357)) (node (lf 117110136316053) (lf 62126769446929) (lf 16443449557) (lf 3162411)) (node (lf 102815008776331) (lf 101167352135846) (lf 15101321375) (lf 3342701))) (node (node (node (lf 13355901063) (lf 10604027934) (lf 13355901063) (lf 13355901063)) (lf 8264866511433774596240) (lf 12027628456416746422278) (lf 1974509)) (node (node (lf 113810124955787) (lf 16241918016) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 8781650092016033906830) (lf 136904768684216)) (node (lf 10671562903) (lf 132504104607889) (lf 122060287918230) (lf 3522871)) (node (lf 990879889489084564) (lf 66524816023577) (lf 1013431976714764496) (lf 3506553))) (node (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (lf 1482915) (lf 14027399367) (lf 16040911055)) (node (node (lf 97317584773263) (lf 126457662455886) (lf 97317584773263) (lf 97317584773263)) (lf 7315234829) (lf 114912858284177) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 133602945163411) (lf 15101272217) (lf 3162439)) (node (lf 720663361889681550) (lf 136902151184537) (lf 1612345848116068390) (lf 113259361976336))) (node (node (node (lf 95118293049483) (lf 126455514972206) (lf 95118293049483) (lf 95118293049483)) (lf 127004935774343) (lf 13893197963) (lf 134706483716275)) (node (node (lf 10134659219) (lf 16644980856) (lf 10134659219) (lf 10134659219)) (lf 131403519221927) (lf 1728595) (lf 3424537)) (node (lf 7969822190145161576596) (lf 12416622741) (lf 1810525) (lf 3490145)) (node (lf 53330676293663) (lf 35738221912093) (lf 66527500755017) (lf 13087473688)))) (node (node (node (node (lf 1006706695) (lf 16241623068) (lf 1006706695) (lf 1006706695)) (lf 123708011454623) (lf 1728707) (lf 15906660555)) (node (node (lf 43433863536647) (lf 1523813) (lf 43433863536647) (lf 43433863536647)) (lf 15637749927) (lf 43435743043599) (lf 66527500640313)) (node (lf 17044108140563) (lf 106114751783081) (lf 9003002018649834406036) (lf 3359023)) (node (lf 837755303000948874) (lf 100617260679318) (lf 1843297) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 136350046027806) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 113812943986823) (lf 1941677)) (node (node (lf 113811198697607) (lf 15033172035) (lf 113811198697607) (lf 113811198697607)) (lf 12550791339) (lf 62128917192783) (lf 1999068)) (node (lf 100615985488019) (lf 8855301943827497320592) (lf 1777753) (lf 3375425)) (node (lf 1302559) (lf 136901614297269) (lf 1013430876934635680) (lf 3383707))) (node (node (node (lf 10403029131) (lf 1982499) (lf 10403029131) (lf 10403029131)) (lf 98967590600866) (lf 14564335817) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 123709085556881) (lf 3449251)) (node (lf 101715094462613) (lf 8929061900174174208146) (lf 136904298930389) (lf 3440975)) (node (lf 999887088878010510) (lf 9150449853405433594008) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 112711552966797) (lf 12483739702) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298439) (lf 5167996941) (lf 134156727894194)) (node (lf 10403111059) (lf 1071953480082833550) (lf 1089987672217763986) (lf 3440927)) (node (lf 1269787) (lf 1499191) (lf 53332555767837) (lf 3228003)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 132506789404873) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (lf 53330676293657) (lf 106115221553312) (lf 136905372803273)) (node (node (lf 17043571204107) (lf 123157516910646) (lf 17043571204107) (lf 17043571204107)) (lf 8486322024707295297670) (lf 14832738507) (lf 16712114419)) (node (lf 14161436819) (lf 35737416622121) (lf 6241820693) (lf 3195173)) (node (lf 2080595979) (lf 1396146674501730326) (lf 123709890863261) (lf 3424615))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 123705863938193) (lf 1679555) (lf 130857723248842)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 114912858300559) (lf 136905641238745)) (node (lf 10256524826167014998022) (lf 132503030849681) (lf 14967054487) (lf 3195187)) (node (lf 86322065875085) (lf 35737953558553) (lf 1585320401054597152) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 1523747) (lf 92919001391241) (lf 92919001391241)) (lf 1400995) (lf 15503777927) (lf 1974511)) (node (node (lf 7600842271574581174406) (lf 16107724912) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 3288703019) (lf 62128917192777) (lf 1949918)) (node (lf 12282224791) (lf 102816619602099) (lf 66526963769369) (lf 3547567)) (node (lf 1288046537603203086) (lf 136901614297257) (lf 827491) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 12483674158) (lf 11476885643) (lf 11476885643)) (lf 56628540203047) (lf 15638012041) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 1982565) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11142049619144025096206) (lf 132506252353681) (lf 3293453)) (node (lf 101715094446217) (lf 4094107701) (lf 136904298930329) (lf 3277145)) (node (lf 35736342749213) (lf 102816283967642) (lf 1071984270166999238) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 106113677910173) (lf 106115221553312) (lf 1117024664621465768)) (node (node (lf 43432789811215) (lf 16241836086) (lf 43432789811215) (lf 43432789811215)) (lf 2751782921) (lf 15906513101) (lf 16443662517)) (node (lf 86321931657363) (lf 62126769446957) (lf 16443416787) (lf 3326245)) (node (lf 102814874558611) (lf 101717107859607) (lf 1008927826794610844) (lf 3178861))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (lf 123708011454617) (lf 1745101) (lf 130857051963562)) (node (node (lf 113810124972175) (lf 12885729344) (lf 113810124972175) (lf 113810124972175)) (lf 1342096881098178570) (lf 8781650092566125297862) (lf 136905574121688)) (node (lf 10268893331) (lf 106114751733905) (lf 14966907031) (lf 3424567)) (node (lf 121506572181645) (lf 66524816023605) (lf 123710025179297) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 1597603) (lf 900812294115631238) (lf 900812294115631238)) (lf 10773348927599370633250) (lf 5973352521) (lf 1958119)) (node (node (lf 114908697059469) (lf 16644595832) (lf 114908697059469) (lf 114908697059469)) (lf 4094042157) (lf 114912858316945) (lf 3219847)) (node (lf 31337759301641) (lf 133603213615283) (lf 14564368537) (lf 3260741)) (node (lf 122606352326807) (lf 136901614280857) (lf 1892455) (lf 105562780467216))) (node (node (node (lf 42333143965709) (lf 113261375242286) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 5302214667) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 8855446076609906966672) (lf 3293461)) (node (lf 119309428007049) (lf 12416622771) (lf 761883) (lf 3375457)) (node (lf 53328528793625) (lf 102816283967642) (lf 1071983720075411622) (lf 12483493912)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 811075) (lf 16040960227)) (node (node (lf 43433863536651) (lf 1597626) (lf 43433863536651) (lf 43433863536651)) (lf 11879653543) (lf 15906480269) (lf 16443416757)) (node (lf 954862087250813074) (lf 106114751783085) (lf 16443482325) (lf 3195179)) (node (lf 711654513434574986) (lf 101167352135830) (lf 1827023) (lf 3285391))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773776) (lf 12027736542807803314182) (lf 16175177933)) (node (node (lf 113811198697611) (lf 136352327729216) (lf 113811198697611) (lf 113811198697611)) (lf 12550774955) (lf 1712209) (lf 16443613405)) (node (lf 100615582834823) (lf 7084346957107568115856) (lf 118761350283414) (lf 3211577)) (node (lf 990879889489084556) (lf 94300641405253634983526424) (lf 1013431976714764448) (lf 3539321))) (node (node (node (lf 2885902347) (lf 15436374118) (lf 2885902347) (lf 2885902347)) (lf 1417385) (lf 14564270279) (lf 16040911023)) (node (node (lf 97316510998665) (lf 131955220676686) (lf 97316510998665) (lf 97316510998665)) (lf 11879686315) (lf 132506252353743) (lf 3293443)) (node (lf 84628054252200188107210760) (lf 133603213598867) (lf 16711885001) (lf 3211591)) (node (lf 8191075032088930599054) (lf 136901614182553) (lf 1612345298024710182) (lf 123154966773776))) (node (node (node (lf 112710479093899) (lf 131953073193006) (lf 112710479093899) (lf 112710479093899)) (lf 100617059360903) (lf 927853687049044106) (lf 134706483585203)) (node (lf 10403094675) (lf 131403519221903) (lf 16309199059) (lf 3490073)) (node (lf 7969822186296669536392) (lf 16443187381) (lf 6510321749) (lf 3514795)) (node (lf 18143888220177) (lf 1423171020843745308) (lf 66528037642313) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 1859779) (lf 15906660523)) (node (node (lf 43433863667727) (lf 15436562534) (lf 43433863667727) (lf 43433863667727)) (lf 12416589993) (lf 1504246261309063238) (lf 1693419988130267224)) (node (lf 17044108140551) (lf 97318524493969) (lf 14967054547) (lf 3440943)) (node (lf 837756402512576650) (lf 1515577) (lf 53332555800609) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 11677319203) (lf 110510650499207) (lf 110510650499207)) (lf 352291) (lf 15503794375) (lf 16175177933)) (node (node (lf 6420178585566483398790) (lf 15033983072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745452171) (lf 53331750412305) (lf 1933532)) (node (lf 10671546515) (lf 8855301943827497287824) (lf 66526963769429) (lf 3440961)) (node (lf 17044242358287) (lf 106115288719529) (lf 1859683) (lf 83572547584016))) (node (node (node (lf 13624254603) (lf 1982627) (lf 13624254603) (lf 13624254603)) (lf 1368103) (lf 15638077641) (lf 1657386792527921200)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 132505178579089) (lf 3482023)) (node (lf 119307280507029) (lf 1482805) (lf 123709622493337) (lf 3457359)) (node (lf 999886538786652302) (lf 9150418326558640242840) (lf 131407143526599) (lf 16241524752))) (node (node (node (lf 918828891648401546) (lf 105565330604086) (lf 918828891648401546) (lf 918828891648401546)) (lf 6715398561535624495238) (lf 6241787981) (lf 134156727763122)) (node (lf 12013723795) (lf 1071952929991475342) (lf 1744981) (lf 3473695)) (node (lf 17044376608787) (lf 31339772698647) (lf 53332555702301) (lf 3260771)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 132506789404841) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 12953518256) (lf 136905372803241)) (node (node (lf 25839664226315) (lf 12214640694) (lf 25839664226315) (lf 25839664226315)) (lf 1384489) (lf 15906480331) (lf 136905641320661)) (node (lf 7748434236364146507923) (lf 35737416622097) (lf 7852433429) (lf 3227941)) (node (lf 87421711769747) (lf 1396146124410372118) (lf 15101304989) (lf 3457383))) (node (node (node (lf 11208302727) (lf 12483543070) (lf 11208302727) (lf 11208302727)) (lf 123708011454621) (lf 1745091) (lf 130857723248810)) (node (node (lf 96216999387271) (lf 13087801408) (lf 96216999387271) (lf 96216999387271)) (lf 15637749897) (lf 131405666967751) (lf 136905641238713)) (node (lf 10256632912558071889926) (lf 106114751766673) (lf 14967005383) (lf 3277107)) (node (lf 121506572230805) (lf 66524816023607) (lf 12986944727638820388896) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 1523875) (lf 110511187435657) (lf 110511187435657)) (lf 1466531) (lf 8486430125394151096454) (lf 16175194343)) (node (node (lf 82209907429036952849072140) (lf 1982531) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094009387) (lf 62128917192721) (lf 3162371)) (node (lf 12282159239) (lf 100617462112403) (lf 12691900403601361141784) (lf 3178821)) (node (lf 88521357615255) (lf 136901614297241) (lf 860261) (lf 95667175669776))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 1085498367919587536)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 1360113478899417126) (lf 8855446076609906966728) (lf 3457297)) (node (lf 119309428007061) (lf 7852204085) (lf 136903761928345) (lf 3359067)) (node (lf 53328528793629) (lf 12550815914) (lf 1071984270166999206) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 123705863954589) (lf 1597507) (lf 1080992019110232232)) (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 3825606697) (lf 14027432077) (lf 134706483601589)) (node (lf 99516339658901) (lf 35737416572945) (lf 14295916693) (lf 3162407)) (node (lf 102814874558603) (lf 100617327796375) (lf 1843423) (lf 3244397))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 123708011454609) (lf 116561924391106) (lf 1941613)) (node (node (lf 113811198713999) (lf 126456722931776) (lf 113811198713999) (lf 113811198713999)) (lf 102816082665643) (lf 8781650092566125297806) (lf 136905574121656)) (node (lf 87421443301511) (lf 132504104607913) (lf 122060287918278) (lf 3473719)) (node (lf 720662262378037388) (lf 35737953443865) (lf 123709890961569) (lf 3449251))) (node (node (node (lf 1138699) (lf 13825064995) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 5436416009) (lf 1958095)) (node (node (lf 97316511015049) (lf 123159127523406) (lf 97316511015049) (lf 97316511015049)) (lf 7315267629) (lf 123709085573321) (lf 3227907)) (node (lf 48929945346057) (lf 102816619585683) (lf 15101272265) (lf 3293509)) (node (lf 87421577519247) (lf 106115288604825) (lf 1612345848116297798) (lf 9664225296))) (node (node (node (lf 9887797121271134789642) (lf 123156980039726) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 100616656707719) (lf 13893214411) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 16242311280) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 8855446076609906933904) (lf 3211543)) (node (lf 6789122479188201341064) (lf 12148170901) (lf 614427) (lf 3440993)) (node (lf 35736342749201) (lf 102816283967642) (lf 1908841) (lf 105563317338136)))) (node (node (node (node (lf 873787397950750854) (lf 126454307012636) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910161) (lf 1630403) (lf 16040960203)) (node (node (lf 25840603750407) (lf 13825949774) (lf 25840603750407) (lf 25840603750407)) (lf 12416524455) (lf 1695823) (lf 1117027414004367540)) (node (lf 954862087519248530) (lf 97318524526737) (lf 14832803989) (lf 3244331)) (node (lf 837756402579759250) (lf 828762948696850582) (lf 1826975) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671624741008) (lf 13893181639) (lf 16175177901)) (node (node (lf 96217938911367) (lf 13825065027) (lf 96217938911367) (lf 96217938911367)) (lf 11611234443) (lf 53331750412365) (lf 16376496348)) (node (lf 10268893319) (lf 8855301943827497320616) (lf 122060287819926) (lf 3277117)) (node (lf 990878240020267148) (lf 106115288719541) (lf 1013431976714698912) (lf 3187075))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 1482921) (lf 15638012103) (lf 16040714415)) (node (node (lf 114910844559501) (lf 16242032718) (lf 114910844559501) (lf 114910844559501)) (lf 11611234445) (lf 123709085573265) (lf 3326211)) (node (lf 88520954929301) (lf 6863008549520194945170) (lf 14564270233) (lf 3342663)) (node (lf 999887088878043286) (lf 7084382990303170461848) (lf 131407277777123) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 16241770542) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 1679437) (lf 133605898215603)) (node (lf 12013707411) (lf 1071953480082866342) (lf 14295916691) (lf 3522841)) (node (lf 7969822190145161576584) (lf 16443154581) (lf 6510321741) (lf 3539297)) (node (lf 35736342732825) (lf 1581121) (lf 66528037642281) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 106113677893785) (lf 696397) (lf 15906463915)) (node (node (lf 87420906365067) (lf 16107651184) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 1504246261309063182) (lf 1693419988130267192)) (node (lf 30238650343447) (lf 132503030849705) (lf 14564352199) (lf 3457327)) (node (lf 1286173) (lf 35737953558581) (lf 1585320401323098192) (lf 3506545))) (node (node (node (lf 92919001325703) (lf 11678277678) (lf 92919001325703) (lf 92919001325703)) (lf 417827) (lf 13490512007) (lf 16175177901)) (node (node (lf 7600770206283894702214) (lf 15435874371) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12550758539) (lf 62127843434513) (lf 16376496348)) (node (lf 12282159251) (lf 8855301943827363070096) (lf 53332287332377) (lf 3473729)) (node (lf 1288047087694594070) (lf 106115288719513) (lf 1594329250314862626) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 16643981347) (lf 10403045515) (lf 10403045515)) (lf 30239724216359) (lf 14027399305) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 16242180192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 132506252353737) (lf 3514795)) (node (lf 101715631349911) (lf 3825639475) (lf 136903762026649) (lf 3490127)) (node (lf 1318945) (lf 9150449853405433495704) (lf 131407143526567) (lf 136349106503696))) (node (node (node (lf 918828892453707914) (lf 12214362166) (lf 918828892453707914) (lf 918828892453707914)) (lf 8486322024707362447522) (lf 7315529805) (lf 133605831098546)) (node (lf 14161207443) (lf 1450033) (lf 6241853525) (lf 3490079)) (node (lf 17044376608779) (lf 11437233557518980268054) (lf 15101305045) (lf 3309923)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 136904835915977) (lf 16241590296))))) (node (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 12953518240) (lf 132506789159081)) (node (node (lf 25839664226311) (lf 126456051843126) (lf 25839664226311) (lf 25839664226311)) (lf 3288670247) (lf 13758980237) (lf 136905641320629)) (node (lf 1220629) (lf 62126769446959) (lf 14564368595) (lf 3260709)) (node (lf 87421711769739) (lf 101717107957927) (lf 14832803997) (lf 3506535))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (lf 106113677861009) (lf 1679561) (lf 130857723052202)) (node (node (lf 113809185431687) (lf 113262583201856) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123400) (lf 122609439694991) (lf 136905641107641)) (node (lf 87421443301523) (lf 132504104607917) (lf 14967005335) (lf 3309875)) (node (lf 121506572230797) (lf 66524279136297) (lf 123710025212113) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 1859747) (lf 1646665) (lf 16175194319)) (node (node (lf 82209907429036952849072136) (lf 1982659) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3020251149) (lf 123709085573325) (lf 3187075)) (node (lf 6715326495144419672198) (lf 133602945179827) (lf 15101272277) (lf 3195205)) (node (lf 88521357615247) (lf 106115288703129) (lf 893029) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 100617059377319) (lf 1663051) (lf 1085498367919587504)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417102) (lf 8265082710607389065360) (lf 3490065)) (node (lf 101715631349897) (lf 7852236853) (lf 9150593986187708924056) (lf 3539291)) (node (lf 18144022437905) (lf 12550815898) (lf 8781695141208057757862) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (lf 88521357598865) (lf 581699) (lf 1117020816129196200)) (node (node (lf 25840603750411) (lf 12886425664) (lf 25840603750411) (lf 25840603750411)) (lf 3825541129) (lf 15906611405) (lf 16712114389)) (node (lf 117108525703317) (lf 62126769446953) (lf 14832836821) (lf 3211559)) (node (lf 102815008776339) (lf 828762948696850582) (lf 15101321423) (lf 3309933))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 7084274890716363292816) (lf 1630279) (lf 1639370194458083372)) (node (node (lf 96217938911371) (lf 131954281152576) (lf 96217938911371) (lf 96217938911371)) (lf 11745468587) (lf 8781650092566125265038) (lf 136905573990584)) (node (lf 100615985504407) (lf 132503030800529) (lf 999917878626533526) (lf 3506487)) (node (lf 8117288054694580748428) (lf 66524816023593) (lf 123709890896033) (lf 3473785))) (node (node (node (lf 1812062219) (lf 13825761358) (lf 1812062219) (lf 1812062219)) (lf 1417379) (lf 7047159881) (lf 1958063)) (node (node (lf 114908697059465) (lf 13825253454) (lf 114908697059465) (lf 114908697059465)) (lf 7315365933) (lf 132505178595529) (lf 3260675)) (node (lf 48932092846089) (lf 133603213631667) (lf 16711950553) (lf 3342661)) (node (lf 122606218076311) (lf 136902151184553) (lf 1612345848116297766) (lf 13087408144))) (node (node (node (lf 86321394720907) (lf 11677769774) (lf 86321394720907) (lf 86321394720907)) (lf 127005875314855) (lf 13758980235) (lf 134706483716307)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 97318524477583) (lf 8855446076609772716176) (lf 3375385)) (node (lf 7969714099905612644488) (lf 16443154611) (lf 1558296054108602394) (lf 3473761)) (node (lf 53328528793617) (lf 35738221977629) (lf 66528037642343) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 1663171) (lf 16040960171)) (node (node (lf 43432789794823) (lf 15033909344) (lf 43432789794823) (lf 43432789794823)) (lf 11342766217) (lf 44535523139655) (lf 2039929)) (node (lf 1237015) (lf 132503030849709) (lf 16443416725) (lf 3309867)) (node (lf 837756402579759242) (lf 101167352037526) (lf 14966972575) (lf 3441009))) (node (node (node (lf 1122313) (lf 16241639454) (lf 1122313) (lf 1122313)) (lf 8265006124671490523280) (lf 127007486189767) (lf 1941709)) (node (node (lf 113810124955783) (lf 13826023502) (lf 113810124955783) (lf 113810124955783)) (lf 102816082649227) (lf 53331750412361) (lf 1999084)) (node (lf 12282175639) (lf 8855234388183685070992) (lf 122059885166742) (lf 3350935)) (node (lf 990879889489035404) (lf 101717107974297) (lf 1013431976446263456) (lf 3219847))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 1482925) (lf 13490512009) (lf 1974385)) (node (node (lf 114910844690577) (lf 136353267253326) (lf 114910844690577) (lf 114910844690577)) (lf 15906218155) (lf 132506252353741) (lf 3350935)) (node (lf 84122774184073) (lf 8929043885775664726162) (lf 16711884953) (lf 3359055)) (node (lf 999887088878043278) (lf 9150449853405433594024) (lf 131407277777063) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 136351119769646) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427527) (lf 6241755211) (lf 134156727894226)) (node (lf 14161191059) (lf 1071953480082866318) (lf 16309182611) (lf 3359007)) (node (lf 7969822190145161560200) (lf 1098979476296319124) (lf 6510321693) (lf 3162467)) (node (lf 53328528777241) (lf 35738222010417) (lf 136905372803303) (lf 10201374744)))) (node (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 11953940565911115726914) (lf 16040878251)) (node (node (lf 96216999387275) (lf 1982650) (lf 96216999387275) (lf 96216999387275)) (lf 15637815465) (lf 1504246261309030414) (lf 1693419988130136120)) (node (lf 30238650327059) (lf 106114751783057) (lf 14564352151) (lf 3506479)) (node (lf 51131384569883) (lf 66524279136309) (lf 1585320401323098144) (lf 3539313))) (node (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (lf 811043) (lf 15503843527) (lf 132507057627309)) (node (node (lf 7600842263877932630150) (lf 15436636262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 6862972516324592599178) (lf 62128917192781) (lf 16376496348)) (node (lf 100615985488007) (lf 1466419) (lf 66526963769417) (lf 3506497)) (node (lf 1288047087694594062) (lf 136902151184567) (lf 16309346531) (lf 86871082516496))) (node (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (lf 56628540153895) (lf 15638143177) (lf 1657386792259289136)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 123709085524113) (lf 3547567)) (node (lf 101715094462601) (lf 4094074931) (lf 136904298930377) (lf 3539279)) (node (lf 18144022470681) (lf 9150449853405299277976) (lf 127008828350631) (lf 85772107743256))) (node (node (node (lf 918828892453732493) (lf 13087719478) (lf 918828892453732493) (lf 918828892453732493)) (lf 8486285992611741450374) (lf 7315628109) (lf 2007157)) (node (lf 12013756563) (lf 35737416622125) (lf 7852466261) (lf 3522847)) (node (lf 2080612379) (lf 1396146674501828646) (lf 123709890928797) (lf 3342691)) (node (lf 35736342700049) (lf 1441187618644951072) (lf 136904835915945) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce3e9830910d9 0x219247ac5c70c5d 0x1f2a47bc3090622 0x23de47b87c5060e) (w 0x173a47cc4b90935 0x10b247dc239047e 0x23dc32f48fd88b2 0x240604482e691ff)) (q (w 0x1bda481c7b90f01 0x241e39c89058f72 0x1eb438d4909837a 0x237a486c7831217) (w 0x1fe2487c8d90bde 0x244e2f789118a86 0x1fea48ac7b90e71 0x245e47788db0a86))) (q (q (w 0x1d0248cc4cb0959 0x246e1ff87418dbe 0x2446475891111b1 0x1bf41ff86dd0e7d) (w 0x247e0bc83e6923b 0x1cec490c7ad0f55 0x24961ff869d1247 0x249e3d587ad0f2d)) (q (w 0x178a494c4590acd 0x1554216492b8b7e 0x24be3dc8718925b 0x24c63d587ad0ed9) (w 0x24d634f89338b46 0x1daa49bc5ef0d35 0x24ee0e08939920a 0x1ea249ec7b90f51)))) (q (q (q (w 0x17bc49b85cd1206 0x239c26287d6927f 0x1d343b487089283 0x1e124a1c41f0496) (w 0xa541c949458db6 0x245648a8718928f 0x188a4a4c93d0e51 0x18424a5c4170836)) (q (w 0xa4257494d8532 0x254624088fc929f 0x1ee43ca4953895e 0x132c268842c92ab) (w 0x255e07f867c8997 0x6fc37fc6df0dfd 0x256e3d3878c92b3 0x1d22382c62f0e0a))) (q (q (w 0x1d2620f862f12b6 0xbea373c7730dcd 0x98c172495b8572 0x257e15483e892bb) (w 0x6fc173896182f2 0x1b8437b871912c7 0x1c6633786228dc3 0xffa4b2c92f0f29)) (q (w 0x15dc40b4967860e 0x1c743cd86fa92d3 0x25b609a853492d7 0x23fa4a9c9530961) (w 0x7b43e948ff8bde 0x1a6432f496f83e2 0x1dac3ca83ff0b46 0xd4c00a46998e72))))) (q (q (q (q (w 0x50c0ed4971848a 0x25d61d2837e92e7 0x25de22884590a69 0x25e6019843b04fd) (w 0x196a4bdc9550f01 0x189a4bec6a1124e 0x6fa4bfc2f700c2 0x247c0df498192d6)) (q (w 0x247e38e86db0df6 0x260e0f5811d0381 0x1ada4c2c36b06a9 0x8640ec498785ae) (w 0x1c6c17449898b22 0x263631886649317 0x188a4c7c5570d61 0x241c0e049918c62))) (q (q (w 0xf1c12c490787fa 0x26562b085b69327 0x1b2e36587610a89 0x7623b0c13103a9) (w 0x15540b749978262 0x15342db49998262 0x26763b987709337 0x26862d0899f8e7e)) (q (w 0x102a3adc79b0eb5 0x13742db49a3865a 0x1d763b9875c934b 0x1b6439549a78e3e) (w 0x26a649c85a08db3 0x523b2c7b90ec9 0x52424c8a51092 0x52428c8511176)))) (q (q (q (w 0x10b2422c893108a 0x16dc2c0857d099a 0x10fc25549ab8b66 0x26be2a885b2935b) (w 0x10b42c084c70b69 0x163c4d585610ab6 0x16042be842c9363 0x26d616d84089367)) (q (w 0xf344c949b78d76 0x24b62a5892c9327 0xba438ec6db0e39 0x8443b049b98e7a) (w 0x65c00581948ec3 0x65e263842c832b 0x1ce4394c7b90e51 0x1cba4dec3831377))) (q (q (w 0x1bf41c189bf8dba 0x270e4aa86f69383 0x1e7a4e2c6d90df1 0xe124e3c65f0dbe) (w 0x524dfc6fd137e 0x1c82420c87f1082 0xc4c20446df8dbe 0x272e32986c29393)) (q (w 0x237a4e6c6dd0df9 0x273e44188a9074a 0x92c39987b70e05 0x1b743b885a08e07) (w 0x64405881d68e67 0xba436e871e93a3 0x1b4439246dd8dfa 0x107a368c7070682)))))) (q (q (q (q (q (w 0x9141f246fd8e8a 0x1c2a4e9c9930486 0xbea36bc24b0dae 0x49c0ea470b80ba) (w 0x1a0c35749d5831e 0x27662c686c293af 0x276e20282d307c9 0x27761f3806307c9)) (q (w 0xba44efc92f0ed5 0x278e4cf83fc93c3 0xe624f2c0b11091 0xbd24f3c241048a) (w 0x279445349e98572 0x105420c853693cb 0x27b615c862693d7 0x92a4f7c3210809))) (q (q (w 0x1a0c33c47058e0a 0x27ce2df862493e3 0x1dac4fac7b90ead 0x12ba4fcc49f13ef) (w 0x1d6c37d49fb886a 0x1caa4ffc49f13fb 0xc9c204472b9216 0x107c36587469217)) (q (w 0x1d1e3d687588d97 0x17aa500c27505f5 0x1742501c4150836 0x24740e045d18bde) (w 0xece38183b2940b 0x1b0415b870b07d1 0x20f443480148e07 0x27ac4f380148e17)))) (q (q (q (w 0x14540d2811493cf 0x213c00a4a0781e6 0xdb408a484f916e 0x28260bf881286db) (w 0x282e174896b0381 0x13d62a584f50a61 0x183a506c24104fd 0x283e334866708b6)) (q (w 0xe4a508c34307c9 0x19aa509c129069a 0x1e6250ac45908be 0x1943134a178db6) (w 0xf7412a83d89433 0xf7618283fe87b3 0x81e098820703a9 0x14ba50dc29504f9))) (q (q (w 0xf9250ec4150832 0x169250fc2a9067e 0xa8c2324a219262 0x28961b583e69447) (w 0x1b12513c72b05d5 0x43808a298f6a 0x17b434e4a2b8496 0x28be2a1869e945b)) (q (w 0x28c6173891507f9 0x1b1636386c50001 0x1b1e1d183a50ffd 0x101213ec24104f9) (w 0xe944324a33865a 0x133c2164a3590c2 0x28e613182ea946f 0x2884517c3a9145d))))) (q (q (q (q (w 0x98c2e94a218a86 0x170612385c09477 0x1cb251ec0b703b1 0x1943154a3f8db6) (w 0x18b43124a4180c6 0x116c2734a438552 0x18aa522c6670cd2 0xba2523c05f00c2)) (q (w 0xe941ff4a4992ca 0x169449886a09497 0x29362f786a08b4b 0x1d5a527c6310c49) (w 0x1b6c39e495592aa 0x294633f86b48db7 0x162a529c03305f1 0xae417b4a558a26))) (q (q (w 0x1b6e36d879894af 0x19fc35c479987fe 0x296e31886b494b3 0x1a5252ec3a5104d) (w 0x26ec1c04a5f8a22 0x24b4095852e94c3 0xdbc35c4a638026 0x299e2b88a5894cb)) (q (w 0x1e12534c29305ed 0x19fc35b4785947e 0xeec2024a3f8c5a 0x29b631686ba94d7) (w 0xb9a537c5f90cc9 0x144c35d496592ca 0x13142f785a494e3 0x29ce26985b08b4b)))) (q (q (q (w 0x1f6253ac66b115d 0xc1c53bc873060a 0x23dc53b4a7985be 0x29ee1d488b294ef) (w 0x153453ec4350a69 0x2a063d6878294ff 0x12c2541c9471419 0x26b2542c651087e)) (q (w 0xcc29b49ad8ca2 0x143c2164a87805e 0x2a2e21a84aa9513 0x279645380b713c9) (w 0x14c2546c0330a69 0x24f43ab4a8f88a6 0x24f62a385348eaf 0x1994334829f0c1d))) (q (q (w 0x2a46288842c8c1f 0x2a4e2a3854d0859 0x10b254ac4410a6d 0x14242164a978abe) (w 0xcec12983389533 0xe6c2f686b08673 0x1abc151860c8677 0xa7c3584a9b8d56)) (q (w 0x2a7e33f869c953b 0x65a550c2bb05f5 0x259432e4197899a 0x1c864e3872092cb) (w 0xe624e3c2951419 0x1f9400a4aa39506 0x129429647e58fe2 0xcdc20444a58b6e))))))) (q (q (q (q (q (q (w 0x197a552c25504ae 0x28a43a24aa78f2e 0x101a514c41f0002 0x1c40d64aa9930a) (w 0x14c428485b280e3 0x93612680149557 0xf6a179c2f30811 0xf6e20484070536)) (q (w 0x75a556c4dd0859 0x16ec33c4aaf813a 0x2ace1a783989563 0xe4255ac34f07d9) (w 0x9fe12a83b504fe 0x2ade2da84590b65 0x75a55cc5110d69 0x10b255dc09d042e))) (q (q (w 0x278c2cf4047808e 0x2af626285a293c7 0xf9a55fc7730f39 0x24b44b64ac1869e) (w 0x2b0e289867692db 0x2752562c2bd07d1 0x1aaa563c5910426 0x1aba564c6090aa6)) (q (w 0x14da565c6ab0546 0x26ec1ff4a8f951e 0xd84368824a9377 0x122424880dc8da3) (w 0x27ce32589f2959b 0x2b3e09e81450029 0x2b460de89390b3d 0xe4a569c34f0cf9)))) (q (q (q (w 0x13642da4ad5868a 0x11ac5144ad7845a 0x16fc33b4ad988d2 0xe044e281c095b7) (w 0xdbc339869495bb 0x16cc11184e895bf 0x2b8621584290b62 0x19aa571c32d0ccd)) (q (w 0x8742034ae58bee 0x15842ad842c95cf 0x2bae2f6866a95d3 0x2ab254bc559152d) (w 0xdbc1f24aad89ae 0x6fc49c85a295db 0x2bc604584bb15df 0x17bc2a189330d41))) (q (q (w 0x1eec0f087de9267 0x164c21f853695e7 0x29a653482fa95eb 0x2bde032805d0959) (w 0x2be623686370c45 0x1dc257dc20f03b1 0xd3c33c4abf957e 0x2bfe560886295fb)) (q (w 0x178c2f5829904f6 0x2c062df86c1107a 0x10ec33b86890859 0x11bc0328b010a4a) (w 0x16fc36088690c56 0xaf434683549603 0x16fc58086770cfa 0x1f9a346c00b107a))))) (q (q (q (q (w 0x45c08e85330a96 0x2c0e56288629603 0x742582c40710c9 0x264a583c09d041e) (w 0x43c40249b5936a 0x2c260ee81e502ee 0x2a6c1b5863504b1 0x19ec2a486af1596)) (q (w 0x18c44394b0b8d0a 0x2c3e25c8658961b 0x1e5431888730bde 0x1bde31686f70f72) (w 0x21943f389b5080d 0x6f40ee81f103d6 0x2c0458588770dee 0x16542c6882110da))) (q (q (w 0x2c464358871107a 0x7dc41081871009 0x17bc5864b1383d6 0x2182586c7870b9a) (w 0x111458181791622 0x1a36346859310d2 0x2b6e3428adb1615 0x14ca55ac2bd1569)) (q (w 0x2c0e3f381370a96 0x19da57fcaff0d19 0x2c462df8b0b8d12 0x218a58ac4b70b45) (w 0x14cc288867b069e 0x1bdc0de4b17822e 0x2c6e2a1859e9633 0x16544108b171631)))) (q (q (q (w 0x164c435858d10da 0x2c4c5814b1782f2 0x21dc2228aff162e 0x164c2c6886d15b6) (w 0x2c444388869107a 0xcac205468d8d1a 0x2c0e1498a0c95ff 0xfb256dc83d15b5)) (q (w 0x2c4e4b8867d0c36 0x2c5e2a5812b0a65 0x6f443181791625 0x1bdc58b87e703d6) (w 0x21ac222886d1602 0x16542c9858d1042 0x20f4434868d002a 0x1bde56d887710e2))) (q (q (w 0x18ac4b882d7057d 0x14ca580c6c10cfa 0x14442c98acf088a 0x1bdc43083510cf6) (w 0x1a3400a8b010b7e 0x2c2a346c83d10d2 0xf92346c68d0c32 0x2b4c1a786f78c36)) (q (w 0x9b41e08396959f 0x2c2e2b886b89603 0x1962567cacf10c5 0x17bc25c859f157e) (w 0x18c434488731616 0x26d45844b138c5a 0x1f14432854b0072 0x7ac0f781f10fce)))))) (q (q (q (q (q (w 0x1654410883d03ba 0x1f24dac58d10da 0xcbc06e80e10436 0x21cc3e2863504b2) (w 0x168425984b90976 0x2c2641e8b0b0696 0xd544c2811102e5 0x2c343b987711612)) (q (w 0x1a2433b867b0b76 0x14cc2178027005a 0x14e42a187e7026a 0x21b456789b51626) (w 0xc215883d0b1a 0x446435868d000a 0x5b2346c74f083d 0x164c088474f8072))) (q (q (w 0x2c444388adb10ee 0x1dc632686c28223 0x1dc24c2c1370fcd 0x12cc2d049b58222) (w 0x2b6e11589b0959f 0x19dc584c6130d85 0x2c462968b0d8a22 0x12e432c897b0b99)) (q (w 0xaf44b8497b8bde 0x264e4c9840a9627 0x21a44da84451621 0x249c32c49b58222) (w 0x21cc2f78937124f 0x1d0c3984b1190e2 0x14b401885308e63 0x12aa586cb0d162f)))) (q (q (q (w 0x2c3258cc4ad005a 0x2c424dac9b50222 0x1672586c8730972 0x101a588c659157e) (w 0x4443614b1d8456 0x14b2088c9b50c96 0x6fa4dacb17088a 0x12e432e49399272)) (q (w 0x2c8629c859e963f 0x444591c6370859 0x14e4298411190d2 0xe4c0178a0c964b) (w 0x13cc2164b278722 0x44608888690c6e 0x2ca6247848b0b61 0x107c3bb87b50e89))) (q (q (w 0x1d343b487a28e8b 0x1732595c41f0d02 0x16344364b2d8bde 0x1f9c1988992965f) (w 0x7bc0f588650f8a 0x264e41e81dd03e2 0x17fc2f282950d61 0x2cce32586c29663)) (q (w 0x25362f1894d0bd5 0xe5a59ac5f70d55 0x1a0c35b4b37877e 0x1ad259dc1111673) (w 0x119c3134b3d8d06 0xe406d4b3f8552 0x2d0e14c860c9683 0x14b429b81370acd))))) (q (q (q (q (w 0x2d1e3a6841e968b 0x1eb4553c2cd154d 0x2c343c587ab0c5e 0x1ddc33f87b50d36) (w 0x219c2dd85bd0cee 0x21c42f7886f1076 0x1ad2317c8730972 0x1ee43b5859d0ae2)) (q (w 0x173449f87810cfe 0x21cc25c88710bde 0x24dc2b88a508f17 0x1eae3b587a90b3a) (w 0x24fe35b867107c9 0x11bc43182bd0c52 0x14dc09a812b002a 0x159c317878b085e))) (q (q (w 0x1dc443589b50a72 0x11d4088883d10da 0x2cec43b8869085a 0x18bc4d986ba8c5f) (w 0x1d22317c8690222 0x14fc29d878b859a 0x1e543d586590cbe 0x1eae2f7886f10ce)) (q (w 0x1674528c9310d35 0x1aec35b85710cfe 0x21cc43884b90bde 0x11bc15e8626961b) (w 0x14cc09a812b002a 0x1df42de85cd085e 0x1f9c20f874d0ed2 0x14e42a1853f0a76)))) (q (q (q (w 0x20ec4338863161a 0x17bc434886f107a 0x12e43d587b90f02 0x21ac438847510e6) (w 0x21dc2c6859310da 0x44459d862f0d82 0x1b0a237c869085a 0x4ac3f3462f8c86)) (q (w 0x1d3629c85430a62 0x22c24e89f70b41 0x12723c0c4bb03de 0x20f62d087b98ad2) (w 0x2cec30784890d75 0x190c434842d0222 0xcc43e2446f88de 0x2c360f881ef10ca))) (q (q (w 0x146259dc6430c1d 0x19c2394519821e 0x21ca5a4c6250c46 0x26125a5c871165a) (w 0x26164328a350762 0x1ad23a3c7470f05 0x283a3c1c6890afa 0x264e4c98b0d04a6)) (q (w 0x44423786890d6d 0x28d63ae849e88df 0x29ca586c4b30cbd 0x21a42394a738b1e) (w 0x14b25a6c42b00ce 0x2d342c98b4f887e 0x188c33b89f30a22 0x11bc32581110b7e)))))))) (q (q (q (q (q (q (q (w 0x2d4624186ba969b 0x188c4348b4d085a 0x11bc32581110b7e 0x2d362fb866488df) (w 0x7625a9c25b0b9d 0x10b25aac1d500ba 0x21a423784f30b02 0x2d6604581be96af)) (q (w 0xffa5adc42f093d 0x2d5c35d4b5d8746 0xbc1c84b578222 0x27fc0df4b5f8726) (w 0xefc35749ff8116 0x170620d85c096c3 0xd621b6c0f506d9 0x90413d4359848a))) (q (q (w 0xa0e120828284f7 0x13e21abc24506ad 0x90c15f44f98832 0x11ce20b8472857f) (w 0x1112140c2410501 0x9141aa4445882a 0x254620b895086ab 0x29da4d6c5931359)) (q (w 0x90450d4a7787ea 0x25e612089789437 0x10ca340c5c90d01 0x8ec1554433881e) (w 0xd0611e83408557 0x10c2132c23904c9 0x8fc2de4431881e 0x13d609584f4847f)))) (q (q (q (w 0x29fa2dec5931529 0x164455d4a7f8b1a 0x2aee0998b00952b 0x2aa24d5c58f1355) (w 0x94413f4aa9848a 0x2c060c88ac484ff 0x1b42570c57f15c1 0x104456c46d18b92)) (q (w 0x1b4e369800095b3 0x236ac6d50001 0x1b3400046c98d92 0x636780008d9b) (w 0x92a367c7010495 0x1c2412547018e0e 0x107e3a5841e8497 0x1b92378c7ad0de1))) (q (q (w 0x1dcc37946e58f36 0x1ba63a186e88de7 0x1dda37ac7430de9 0x1ed43a847078f6a) (w 0x1c363da870c8e13 0x1c8a388c7b50e21 0x1edc38947238f6e 0x1b263db86c88e27)) (q (w 0x1b323a1c7a70ef1 0x1e4c3bd46cd8f4e 0x63c980008e97 0x107a380c7930e01) (w 0x1da4371441f8f26 0x1bae3b486ea8dc7 0x2d1a369c7690da5 0x1cdc36a47518ed2))))) (q (q (q (q (w 0x90612080148dab 0x52128c2510029 0x90c00a4247848e 0x91612280148487) (w 0x52127c24f0029 0x214c00a4737903e 0x1dce42d80148ed3 0x523bbc8570029)) (q (w 0x217c00a47799006 0x563e180148ef7 0x962003c00704b1 0x4412c400d801a) (w 0x96642582588023 0x8fe2e18413047d 0x91a3c9c50b15bd 0x20ac39b42478836))) (q (q (w 0x1da645f87688e6f 0x1dda3b9c8c70ee5 0x203c3bc47779186 0x1dee465877a8ef3) (w 0x1b4200ac7cf0029 0x18c50c46d1847a 0x1e9e0f78af08f37 0x1eb625984d911fd)) (q (w 0x14c23dac27906a9 0xfdc34e47b781f6 0x200e01684448f87 0x207e00680070489) (w 0x2a8a425c48f0cd1 0xe4a429c00501fa 0x1b4c39348578a3e 0x216e31d860e8e4f)))) (q (q (q (w 0x19f242fc5091585 0x6fa50cc6790a16 0x19143614ac393fa 0x2bc63428b3495bf) (w 0x2d1e09f8139048d 0x16d25b1ca170cb9 0x2d962c184d90446 0x27625b3c6510d85)) (q (w 0x248c3504b698c8a 0x1c385492387fe 0x2bb25b5c00d0022 0x2b0c24e4b6d8552) (w 0x2dbe04584bd1587 0x2dba558c33f1561 0x4e41c94b6f83ce 0x110c3854b7186a2))) (q (q (w 0x2dd6149839096e7 0x1b0a578c55915e1 0x2d5c43a4b778c8e 0xf241e78b6a96f3) (w 0x19644aa849a96f7 0x2dfe31a866896fb 0x2e060d980d50811 0x20825c1c9d3080d)) (q (w 0x16342d94b85837a 0xbf41cd8404970f 0x2e2e08b85349713 0x1a7a5c6c02b0481) (w 0x28c0ec4b8f94b2 0x5cc137804a9723 0x2e5610989969727 0x1dc25cbc5470b65)))))) (q (q (q (q (q (w 0x1b6c32f4b998b1e 0xefc3584b9b87fe 0x2e7e1dd8336973b 0x16c2429c10310a5) (w 0xef45734ba18b1a 0x2e9601685369747 0x188a5d3c58d0b69 0x122452d4ba98906)) (q (w 0x190c2df866f0c1e 0x2eb62b886ba9757 0x192c15e8b731299 0x13dc08889f30b7e) (w 0x1a2c5b54b7388de 0x183c3328a5b0bf6 0x189424084830566 0x4444348b490c46))) (q (q (w 0x2a6452d4baf8c86 0x2a665d7866f1756 0x14c25d5c5950d85 0x10b25d8c5950262) (w 0x1aec5d9c5870b12 0x7945dbc805176b 0x5fc5db4bb990d2 0x13cc28c4bb790d2)) (q (w 0x143c55c45198d12 0x2eee10187e69573 0x14d429680fd09f1 0x19142fc85e2977b) (w 0xdbc1f34bbf8876 0x10225e1c6951783 0x10ec2f14bc58662 0x2f262138b48978f)))) (q (q (q (w 0x2daa5e5c5bf177d 0x19925e6c3cd078e 0x199a5e7c45508a2 0x14d25e8c66908b6) (w 0xbf41ff4bd38262 0x24ae325892a97ab 0x74a5ebc3470725 0x16fc3114bd98262)) (q (w 0x1a025eec64b17b7 0x19da5efc6a106ca 0x1a6a5f0c68909e6 0x1140ba4bdf97be) (w 0x2f9609b853497c7 0x19e25f3c43b0bd1 0x7f45824be98d16 0x2f343f34b0583ba))) (q (q (w 0x7f40fb8b0510ca 0x2636321898c960b 0x2e1608b81311709 0x196432f847f0f15) (w 0x117c296478b8bde 0x2f36237843b1256 0x12725f5c06f0365 0x11542f24bed88ce)) (q (w 0x12cc3324bef8bd6 0x18c438c8a5a97e3 0x15a42ce47198c86 0x19bc5e48bae97e7) (w 0x2ebe434863114b6 0x16fc5ed84831691 0xf9c33886b69793 0x2fd621e853497b7))))) (q (q (q (q (w 0x2f7a5fbcbcf0a59 0x1e443d288f5083a 0xb3414683650dae 0x248432f89370d42) (w 0x2c443b7876d142e 0x6f2146c5ef0b3a 0x117c4c643659352 0x18c45fb841d88b2)) (q (w 0x21bc14647918c86 0x21cc43884b91076 0x1e8c4908bde97ef 0x15cc3c587510f2e) (w 0x1e2e2f7828d0aea 0x2df411f84690e89 0x1d1625c85ef12f6 0x14b44bdc42f14da))) (q (q (w 0x12e43c585390a76 0x111c3c8887110e6 0x219c437846f179a 0x2eba5bec8751076) (w 0x2a045534baf8c86 0x1aea553cb4b11ea 0x2f7e43a8bcd8222 0x2fe6345834b0cf1)) (q (w 0x2d24300863916d6 0x16fc325843b1256 0x2e125fdc42710d2 0x2faa2cdc56b0b36) (w 0x7bc40287c5031a 0x2c162d081dd160a 0x1e7437f899d0b36 0x18b431c86590f3e)))) (q (q (q (w 0x1aec098882110c6 0x14d44b6859b8e16 0x14e443a84f710d2 0xfb25f5c5430fce) (w 0x19bc339862900ca 0x1c2c31686b5057a 0x2fac217843d0e8a 0x21c42f7878b0a76)) (q (w 0x2f7c213844717f6 0x13dc5d788730972 0x20ec433886f16fa 0x21d44318877092a) (w 0x2ebe31886ba96fb 0x1f9c09581350b35 0x2d4c01a459b8a86 0x12743be8081047e))) (q (q (w 0x27d42ba85690ea2 0x274c4324b539206 0x16840ee81f102ea 0x219c437803f16a6) (w 0xf925a9c44710c6 0xaf45828b0b0ce6 0x1e744ce8b530e16 0x18b431c86590f2a)) (q (w 0x2c1625c887510c6 0x2c1435a866f1691 0x1b04434853309ee 0x21c421385951042) (w 0x1254431887517f6 0x150c3f3859b12f6 0x17bc3c585390a76 0x2f342238bfb10e2))))))) (q (q (q (q (q (q (w 0x2df45d788730972 0x125441d886710de 0x166e43a886310ee 0x18c44348a9908dd) (w 0x2d2433786b68f17 0x1e2c21387910cdf 0x25ee43486430c62 0x5fc0f289051709)) (q (w 0x1f9c09888210f56 0x14e42a188050a6a 0x10b414684750b12 0x2dcc08884f310e2) (w 0x20ec437886908de 0x21cc2b8887510ee 0x2c160c683e89533 0x25b43858b7d857a))) (q (q (w 0x150c29687e709ee 0x162c438828d0a72 0x2a64213842917f6 0x21dc41d886f10d2) (w 0x21d44bd88730ae2 0x8fc5534a998b32 0x1d143a8877d0f1e 0x17bc29f853b08ea)) (q (w 0x13cc4388bf7085a 0x21bc434846f16e6 0x21d4431887710ce 0x1d323a2c8730972) (w 0x2fdc5be870b09ee 0x10a45fd843d0b16 0x2a642178745084e 0x12544bd88730972)))) (q (q (q (w 0x21d4431859910ee 0x15ba3a6c59b0ae2 0x24143b281bf0932 0x21c425c84750f56) (w 0x13cc5e48873085a 0x1d145dc8bb709e2 0x21a423781110f16 0x21d44318877092a)) (q (w 0x2084360859b0ae2 0xffa088c74d0b2a 0x21944c2846f8e72 0x6f43038ae3120a) (w 0xf9c159817916d6 0x1a2c33881170c4e 0x1adc29982fd08e6 0x2f444c98b4916fa))) (q (q (w 0x21a43188bcf083a 0x12665fd842710ee 0x1d1609a812b0e15 0x25c40c5810b0209) (w 0x1d14299843d0e16 0xa3429c85430fce 0x21a424c88730972 0x15c443b883b10de)) (q (w 0x21c42ca88210d82 0x2df424a887517f6 0x10a42cc84270b16 0x218c3a6859b0222) (w 0x1f9c4ce8b528933 0x14ec2a187950f3a 0x12e42f7828d0cb2 0x18b4318863910e6))))) (q (q (q (q (w 0x149c28d870b0cde 0x2df424c84f70a4a 0x10a45fd858b10e2 0x16544108111084e) (w 0x166c2b8874d0d82 0x21a42cc886310ea 0x21dc24a883b10de 0xa3607f83928223)) (q (w 0xfa224ccaad0b69 0x2e5c24c459b8566 0x13745bc47458b1a 0x11445de474d8b62) (w 0x26923c5c4290ecb 0x16345bc87ab8a9a 0x13dc21e870a92f7 0x17024c9c5310a6a))) (q (q (w 0x26345a48a998bf2 0x21b2553c6310c86 0xe424bdc11112f6 0x2a7c35b4ae3869e) (w 0xcdc3cb86391242 0xbf41cd829b0cbe 0x25da5a4c409080e 0x1e7c3a083ff130a)) (q (w 0x219447f88f703f2 0x1f1443885ef1692 0x116c26f84511256 0x2adc2c288050966) (w 0x21dc4cd887316ae 0x444436887516ae 0x3c408a497b92f6 0x25ea4c2c17502ee)))) (q (q (q (w 0x25ee088886d0b1a 0x1d324cdc111165d 0x21d45ab899b0a9a 0x1c2a3a6c11110da) (w 0x266e4318b010282 0x1bec50b8a6d0cb1 0x266c410808b0382 0x13dc49588710bde)) (q (w 0x25dc3e2852d022e 0x12cc22d84df08a2 0x2d5c43b858d0b62 0x77443a811110da) (w 0x15343a6887312f6 0x444436887516ae 0x264c09d899a8e9b 0x16a443a8b571602))) (q (q (w 0x1d34431897b0b5a 0x19ba4c9c11110da 0x266e31887910c86 0x12f447f4b2f884e) (w 0x1bec50b8b2f10e6 0x8ac11487c516b2 0x2fec43881dd10d2 0x266a597c49516ae)) (q (w 0x1e924cdc42710d2 0x13fc34082cb0dae 0xfec1ff825f06be 0xe0c1c0869d0d42) (w 0x241436c89210e72 0xec408e81bd0df2 0x46c0488a2a84bf 0xb2c1f7830f0232)))))) (q (q (q (q (q (w 0xfec1ff81bd037e 0x23d25a4c7410dfe 0x197c32c878f059a 0x2d2c23484970ea2) (w 0x19e427885bb0ade 0x1a8433f84ff0cf6 0x1e243cf87b30d3a 0x21841a78b490ece)) (q (w 0x219c43783b104be 0x15c40ee84471076 0x20140bf8b2f0fce 0x17bc4c988210b0a) (w 0x25ec2d4899b10e6 0x218c5ab8bfb10e2 0x21d4088886d0e9a 0x2a7a12fc877092a))) (q (q (w 0x18b420286b70736 0x285c32f865905fa 0x12f437c86fb1242 0x219411687c516b2) (w 0x266c43985ef04be 0x20840bf8bfb10e2 0x16a440288631326 0x25ec0ee874d0b0a)) (q (w 0x444436887516ae 0x1012088c49510ee 0xcc4334425f877e 0x178c019827a859b) (w 0xdac1ac44978bca 0x9e4278c399072e 0x180c216456f827e 0x154c2a4842c8e9b)))) (q (q (q (w 0x1e3e2fe85e28ecf 0x10b22fec5fd178d 0x23f22aec5650aba 0x19922b2c50f0912) (w 0x18e435d47c58c66 0x31c0a681c0900b 0x1a441dc86ac829b 0x218e34886b89077)) (q (w 0x21be1f480ff06ad 0x23f630b887187ca 0xe624bdc64b0b81 0x17642994993869a) (w 0x1ac435783970a16 0x1aba4cdc3c5026e 0xd0c1f34a9f8772 0x199c14d86b0965f))) (q (q (w 0x2d2631886430c0a 0xcca5a5cbbb10c9 0x18245b54b5385a6 0x26325b9c63916f2) (w 0x14842f14b79955a 0x1f1655687c4970b 0x168254fc687153d 0x4740de4bb7957e)) (q (w 0x1a1c1a5867a9773 0x2f1e31b86b69777 0x44434188690ece 0xf2c5a54bcd90ea) (w 0x3625a5cb6b16f6 0x2d2c5db4b7b80ea 0x2ce431686390cb2 0x17b43578acb10da))))) (q (q (q (q (w 0x21b425c86830d56 0x21b60888875179a 0x1ada5a5c63d0d6d 0x21d45dbc6830c62) (w 0x2c2c43688730222 0x21b608888750d06 0x17f2585c34f164d 0x19e25e6c5bf0c96)) (q (w 0x1adc5b9836b1612 0x157c34186ab0d5e 0x21b4088887516ae 0x4442c6886c8223) (w 0x2ac10481d68223 0x4443b8886a90db 0x2d5e14f860c9613 0x14d25b9c2d7057d))) (q (q (w 0x1c2a4a7c441129e 0x1ada5efc0a70142 0xca43344beb8c72 0x2afc32e4bf78c6a) (w 0x2ff631b86ba97f7 0x10d45de4bff885a 0x17c2564bbd8852 0x300632684710c56)) (q (w 0x162a498c9310b3d 0xc3c36b4c038852 0x5e40df4c058616 0x30261108406980f) (w 0x2a22605c3bf080d 0x2042564c0d8906 0x13dc09e8530981f 0xd3c5418ab29823)))) (q (q (q (w 0x246623689189827 0x7e2e7801f0861 0x28da218c46d0955 0x133c54544ab8992) (w 0x28de27b85308993 0x18c420e8ab90859 0x246e48d87749517 0x19a260ac29b0cd5)) (q (w 0x164c5844c17864e 0x168a088c11110d6 0x13e2584c659157e 0x164c3614c198a0e) (w 0x14d407e8b4e9837 0x2bd25a7c43f0b26 0x253260ec10101f2 0x168a60fc5e308be))) (q (q (w 0x18ec35d4a5194a2 0x17fc1e986b09843 0x194421b878e9847 0x1e3e149827a886f) (w 0x1a7200fc01f0b99 0x2afc32f45cd86ce 0x309e2628abd184b 0x14b25e9c92d17a5)) (q (w 0xf9a614c43509ee 0x4ac0b74c2b92e2 0x30be09c81d4985b 0x2ffa618ca930b6d) (w 0x30d62a68c339366 0x26ca61bc6910d5d 0x30e62db85b50abe 0x1ae261dc11d15b9))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c35b4c3d8d16 0x31062a689b2987f 0x2af62628bfb1579 0x762621cc250b45) (w 0x2ac0ec4c45825e 0x31263268c1a988f 0x902625c9cf0d39 0x76a07ec02f01fa)) (q (w 0x1c441554c4d8282 0xadc1f44c4f8d9e 0x314e0c2884098a3 0x223262ac5510a69) (w 0x1dd42d04c578762 0x316e15c83ec98b3 0x31764fa8b5b0a69 0x18aa62fc0630485))) (q (q (w 0x141c4a94c618b7e 0x16f62de84410a6a 0x314a631ca5710c1 0xaf41f64c53830e) (w 0x245648a82e698cb 0x1b4a633c53b1285 0x10b2634c1810306 0x16c4635c5830afe)) (q (w 0x44006884098db 0x31c62be86ba98df 0x1e3a639c3af0dad 0x31ba177c02b05de) (w 0x29417c478f800e 0x31d615c83e898df 0x15662ac87c5152d 0x75a63bc26b0bc9)))) (q (q (q (w 0x31e62c88189041a 0x18ac312848508e5 0x27de4fb849c98f7 0xcac63ec3cd0815) (w 0x32061e3840698ff 0xf9a641c3250811 0x17bc4914c8586a6 0x3cc0db4923860e)) (q (w 0xb6c35d4c878366 0x322e14c82809913 0xf92646c26b05e9 0x1e3a647c3e901fe) (w 0x6fa648c3c7079a 0x1e8c3404c9382fe 0x7ec40047a386c2 0x110405384ae992b))) (q (q (w 0x32661b78356992f 0x14d264dc62d0cb9 0x91207ec52d01fa 0x174a64ec0fb0052) (w 0xc5c5074c9f8f0a 0x1b7c1734ca184a6 0x1c8639082e89947 0xffa652c48109cd)) (q (w 0x306429a49bd937a 0x329e07d82449833 0x19f433b836f06a9 0x32ae1e283929953) (w 0x11124abc4f712ad 0x32b629b853108a6 0x1692515c2c51455 0x9d41cb45a58a86))))) (q (q (q (q (w 0x90c12082fa995f 0x26f61d189bc9963 0x178c2f5829904f5 0x32ce48788da84f7) (w 0x17aa65ac43b04f5 0xa6c2034cb78886 0x98c1744cb9866e 0x18ac5b986229977)) (q (w 0x32f609d81d496e7 0x17aa65fc13b0fc9 0x10bc2e94cc1887e 0x330e21d842c8ba7) (w 0x95414a83590725 0x162a662c4f1141a 0x1ae435b8cc7891e 0x332e18487c89993))) (q (q (w 0x13ba2d2c3a90b49 0x12c425684350912 0x13be1838b5c8963 0x14d25aec3270809) (w 0xdfa666c45f08aa 0xba2667c7390e52 0x190c5b94cd1811a 0x331401584f096e7)) (q (w 0x185c3c986b699a7 0x17aa66ac3e907ce 0x329a66bc02b005a 0x33661cb8391027e) (w 0x2baa66dc26311b1 0x15fc0cb4aeb8966 0x190435d4cdd8b6e 0x1b24387826499bf)))) (q (q (q (w 0x2bf63418afc8e1f 0x338632386030cc9 0x2f1c671c4190ecd 0x207a5e3c6830cee) (w 0x1abc565836b17d6 0x19dc20c8103178e 0x18aa5e3c6830cf2 0x27fa672c625090a)) (q (w 0x26c3df4ce7897a 0x2243e84ce9811a 0x197a674cce9105a 0x12e45844ceb897a) (w 0x336e66d88829613 0x27de25c89f70b45 0x22a441381ef0f95 0x33be0c481d499db))) (q (q (w 0xfa42c9806508e5 0xacc672862b0d86 0x33ce25c849c99e3 0x196c25c8307114d) (w 0x26c4134cf58cb2 0x193c5504cf7914e 0x1f6c18f88b09543 0x34003877299f3)) (q (w 0x2eb63168bac99f7 0x33f618c831319f5 0x33fe18c8313103d 0x340600680071089) (w 0x1c121824105e9 0x2e32681c259001a 0x2e3617b82f500ba 0x75262ecc5d0ed5)))))) (q (q (q (q (q (w 0x446804d058b2a 0x28f62cb8a3c9a03 0x340a5c6cc8f1719 0x2e341f44d038022) (w 0x13e2683c2ad171b 0x3439b4d098a12 0x1a52685c011000e 0x2122686c6b70a26)) (q (w 0x343e003800d0022 0x2122650c6491941 0x192417a4d11816a 0x34460578d109a27) (w 0x212268ac9310d3d 0x17aa68bc18f0322 0x16fc2f24d198b7e 0x347634183569a37))) (q (q (w 0x347e14d829505e9 0x343631c8d0d1009 0x173a690c20f1721 0x29c434a4d239206) (w 0xfe01f816e94e3 0x3282692c0ff0731 0x18e43124ca18c7a 0x34a63278d27855e)) (q (w 0xf92695c64f0d85 0x13144694d2d86d6 0x63c4284d2f8976 0x1f7a698c8970322) (w 0x19aa699c81b0a86 0x13144994d35955a 0x15dc4044d378402 0x27d424e4d39912e)))) (q (q (q (w 0x34f631886669a77 0x6da69fc1851979 0x35062c185b5091a 0x32f26a1c4f71959) (w 0x306265ec595031e 0x12726a2ca870066 0x9cc1cc4ad995b2 0x35263278c7a9a8f)) (q (w 0x165404e80a313cd 0x2fc0ed4d4b8286 0x17c1f44d4d994e 0xf9a6a7c19103ae) (w 0x32766a781d7193a 0x5b26a8c2b91a59 0x16540eb4d53853a 0x355e65e87e49aab))) (q (q (w 0x256a6a4c2b91a91 0xf3c205495b8c9e 0x35466a884069ab3 0x356e2a182011579) (w 0x2c5e2988b17028d 0xfe2134c26918dd 0xaa43134c6f999e 0x3576410808d05ce)) (q (w 0x357e26c84df0859 0x3586014802f05f1 0xe446538d638d82 0x26cc2c54d65872e) (w 0x359e2898bb30912 0x35a616b86bb130e 0x1ab4357845f1685 0x13ac21384ec9687))))) (q (q (q (q (w 0x13b621584e689d7 0xdbc576806307cd 0xb5c16d82f49ad7 0x12e42d04d6d8d82) (w 0x196e2f7865a9adf 0xcbc6854d71860e 0x1140b74d738652 0x31562c68c549aeb)) (q (w 0x29ba6bbca190859 0x359c35d4a6f8c8a 0x19143334d678d6e 0x2fb46ae4d798bee) (w 0x1dd43b586df13ea 0x209c67482050b42 0xc5c19386611042 0x137441784b305fa))) (q (q (w 0x13843df84cf105a 0x35763218bd097db 0x18f435d857117da 0x2fb6415863d1ace) (w 0x10126bdc6910d6d 0x2ab42d84d7d879e 0x35fc3608d349aff 0x36064d986b89a6b)) (q (w 0x18426c1c4e10859 0x1aa635482a308be 0x361622f84531255 0x20ac412844312e1) (w 0x13dc39b4d8780ce 0x19c6c3867d0886 0x2f842164d878b7e 0x20ac6c38ce50876)))) (q (q (q (w 0x2f826c3c5bf0c96 0x2f744158b230b7e 0x2f1a6c3c43b1b0e 0xd1c5f44d898b7e) (w 0xad413d8d0b1b17 0x17ac14c80030576 0x361c49585bf0c96 0x1cdc13b82be9b1b)) (q (w 0x19dc33c81030696 0xb5c6858d8f8d16 0x16fc32585eb0532 0x36466c68d871256) (w 0x17ac6c682571b1d 0x363e2df864b1b0e 0x9ea3dac7b50e6d 0x17ac3da800506a2))) (q (q (w 0x364e27b867c8f6b 0xacc6c682af0f6a 0x17ac14c8d8f1a16 0x361c49585bf0c96) (w 0x2fb65f686689b2b 0x1f844138adb105d 0xea41d284c5105a 0x1e5434e865f19d6)) (q (w 0xb9438d892f1242 0x37441187bf0612 0x118c39b8cd704f2 0x20d43088d9508b6) (w 0x19fc341883917da 0xacc41087b50cf2 0x342c16982d5055e 0xaa46c68d911b1e))))))) (q (q (q (q (q (q (w 0xa6412d85ed1056 0x24ac2df864b0bd6 0xd2c41247b59b0e 0x18e4685868b0cf2) (w 0x361c49585eb0532 0x192c2df87b50c4a 0x2fb61df83908f6b 0x30ba66bc3bb0815)) (q (w 0xd62692c1391a4a 0x361e1b786730206 0x3636214842b09d1 0x2d841c98d870a61) (w 0xdbc1c84d8f877e 0x28063298a009b23 0x115629684551369 0xbd26cac3130809))) (q (q (w 0x3ec1ac4d9780be 0x2f4a6ccc3970722 0x11740254bd38b2a 0xa4c09b83969b37) (w 0x25fe15d897e9b3b 0x1ea6cbcd9705f1 0x2ba44d24d9f8926 0x2cfc24e4da1884e)) (q (w 0x20b467484bb05ce 0x342a410c8210f7e 0x20da59fc32d064e 0x36964198da38f6a) (w 0x369e14f829905f1 0x6446d4c18f13cd 0x2ee26d5c14312e6 0xf4458e4bb983be)))) (q (q (q (w 0x36be22b804a9b5b 0x25bc3df8205105d 0x36c6536865c92df 0x12e44404db38ae2) (w 0xcac3c74db59112 0x26c4404db7864a 0x49c09688409b73 0x34260808d089b77)) (q (w 0x27b2056c0ad17bd 0x19145a649ed8c9e 0x25ce2ca8972969b 0x3242542c5931509) (w 0x25bc6764bdf877a 0x303620b8c0c9923 0x2e52676c12f1b75 0x19342184b958b2a))) (q (q (w 0x21b62cb886c8863 0x325a264c5930991 0x4440f4c978b26 0x133e2678ce0903f) (w 0x3482646c6531919 0x190c69e4ce1825a 0x33063288cc09a43 0x129269ec1451a8d)) (q (w 0x152c28c44a58b26 0x1e2e22c878a8a33 0x2ef24a7c593129d 0x95c6864bbd8b26) (w 0x25fe327897e9a8f 0x15ba4b6c00912d9 0x190c2ac456f800a 0x169610085a48ab3))))) (q (q (q (q (w 0x1f124cdc5491335 0x108455347c58c86 0x16f600485bc954f 0x30606080030185) (w 0x188c312806708e5 0x132632384c88187 0x146240fc259103d 0x164c61445198b0e)) (q (w 0x154e2a98bbc9853 0x2e025dec5951b55 0x192c5e44b818442 0x2a9e2138aa69793) (w 0x19ba2dec5930b79 0xa45d2466f8832 0x36ae3188888974b 0x20426ddc3b50809))) (q (q (w 0x340a6dec7bd0976 0x2b526dfc3bb076a 0x1dfc11f4dc18272 0xeec1da8b6a8eff) (w 0xd640028a0c96d7 0x371622285349b87 0x192413a8267141d 0x372601483969b8f)) (q (w 0x2d0a6e5c185185d 0x147c33b4dcd84ea 0x3412c82409b9f 0x37366e683969ba3) (w 0x18426e9c1f71015 0x90a308c5e517de 0x8b43df4dd5827a 0x375e25c84bd105e)))) (q (q (q (w 0x376609c828d185d 0x7526edc18703ad 0x19c15f4ddd825e 0x101a033c6250c46) (w 0x12f44664ddf8416 0xd141c84de18fa6 0x23a42f788f09bc7 0x32c60088cb09bcb)) (q (w 0x1c00680110ef5 0xa3609c828c9bcf 0x37a60a1859513d5 0x14c2498c9310d41) (w 0x3e40c9450b8a16 0x37b632486c29bd7 0x1f26f7c0f9028d 0x3e41f344938926))) (q (q (w 0x3e4506838e9be3 0xcb4535438f800a 0x37ce09b839294d7 0x2dda6fac63d0d75) (w 0x29c45a54b778b26 0xb5c1f24df78c7a 0x37ee2c18a929bf3 0x2c2e585829315c5)) (q (w 0x91a6dfc64f1b7d 0x37f6003800d0022 0x9026ffc343103d 0x12f446a4e018022) (w 0x1c0439a4e038fb6 0x1cd618c84048e03 0x323c1f480650325 0x381e2f7869c9c0b)))))) (q (q (q (q (q (w 0x382615c864f1719 0x1b52705c64f13b1 0x17020bdc17d02f6 0x25ec314417d9402) (w 0xcac6ff497b8c4e 0x5141cb4e0d864a 0x38461a783e49c1f 0xe4a709c2210811)) (q (w 0xbc1c94e15827a 0xe4a70bc34f15c6 0x3866017826d1bfe 0x19e270dc05d0e6d) (w 0x29c435b4e1d86e6 0x38862cf882e9c3f 0x388e3c98d090d71 0x14dc4f584531511))) (q (q (w 0x38446a34a898a62 0x3c39b4e258566 0xac6e44e278012 0x38561a68e149b93) (w 0x18aa70dc0291c35 0xc243df4e298c9e 0x38b613a83909c57 0xe4c1cb826f1bfd)) (q (w 0x38c659086b09c5f 0x38ce1dc83c31bf9 0x1f9271ac141197d 0x38de003800d0022) (w 0x38e61e08267072d 0x38ee00880070485 0x440068007109d 0x19ac31d84e69c7b)))) (q (q (q (w 0x98c4404e3f8cce 0x24341744e4191a2 0x1adc33186ac921b 0x17dc24b4663880a) (w 0x1c1218a4e892f 0x37f412c8011001a 0xc9c51986630d22 0x1ab2331c643080a)) (q (w 0x10542964a338d06 0x1a9435b4e438832 0x19942d386c29c8b 0x100433085b68b4f) (w 0x16bc33646618d82 0x1aec2d386610812 0x198c72286b70d4e 0x34d420085b88b4f))) (q (q (w 0x1aac34786b3155a 0x18f412c863b152e 0x198c1e483cf0b4e 0x1a943018d808cc3) (w 0x169c31e82590cc2 0x169e33183cf0792 0x90c330c643149d 0xf241e782591bfa)) (q (w 0xf3c1e480070cc6 0xf241e7800d0cc6 0xf3c1e480110cc6 0x23446a4d358cc6) (w 0x2ce43b284e69b03 0x8842c544e78912 0x191c244840909ce 0x1a3c333866d0d82))))) (q (q (q (q (w 0x198c35b86a50d4e 0x18c469a83270b4e 0x2142273c6310d76 0x1c2d3c7790aee) (w 0x2142331c00d0022 0x19b60068011000e 0x6dc0d8805900f5 0x98c08e87f880f7)) (q (w 0x79c0f587d28d4b 0x391600680149a6b 0xb9a723c14303b1 0x4467d49df93be) (w 0x2241318a0a99f7 0x1f2444d8825023a 0x269c24e4e498fd6 0x1b7464949a785ce))) (q (q (w 0x223413188ea8dbb 0x35bc04d893a9c97 0xb940288a2a9c9b 0x854204405185d2) (w 0x2e9454382fa9c9f 0xc1c3cc8d70950f 0x173c33f8ab08f33 0x1b64540869d12ea)) (q (w 0xacc7084ab19242 0x1e163c285ce9ae3 0x39461d181e907f5 0x394e09581350485) (w 0xc1e583b9028d 0x1a2c46e4e558016 0x35ac6f882409caf 0xdcc1c88393005e)))) (q (q (q (w 0x26c4664e5986de 0x397604d8a0a9cb7 0x281272fc595105d 0x12a730c3050112) (w 0x22ba067c45d019e 0xcd253cca7911ee 0xc7c2044e638536 0xf941c382f49ccb)) (q (w 0xf2c1e98e3c9ccf 0x39ae1a7867a9cd3 0x29861d18a6109dd 0x2652736c2b91141) (w 0x18c416649958426 0x24140de42cd8c86 0x35b613a8d6c9cdf 0x752738c2b91719))) (q (q (w 0x30143d24c9d993a 0x2c5629f8b148f4b 0xb94173801b04c9 0xe9c1cf86d684cb) (w 0x624436439f8602 0x6241068c9c874f 0x30165f7842c90db 0x996367870d04c9)) (q (w 0xbda23fc47f0e91 0x5e449c470d8576 0x61c55747498b42 0x39ce23686269273) (w 0x39d62c784d50b6d 0x16dc2d9857f1abd 0x39e65b28ae91cef 0x2b9a73dc31119d5)))))))) (q (q (q (q (q (q (q (w 0xf243574e7d878e 0x48436246878d0e 0x131e2638ae88d8b 0x2eca73fc36b13dd) (w 0x3a0631e86bb17a2 0x267432e8bad0b41 0x2eb639e873f142e 0x2fba516c67f1459)) (q (w 0x14ec3464e838b7e 0x322e0158c8a9d0b 0x16cc2da855b1abd 0x3a2634186b89d0f) (w 0x31f2745c3c71639 0x12e44994c7d8422 0x3a3e31c8b389d1b 0x702748c4db0185))) (q (q (w 0x6ec1c24e9386f6 0x47c36241bb85d6 0x1df411f85ce8d8b 0x3a5e36281c29d2b) (w 0x101a2cec53f0b39 0x2041744e998792 0x65c54b85b69d37 0x33422bfc57f0b06)) (q (w 0x18ec216458384c6 0x1d2c3d08680952f 0x1a74350823f0a76 0xbf4174474b8b9e) (w 0x25404786d28f43 0x3a76081835499a3 0x25143d485cd0e95 0x17361bf872d0e52)))) (q (q (q (w 0x18c4396c6430cd1 0x16fc3448c048e97 0x26cc2d947a98c96 0xb4c16d8626928b) (w 0x19ac31f874c980b 0x136c6c1463f8cd2 0x329a6c1c63f0e9b 0x32bc1c88d971ac2)) (q (w 0xdcc35b4caf84ea 0x35966cb8d649d3f 0x19a4750cbd11acd 0x28cc22f8b569d47) (w 0x117c5d94b5793ae 0x3a964eb8a331d12 0x1a44306845f0d5d 0x1384537483b9076))) (q (q (w 0x1ea631b87a894df 0x1a7435084ff0d01 0x17e4270866a89ff 0x1a065378bb48bf3) (w 0x10b2537c2a30ccd 0x1f0c32d4bb58c0e 0x45c1cb47c38bde 0x3a1a753c1c104b6)) (q (w 0xc845934e878452 0xb9a754c3bf0bee 0xfea755c305011a 0x1c9c1a04ead874a) (w 0x3abe01281728e4f 0x292a6cfcd9f0369 0x24ec2d14a4b860a 0xaa412d82e29277))))) (q (q (q (q (w 0x5e408b83e9072e 0x1b7c37f81bf0382 0x2c1615b8b0485c7 0x1c00682410731) (w 0x3ac66ff82590022 0xbaa759c2d50369 0xfa275ac1c112d6 0xbe40884eb785ae)) (q (w 0xbf4040825b05c2 0x8f4077872685c3 0xc3618683fe81df 0x3acc1f447278742) (w 0xfce38083f29d67 0x2f1a380c04302e5 0xca46c14eb98cea 0x3aee05c82fa9b07))) (q (q (w 0xe4c0c6813310a1 0x1f62099ca1307ce 0x34be69787d10972 0x3af620282d307d1) (w 0x31a2568c17f15a1 0x13045144ebf812a 0x3b060d083e68983 0x3b0e156831505ed)) (q (w 0x9126dccdb91045 0x315c3f44ec5814a 0x29ec3f64c578d8e 0x26c0e046c78d8e) (w 0xc6c13382f894f7 0x9640068e3a9d8f 0x218c74483569c77 0x1aba764c18b0342)))) (q (q (q (w 0x367a765c6910796 0xd5c16b800b0216 0x5ca766ce890d76 0x1a3c1ab836d01f6) (w 0x10c1e98acb13ae 0x3b3e765881f1d96 0x3b467448cc71671 0x5ca739c6371ce5)) (q (w 0x37f2769c04307a6 0x340c94ed59596 0x2df43b94ed78022 0x3086610842c9db3) (w 0x1ac434786031766 0x1b1437e4edb8d5e 0x49436486ec8d8b 0x1a7c533859e824b))) (q (q (w 0x1cec39f8921133a 0xeac1f8824a8d93 0xc1c4b383fd075e 0xb8c1cd83dc94cf) (w 0x23ba76ec3050e82 0x18c43ec4edf8c62 0xf041db8eb09dc3 0x396672c86b69dc7)) (q (w 0x2b42771cee30725 0xd3c46e4ad18aee 0xf041db866c9dcb 0xf9409986bb05ae) (w 0x1302099cee51d82 0x16840c1853b0a7e 0x24144ce81bf0b3e 0x1ce439f8121023e)))))) (q (q (q (q (q (w 0x13060448a4b1cc2 0x14ec29f84bf1451 0x167c2d0808f023e 0x24144ce8c93037a) (w 0x15dc4b387390e7e 0x4847374ee582fe 0x5fc4b38ee50e72 0x3b3676683e69cdf)) (q (w 0x21be12b82d710dd 0x1b04302832f0ccd 0x37f471d86249dcb 0x277c2d04ee78d82) (w 0xfa42b882a913bf 0x2345184ee98d76 0x3a8431f4eeb860a 0xfa45a582d30d1e))) (q (q (w 0x1f1a31fc6c11d6e 0xfec18287dd074a 0x2d8c37d4eed87fa 0x12e45d6896696c7) (w 0xc1c58f4eef860e 0x3bc61208390963f 0x387a779c007001a 0xf9c40f834f1d6e)) (q (w 0x2c7c55f8d6e9deb 0x35bc55f8b0e9def 0x12e46128d6e957f 0xd5c338862a984b) (w 0x1b041f28c8f1c0a 0x3be61838c2486af 0x277a77dc51706d9 0x277e0888d2f14f2)))) (q (q (q (w 0x6d2759c1791d65 0x12ec4d04efd8ae2 0x3bfe0bf88169343 0x3c066b7899f12cd) (w 0x207c781ce3b07c9 0xf7474982e89e0b 0xc143a086df0dfe 0x3c1e22285329d27)) (q (w 0x3b5e76b881f07cd 0x301a260c3a50981 0xaa43ba83e90dfe 0x277e69789df0b42) (w 0x3a4c3dcc75f0f71 0xfbc25a8c669e13 0x3c2e5db88d498cf 0x34bc4698db313bd))) (q (q (w 0xc14749879f1e16 0x20b444088a70fa2 0x4442ca8ce903ba 0x12ec7498c589b67) (w 0x1f6c7708b3898b3 0xfca785c65718b2 0x3c361b182c50512 0xf741fe82e705d2)) (q (w 0x16843ba87410dbe 0x20fc3e384bb060a 0x3c2c4ef4f0f910a 0xb141f94f0b8222) (w 0xff4173839d1e23 0x1d0436f83dd0e4e 0x12ec18285a10eea 0x3c2c40e88310f7e))))) (q (q (q (q (w 0x3c2e0888ce91e1e 0x5e431f8b491a1d 0x16843ba86ff037e 0x1f2c45289df0976) (w 0x4446748f0b104e 0x1d8c471841e8c7f 0x11dc27e84490a8a 0x127424f85a30822)) (q (w 0x12ec749875f0eea 0x151676683e8883f 0x10b44e681bf1c4d 0x263c17386090e3e) (w 0x18c431b83d314f2 0x37e41f28e3b0552 0x15140bc818b1d92 0x15c435c86bb0d1e))) (q (q (w 0x33a40ce8db30c7e 0x155c2ca8ecb0466 0x1516088859303ba 0x2414304c56b037d) (w 0x1f442608a4b0e72 0x235c45a884d119e 0x33a44168881114e 0x263451686b68983)) (q (w 0x1ecc2d084b31dc2 0x38fa31fc6570eea 0x3a0440f85fb17ce 0x96c13187d71406) (w 0xf9c1ad835f12ea 0xbfc181817907e6 0xffc1fd81bf05fa 0x18fc3a086ff0e62)))) (q (q (q (w 0x1f043ea87dd074a 0x6743608f0f18b2 0x6fc2b6849c8c7f 0x1dd43b586ff13ea) (w 0x18fc3e584bb0b42 0x292a31fc11113be 0x208c41c87bf1342 0x1304674863f104e)) (q (w 0x12ec784463f8222 0xe947778ee08ec7 0x15c435d87630fba 0x1e7c58f8daa8ec7) (w 0xeac78847c18c5a 0xf741fe82e7075e 0x1f043eac7410dbe 0x20fc3e3888d060a))) (q (q (w 0x15c435d8763110a 0x1ee437f86088ec7 0x1d8c3e584bb0c13 0x12ec3a087b88ec7) (w 0x208c41c87bf1496 0x130431f8763104e 0x7741198ce9033a 0x164c2a285950222)) (q (w 0x15165db88dc8983 0x1d8e1e982b31c75 0x18b43588b3912f6 0x127432e85ed08ce) (w 0x151446d8de11cf6 0x234749875f0f3e 0x3b2c3e98305119a 0x4442c981dd0aae))))))) (q (q (q (q (q (q (w 0x165441788831152 0x1b8439c45458982 0x151446f8a4b0dc3 0x16540468305105e) (w 0x22a446688830fa6 0x4442c981dd0982 0xdec36f80508983 0x39343ba811f0242)) (q (w 0x2d8a028c4b90b42 0x67c35d81bf0c5a 0xe841fe80510ae2 0x26c7778bad073a) (w 0x1ada0cfc3070972 0xd5e31c82b306ae 0x38ec09580f31da5 0x27741f283e70326))) (q (q (w 0xe762ab8ecb1d9e 0x151633484db0b15 0x155c76583570739 0xffa1cec20f0436) (w 0x12d474246e18dc2 0x16842cf817b0f83 0x24144ce81bf162a 0x1a320bdc7390e7e)) (q (w 0x167a2bcc57b0af2 0x1d2a2bdc5a10f82 0x3b9c2c5832f09b6 0x1adc345851306ae) (w 0x83c46a86310d76 0xe9473788d30436 0x22d442688cf1022 0x20b444088a711ae)))) (q (q (q (w 0x83c10d81dd119a 0x21740cf881a8f83 0x3bbc1d288c911ca 0x324c4828698833f) (w 0xc1c0cf8807111a 0x167a0cfc09b0972 0xfec58a85a118ce 0x1ce43b582ff0606)) (q (w 0x15dc1d289050dc2 0x215447088ef037e 0x205c44488c11dfe 0x144c2a249a18136) (w 0x1b045a5863d1bea 0x1adc26d8a548a8b 0x28b6318874b0d76 0xe943708a4b85fa))) (q (q (w 0x44404d881b17cf 0x1516194854498cf 0xcbc1738b6d1bcd 0x3b7c51686b705fa) (w 0x26c64986fb0e3a 0x323c0c94b6d8a8a 0xfbc1fd4dab87d2 0xbac39589749b67)) (q (w 0x389e11d82390e57 0x26c6338be716d9 0x1a2c3c74b6d8222 0x28b435b832f17cf) (w 0x15145b6888b0c62 0x67e088819f1342 0x28b435b868b1ae5 0x1b5a5b6c8370c62))))) (q (q (q (q (w 0x38fe1fd868d07de 0xe947778b6d1069 0x4440cf88231072 0xcbc3458d0e833f) (w 0x15143188a2d0d6e 0x22c43b58d6f115e 0x33dc2bb8c93120a 0x4440cf880b104e)) (q (w 0x119c3168626833f 0x27d450b8cf3163e 0x28c439c873d0552 0x26c360830707fa) (w 0xffc52588da8a8b 0x6fc482873912ce 0x20bc4e7817f0136 0x1f040cf88a91026))) (q (q (w 0x130410d820f073a 0xe762c981dd0222 0x266c0878eaf1419 0x4dc1cb82990aae) (w 0x1682260c3c5131e 0x3b6c30647c18ae2 0x14cc20a89790bb2 0xe5c14c84c109f2)) (q (w 0x4dc4c78233069e 0x284c2ca8df30aae 0x14ca260c39d078a 0x266c2ecc5d909f2) (w 0x3bec0b98039141a 0xd3c35783970532 0x37cc2ab8137131e 0xf1450984c10436)))) (q (q (q (w 0x2c542bd44c1873a 0xebc17186d70eea 0xfbc1f886e10736 0x74174457b8136) (w 0x241c39c817b125e 0x5ee04d857b07fa 0x247c154825b05d5 0x15ee1a78e111566)) (q (w 0xe6c46a834f1be5 0x1f4441683050dc2 0x1836088859519d2 0x112423b85730d95) (w 0x127c24e85a10b46 0x12ec76e875f0eea 0x239446f87dd1072 0x12ec77044499192))) (q (q (w 0xd3c1a185a11c3e 0xe6c1718df30eea 0x4dc2bd42e38dc2 0xb8c18287da88ef) (w 0x183423b89df0cae 0xb8e088859519d2 0x43c0198b930889 0x297c34a85330852)) (q (w 0x37cc1cb83430f26 0x18f453b4573826e 0xf041db86e11d62 0x1aec35c85730736) (w 0x4dc23b82e30ae2 0xb8e088859519d2 0x16822b9c3050fa9 0x15cc2bdc7750f72)))))) (q (q (q (q (q (w 0x20c43df84bb0ae7 0x165467482e3103a 0x4cc088860d033a 0x7740a4860d0892) (w 0x33a411984c1073a 0x4ce08885930b2a 0x22c4171c1791581 0x11263ba86ff037e)) (q (w 0x28d2306cdf91dc5 0xd3c45846cb885e 0x16842b886bb0c1a 0x1f2c41384bb0892) (w 0x33a409988a9114e 0x1654088859303ba 0x2952099c39d026e 0x1adc04082d3159a))) (q (q (w 0x59c23b8e110d76 0xd3c6f9860d1dc6 0x4440ee882d11aa 0x59e10d81370b2a) (w 0x3964194832f1bcd 0x12cc4778edf0cd2 0x24143b585a11ade 0x237c40d85771926)) (q (w 0x44404d86c11196 0x23b4525817a8c1b 0x35bc42c88c511c6 0x206464989050ed6) (w 0x15dc40c417b8136 0x237404d847702f6 0x44404d860d08ee 0xd3c6b88ee282f7)))) (q (q (q (w 0x3b8a3eac1370c1b 0x1f5441b491f9bfe 0x7740b3817b12f3 0xe742ca84c10b26) (w 0x2dfa0b3c1330436 0xba425988af05fa 0x3b8c12d85a11ade 0xd3c559871d0ed6)) (q (w 0x15dc45886fb120a 0x202c4138cf71926 0x86c0b388a9114e 0x4442ca81370266) (w 0x7743608593073a 0x15e42fb8e308267 0x98c1cd86d71136 0x210c5058a0504ba))) (q (q (w 0xeca0b3c8991122 0xba41f783f10512 0x1c7c39f83fd07fe 0x9761378d9882f7) (w 0x32921cec74b11a5 0x18c4313874b17a2 0x3a2420f43b38d82 0x1a5c0a48c590ae2)) (q (w 0x14cc365871e883f 0x1abc12d8d8705d2 0x4dc1e283970726 0xc142ab841f10f2) (w 0x107e2c988950976 0x130625d8f0918b1 0x12ec20f85731141 0x210c44c88950f92))))) (q (q (q (q (w 0x6742c98ce903ba 0xe5a20fc5950466 0xffc12d85738736 0x107c088457985d2) (w 0x107e09988970266 0xb141b1837b02cd 0xb9c17483ff07fa 0xdee17e874a82cf)) (q (w 0x1ce437d871d02ce 0x24143b585a10966 0xdec0bd41679926 0x210c0a4869702ce) (w 0x168425989cd1132 0x59e64989050ed6 0xff4162836318e5 0x1d2c17e82e707fe))) (q (q (w 0x59c450853b0d1a 0x12cc25a84b7113a 0x1dac2d0859f1ade 0x1bec482871d0e72) (w 0x202404d8d391926 0x210c4488899112a 0x4cc08881dd02cf 0x225c20f821b0b26)) (q (w 0x1ce42bc417b8266 0xdee37d89050e3a 0x1654099817b1049 0x1ac2099c133111e) (w 0x2df43b4417b8bee 0x12d60c08a28883f 0x1b2e1f28df91c75 0x1b5e365886f103d)))) (q (q (q (w 0x21be20d84150bc5 0x18c43a583291dcd 0x3b9c15988709337 0x308c7658d890dae) (w 0x12d40de46d791d2 0x1ce45d68905097e 0x12d60f8830712ce 0xc1c4b384bf1759)) (q (w 0xac615883e893bf 0x6ca516cdff164d 0x140c94a3580ea 0x2df44b84a4b8006) (w 0x447224b6d87ce 0xdbc40f4b7f800e 0x3424b87689727 0x1b0400380111bfa))) (q (q (w 0x2ecc2ae8d74892f 0x1d40858c870b12 0x329603b81ae98e7 0x337a6bac10d02d9) (w 0x207c7794e318b12 0x39be08681b09c8b 0xe5a740c2451de1 0x1b241ff4e85852e)) (q (w 0x3a4e5c986b88d93 0x39a2757c06f01b1 0x155c46a89d71d1e 0x25643dc4e698b26) (w 0x12e43048ef892b3 0x293a758c09b03e2 0x18c42e08ee70566 0x275c47686050bee)))))))))) (q (q (q (q (q (w 0x3ac4527c6c11d96 0x1b841cd898f0bda 0x44404d855703e2 0x261c6398d1c9d93) (w 0x3b2c6118a031c76 0x1b0453c88e71dfe 0x18147658496930f 0x1b04334866b1d6e)) (q (w 0x125e0bc82fd130e 0x125c131887d0249 0xbac12d8239003a 0x5241f483e70552) (w 0x125e0bc81170aae 0x261e5658b4b0f1d 0x17043a586311d21 0x1b044c789d70bee))) (q (q (w 0x37f2611c5570b26 0x1a0c5e38acb1d1e 0xbaa639c8ed1d96 0x1b6438e837f143e) (w 0x1b5a68ec6f90df6 0x155c68e8263176e 0x261a36bc1110136 0x308a4c3c88b0d06)) (q (w 0x15ac78583e90ec6 0x1b5c0df8c9302f2 0x6e41fb8ecb130e 0x26c2ab859303e2) (w 0x263a36bc11105fa 0x125a3b1c557149e 0x60c0c0856b159e 0x24bc4ce81c1037e)))) (q (q (q (w 0xfec39c873f120a 0x31cc36b87630736 0x7c40998ec9060e 0x444734809b0aae) (w 0x145c2ec8a0c892f 0x5c414c8025069e 0x284c4c786af02ea 0x4dc1e283970726)) (q (w 0x125e0998557092e 0x26c25c860900a1 0x24b45f1405186c6 0x67c08b85891766) (w 0x316472587dd1cba 0x3b7c35d85711792 0x1b841cd83a100a2 0x23240f881b90266))) (q (q (w 0x26c465885d11ca 0x2234088859311ae 0xba2028c49711e2 0xaa449789f31c96) (w 0xff45188edf0e72 0x26c0f880510a8a 0x23c4088859311ae 0x3b7c7514051892e)) (q (w 0x14417e830711de 0x125c46581110d82 0x49600e812480a3 0x26c028847711e1) (w 0x7c4088849711ae 0x1b1425a40518b26 0x23c04a81f113be 0x16842f68bf08267))))) (q (q (q (w 0x1aec33f85710d3a 0x4cc46986310d6e 0x1b04364853f0a76 0x2484467884d116a) (w 0xffc39f899d0e76 0x7c437081f1074a 0x18c46b34133874a 0xe7446987d109c2)) (q (w 0x4cc17e8307060a 0x183446a4133916e 0x4cc44081370b26 0x7c437041338b26) (w 0x17e454b8680873b 0x1bfc4b143a18d82 0x2f9a24bc1f10dbe 0x1d2c35b832f0652))) (w 0x12e43e388890c62 0x222c2bd84b30976 0x7c437083a5092e 0x24bc1110136))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(15,108210888601076362436526152),(31,65289410570967669760229511),(35,7822338328240803946633),(40,37222907334744757551620201771187052575),(51,8781713152855103619244),(56,6383294111765882896523),(61,66498447125093785481150608),(86,932325396946477102),(96,927837191354318991),(97,1071986468854546636),(103,941344690694856838),(119,2435204432949642608646),(126,8191327255111224582282),(136,1425454),(146,163424407123234167112901738506),(153,4523440377434892385980502124126239),(166,47525417885100442990887960881211252750),(179,37222562518916845051680935078162333727),(189,1121528813870317752),(190,8929246549407895470222),(202,102265185861787),(203,1013426478418354370),(207,185596095411464875794458430578399403708995528846598176),(221,6288294709540321106910483858055195),(259,999886538988011673),(287,2900067),(288,873790146729820294),(289,873792345753075846),(290,873796743799586950),(291,124804368777350),(293,14905419600110310195234),(294,873791246241448070),(295,873793445264703622),(296,873797843311214726),(300,107214464712872),(302,73148535320217816925634729),(303,136902151168176),(306,411078048925814595148352666896638757109794),(308,8781442908838773792903),(317,71939609680754869359984774),(318,1035927981531660455),(319,69520355895311878990446726),(320,1035927981128999046),(321,1035927981531652230),(326,828762947421692051),(341,163830185680906),(344,102815948292235),(351,837765199746654346),(358,132505111371921),(368,130845172359183),(369,133603213631515),(375,100067437764751),(377,1076466425558990991),(390,11806208971938969419793),(412,1080969475564880016),(413,136903694032953),(416,168228769128466),(426,837769598330101906),(427,67404514345553243701231772),(428,1089973376486105234),(434,29319845686869884500394006),(438,116560246309013),(445,710632896440371629556918124558),(455,569508035411287266775788642451),(462,463018893542186835122566979598),(463,8295805143538884275084386078416930),(464,596756922629838763996120064145),(467,932347937874485393),(473,72846045777542408069005456),(492,1116998273120780440),(493,9150454355355659141272),(494,11806208971939372072977),(505,30225396227354094496661532),(526,16175014089),(527,8486344533358173798502),(536,999913480378753222),(537,1468229558448218118),(539,1121523315976560841),(546,1035941177416278150),(548,874043703074726453764868530190),(554,70428415494743934446977218),(567,1855518784363036704),(569,113263389532298),(571,601695383126959205076246454286),(575,32946918352194336587268140),(585,1067447680156934282),(587,3793261258649899949893005009616927),(588,72846082666534654858248352),(594,8818557095910674391200),(597,1085484072456282306),(600,4868367632043137990955483775762574),(608,1967589345727493043478926328995854),(611,8302012229201295851673),(612,132505044336841),(613,954878033860771985),(615,1121528814205788361),(627,16712081601),(629,1080987069898670224),(630,8265100726655300206736),(631,96718234826095207838384153),(632,8929061901822569136274),(634,122060086124691),(636,133055135768722),(639,13873626949018397900852),(645,1103503968993714326),(652,133604958249113),(674,4523257145382567004467732116930591),(681,136905439699145),(684,9187564043776003088578),(686,1121515617918664857),(690,121510599205058),(695,8929264565456209174663),(697,100616455241785),(700,6491118844266153468700924303376398),(701,15938423772834674507790),(703,616562149832822477848004788381),(705,91277699765998297211592721),(717,12550774938),(718,12987052816778924785737),(722,299615645461932318729022152721),(723,8264843986837359870045),(734,1071970520835145863),(736,16242229475),(742,2454429084703442278572164611719206),(744,13208413754460270542886),(745,1612398074918617126),(766,1121527164602958025),(774,1094477526070403222),(775,74962293218737005958660296),(776,74962256325246109491724454),(791,1974494),(799,185596095411464875794458430578399403713498578718261280),(813,13577348635934797389872),(816,16175087786),(817,8264952087524081369181),(822,1008905284121591904),(823,8966189606290689999052),(832,8892393620046676730001),(835,1121529912375124149),(838,15052993570294320398402),(844,1020099166546597742856454406176),(850,69518842685763405895426071),(852,131957033476281),(867,1116998270905163831),(869,1067455928105058472),(870,14647012050793696149510),(871,14315123789751604543522),(872,526949196901974034),(873,14942159955973048975366),(874,15089733908562725388294),(876,3449143),(877,3023169),(878,14508844000472858901061646),(879,3547439),(880,463009221803552495414615990286),(881,3318029),(882,3481873),(883,3514641),(884,3547409),(885,3318037),(888,3449113),(889,3514649),(890,3547417),(891,130307363135666),(894,14315123807345938333762),(895,3547423),(896,65288783422201560281809041),(897,1004405532986228875),(898,32946918275615548856664098),(899,3187043),(900,3187015),(901,783706608773414958),(902,1071953480082636939),(903,2068969203979630533421375311396870),(904,3186987),(905,3219755),(908,1094507215367856330),(910,3481903),(912,34155991687194967395319822),(913,3219763),(915,11806208971389213605905),(916,3383607),(917,299601136580997818180438376462),(918,132506990543024),(920,3547447),(921,1932097572630560800),(922,106115221545129),(923,711649014735487006),(928,3547457),(929,3252579),(930,1085491220019953824),(931,2941263),(932,46849454592792328503812110),(933,16174940336),(934,1085484072456175761),(935,55616491349509745386070151),(936,14942313105852063088706),(939,3088719),(941,3481935),(942,3514703),(944,999905230819901593),(946,8929224049554183823561),(947,136903761952962),(948,1035908187906162790),(952,1818831),(953,133050705985670),(955,1080944184179867760),(956,702641815480746012),(957,1116972981198831736),(959,3342435),(960,3579082724901046706193),(961,133606502310101),(962,1400676665629884454),(965,133055806841033),(967,819754099772031030),(968,132506051035337),(969,136355885244595),(972,299615645646426766220542205984),(973,130857722667147),(976,1360184397399375886),(977,222109201236019),(978,112736502093620529255030818),(979,3579064710499651502097),(980,9039999101134762950822),(981,1085491220154228896),(982,7464483870335431241857682461565031),(986,133606166216734),(987,999917878626377875),(988,1945606171684102158),(992,1585388571379499040),(993,7627097171416228316220263823319101),(994,8892375602350840717506),(1002,133603213631641),(1010,684627416971264024),(1025,1035941177416278159),(1026,1802413),(1039,98968060395688),(1040,454667425391012523395010743373531999240222),(1053,75264487744095128357609640),(1054,106397794988021754976534542),(1056,819735405792378934),(1058,102264380407942),(1060,864771402066083904),(1061,8892402621749313249456),(1063,927821796849270862),(1064,1008886590141939808),(1065,1035943925054292115),(1067,977397129965658290),(1069,74962293218733705947357384),(1071,133605831188693),(1073,16711909557),(1078,8302034738951753031837),(1079,130857454854339),(1080,1089973926376145066),(1145,8264925050529462878257),(1146,200118431744044),(1147,864786795631353905),(1148,12322934001327489499206),(1149,196819561537571),(1150,8929300622291043270836),(1151,911181903773496907051444265040),(1152,11142049619144025038865),(1153,3383655),(1154,3383583),(1155,19647258394216945615552526),(1156,1445673074652561430),(1157,132504104575136),(1158,1616818657659502606),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,69518842983037269615321177),(1162,1445681871819456526),(1163,9150666047626010296409),(1164,8781650092016234799246),(1165,1589806406348177440),(1166,1292568830941724704),(1167,6899906536868456636566),(1168,3449209),(1169,299615645461891771489036132384),(1170,36574286156377732283760672),(1171,1697919189174255696),(1172,9150593986187708997784),(1173,133606233923782),(1174,119310703411353),(1175,3383599),(1176,36573843403009611417452576),(1177,299615645461932312132019552281),(1178,36574286124865180886564896),(1179,13872496542763753201752),(1180,8191075032089131884683),(1181,29319698112917294823948302),(1182,1013431976244854934),(1183,1094504467058352298),(1184,8855473062466563088465),(1185,2028448957264014187371642338213922),(1186,8302034751047253639328),(1187,824256599686439062),(1188,3088695),(1189,15973843139),(1190,74962256325246109491986630),(1191,1071975472530317447),(1192,119311240405195),(1193,589326562089671427694869889166),(1194,3023183),(1195,133605830647955),(1196,28110477140893886669078542),(1197,102816082608270),(1198,11142297321521979711530),(1199,12550619179),(1200,12549709851),(1202,34156139261147557071765518),(1203,11806425149669892284448),(1204,1080949679992873053),(1205,2482463),(1206,999911280751091847),(1207,1008893187613794337),(1208,8965991420966902775942),(1209,100615985512590),(1210,11437526296992653131814),(1211,122059818082454),(1212,842273746236678174),(1213,133056746307754),(1214,36574175493949131160223792),(1215,129754184671371),(1216,1364608281359892494),(1217,10551974489564368805902),(1218,534854176828936409132123234440),(1220,1013416029701980302),(1221,1891538234929102862),(1222,16175136976),(1223,136904768422041),(1224,132507124908234),(1225,842273746773524627),(1226,8302034746649273950361),(1227,999887088878035086),(1228,7416311780993062305928),(1229,8892335060606197760145),(1230,3514721),(1231,2892097),(1232,2765619106764437556766772797587205550927773727),(1233,1085473625417785504),(1234,8892344075504450085024),(1235,24181431311148993462222862),(1236,1292586425543950368),(1237,1013428677307285664),(1238,127007553347786),(1239,1013431976714305689),(1240,1013423728632266905),(1241,123709890822338),(1242,69521425955102886645530818),(1243,120959232483488),(1244,1445681871819423758),(1245,1400655221998616608),(1246,19647073926779507122053142),(1247,1292563332980850710),(1248,1292563883072208918),(1249,3023135),(1250,2547999),(1251,1035929630799093894),(1252,106114617548960),(1253,15503966383),(1254,3514655),(1255,9150593972441799458873),(1256,8191286716664982528139),(1257,869297544836251801),(1258,8191196629828960985235),(1259,136905506881720),(1260,1949921),(1261,869297544769192109),(1262,12550815883),(1264,1589797059895279630),(1265,29319845722916825407553568),(1266,7084265876919165763648),(1267,8191178609932020826246),(1268,1071959527463968934),(1269,14899765398),(1270,129755929600175),(1271,132504104665263),(1272,136905506963634),(1273,133606502359210),(1274,3383631),(1275,34155733468823776722681870),(1276,1589814654229069838),(1277,8781650092566125289614),(1278,2744607),(1279,24181431293125797785845777),(1280,1040432130981970062),(1281,130857387450534),(1282,19647110820264355939139598),(1283,121508115734677),(1284,1008892084880662555),(1285,14508844000472858901004302),(1286,1035923583082487942),(1287,74962293218737005958398120),(1288,102816619602090),(1289,842274297670213779),(1290,1085498366644265136),(1291,3481969),(1292,133605831123122),(1293,1035929631336022183),(1294,122060287795350),(1295,12549775403),(1296,299616551934913576221182001177),(1297,65289669010057027776749704),(1298,102816753819802),(1299,1400645325454360590),(1300,2028448957264014187361744988487686),(1301,16616688737389691836617105506075492358),(1302,69520134538887693346373800),(1303,13872496542762679066649),(1305,136905507012792),(1306,8117346603139205382289),(1307,1094496769738457235),(1308,11142297321521912561678),(1309,13208332681418425950255),(1310,932333094467453063),(1311,958573),(1312,130857051578507),(1313,130857051201579),(1314,596759038729692485308101558416),(1315,130857051480203),(1316,1661854653933207566),(1317,86871888846983),(1318,13872496541113814548536),(1320,36574286156395326617550880),(1321,8781546492180361756807),(1322,1103505068840812700),(1323,1071959527463968910),(1324,1802357),(1325,16376537308),(1326,7084261359569871495198),(1327,1117027414004408500),(1328,279794095952431733781381193750),(1329,8191300236812263563411),(1330,14765433011),(1331,67132504457827065467285634022837059613),(1332,1071952929991499918),(1333,132504104657065),(1334,1802349),(1335,8892402629994106716329),(1336,1117027414004564148),(1337,1085491220020134095),(1338,71939646493174924548374592),(1339,1080959577744744497),(1340,8855301942176215605295),(1341,10551893420373096783894),(1342,999917878425231510),(1343,123708951306390),(1344,3449191),(1345,69519986937908557633470598),(1346,127007486197902),(1347,8781650093663489179783),(1348,999920627405652118),(1349,132505715441858),(1350,999917875740459143),(1351,122059885191318),(1352,1103501219409232066),(1353,123709622419650),(1354,1013397337668722827),(1356,1090003616613032137),(1357,9187577558973267247304),(1358,1121515066820534441),(1359,1121529912375042229),(1360,96218408665227),(1361,8486326530506415587462),(1362,8855306449626147848336),(1363,1090003614935138505),(1364,7121280982050149761170),(1365,8302034751048125776022),(1366,1085491219483205826),(1367,8191075032088930558091),(1368,8539496118570289373311757392994342),(1369,1094477526070509718),(1370,1094477526070411403),(1371,1013431976714641568),(1372,15839469781),(1373,100616656593031),(1374,34156139337730741036646417),(1375,34156139369260889183739936),(1376,133603213631642),(1377,24181431311140196295327758),(1378,12550619275),(1379,1013412731167121555),(1380,136905573867689),(1381,136905573990569),(1382,8154384215269987958920),(1384,3579064684661128273942),(1385,1094498968359362743),(1386,828762948898046099),(1387,8302034753246612430993),(1388,55497297272978710892022359770565558278),(1389,1013423728632537241),(1390,16926990841650492131688462),(1391,16175128798),(1392,72543851211628798608523421),(1393,1094477526137757862),(1394,9187564047074940551344),(1395,106115221397657),(1396,1013429226861772953),(1397,1085498363892015185),(1398,134702725243050),(1399,29319698112917294823981070),(1400,9187573055923462873301),(1401,5756068777307792465944),(1402,127007687565462),(1403,8781650092566124912779),(1404,130857052004557),(1405,8191070525190499868814),(1406,1121529913046163639),(1407,869295894494970001),(1408,12550660235),(1409,1035925232752582790),(1410,102816082534539),(1411,5866758253904959512715),(1412,34156139369260888915304480),(1413,73450729886136926427553966),(1414,1657439569421598768),(1415,13577312604388730871887),(1416,34156139369260889183813712),(1417,8965991420966903046278),(1418,12987052816778052313120),(1419,67103352927907749632868498),(1420,8781650092566125297799),(1421,12987052816778924392473),(1422,123708011643033),(1423,111225344855148633803726895),(1424,1585386372356341792),(1425,130306356609218),(1426,122059884773465),(1427,8486331036855090659496),(1428,1067476821644869837),(1429,35364769950886800243834932),(1430,13208413754460270772294),(1431,102816619602074),(1432,9187550532427432263849),(1433,1892574),(1434,1121530463808970968),(1435,1121502422369616022),(1436,16712098028),(1437,9150670557827942711496),(1438,136905507045596),(1439,8892199937224012447774),(1440,62870046267194771252543623),(1441,9187577558973266985127),(1442,614085967522756282893936935095),(1443,1022417731398590602),(1444,136905372663977),(1445,16376537261),(1446,1121528814205984976),(1447,127008090218643),(1448,15839371467),(1449,7084346957107501006992),(1450,999887088878010507),(1451,9187573055373639614641),(1452,10551893412126692425745),(1453,1504311682318065678),(1454,132504104665261),(1455,101167352135815),(1456,1121530462130938039),(1457,1292595222710714416),(1458,1013431975707648145),(1459,15503966415),(1460,16175128801),(1461,7121276478999942758446),(1462,8965991420965426512006),(1463,34155069322960336895287313),(1464,1094475876803010707),(1465,8892348568106947690634),(1466,828762948696940713),(1467,1974479),(1468,1085495068646342850),(1469,53199119357155448965939336),(1470,12550643851),(1471,810742502202146832),(1472,8117508750867732578449),(1473,869297543963738265),(1474,8781695141208057962713),(1475,123709823844512),(1476,12952477745),(1477,122060287819799),(1478,8781523980229606236330),(1479,1693474414291255352),(1480,8191075032088662122631),(1481,134702188298408),(1482,123705729687694),(1483,1013431976714739872),(1484,1843407),(1485,34155991687204313848217632),(1486,1121523865061171383),(1487,594269556353898501132059508880),(1488,123709823844560),(1489,106115154288793),(1490,122059884716167),(1491,123709823778976),(1492,1071986468854669517),(1493,1949855),(1494,11843318655411108053024),(1495,1974492),(1496,118761349963929),(1497,121509458231453),(1498,8892380098803105546409),(1499,16712098033),(1500,10551785325185745502233),(1501,1121529911972421813),(1502,842273746303697030),(1503,132506655146185),(1504,134702725243034),(1505,9150688575523778945178),(1506,132504104468625),(1507,16712098018),(1508,8966180596343327277250),(1509,133606837903561),(1510,136905507004617),(1511,1085498367919333575),(1512,1085498367919333552),(1513,918843188655153305),(1514,1441249191900151840),(1515,1094475876803190934),(1516,8191075032088930623630),(1517,1094504467058352282),(1518,133606502359242),(1519,869296444452053046),(1520,16309305557),(1522,999917877821104281),(1524,133605830860978),(1525,1999021),(1526,1121502422369714342),(1527,1071983720075436198),(1529,1585320401054597195),(1530,999917878022160519),(1531,1085498366040055953),(1532,133605830910133),(1533,1589832798117167152),(1534,1802445),(1535,120960507773122),(1536,1017935575536754827),(1537,1008927826257715356),(1538,130855441146029),(1539,1288114707726852110),(1540,106115221397649),(1541,136902151168160),(1542,121510599155912),(1543,8781650092566125297679),(1544,1094496769738727571),(1545,73450729886136376067539078),(1546,8892402627796627038377),(1547,8892402629995650359469),(1548,8929224046804464746642),(1549,1949903),(1550,127007485812883),(1551,74962256325246109492125894),(1552,1085488470704062658),(1554,34155991763780352463994912),(1555,34155991763778151360233489),(1556,1094493470600011923),(1557,8965991420965225054342),(1558,7969714099905478418568),(1559,8191178615430451511443),(1560,8302034746649475563680),(1561,123709286842562),(1562,123709622485186),(1563,136903694680245),(1564,9187491980683265982624),(1565,16926990841650492131713038),(1566,16309256373),(1567,16309387445),(1568,123709890961602),(1569,34155991763778153507848224),(1570,8191178615430451503246),(1571,8191286701821508370577),(1572,207),(1573,7626800096939443895885715120914528),(1574,999886538786586759),(1575,30225064149931420949954570),(1576,102816082509963),(1577,6715331001493094449206),(1578,123708346933398),(1579,1116992773347090489),(1581,102816284008602),(1582,106695894908219739962204174),(1583,873792346357121158),(1584,1094505566838538410),(1585,71937986169105902001897518),(1586,102816283836555),(1587,22655962923349493167333557786990547451885234937884),(1588,14942159955973921529862),(1589,1013431425616593053),(1590,68010268680583500262817949),(1591,19647258430258388293517350),(1592,15839535317),(1594,12550791322),(1595,8781695141208057569449),(1596,1013412731167154318),(1597,1071980969953935498),(1598,869291496448450713),(1599,869287647553724561),(1600,106115020095641),(1601,106114483224721),(1602,133603213394067),(1603,990879889489027212),(1604,14765400237),(1605,1049465169229701263),(1606,1040428282691272873),(1607,12550750355),(1608,1008911880251637793),(1609,1288047087694618638),(1610,5829873742162616893457),(1611,1071971074416189575),(1612,1103514961828012178),(1613,1657454962584191024),(1614,8191228169869826711706),(1615,1400676115538296870),(1616,1117025214175502509),(1617,1950085030084952078),(1618,66498483964537087903039633),(1619,873796744135131270),(1620,8966135548799832473746),(1621,1121496924475826326),(1622,8486502188486216564870),(1623,71939609536631984769859759),(1624,4827693860812459306241722286162054),(1625,9150666050929376960608),(1626,71939609680756518627426438),(1627,1071983720075149447),(1628,72542670417323005469524112),(1629,11142297321521979711502),(1630,102815075917971),(1631,5866749245605387747352),(1632,127008761307302),(1633,1040448075846967490),(1634,599232499111764944048062873734),(1635,1067476271821914268),(1636,134155452711068),(1637,837748703111815215),(1638,128108004450454),(1639,1445686270402904102),(1640,122406174417886809864421391),(1641,599232499111764944048062873743),(1642,1117024113388904602),(1643,869295345208991904),(1644,7158165463547197513866),(1645,8486511180284925698087),(1646,557140121215843507535409840285),(1647,14765629613),(1648,999886538719502471),(1649,136903762010316),(1650,130857051988138),(1651,34155069304946488477171729),(1652,927828394320977935),(1653,13577312602188029493265),(1654,716156463526002742),(1655,8191196629828961018006),(1656,130857051840685),(1657,12322934001327489499150),(1658,911186135677808726171221499951),(1659,7600923336362504347663),(1660,1089968428347293712),(1661,133052987965608),(1662,8929093425371431690386),(1663,58640023505268317957251218),(1664,102266662387880),(1665,8781460923787441963176),(1666,87971601793174),(1667,8781523980229606236333),(1668,133055739748507),(1669,810742502202261534),(1670,136355683664045),(1671,864790096045736000),(1672,7084337941660231131200),(1673,1085464278964977830),(1674,36574286124867380446691360),(1675,7084391984856363483200),(1676,1094505566838505638),(1677,1094505566905884838),(1678,86747326891865029514412046),(1679,1071958427885191337),(1680,16175136944),(1681,1860043827621675046),(1682,8191178618729053544595),(1683,130857051742381),(1684,15168037037),(1685,1818799),(1686,102816753819818),(1687,1080977169931051089),(1688,1008893738108371040),(1689,9150287705671201398812),(1690,1008885483583037465),(1691,36574175471427282584936465),(1692,123157785837661),(1693,1860030631871332366),(1694,100617260753031),(1695,999887088878067859),(1696,8302034744997255028884),(1697,73450730043775005798588550),(1698,8929224022611987677319),(1699,16644980909),(1700,1017926778034184330),(1701,824246152782291087),(1702,36890255539784608810526375036708798598),(1703,999901932352168075),(1704,869297544567840928),(1705,55617118610871343442477204),(1706,87971601793166),(1707,56523185741243413871771672),(1708,1121502421899878560),(1709,36574175493945280184918033),(1710,132506990485680),(1711,1013426478418247825),(1712,1071953480082710663),(1713,1004399485672153223),(1714,589326863472449989976341733542),(1715,129756399468738),(1716,941362286303748267),(1717,134702725243019),(1718,8744797145060078903469),(1719,12987016787981905813536),(1720,133603213631661),(1721,8892141388778314014750),(1722,55617266144289887205113992),(1723,8966135545502237212850),(1724,1121528814205984944),(1725,16712040629),(1726,136902151110825),(1727,72846082666534655126831298),(1728,1089984362675576847),(1729,75264524673627466696597649),(1730,133606166700233),(1731,134704335896755),(1732,16712098023),(1733,133605830877365),(1734,1080981022584717456),(1735,75263823598263028034232470),(1736,1103483076057931942),(1737,133605830836371),(1738,106115221545133),(1739,1071953480082833547),(1740,8929061902373466046630),(1741,941344690761965702),(1742,828762948629766297),(1743,586850075887736166076705276042),(1744,72846082666524208289546393),(1745,15503441950),(1746,10604036126),(1747,1071984816164249742),(1748,549701901477000314509795082374),(1749,842266599411122314),(1750,136904298733721),(1751,896308694488260742),(1752,1657445616735354928),(1753,11806208971939774726173),(1754,8855364996965891448886),(1755,7121262966551994310710),(1756,7600878300365559554063),(1757,106115154485424),(1758,7600761199081552486428),(1759,7121276479000077000876),(1760,828762948898119827),(1761,599232499111751435999570624679),(1762,69521425955100687219212422),(1763,74962293209700666021634215),(1764,101167351849095),(1765,8191178615430451536019),(1766,75264635363083714307678358),(1767,1099011914909556887),(1768,6641602578041531416710),(1769,7084252339176946802713),(1770,7158160953349493571718),(1771,58336611359628461123166238),(1772,8191183131674529751187),(1773,8191075032089131860107),(1774,8191178615430451511449),(1775,106115221414045),(1776,8265069165717538734161),(1777,828762948898177171),(1778,1117025763930808425),(1779,1116991675178483832),(1780,13087727775),(1781,711654513434615946),(1782,16175055023),(1783,6715326496793754263686),(1784,102816283811987),(1785,101167352135833),(1786,16175038637),(1787,1117025764669554861),(1788,130304678707373),(1789,1013431426757443741),(1790,124806650757288),(1791,842273747646120104),(1792,58639543853887556504600710),(1793,1089984369185923153),(1794,914333540103209116),(1795,13872496542763753201720),(1796,106665178693807),(1797,1843375),(1798,7121285486199533084817),(1799,101167352037511),(1800,133603213631658),(1801,106114684526737),(1802,102816686727315),(1803,1094477526137757831),(1804,6899911046515666509959),(1805,5829869268257387700254),(1806,1094498966681591986),(1807,136355684122804),(1808,106393736979051713818525726),(1809,1117025762656280731),(1810,136351992701101),(1811,36572404367797585227046926),(1812,124258371362986),(1813,5829819707764255350814),(1814,1040432681274720431),(1815,8523238036351483216022),(1816,13758734493),(1817,1121521114201645228),(1818,716155913770188824),(1819,810742502202212376),(1820,824254950418882710),(1821,98967590625448),(1822,927840490828922958),(1823,29231147898225489307122973059942490050185186770973),(1824,8486430115490425069607),(1825,14899937475),(1826,58639691477386339487645842),(1827,999899733328912526),(1828,4665414770292676692494976507306016),(1829,9150620988537844391975),(1830,279803768724178316658479456278),(1831,106114684543121),(1832,11806208974138932191257),(1833,873792346222944394),(1834,9187311814154826997899),(1835,134705208270944),(1836,1062956177238188213),(1837,8265069139324829949967),(1838,23878056036510077672480790),(1839,123160268374046),(1840,19647110815760756311769105),(1841,8855301948225745174700),(1842,106114617442449),(1843,71937986182620551457398954),(1845,1099011913835569335),(1846,136351187296376),(1847,8117382631936224346265),(1848,1071963376492871855),(1849,130855776919722),(1850,1013428677307007121),(1851,68010268680575800996765841),(1852,68010268581477917295583377),(1853,13577312602188029632529),(1854,106115020071065),(1855,1085473625216540847),(1856,7158165463545855164550),(1857,1094505566838530214),(1858,828762948092739721),(1859,8302034753245873905809),(1860,16712098012),(1861,123708011618457),(1862,299615645461932311582263738393),(1863,16712097965),(1865,120958292951208),(1866,1819651069019217958),(1867,7890565457472276351061643988418570),(1868,136902151151776),(1869,1360165705768886310),(1870,950361788171845811),(1871,15839207605),(1872,8892402629995717476528),(1873,1085498367919276208),(1874,1121529910898655389),(1875,86444985328445285539766286),(1876,616566985941803192001534238888),(1877,11142189240628413808657),(1878,11806461178467179749408),(1879,53198639728292136364368008),(1880,34155991763773204698882079),(1881,8117409660680814100507),(1882,14206428078128464511811598),(1884,136905506840755),(1885,8781582520427289559175),(1886,869297544769151130),(1887,122406174417886809864495119),(1888,995398333932773533),(1889,8781492448434943303822),(1890,58639506973898111863349386),(1891,8781474434036165386382),(1893,136903694655641),(1896,1121529912912150684),(1898,9187577551825501847724),(1899,6899893026069574566044),(1900,1089973924698144902),(1903,136355347628144),(1904,130301792485392),(1905,6899906540167259955350),(1906,9187564045974891733137),(1907,1062972119686938792),(1908,4787111702583710036102248078245902),(1909,23878683284360327426474001),(1910,792356585258722879859044245536),(1911,34155733428283682287116320),(1914,9150427334307650797722),(1915,279807093454708262015361998880),(1916,279805884528888647386187292704),(1917,134702188167317),(1918,707149813825765469),(1919,1080949679992332315),(1920,279803768724178326555694850080),(1921,842272098311569576),(1922,102816418201768),(1923,69521204567150204940370054),(1926,30225396249871542810591260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7447385ed1a35 0x3474490825b04c6 0x32da25ac6c10df2 0x96c13188e70b7e) (w 0x321415487770e56 0x12d40df817907d2 0xfcc5be836706be 0x238442a88ed033a)) (q (w 0x1a5c0f886c11342 0x2bac34e44b58136 0x1be437f89210af6 0x6740cf45178d82) (w 0xd9c35b83f31dc2 0x67e2c985c90cfe 0x18c43a580091d41 0xe8220fc6c1083e))) (q (q (w 0x321428c841f1406 0x18c470f43a18d82 0x164c1d0863e883f 0x7c463387bc8743) (w 0x18c450186808b93 0x172431f83a111d2 0xcfc395825b04c6 0x15ac1f483e70552)) (q (w 0x145c64981bf02f2 0x1a5c0f881b9033e 0x164c25a83050136 0xc1c17f830307ee) (w 0x444099849705fa 0x389a0cfc6c100a2 0x26c0cf823d847a 0x67e08880510266)))) (q (q (q (w 0x359c1d0c41b0185 0x18c43a58bd109b6 0x67c44484b58f8e 0x125c17e8307060a) (w 0x14409985930d82 0x28e4219419f8222 0x1b5438b87550556 0x103c0c0818318d2)) (q (w 0x12841ce82ff047a 0x70458a856d0242 0x24bc4fa899d037e 0xfec39c873f120a) (w 0x8f604d81f1074a 0xba40c181810249 0x1ce4482892f037e 0x12d2092c3fd120e))) (q (q (w 0x222409282fd060a 0x151411e883f10fa 0x7c40a486c1033e 0x144099809b0b26) (w 0x379475841818222 0xf0420f8e2f11da 0x351c771891f0686 0x26c34b81f108ee)) (q (w 0x4cc0c081370222 0x3402028c11100a2 0x1a0c7658acb1d1e 0x4ce450889f0aae) (w 0x6061db83471be5 0x266a099c0510265 0x2ecc2708bd1065e 0x1a2c2c480c30836))))) (q (q (q (q (w 0x227431886b70d76 0x67e44a86c11dde 0x13041d2823d8f92 0x59c43c889f0136) (w 0x164c0f88111112a 0xa4c690889c873b 0xb3c6808ef70532 0xebc1cb83f30582)) (q (w 0x2264421839b0756 0x1f2425d857a8583 0xb041ff819f0e82 0x7c41bd81bf0ad6) (w 0x227c0ce88950136 0xc141fb823c833f 0x67e44f81f1033e 0x2f4426d83a10859))) (q (q (w 0xc14318874b0f92 0x1514092889d05fa 0x227c0c08519033e 0x224444a81670136) (w 0x7c40a486c11086 0xe7409b83790b26 0x14608880510266 0x2fda092c73917a9)) (q (w 0x28fc34e41338d82 0x1a5c46c890f0cb6 0x6340c5885082cf 0xf4c31c866c833f) (w 0x22ec7528b390796 0xb065138384847b 0x155c4eb839b0dc1 0xdee2c988cd0136)))) (q (q (q (w 0x26c1bd89cf0dc1 0x189a1bdc593119a 0x38c4159863908e6 0x1ada1cec5930d82) (w 0x395c5fc834b0dee 0x24843ca81668743 0x98c174871b125e 0xa542f241678b96)) (q (w 0x2db21e9c6c10546 0x32da20fc8bb033e 0x11de36085bf04e2 0x236c318832f1d45) (w 0x107c23b88d902ce 0x273c1ce83a10cda 0x204c5be823d11be 0x1b041bd81e312de))) (q (q (w 0x233404d88bb0372 0x237444b81110b26 0x3a8a0b3c0511106 0xbf418388db0c62) (w 0x59a11ec8bb0d82 0x225c46e823d0faa 0x31ea028c0510222 0x35cc69041678d82)) (q (w 0x17342f685ef106a 0xe9419f834b18de 0x1ef211ec7b51066 0x3b521bdc1fd040a) (w 0x18e431b855d1d96 0xe863418b39178e 0x107e2ca882b106e 0x25d224bc4b70b39)))))) (q (q (q (q (q (w 0x24bc39482e5143e 0xd0439186ec896b 0xe0c076835f0246 0x1c6c00b86d912ea) (w 0xaa40c582e50e6e 0x8f45be83e507ce 0xfe40fe896f1002 0x98c25a873907fe)) (q (w 0xe9441b87b51066 0x524411841f1072 0x20944bc8595104a 0x48e02881110b2a) (w 0x8f6287851502dd 0xfe600780130ed1 0x1d2c318845b1acd 0x20ac17e841f9a42))) (q (q (w 0x48c2ca8307106a 0x3692091c0510222 0x37f40b344b58bde 0x165c25bce3b001a) (w 0x22041d288d68983 0x1c008877889b7 0x61c5834517801a 0x1c00887768a8b)) (q (w 0x7f4408459d801a 0x238446089428b93 0x3a7433c45cd90aa 0x105c5b945d98cee) (w 0x34822fcc41b001e 0x2d4431146098bda 0x1204307463f8d82 0x1b040618623084e)))) (q (q (q (w 0x3a140ba46818c62 0x1b263068d468d8b 0x14602881231cbd 0x48e360863f0185) (w 0xe7e350839f0cbd 0x24fa31fc6c119e1 0x33ca30cc6210c32 0x12e43ae899d17e6)) (q (w 0x173c1cf877e8daf 0x1b5c3d887870f3a 0xe7e2f784b904c6 0x11ac2b68e970df9) (w 0x27343ae8cf308d2 0xbac52186588daf 0x14fc36b871f0f3a 0x12e42f7839f0a76))) (q (q (w 0x2f1c4598681115e 0x228c42388ab0d82 0x229c43d88ad04c6 0x22941d046819162) (w 0x70c0bc8bda8743 0x1d745f9849c8dc3 0x24342e746ed933a 0x26343a585ed05fa)) (q (w 0x173c17e86088e47 0x1bb438f878705d2 0xe7c45787230966 0xe7e13188471156) (w 0x12cc08f812115b1 0x22bc31887230dc2 0x22ac4e6875d0dae 0x223c13188a3108e))))) (q (q (q (q (w 0x22ba304c5bb1162 0xbf42f685ef1a42 0x1c7c3c382e90b9e 0xe7c29d853f0c12) (w 0x1a042dd83a11166 0x164c4538cf71162 0x22b413188271152 0x144432859510f6)) (q (w 0x19a419487ca873f 0xe8636084b30976 0xf94304c33f0709 0x1b5e5898ce48d03) (w 0x10ec292842d0cfa 0x2fe4687847704f6 0x1b044478be10c7e 0x14445885bf114a))) (q (q (w 0x144458439f873e 0x1ab633886ac88ef 0xe7c1e2855713ad 0xd3c3648ee28dc3) (w 0x11dc3708137111e 0x202a028c051073e 0x18f41d0439f83ca 0x21221d0c4b9115e)) (q (w 0x162c35d4477831a 0x1b861698e3a8d93 0x381c45046ed853e 0x37f2391c89b113a) (w 0x101c1e683c71216 0x15dc4d48c928e57 0x7940f787bc8eab 0x1dfe71588348ec7)))) (q (q (q (w 0x1b7c37f82e9037e 0x22ae11384088fab 0x22de12c80111c89 0x232612a8257066d) (w 0x26743e0c7c10d75 0x1d8c64a87be920f 0x225404d8824921b 0x250e1088406923f)) (q (w 0x1424b1cccb1139 0x1cac091496f880a 0x101c028472b8c62 0x261e25c875492f3) (w 0x36f425d8c930f7d 0x267467488d50b42 0xaa4173871f139a 0x1a2c2c584830c4e))) (q (q (w 0x1adc6fe85710d26 0xbf419683270d76 0x1b043188123080a 0x8440888ce903ba) (w 0x1444bc821d044e 0x268664988089337 0x16842b88db112d1 0x1bec4828a170ed6)) (q (w 0x277c4d0882493bf 0x844674821d03ba 0xbf41138d2f0222 0x25e44cd896f00a2) (w 0x2f446b4496f912e 0x10046fe83b30e96 0x18c43958123044e 0x17e41e383cd0d82))))))) (q (q (q (q (q (q (w 0x1421d9c05112de 0x248439145f99156 0x225c69785a10eda 0x15c433f8a710b7e) (w 0x18e409186bb0d6e 0xe6c20481dd1a02 0xf441d983c7079a 0x48e2fc805112de)) (q (w 0x17e635b848314a9 0x1272395c325096d 0x16fc44a87230eae 0xe6c35b867f14e2) (w 0xb4c312859519d2 0xcdc602846705b6 0x48c3958d2f0d82 0x25bc1e883cd078e))) (q (q (w 0x225c1d980510222 0xece1138bc48247 0x1022395c2110811 0x31845074757843a) (w 0xacc31a88711c0a 0xf341e386c11dae 0x1cac3ab840507a2 0x84464084c08c6b)) (q (w 0x328c3ba859e8983 0x37c402581730a72 0x292c2c58193084e 0xdbc0ee82a907ce) (w 0x2bb46b5869306ea 0x101c77385711cae 0xbf431886bb0d6e 0xcb419384c119d2)))) (q (q (q (w 0x48c57383b30c6a 0x59a1d9c0510222 0x2df4349cdfd1c76 0x13041d983c71dae) (w 0x14431a832d064e 0x381460243b38246 0x101411383370566 0x1b045738943080e)) (q (w 0x13061d9812300a2 0x59a31ac3c70d25 0xacc60288710c32 0x1b045be87570c6a) (w 0x14409184c1078e 0xf1c2ca8ed68c33 0x18d41e383568c6b 0x14426085950c32))) (q (q (w 0x89c63f43578246 0x15dc25a8c248983 0x12d641a88011072 0x3ba4154862d12c9) (w 0x6fc0bc8eff07d2 0x12d4416461993be 0x12d66748d2f0c32 0x285c2f4890f19d5)) (q (w 0x324c4ff86fb085e 0x204c3e98a091bc2 0x12d4466882f11b6 0x33a457386c1131e) (w 0x101417e840703ba 0x1304202829f0526 0xecc1ab83cd0b2a 0x48e02881110246))))) (q (q (q (q (w 0x9021abc1e11025 0xe4c1c88b5f0252 0x18c45c986b68767 0x17e435d44b5864e) (w 0x12d419b82db180a 0x89c57386c11be6 0x48c1de8405080e 0x1d543de44b580a2)) (q (w 0x18663aa88168bf3 0x1c7c4ce8d390b41 0x17e430c830905d2 0x17e66748d2f104a) (w 0x12d41de8d9d0809 0x1012028c0510246 0x165c41b41238526 0xf9c4ee8192896b))) (q (q (w 0x1462c980508c33 0x18d60f881eb0fd9 0x1f82395cdf51d25 0x2cc23abc1f10406) (w 0x38da4a1c6c1170a 0x7bc0f587bb064a 0x27746f5839292cb 0x101c1188e0d07ce)) (q (w 0x7943ef496f880a 0x7dc400497983d6 0x8c24bcc9790fc2 0xcc620384050662) (w 0x263e3f9854311ad 0x263c4c3c09b130d 0x3b5a4cdcd33122e 0x27fe1dd83b51c4a)))) (q (q (q (w 0x167c2d184b912d1 0x26c4d089050ed6 0x37d43314a09912a 0x24143b5859f0ae2) (w 0x282444a809b1342 0x3b7c60b46638b32 0x1eea504c6c11bce 0x245c5048543059a)) (q (w 0x1d546b784b30976 0x2684482876b0aee 0x198c699898f0136 0x166416f805113fe) (w 0x2f5a166c3bb076a 0x204456888d5022e 0x27fe4b4859e8cc7 0x24144ef876b0972))) (q (q (w 0x266c331809b1342 0xbf4192832b116e 0x101c202896f0462 0x166416f80510662) (w 0x152466342cd859a 0x1a445b086b90d6e 0x8c4192832b116e 0x198e1df8407080a)) (q (w 0x166416f8051059a 0x25be7128d0a859b 0xed41df83bb104a 0x18b472c88249337) (w 0x168c3b78a170cba 0x166402887e10a86 0x198c41c49df9056 0xc941958d0b13be)))))) (q (q (q (q (q (w 0x20d411882fd1bae 0x1441988407080a 0xb34416899b0b32 0xb7c028897905be) (w 0xc2432e42cd8b32 0x266e7128e3c8cc7 0x277e4db82211a5d 0x1aec3658dff0e56)) (q (w 0x1dac2cf85a30ae2 0x266c04d81bf120a 0x14ca395cef502f2 0x1ae436583890f26) (w 0x127c2b8842f0d76 0x242a365c4b91ade 0x245c7828df50342 0x24143ad876b0d96))) (q (q (w 0x263c04d81bf0df6 0x3bd40bc872b0a72 0xed42cc82df00a2 0x277a365c3bb077e) (w 0x1cae2cf85a30ae2 0x1c3a4cdc2211905 0x197c17485f50472 0x227445089330612)) (q (w 0x46c02a84110f92 0x7040df849d0232 0x1bfc4fa8a170fd6 0x1dd43b5876f0dbe) (w 0x1444cd872b1a5e 0x340404d859905be 0xc9c5224055912a 0x1b04718899b0c7a)))) (q (q (q (w 0x166402a8d010beb 0x1fac2a188a080ab 0x1cae2b888048e1f 0xeec365870f00a9) (w 0xde41cd83b5077e 0xb342cc82df00a2 0x1b2e0d086ba80ab 0x1b7c37f8ea705d1)) (q (w 0xb6c69787c093bf 0x1eea3e0c5990bea 0x263c25d87dd0a86 0x2eba504c59f0b42) (w 0xcdc2738a090ae2 0x1f042cc82df00a2 0x101420382210eea 0x1aec64d8916943f))) (q (q (w 0x168429c85710d62 0xcb414f8d2f0b46 0x277c3ba879f143e 0x101411082fd19d2) (w 0xb7c0288055080e 0x259202ac2cd0b32 0x101c20483b50776 0xb7c028805503ba)) (q (w 0x1ed453840558b32 0x24cc31688330d6e 0x1dfc41a8d2f157a 0x266c2fa85430f7e) (w 0xefc1dd8d0b1072 0x1f84166839b076a 0x1542cc82df00a2 0x1b7c4fa88208beb))))) (q (q (q (q (w 0xb6c3e087750ed6 0x101c11086c1116e 0x309a3e0c40505fa 0x20cc2a188218bde) (w 0x14ac35885e91072 0xa7c1cb86c10a46 0x2cfc41a87c10526 0xbf42cc80510fc2)) (q (w 0x101c11087bf080a 0x1b4371824a8bd3 0x15c163828b08f2 0xb9c06380c5093a) (w 0x1b7c37489f505d2 0x150c2d187750ed6 0xd6c46484e71072 0x33a43df84bb0bd2))) (q (q (w 0x101c202822105fa 0x1f84166819d0bea 0x20742cc82df00a2 0x15e02a882d1062) (w 0xed41dd83251a15 0x80420384090f7e 0x1543f0805703ba 0x1562cc82df00a2)) (q (w 0x15e37f86e90299 0x6fc0bc859b111d 0x1682036c7750dfe 0x1b61d0806d0e56) (w 0xb7c02886351a1e 0x2acc447414d8b32 0x70445881170517 0x29d2163c7750dfe)))) (q (q (q (w 0xb3636084b30972 0x150c16682c70b45 0xa6c14a82a31166 0x14431a87ed0786) (w 0x223a163c59905be 0x15c42a1859f0892 0xdcc1dc86b91166 0x1fb445382c7029a)) (q (w 0x154413863519ee 0x166416f80510b26 0x33dc03688a6829b 0x164c02a88270c6a) (w 0x1b62cc82df00a2 0x6fc0bc8b2f111d 0x15c45d788ae858f 0xb362d1859f0972))) (q (q (w 0x14e42a18c371165 0xb1c482876b059a 0x18d467b87ed114e 0x1442c98055104e) (w 0xb1e0a6859905be 0x96c175895f111d 0x6fc08b8179072e 0xb3636f86ff0382)) (q (w 0x22bc3e5832f0e95 0x168c25984b90976 0x1444138635114e 0x275c458435b8b32) (w 0xd6c29c85431166 0xb1c68782cd0eea 0x33dc3f6814d00da 0x164c02a88270c6a)))))))) (q (q (q (q (q (q (q (w 0x1562cc82df00a2 0x393a036c3b9186d 0x37fc781414d864a 0xb362f788ac858f) (w 0x324a02ac59500a9 0x12e448b435b8136 0x16642cf85a1131e 0x7bc10087e08743)) (q (w 0x1efc0f587ba8893 0x34dc46844498892 0x1fcc46b87d111a6 0x884192840288f3) (w 0x33a4697893a8bd3 0x1b8e40f89f08beb 0x2aca395c2571bed 0x383459347c18052))) (q (q (w 0x101c0d083309063 0xf9c71d83b5175e 0x139c3958dff07ca 0x14dc0198cac8663) (w 0x178429b493b872e 0x26c44a45e1872e 0x258c174495f8382 0x34bc2d187750dbe)) (q (w 0x514123496599d2 0x12ec3ed49df827a 0x175c36149f191aa 0xfd402a862e943f) (w 0x28c604d89f6944f 0x13c6278827913cd 0x101212ec25504b9 0x276c6e84a399c1a)))) (q (q (q (w 0x101251cca390722 0x168c3ba86df0f42 0x34ea51fcce91a5e 0x2a8a521c76b0976) (w 0x3802522c81f000e 0x293e0068259000e 0xe5a198ca6b0661 0x275c2eb85d51b9e)) (q (w 0x20422eac6831466 0x168c4b484b915a2 0x257c482876b0b3e 0x257e08b85f51812) (w 0x29561fa80551665 0x159a535c91f0381 0x14dc22985db17c2 0x2b4440a45db8a62))) (q (q (w 0x1543b8895e94eb 0x184c35d4a9787ea 0x14a42328bfe959f 0x19f450c84190a3e) (w 0xdc2b884b3159e 0x1dac0a9859f0b46 0x29ac37c89050de2 0x1dc4305811703d6)) (q (w 0xe6c1df83bb0712 0x1b0c51381eb152e 0x147e52a83f500aa 0x235c47789871035) (w 0x2fac0918d008a53 0xfd402a893b1b0e 0xe4c1a3839714aa 0x114c2b341238a3e))))) (q (q (q (q (w 0x2d0a305c5310a6e 0x1dc409149878d06 0x1b22091c3f500aa 0x109c52286391336) (w 0xcc4b280fd0ace 0xe64551825b0006 0xfd402a89eb0b32 0x361c5f546c985be)) (q (w 0x52427986c9103e 0xefc1dd83b50a3e 0x7ac5138a550246 0x18e455c85668d93) (w 0x14c429b8a4508a6 0x5242cc82df0d92 0x147c52a83f500aa 0x48c1dd83bf076a))) (q (q (w 0x227469b87c88247 0x48a28fc8a11136 0x48e1fa80550ee2 0x1c3a2bdc6ff0af5) (w 0x1c3a364c53913ae 0x52409186c9077e 0x2a1420b89528247 0xd62328c43f0ca2)) (q (w 0x247c17446c994ca 0xbf42cf87750dbe 0xd643648dbb0ae2 0xe5c49d825b10a6) (w 0xfd402a895f0726 0x343467d46c985be 0x1b241da83bf0776 0x2c9c002835892a7)))) (q (q (q (w 0x1a446cc8299141a 0x1c3c1df8b9d0d5e 0x52416f89530a72 0x29540918a2703d6) (w 0xfd402a87708247 0x297c285869492a7 0x48e4a981228a17 0x214c1dd8e170485)) (q (w 0x362c5698e3b0832 0xf9c0318d710c3e 0x295434ace11069e 0xfd402a86c305be) (w 0x1b2c1f4495f8246 0x383412d8a3e8d97 0x28e24b2c393072e 0x4f41958e0d04fe))) (q (q (w 0x259408b85f5028a 0xb7c1df825f04ff 0x20c619588308beb 0x9fe16f827f0809) (w 0xed4163c3bb058d 0x29542fa8d4704fe 0x20140d0859a84ff 0x2c9c7068dff0462)) (q (w 0x97c6058b9d053e 0xa4c6ff45f5877e 0x25962028393072e 0x23c250cc3bb1489) (w 0x9fc29c85430bea 0x5242cc82df14aa 0x257c0918a2703d6 0x9fe412812392a6)))))) (q (q (q (q (q (w 0xf941c980f918bd 0x20ac1a78e1707ce 0x48c13f88370beb 0xefc1dd896e92a7) (w 0x48c13f8953076a 0x1d8c73e8b7e8247 0xb6c19b427f83de 0x254e0bf88088ec7)) (q (w 0x2e724afc12915a9 0x40c662496f8bee 0x14d429883970066 0x283251cc1371be6) (w 0x24ec29b83970882 0xcc5064a3f826e 0x2c9c1a3881e948b 0x2a16113840694d7))) (q (q (w 0x2a5e5938dc31b31 0x2ae60918ba30fd5 0x3322567c1230fd5 0x37cc2f084f31b0e) (w 0x1b0c1de8599026e 0xfd402a8acf1572 0xcac01c8a0c8bc3 0x17e4113840b02da)) (q (w 0x24ec12d84f306da 0xb7c09b8df3072e 0x1543b883bd0b32 0x289c5678ab907ea) (w 0xc2461345e18bc2 0x2ae60ee84068bf3 0x178656783bd0bc2 0x1dc451c85390d91)))) (q (q (q (w 0xef41fa805505be 0x295456785e1144e 0x209456783bd1572 0xe440a28ca68bc3) (w 0x26064c082e68d93 0x17745f489db1c75 0xd3c5718e111616 0x1b2a513c4050d86)) (q (w 0xcc419b876305a6 0x101c1188405144e 0xa4c57187fc8663 0x1542cc82df0662) (w 0x1784202812307ea 0xfa42b887488663 0x34bc67482d30d76 0x2b7c5b383370ec6))) (q (q (w 0x10141fa805505be 0x1b2e2f0840703ba 0x28fa3a4cb5d1459 0xb4c35d83e91a12) (w 0x1b2c3a483370ec6 0xfd402a82df144e 0x1b2e2f08331080a 0x289e129813712c9)) (q (w 0xcc62f086cb0662 0xaf4599838f0325 0xcac70683e507ce 0xb7c20283311812) (w 0xcc62f083f500aa 0xefc1dd8e251c6d 0x48c19883b5077a 0xef454243318bc2))))) (q (q (q (q (w 0x2b7c1968748871f 0x38144bd46cb880a 0x2324685876305a6 0x101457386cb144e) (w 0x1f841de85f5071e 0xb7c09185e10662 0x25ca091c3f500aa 0x28340018dc90332)) (q (w 0x6665b88143072e 0x279a198cd4b1c8d 0x147c3f5438f9b92 0x2fc60e89e68a3f) (w 0x283469245e180ba 0x334c0ec45f5800a 0x235a365c1430bea 0x1f6a3a4c7dd011a))) (q (q (w 0xb742494a279b02 0x33e01080ce85bb 0x386a249c2df14f1 0x4c471a41cd839a) (w 0x28e63258c60945b 0x2652158c18d0561 0x193448c49958b22 0x28fe32a8eba9233)) (q (w 0x24e24a1c5ff1285 0x3ec6f849398412 0x29e62108da094ab 0x32ba567c3cd1639) (w 0x18147544ad58ca6 0x2b7e3608d6495b3 0x19421cec2b10739 0x165419846518b26)))) (q (q (q (w 0x11fe2e3847e8663 0x227a575c21b1cf1 0x7b47304b079db2 0x15fe2c7857e9617) (w 0x1b2a02bc1e700ad 0x16544cb46cb8b2a 0x73258ac211132f 0x108c3e241cd81f2)) (q (w 0x2b460f28ad08f8b 0xf923aac1e50ea9 0x2cbe5088b1d903e 0x90a276c42909d9) (w 0x2ef209cc13f0272 0x4fe0a181c71a8a 0x71e5d2802d1831 0x2082598c2d71c75))) (q (q (w 0x226c45087c90612 0x8043f54b3f913a 0x23246dd4b518f92 0x2d761958cd69193) (w 0x25925b3c3b5080d 0x2db67128a199432 0x2ccc5b6870f167d 0xfd402a82df1192)) (q (w 0x84410a81dd0286 0xfd402a862f0246 0xd3409f8ebc967f 0x50c1cb839312ca) (w 0x14dc25486c2827f 0x3fc08189731a9a 0x4fc1ac80050016 0x50c1df83931bd2))))))) (q (q (q (q (q (q (w 0x3fe10a84e71192 0x3fc36185d5130d 0x2cfc1df84e7072e 0x50c1fa805505be) (w 0x352c5cf40ff8246 0x32f4203840905b6 0x3762081cb671c3e 0x7643658cd30776)) (q (w 0x2d7400843598286 0x15bc27885e1029a 0x1745b3810306b2 0x40e0a181d503b2) (w 0x76402e8dd9071d 0x10221acc14303aa 0xe6433986b70ec6 0x352c4f38ba50056))) (q (q (w 0x50c0ea81d900ba 0x17d21c7c3590776 0x1b0c1c784f70bb6 0xef41dd81430206) (w 0xd641df862f06b2 0x166402a812301fe 0x25ba07fc3f505be 0x106433b41038ab2)) (q (w 0x13c649c885086b3 0xf94647818d0489 0x79c3de455987d2 0x2240f08c928adf) (w 0x175641b87db1032 0x15ba2edcaf30fc1 0x12622b7c5db03be 0x2cba24cc5b30ab6)))) (q (q (q (w 0x156e70f86391662 0x17862d98a5f0d71 0x1b2e133864f13d1 0x232613a86530c21) (w 0x24343e98357105d 0x25be327862486af 0x24c64508931112d 0x85410c88f311b5)) (q (w 0x31c0a586a091e7 0x1ba402b89210382 0x33ac3cf87970dfe 0x1f6c6f288d5097a) (w 0x204a02bc7fd106e 0x53c34d414b83be 0x1ba449080c70d3a 0x12f4675879f0f2e))) (q (q (w 0x10542128b44829f 0x261e2f7814e92e7 0x9724f4c42f1715 0x2244c0425d8776) (w 0x357c5498aaa95e7 0x2b52555c4d913d6 0xfa256ac3bb0632 0x15c4764b3f82f2)) (q (w 0x21d40ee8ce911e2 0x4fc4b281371062 0x19346a382fd0802 0x36ec16340578d86) (w 0x15e6a38057080a 0x2d9c20383bb0ab5 0x1a54361405780ae 0x15e695862f00ae))))) (q (q (q (q (w 0x2dd4593413f913e 0xe5c1498198858f 0x225a0ccc1430416 0x514740440181fe) (w 0x19dc1cb80690832 0x184c30a829300fe 0xcdc0ca85810c2e 0x10145f586b90d6e)) (q (w 0x1efc4c3882c80d3 0x20d441c88330fc2 0x22744c3889480ff 0x1f2444d855b9142) (w 0x1a433f8ce90fd6 0x894115822d0182 0xb1c1a881990802 0x774361840505fa))) (q (q (w 0x4fc02b81110ee2 0x23433f814e80d3 0x19b43e9890f17d6 0x236c46f88cd0fea) (w 0x77410c821511e6 0x37f440f8678829f 0x1dfc03f419997d6 0x156c3e4407f99d2)) (q (w 0x33a444d87eb12c6 0x8b40cc867f0803 0xef41dd814f112e 0x3fc3b88069076a) (w 0x77409f80570222 0x53e2fa838e80d3 0x15341c7c9b30b69 0x20040f987be8ab7)))) (q (q (q (w 0x101a2b7c56f0bb6 0xc9468045db80d2 0x357a200c1110802 0x16d4402876304b2) (w 0x342a2fac5850d76 0xc9471b851703be 0x225c2fa84010ade 0x10240cc867f0d12)) (q (w 0xef43b88b6701fe 0x1a42ed83bb029e 0x15e02b8111027e 0x228444e88211135) (w 0x20e04186d480d3 0x20e441788210f7d 0x53e1dd8d02827f 0x20a200c3190815))) (q (q (w 0x15a041c11b0232 0x365440f40579a56 0x15e31780568233 0x15a08dc5850bc1) (w 0xbb41f240579666 0xab471d45db8722 0x108420c89728bc3 0x176e6ff85da8beb)) (q (w 0x1f243878b5100d1 0x185604f870c80d3 0x4f433d85110c15 0x1b5627b8c1106a2) (w 0x1f94386c3b11245 0x1da63b488490eee 0x208631a8757104d 0x1f2a418c2971419)))))) (q (q (q (q (q (w 0xb3435049738402 0x1db43a0892112ce 0x1faa166c5a30eea 0x3492593c88f0406) (w 0x2a8a5a2cdd9138e 0x264a5a8c34d027a 0x271e0948a13138e 0x279a4eac20f13a9)) (q (w 0x2a0c4c94a13826e 0xadc7084993869a 0x2d7655a88b09507 0x2d740c68ad11015) (w 0x45c3f685431092 0x2d760a1813d104e 0x2d745b6cc131161 0x2db609b8b6c96bb))) (q (q (w 0x11da380c3c10e01 0x209c0f2880b0316 0x2db45ae44779a2e 0xec43dd4b5d80ae) (w 0x2db62f789230bf2 0x1fe44a083b10599 0x50c0ed809d16da 0x25065ae811100ae)) (q (w 0x1f5c41983b11615 0x1ff2585cb6d0ff2 0x2db649183b11582 0x167c03781071df9) (w 0x1bc44ce8a7502a2 0xec44b3873b0e7e 0x2c2c5b687f91066 0x18b435e4107822e)))) (q (q (q (w 0x248c1d887fc9617 0x12e460088d096db 0x1fe41d882cd0966 0x41c60985c116da) (w 0x2d7408880571282 0xb365a88768820f 0x41e0888057020e 0x1da63f08ad10fbd)) (q (w 0xec44918a751065 0x248c47447698ed2 0x45c60987fd0762 0x4440c8818d0ed2) (w 0x44402b8107059a 0x2ad43fe410796ba 0x38443fe42cd8a86 0xb362a182cd00c6))) (q (q (w 0x1da624f89f50d31 0x1f924a0c4b90136 0x41c2a18b51059a 0xb360c48c9c820f) (w 0x80c41087df0fe2 0x15c08381dd03fa 0xd344f3410796ba 0x90a53ac13707ce)) (q (w 0x2db61f483e7069a 0x29d60838ac514e9 0x18ac3268e231275 0x19408889230736) (w 0x23a403183e50b82 0x41c5ae81371826 0x271c0c9493b94ea 0x271c0c58b06938f))))) (q (q (q (q (w 0x4dc6d481371826 0x24ee0838a751276 0x8ca4e3c57312cd 0x1b161e086c50e02) (w 0x1c0609b8b5113cd 0x18b450685730f31 0x1e4c28686bd0d8a 0x2a8c29884f91a12)) (q (w 0x63409b8c1311d2 0x166402b800b0322 0x14e453a87010222 0x41e0838b5d1276) (w 0x15ce0c8818d1001 0x1b160c781890ef1 0x1b14400818b0e6d 0x7f40f88a750ae6))) (q (q (w 0x205a083cb5d020e 0x50c41a8ad116fa 0x304c4764701822e 0x166448b87010f33) (w 0x4dc3cc4701820e 0x1dda380c1070e02 0x41e083870116a2 0x248c380c3b10fd5)) (q (w 0x223c44d870f0f33 0x4dc083811100ae 0x1e7c3a089c69277 0x96c44d811111fe) (w 0x223c34c892f05d2 0x34bc47b80810222 0x15c0ed809d0162 0x11c432684ac8163)))) (q (q (q (w 0x12e444a80a18142 0x17e43e48c430966 0x1f2247fc5ef060e 0x271e25984c50142) (w 0x2cb42dd8b230c45 0x10d44e386991206 0x10bc00784710c9a 0x271c4a08894938f)) (q (w 0x10bc44f882509e6 0x23fc29c85310a6a 0x223c44d8941860e 0x24ec058811100ae) (w 0x2abc3dd40b1820e 0x7c410188251bba 0x24ee0ee888f040a 0x2c24b9c9730fd9))) (q (q (w 0x2c608380571276 0x24ee0838057111d 0x14e40a18c1113cd 0x1f241078ddc941b) (w 0x227c50685f90f32 0x334417447998bde 0xfc43ba824b0dbe 0x34e4404859f13c6)) (q (w 0x210c44888990b32 0x42c10d816c8497 0x96c418824b13c7 0x3941a88129072a) (w 0x227c3e487eb108a 0xeac072c111104a 0x17e41cd83b1075e 0x1e642f783071246))))))))) (q (q (q (q (q (q (q (q (w 0x304442241298222 0x226c0948539113e 0x4a649d80b1020e 0x7c44128c2f1089) (w 0x2c449d812903ba 0xe7c41340b1820e 0x34bc04687688253 0x271c10788950f92)) (q (w 0x14d40ec84f3085e 0x1fac09b89410a62 0x226c47f85390a86 0x44402e8307113e) (w 0x15c08380b1111e 0xeac14680e48497 0x248c1cd83b1075e 0x4042f78b250bf2))) (q (q (w 0xc1c422889b01f2 0x2c4447824b0222 0x1f7a072c057020e 0x1740ec8187025e) (w 0x2d14422424b904a 0x7c4101824b104a 0x223c07281dd03fa 0x2c608380570162)) (q (w 0x2c605881071139 0xffc1b387a509fd 0xe5c1cd869d07f6 0x1744596825b0b86) (w 0x240c49085ef11f6 0x1e7c3ca87970e82 0x2c669580b081cb 0x38a2083c4f30cf5)))) (q (q (q (w 0x18c0328a830b82 0x92e50987e480cb 0x934128814907bd 0x92e2fa824b1d02) (w 0x323a146c01316d9 0x7c440043958572 0x4a6094839f83fa 0x13fe45381f11059)) (q (w 0x170e45681f11065 0x62c2fac1f10e6d 0x21222fcc12908ee 0x7c444745f58bea) (w 0x1a7622884448cf7 0x23c23b4c64f0c29 0x22823ccc8a1156a 0x2c43cc877b051a))) (q (q (w 0x63c0c8877a851b 0x21dc3b885288f33 0x2d423d2c065031a 0x20e43d2877b072a) (w 0x2284058828d0f32 0x24e43bd428d8162 0x206c3ee88391b96 0x7740fe820503e2)) (q (w 0x15c05888b3051a 0x10a42838dc48163 0x8cc0b7428d89f2 0xa361468cac8467) (w 0x10b2186c3af0619 0x99c17a439590b6 0x2db227cc649063a 0x11c232477b98a2))))) (q (q (q (q (w 0x8d403d46078c0e 0x8d60318e1080f7 0x2c2251c4a308e5 0x80c3dd47a58c5e) (w 0x7f43624831840a 0x17e2362c4770322 0x20922fcc129031a 0x7ec3e5467b8cf6)) (q (w 0x1f8243bc37b1016 0x178247dc8350e1a 0x178617c82fb0536 0x41a0e3c005038d) (w 0x18425741078d12 0x24ee1a88d9291ff 0xf7a286c50d02dd 0x9147408399025e))) (q (q (w 0x2506128824d0482 0x271e4b383071371 0x283621084151299 0x2d3c07e82471981) (w 0xc445cd443f887e 0x26b4238843e9427 0x275a21fc64d129e 0x98c4ba415d82ba)) (q (w 0x2a0e0fc87ba94eb 0x1ef255ac1411721 0x239a562c1f503fe 0x28da53ac88914ea) (w 0x2a0c3ef4a378276 0x2c960968a3c9507 0x3a0a16cc2d900f9 0x29d44394b2d84b6)))) (q (q (q (w 0x2d3e0ff801490e7 0x1f2444a8e7b1139 0x1f1c73d888896bb 0x84c2d94b719102) (w 0x26ae54989aa96e7 0x32a25bac4510a59 0x2e1620d84190026 0x2a525c5c54f0b65)) (q (w 0xdc408a4b918322 0x30a5c9c16f02ea 0x2b145414b9f8c62 0x1fac0fa88089507) (w 0x2ef6363887a9747 0x2f1601680290a69 0x2f560f681e30f79 0x11243fa8d35105d))) (q (q (w 0x13fe27f88cc8893 0x22a45ebc1e90fe9 0x229c10287d097b7 0x77c4134be3919a) (w 0x1f7a5f3c80b0fda 0x5046534be983d2 0x2fce0f488a497e3 0x24225fbc22d0811)) (q (w 0x1682484ce51023a 0x290e25d808d1486 0x20c43fa81ff0fa5 0x2941a882429063) (w 0x12ec4d48b5897ff 0x212e244884a9803 0x3046244848f1675 0x212e2418c051095)))))) (q (q (q (q (q (w 0x44260bc4df0b6d 0x4747264c199a56 0x2a746ac4c1d83d6 0x2f145a043cf879e) (w 0x2d060f18be8953b 0x10025f4c2bf0c4d 0x17bc73d4401879a 0x26542288bd29847)) (q (w 0x137c11485b6984f 0x30be21e896c8453 0x22a440981e3105d 0x3ec33e41298252) (w 0x35b435b4c379952 0x23246fe83990ce2 0x60409b8e3904ea 0x6f2628c58d00a2))) (q (q (w 0xc8c5e84c599382 0x42c6164bd18d82 0x31863188d5c985b 0x16fc2478be10b15) (w 0x190c1ca4c679792 0x300e2138c0298df 0x20d2337c66f0f21 0x2fd23c8c82d0972)) (q (w 0x359c59d4bf5828a 0x1a2c6fe4c738c62 0x190c337842c98f7 0x161c2c4866f8c62) (w 0x2f463188bd0992b 0xf5436186131d3d 0x22a264dc143178e 0x33d24b9c83112e6)))) (q (q (q (w 0x2a6a36dc9670db6 0x300c6338bb7976e 0x52651c58d0d06 0x6940b74ca783c2) (w 0x4c45e981d508ae 0x2ecc2c4820b07b6 0x14d4017827a834b 0x192c2df843b17de)) (q (w 0x305e1168c16995f 0x31ea65bc11d18b1 0x30c35b832d064e 0xe4a63dc63118c2) (w 0xef40c08e390232 0x31ec5d94119826e 0x8847324c7b8b12 0x16fc56a88c89983))) (q (q (w 0xf245f58dfc9193 0x17262e488a695ab 0x2fae6018c671821 0x2faa608cc5707fd) (w 0x19e2662ca8b0b12 0x1a2c74f836b0c26 0xdae6ef86c307b6 0x1eea663c50f1991)) (q (w 0x7d40fc87e51722 0x15cc54a8ac49723 0x6e45c887df0ef2 0x1f840fa88008ae7) (w 0x7640518a82952b 0x32f42c685730282 0x2f9c5a08a948ae7 0x2acc5468c129507))))) (q (q (q (q (w 0x2a5625e8b9a951b 0x32da562c17f1771 0x324c4164b418752 0x98c3e34b919022) (w 0x1edc58b4be78fae 0x30ae5828c2a8f6f 0x32de13c81451565 0x2b04031818b0485)) (q (w 0x165410340639c22 0xb32665c189040f 0x9dc2f54cd38416 0xf9266bc6530886) (w 0x30ac4b8818b0486 0x32dc0314b05960a 0xac6158800c9857 0x1fec65bc11d14f5))) (q (q (w 0x334a67ac889106a 0x6246264d0d8b2a 0x39040dd8880989b 0x343e17e8b8c8377) (w 0x346e247848313d9 0x26d2558c3a51561 0x30ea68ec5090a1e 0x33a41734d258136)) (q (w 0x34d630f8e109a67 0x34ee28485131cd5 0x31340ed8a550485 0x98c4444d458312) (w 0x190c4254d4791ce 0x352e2c6862e9097 0xffc5ae82291745 0xc1c558873b0f2e)))) (q (q (q (w 0x98c6a5889d0bde 0x382c0888caf1136 0x163443c88a1074a 0x24140924d59911e) (w 0x5fc5dc82dd01ba 0x209459c8e55178a 0x326c1ea8147045e 0x13dc0ee815d0fd6)) (q (w 0x118c22d84551872 0x2b24355839b199a 0x35643418bcd13ae 0x26cc2c68879111e) (w 0x4962c288091882 0x258c2f78a4919d5 0x234450862f113a 0x34ac08888950f92))) (q (q (w 0x275c5648ad4845f 0x98c1178683178e 0x305c0888caf1136 0x26cc62081251a56) (w 0x1faa092c8790b1a 0x1d0471f422f983a 0xc2c187853b0a7e 0x35bc61289310eea)) (q (w 0x11d45f5889d0bde 0x226444a88430ae2 0x20240fe88a11122 0xb76633889b112e) (w 0x18c444e85ef157d 0x162c28986b70c5a 0x319c0fe889b05ba 0x225c44a85711012))))))) (q (q (q (q (q (q (w 0x21e444783a5024a 0x2ac43cb42dd9142 0x118e2f783070cbe 0x98c64a889d0972) (w 0x228444a8d2b0222 0x14fe599889b111e 0x2926391836707e5 0x225c16e853f10f1)) (q (w 0x2f44028453f824a 0x167c25d870f0f92 0xffc39f899d0b42 0x2b5644b8c6105fa) (w 0xd9c1bf8b2d0e45 0xc2c18783f306be 0x1cc449083ff07f6 0x35bc3ba876d0e82))) (q (q (w 0x20940f88ad5113a 0x2ecc29f86c10b2a 0x223c1d282dd033a 0x226444a88430ae2) (w 0x49444b88a110f2 0xbf4727896285bb 0x1b7c74d8b14861f 0x197c0fb879f0fd6)) (q (w 0x227425c830f184a 0x209448f8754861f 0x227425c85ef061e 0x162c0888beb04c6) (w 0x22542b88d1d1a56 0x202460188971142 0x183a187cc671136 0x319c60186311ace)))) (q (q (q (w 0x49416e830f0d82 0x1b4c74a436790f2 0x25c170811f1206 0xd94612876b0122) (w 0x12e42f78d6f0eaa 0x5fc0f28367113a 0xc3c3608595104a 0x15c44048c671136)) (q (w 0x21e444888951086 0xb7409288971142 0x25e6c28cae8123 0xdac1e385550349) (w 0x6965d9820b1bbe 0x39346b7811718b9 0x5640d6430f8972 0x3644bb805d06cb))) (q (q (w 0x1c8417e840301c6 0x114616884500de 0x30bc18781ef0f92 0x30743f5821d0aaa) (w 0x17bc0d28825123e 0x12e404b889b04c6 0x34ac3378111113a 0x228443c88950ae2)) (q (w 0x161c2c48125112e 0x69616e80911766 0x1e040f7856d1801 0x444028822e86cf) (w 0x22741b387c91982 0x1b042ca8c7b104a 0x15c416e8091034a 0x49444b8879112a))))) (q (q (q (q (w 0x300c6638bb68123 0x2afc44e41a58d06 0x17b4301862d164e 0x275c3558e9f0796) (w 0x3a3c3b38ac91bfa 0x15c40d285891766 0x36245e38683112e 0x8be6638a9a834b)) (q (w 0xb7627386831806 0x3a941b5c3c90331 0x69416e8bb31592 0x49404886831b12) (w 0x270453d4091912a 0x137c10b85b6824b 0xb761888a94834b 0xf2604583111409))) (q (q (w 0x1cea1e5c7b70cf9 0x474568453f8de2 0x1bc63f9898f0c1f 0x28a24e0cd9712e1) (w 0x26404980ed0a76 0x25d41c185f10b3e 0x1ca4558899d05d2 0x1ce439d873f125e)) (q (w 0x24e1d2826307fe 0x16044e580970859 0x16fc6338be10b1a 0x16042c6866e8133) (w 0x2ac439d45f18afa 0x17bc4408e4112ce 0x2c342db4abf91a2 0x2afc55881dd0f2e)))) (q (q (q (w 0x31042f783071c82 0x136c44088d311a2 0x1e5e2c688a711ae 0x160e47385830fb1) (w 0x10cc15587130ea5 0xb9c164826108d6 0x1974174849d093e 0x9863eb84bd011a)) (q (w 0xba2219c5ef1561 0x98413184330e92 0x24bc4fa8a170b06 0xffc39c873b0e7a) (w 0x309c0d286c714ee 0x153422381110b1a 0x8a453b85828e27 0x47437d87fb0e3a))) (q (q (w 0x98c04d81251926 0x205c4738835074a 0x20ca3a9c11111de 0x10ca1adc81506b6) (w 0x1cec482835b04c6 0xd6e1d289670e72 0x20e4725809b0db9 0x1d4c183835b1036)) (q (w 0x1534088858d0e26 0x4443cb85811366 0x2642f8858d1a56 0x1b76046872086b7) (w 0x22bc3e58493097a 0x1d4e08e81248e27 0x69436387ed104e 0x98c2f787130452)))))) (q (q (q (q (q (w 0x22cc45789b31882 0x4443cb835b115a 0x2642f8858d1a56 0x315c54a87c686b7) (w 0x1f5e2c68c27034a 0x1ce45b882291821 0x324c37d8905142e 0xc1c3eb88230136)) (q (w 0x22244d98c410bde 0x2234403888710f6 0x4443cb858106b6 0x2642f8858d1a56) (w 0x774613857286b7 0x20040fc87be8faf 0x357c5ea87d71003 0x16344d98c410b6e))) (q (q (w 0x1f5e0ee857d0b02 0x357c43d82630e25 0x22bc62085ef0b6e 0x7743eb88ad1166) (w 0x15f4088879706b6 0x163469580990be2 0x2afc469435b8122 0x17322f8c8d709b6)) (q (w 0x167c24b83ef0a76 0x125e39d876d07f6 0x11140138bc51599 0x1b4434f44458a6a) (w 0x45c07684450a72 0x248436c8a750706 0x124c18182ff092e 0xe94131809305fa)))) (q (q (q (w 0x230440b88e711b6 0x15c447788e110aa 0x2ac2049c5f108ea 0x2364487873b04c6) (w 0xbfe1d28f0112ce 0x20e2181c13115f5 0x2043a483030a52 0x1b1c3ba86df05d2)) (q (w 0x237c7258f011ade 0x15c4049830705fe 0x3be2049c5f11806 0x221c44484458bde) (w 0x24c44684979106 0x162c0888beb0be2 0x2642b88d1d1a56 0x1852049c35b1806))) (q (q (w 0x27b427684730646 0x2e42276c6311676 0xbd404082fd123a 0x25d2294c2b912b6) (w 0x17bc294825b0f0a 0x16ec19f84ed11a6 0x346c2c5885f020e 0x234441686f100a2)) (q (w 0x235c40884db1102 0x16543608c03119a 0x13b66018c7289b7 0x14ca294cd0f07fd) (w 0x96c08b895b1006 0x1ce439489750702 0x14a615c83a50a52 0x3b0c17b831b1dad))))) (q (q (q (q (w 0x1d5460080810fba 0x20e446f84b902fe 0xd2c294881b11de 0x1424083850f067e) (w 0x15c415c8d1b0b16 0x14a62ca86c11806 0x20d448b860f0ff5 0x237a2e6c81711b6)) (q (w 0x1b1c2e682ff1e02 0x15c4294811100a2 0xbf463145298b2a 0x1d5461280810136) (w 0x222441184b90bde 0x22344038883110e 0x165426d84ed0a52 0x2442b880930d82))) (q (q (w 0x2332049c35b0132 0x7f446d44db8b92 0x34c40ea4529902e 0x1fd43e9813119c2) (w 0x77440981f503f2 0x98c40345c98b2a 0xc0c2f780810e42 0x12e440d88150fbe)) (q (w 0x17240fe820306f6 0x44426d8529060e 0x4a42ca8d2b0c5e 0x24e1ad80990126) (w 0x8fc47a87430f19 0x240c50b85cf161e 0x30943b5876f0602 0x98c45785ef1ade)))) (q (q (q (w 0x162c088847517d6 0x300c2b88d1d1a56 0x22a445988ad114e 0x26c52b88648603) (w 0x30943aa82fd0102 0x209c45785ef0972 0xc04360859509da 0x22b440588a70ae2)) (q (w 0x752180c8a91166 0x1f2c0988ce108ee 0x7dc0fd85950fda 0x22a418081dd0252) (w 0x244049880b10f6 0x3092049c35b0132 0x2e946a243018bde 0x2df43618b1319aa))) (q (q (w 0xd6e0c483e907ce 0xcfc11f8c9f14e9 0x63436983eb0efa 0x1ddc217804d057a) (w 0x13dc2aa8c2f0a6a 0x48408f8a890ff6 0x98c0928117023a 0x215446088e7106a)) (q (w 0x4862b883a505fe 0xc1c6b7809b13c1 0x23bc46f8e4b1072 0xdec090849686f7) (w 0x44404b85f106b6 0x16242b8866f1a56 0x2445d985850b0e 0x7c441c41218126)))))))) (q (q (q (q (q (q (w 0x7c4411447791be 0x10cc4c544979106 0x20bc13183070136 0x118a219c8d911b6) (w 0x170c3c8883504c6 0x44404b843303e2 0x11dc24b866f1a56 0x4840ee82cd09fe)) (q (w 0x2442c385891766 0x1fb204bc0930b0a 0x33dc60e830f0aaa 0x19bc1ad88af104e) (w 0x229c2c385890ae2 0x4445d985851152 0x25c43d80911a56 0x2df442441218126))) (q (q (w 0x15546178045185a 0x7741668c911042 0x25c4548bb30242 0x24c2c280910b12) (w 0x1dd437f8cf4812f 0xc3e13187528243 0xd6e3ab8bd7105d 0x24144ce81bf1c41)) (q (w 0x155460887390e7e 0xbec23280810a72 0xa7c14e84eb1922 0xd2c40f831b0526) (w 0x10f431882fd02f2 0x27b45c683e907ca 0x1a4a231c2b9160a 0x16fc4958bf90c02)))) (q (q (q (w 0xbf44de44db8876 0x20b43f98c61023a 0x13b644085f11c82 0x1ce4197892f1a65) (w 0x1a2c1548c110d26 0x318435b862705fa 0xe8227fc6c10c62 0xdec21982ff0242)) (q (w 0x220c78088888243 0x315c27684ff0242 0x44402884db06b6 0x2df41ce847308c6) (w 0x1b042c285890ae2 0x24404b8bb30b2a 0xd9c3e541218126 0xf941a5881f0636))) (q (q (w 0x1d4a17fc2b9171a 0x98c5de87ed1042 0x22b417f811100a2 0x209c5be839d09b6) (w 0x484453887b1152 0x25c36085951766 0x24404985850ae2 0x25e23c88cc8127)) (q (w 0x4862038c8313a5 0x309c17fcaa507b5 0x2d021adc4270432 0x390441687f302fe) (w 0xdee46b88111102 0x10ce08e83a90249 0x118e30f8613127d 0x98c2f78dd70e41))))) (q (q (q (q (w 0x20e441988350efe 0x2b74352837e88f3 0x160c131826086ff 0xe6c20282fd05d2) (w 0x285c38e875b06fe 0x6fc37c86fb0db2 0x339c3e3426188f2 0x10bc13088231112)) (q (w 0x292c19f81470a6a 0x13dc66a861902f2 0x15bc1bd83cb07b6 0x1b0c2318bf90c5e) (w 0x986695811119d2 0x1d8c1598e050c51 0x8ac5678409066e 0x111c60b835b04c2))) (q (q (w 0x34ac04c89b31882 0x24c36184630c5e 0x16943e842618122 0x220446888d30fe6) (w 0x1f4a1adc8cd11ae 0x236c3fa88f3130e 0xdee10a81dd11b2 0xdfe1d08d2f13f1)) (q (w 0x7741bf837b11bd 0x28843e3437b842a 0x1d243e987bb1a5e 0x10bc1ad837b011a) (w 0x26d466a81c50a6a 0xf6c2b381dd042a 0x2e0a1bdc62f1a56 0x18621bdc37b0422)))) (q (q (q (w 0x20ba1bfc4f70ce6 0x26742cf88131926 0x33a4173871f139a 0x101c17e832b03ba) (w 0x14e42b389d3080a 0x38ec1bd837f136a 0x19fc31482a90566 0x162c664848f0906)) (q (w 0x2fe41308be11806 0x264695811108c6 0x24c04886c30ae2 0x274c169855884c3) (w 0x8745738c2f0812 0x1a6c5048cb286f7 0x1be448289210ed6 0x1fc75a8a7b1c96))) (q (q (w 0x2a2429c867f022e 0x33a415487b70cee 0xfa41f38cd506b6 0xf6c0ee81a10442) (w 0x18bc231811117f2 0x2ecc1bd864b1a56 0x9842c485851a1a 0x24404985710d86)) (q (w 0xc4c18c8ed680ff 0xae41f28b8d0696 0x295478342618d82 0x18642b38a4b09ee) (w 0x3b5a1adc10707ce 0x3721bdc32b064a 0x189c02e848f09ca 0xfa4702819300b2)))))) (q (q (q (q (w 0x186c35b437f9806 0x123c31143cb8ce2 0x118e5f0858b0906 0xdec20282a106fd) (w 0x19c41e582310332 0xd6c1a5835307b6 0x16342318c030b2a 0x31cc13080510d82)) (q (w 0x2440498c030132 0x66603f85950b1a 0x2e341a58319103d 0x3a7a130c2b907ca) (w 0xf6c1adcbf90c36 0xdee1f28ec1080e 0x149c23282990069 0x30c35986770a36))) (q (q (w 0xfa427580c10796 0x10f402081a10442 0xd2c4b8881f07b6 0x16242ca858d06f6) (w 0x9845be8c7b1766 0x1fc3608199073a 0x98402880910126 0x1b042c68199073a)) (q (w 0x106049809100fe 0x332203fc29b16ad 0x37f437140939a3a 0x186c52583ea8333) (w 0x57464d8b39028e 0x333427b8eb91872 0x1aac565845508b6 0x2442a789b313ae)))) (q (q (q (w 0x1045e380990d06 0x574601809282bb 0x57602080990d06 0x3b5a130c58d1da1) (w 0x2eec5658a9b1696 0x300c13085090a1e 0x2640ae858d0b2a 0x26602086830122)) (q (w 0x1d9c4eb8acb06d5 0x1a0c04c86b7091e 0x34b46fe40998082 0x2b245e386390c36) (w 0x2ce45d986831d4a 0x10604880410132 0x2b047088bf518bd 0x24649d89b31882))) (q (q (w 0x92c04cc2351581 0x2e8c21780e482bb 0x694613853516ba 0x39644e85ef0286) (w 0x2d741ff82290e01 0x1bec4828a170e72 0x247c0f1817f037e 0xc1c2f780e5104a)) (w 0x2ccc44d862f113a 0x223c2c08c411366 0x34ac08888091142 0xe58082)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(15,108210888601076362436526152),(31,65289410570967669760229511),(32,1094496219311915190),(35,7822338328240803946633),(40,123160269013145),(42,1004403328727646255),(43,136354341593271),(49,8965991420967171367046),(50,8486344547653771288715),(51,8781713152855103619244),(52,614090803521065521110080823344),(54,136903694672053),(56,6383294111765882896523),(61,37222846517228018622968136861435986064),(63,9187573055373639557289),(65,1012654900665982928595003252751),(72,601707171703537793944975270071),(73,4949477463417116106566324505297052),(75,5030631862445970944682165109637176),(76,133603213631627),(80,999913480378261643),(86,932325396946477102),(88,74962256289212361784475745),(96,927837191354318991),(97,1071986468854546636),(103,114910240563337),(114,41210997052006200631729502442929733788),(119,2435204432949642608646),(126,8191327255111224582282),(127,106115153797167),(129,616566985905080863730773270711),(131,16309199026),(136,1425454),(140,1094480824605466777),(141,74962330053670658284716189),(144,869297543158374545),(145,869295344000442415),(146,195611453197918226425913270294),(148,1008911880251736097),(153,1085490119702847633),(156,7158160953350030549130),(159,41210611520316187947307356373102362654),(165,8264843959342521901081),(166,106114483216529),(167,589317796196756981681864695980),(174,5030639288272744077534425192218758),(179,1017936125158047882),(189,1121528813870317752),(190,8929246549407895470222),(192,133602945179801),(202,102265185861787),(203,1013426478418354370),(204,1121529909959033000),(207,8264983604474263158880),(210,8302034751047320461457),(221,422000318004268870413859115859993249964059),(227,1089993165681844359),(230,85222285762590),(259,87421711761561),(276,8302034751047320412305),(279,616567892894588975734435938460),(281,37222765357868766613652257921465188488),(286,8154420235271450837128),(287,2900067),(288,873790146729820294),(289,873792345753075846),(290,873796743799586950),(291,124804368777350),(294,873791246241448070),(295,873793445264703622),(296,873797843311214726),(300,107214464712872),(302,8929264569304701395113),(303,136902151168176),(306,411078048925814595148352666896638757109794),(308,8781442908838773792903),(317,71939609680754869359984774),(318,1035927981531660455),(319,477896845173195353846318374943),(320,1035927981128999046),(321,1035927981531652230),(325,8965982411567752462400),(326,73148498588871348504903814),(341,163830185680906),(344,842272097640358027),(351,837765199746654346),(352,16624574905800796888285198),(355,8486331036855090684078),(358,8191228169869826711709),(364,918831641232777354),(366,34155991682700714220716049),(368,130845172359183),(369,133603213631515),(375,100067437764751),(377,1076466425558990991),(383,614090802155988457352766619792),(384,299615645461932318730632953888),(385,999886538719502478),(390,11806461178465904492561),(391,255039526444008785631066185753),(408,824246703410528401),(412,1080969475564880016),(413,136903694032953),(416,168228769128466),(426,837769598330101906),(427,1008893188419747873),(428,134156727894211),(429,1094477526204850347),(434,55918722822430000548077708),(435,436899746691670033),(438,116560246309013),(455,8302034746649207128224),(458,614091106047866521319976272066),(463,711654509541597217),(464,871584749913088801011032358944),(467,932347937874485393),(473,7158165463548002771082),(484,279798327561762279809043578897),(487,1121515067424448672),(489,1040455773703315625),(492,1116998273120780440),(493,9150454355355659141272),(494,11806208971939372072977),(505,30225396227354094496661532),(508,126456924520550),(512,869290946692645017),(526,16175014089),(527,16174825648),(536,999913480378753222),(537,299605367821352953635194265625),(539,1121523315976560841),(543,8523395679932305236162),(546,2454451367624149555041346299224096),(548,1008893188151312417),(561,8966189600794004398236),(567,1855518784363036704),(569,113263389532298),(571,9150593953745940783137),(575,4021809089018348453932),(585,1080969473349263407),(587,8264961087019841667105),(588,72846082666534653650010265),(593,941364485930737802),(594,8818557095910674391200),(597,1085484072456282306),(600,4868367632043137990955483775762574),(602,133055873933342),(603,1004415978682286248),(608,106114214731921),(611,8302012229201295851673),(612,132505044336841),(613,954878033860771985),(615,1121528814205788361),(627,16712081601),(629,1080987069898670224),(631,96718234826095207838384153),(632,554664238849610735929219137632),(634,122060086124691),(636,1085468127255675049),(645,9150688575524449976470),(646,65289853522512868277403784),(651,810742502202245148),(652,133604958249113),(655,614090803521065521110080823352),(660,8855446047466539458593),(671,2629913),(674,5866771764703841624203),(681,136905439699145),(685,8302034751597546324128),(686,1121515617918664857),(690,121510599205058),(695,711654513233231905),(697,557129540864162369318439886881),(700,6491118844266153468700924303376398),(701,10588867991458904539150),(703,75263934301253165546471581),(717,12550774938),(718,1080962878159519856),(723,8264843986837359870045),(734,1071970520835145863),(736,16242229475),(737,8486367051903113371681),(744,13208413754460270542886),(745,1612398074918617126),(746,10552627568143575941167),(748,9003105606937009897652),(749,56524071293059089365827752),(752,71937986182618902122774670),(756,869295894763380881),(762,58034269170230913495998497),(764,58035339135439730027274273),(766,1121527164602958025),(771,40047374898444427758836872034806734993),(772,1396214294466838550),(773,74961665957367710313808022),(774,1094477526070403222),(776,74962256325246109491724454),(780,842270997457633426),(791,1974494),(794,864774697848676383),(799,124259780747437),(808,1040450825162973326),(813,13577348635934797389872),(816,16175087786),(817,13577312604387119849489),(822,1008905284121591904),(829,864793393640513569),(832,11437823592292419944470),(835,1121529912375124149),(838,15052993570294320398402),(842,73451062121189985247223982),(844,1020099166546597742856454406176),(846,1035942827086372998),(852,131957033476281),(854,9187573050975391776947),(866,58035339139943329654644769),(867,1116998270905163831),(868,7158165463547197448330),(869,842273747444818089),(870,14647012050793696149510),(871,14315123789751604543522),(874,74962366942655206277709971),(875,601710798517813549942376390790),(876,3449143),(877,34231515393912578560979619022712987680),(878,279805883901640785041268457489),(879,3547439),(880,98967926169768),(882,3481873),(883,3514641),(884,3547409),(885,3318037),(886,128105185681579),(889,3514649),(890,3547417),(891,130307363135666),(894,14315123807345938333762),(895,3547423),(897,1004405532986228875),(898,32946918275615548856664098),(899,3187043),(900,3187015),(901,783706608773414958),(902,299615645461891771488432029721),(903,1116994972370608217),(904,3186987),(905,594269252609454745176567570470),(908,1094507215367856330),(910,3481903),(912,34155991687194967395319822),(913,113648177709826069249294392),(915,11806208971389213605905),(916,3383607),(917,136355684163757),(918,132506990543024),(920,3547447),(921,1932097572630560800),(922,106115221545129),(923,711649014735487006),(928,3547457),(930,1085491220019953824),(931,2941263),(933,16174940336),(934,1085484072456175761),(935,55616491349509745386070151),(936,14942313105852063088706),(937,195611453197918226425913270297),(938,436893146400661518),(939,711652310518341665),(941,3481935),(942,3514703),(944,999905230819901593),(945,8855504605810728960144),(946,8929224049554183823561),(947,136903761952962),(948,96768768483467),(952,1818831),(953,133050705985670),(955,1080944184179867760),(956,702641815480746012),(957,7158178974346683564166),(960,3579082724901046706193),(961,133606502310101),(965,133055806841033),(967,819754099772031030),(968,8855364983771751915550),(969,136355885244595),(972,9150427321111833264248),(973,130857722667147),(976,1360184397399375886),(977,222109201236019),(978,9150621010532305518689),(979,3579064710499651502097),(980,9039999101134762950822),(981,1085491220154228896),(982,7464483870335431241857682461565031),(986,133606166216734),(987,67103352927907751042203800),(988,1945606171684102158),(992,8965959893569615552647),(993,7627097171416228316220263823319101),(994,1085495068646342861),(1002,8782877617357913024862267493269518),(1010,684627416971264024),(1024,5829873768003287654430),(1026,1802413),(1039,98968060395688),(1040,864778000075071521),(1048,1008889889078911009),(1053,75264487744095128357609640),(1054,106397794988021754976534542),(1056,819735405792378934),(1058,102264380407942),(1060,864771402066083904),(1061,132505983885485),(1063,927821796849270862),(1064,1008886590141939808),(1065,1035943925054292115),(1067,977397129965658290),(1069,74962293218733705947357384),(1073,16711909557),(1078,8302034738951753031837),(1079,130857454854339),(1080,1089973926376145066),(1081,6288141257870824840332470433357874),(1083,864776900026572833),(1109,106114684493969),(1115,828762948831117480),(1124,614091710584567798632417779887),(1147,864786795631353905),(1148,12322934001327489499206),(1149,39880044870635198900265773264640671774),(1150,8929300622291043270836),(1151,71939277558301698507194507),(1152,11142049619144025038865),(1153,3383655),(1154,3383583),(1155,1932173989024235552),(1156,19647258425742143007178777),(1157,132504104575136),(1158,711654512695975969),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,69518842983037269615321177),(1162,1445681871819456526),(1163,9150666047626010296409),(1164,999912930488230030),(1165,1589806406348177440),(1166,1292568830941724704),(1167,927843788423290895),(1168,3449209),(1169,299615645461891771489036132384),(1170,36574286156377732283760672),(1171,1697919189174255696),(1172,9150593986187708997784),(1173,133606233923782),(1174,119310703411353),(1175,3383599),(1176,614085966194104255948389810208),(1177,299615645461932312132019552281),(1178,36574286124865180886564896),(1179,13872496542763753201752),(1180,999886538987937931),(1182,1013431976244854934),(1184,614076899472173896322188918918),(1185,1121523315976691881),(1186,8302034751047253639328),(1187,824256599686439062),(1188,3088695),(1189,15973843139),(1190,74962256325246109491986630),(1191,1071975472530317447),(1192,119311240405195),(1193,102265050619931),(1194,3023183),(1195,133605830647955),(1196,28110477140893886669078542),(1197,102816082608270),(1198,11142297321521979711530),(1199,828762948898070675),(1200,12549709851),(1201,1080966174814380079),(1202,7121285486749557293206),(1203,11806425149669892284448),(1204,1080949679992873053),(1205,2482463),(1206,999911280751091847),(1207,129757540114602),(1208,8965991420966902775942),(1209,1008911879848984609),(1210,11437526296992653131814),(1211,122059818082454),(1212,711654513232846881),(1213,133056746307754),(1214,36574175493949131160223792),(1215,129754184671371),(1216,14508844018487257410519054),(1217,10551974489564368805902),(1218,534854176828936409132123234440),(1220,1013416029701980302),(1222,16175136976),(1223,9150512885652569923662),(1224,132507124908234),(1225,69520134534379144305860742),(1226,1013424278857834649),(1227,87971601784974),(1228,7416311780993062305928),(1229,106114483200145),(1230,3514721),(1231,2892097),(1232,10552375365456609140750),(1233,1085473625417785504),(1234,8892344075504450085024),(1235,24181431311148993462222862),(1236,1292586425543950368),(1237,1013423729303634080),(1238,127007553347786),(1239,1013431976714305689),(1240,1013423728632266905),(1241,123709890822338),(1242,69521425955102886645530818),(1243,120959232483488),(1244,1445681871819423758),(1245,1400655221998616608),(1246,19647073926779507122053142),(1247,1292563332980850710),(1248,4929214851785857893864218459160710),(1249,3023135),(1250,2547999),(1251,34154552733070276633559054),(1252,106114617548960),(1253,15503966383),(1254,3514655),(1255,9150593972441799458873),(1256,8191286716664982528139),(1257,869297544836251801),(1258,8191196629278802469009),(1259,136905506881720),(1260,1949921),(1261,869297544769192109),(1262,12550815883),(1263,124806851911818),(1264,1589797059895279630),(1265,55616380669045303061651592),(1266,7084265876919165763648),(1267,8191178609932020826246),(1268,122060286779415),(1269,14899765398),(1270,129755929600175),(1271,132504104665263),(1272,1089984369185792081),(1273,133606502359210),(1274,3383631),(1275,34155733468823776722681870),(1277,8781650092566125289614),(1278,2744607),(1279,106394327265865868990152736),(1280,1040432130981970062),(1281,130857387450534),(1282,19647110820264355939139598),(1283,121508115734677),(1285,14508844000472858901004302),(1286,9150666055327894225091),(1287,74962293218737005958398120),(1288,102816619602090),(1289,34155991687204313848086545),(1290,1085498366644265136),(1291,3481969),(1292,569510755641977873578182672534),(1293,1035929631336022183),(1294,122060287795350),(1295,128108608602279),(1297,65289669010057027776749704),(1298,102816753819802),(1299,1089984369185382415),(1300,2028448957264014187361744988487686),(1301,16616688737389691836617105506075492358),(1302,87421308977176),(1303,13872496542762679066649),(1304,279803768576604378913216659487),(1305,136905507012792),(1306,8117346603139205382289),(1307,1094496769738530963),(1308,133606166577322),(1309,13208332681418425950255),(1310,932333094467453063),(1311,932341341542989959),(1312,130857051578507),(1313,29319845682389375690997777),(1314,1035937327380496551),(1315,130857051480203),(1316,4192877697313248009864706784587014708876558364),(1317,86871888846983),(1318,13872496541113814548536),(1319,98967590600871),(1320,36574286156395326617550880),(1321,8781546492180361756807),(1322,12550594707),(1324,1802357),(1325,16376537308),(1326,7084261359569871495198),(1327,1117027414004408500),(1328,279794095952431733781381193750),(1329,8191300236812263563411),(1330,14765433011),(1331,67132504457827065467285634022837059613),(1332,1071952929991499918),(1333,73450729872625577185607848),(1334,1802349),(1335,8892402629994106716329),(1336,1117027414004564148),(1337,1085491220020134095),(1339,1080959577744744497),(1340,8892344075503443116185),(1341,10551893420373096783894),(1342,999917878425231510),(1343,123708951306390),(1344,3449191),(1345,864778000343957537),(1346,106115221364881),(1347,8781650093663489179783),(1349,132505715441858),(1350,601708380518649903841692467350),(1351,122059885191318),(1352,1103501219409232066),(1353,123709622419650),(1355,599232499111769452597506064552),(1356,1090003616613032137),(1358,549710667111534226756569497735),(1359,1121529912375042229),(1360,96218408665227),(1361,8486326530506415587462),(1363,1090003614935138505),(1364,7121280982050149761170),(1365,8302034747196278227089),(1366,1085491219483205826),(1367,8191075032088930558091),(1368,1042418959786412277015595376678),(1369,1094477526070509718),(1370,999887088877969543),(1371,1013431976714641568),(1372,12953518113),(1373,100616656593031),(1374,34156139337730741036646417),(1376,133603213631642),(1377,24181431311140196295327758),(1378,1288059732078338073),(1379,1013412731167121555),(1380,136905573867689),(1381,136905573990569),(1384,436897544447172630),(1385,1094498968359362743),(1386,337600155522755909577219331131931080720416),(1387,8302034753246612430993),(1388,75264524651099022461124785),(1389,1013423728632537241),(1390,16926990841650492131688462),(1391,67404772608979124358602918),(1392,72543851211628798608523421),(1393,1094477526137757862),(1394,9187564047074940551344),(1395,106115221397657),(1396,1013429226861772953),(1397,8302034738949739716753),(1398,134702725243050),(1399,29319698112917294823981070),(1400,9187573055923462873301),(1401,14508844018487257410519057),(1402,127007687565462),(1403,8781650092566124912779),(1404,130857052004557),(1406,1121529913046163639),(1407,869295894494970001),(1408,12550660235),(1409,1035925232752582790),(1411,133051444248710),(1412,34156139369260888915304480),(1413,16376365165),(1415,13577312604388730871887),(1416,34156139369260889183813712),(1417,8965991420966903046278),(1418,106113543643278),(1419,67103352927907749632868498),(1420,8781650092566125297799),(1421,12987052816778924392473),(1422,842272097908900008),(1423,111225344855148633803726895),(1424,1585386372356341792),(1425,130306356609218),(1426,932333094467477639),(1427,864793393237860385),(1428,1067476821644869837),(1429,35364769950886800243834932),(1431,842273747176341672),(1432,130304208887976),(1433,1892574),(1434,1121530463808970968),(1435,1121502422369616022),(1436,16712098028),(1438,136905507045596),(1439,12550750235),(1441,9187577558973266985127),(1442,569519520206555583657253429382),(1443,1022417731398590602),(1444,136905372663977),(1446,1121528814205984976),(1447,44131105699797613446176793),(1448,8486344547653704114310),(1449,7084346957107501006992),(1450,999887088878010507),(1451,9187573055373639614641),(1452,10551893412126692425745),(1453,1504311682318065678),(1455,101167352135815),(1456,1121530462130938039),(1457,1292595222710714416),(1458,1013431975707648145),(1459,106115154485408),(1460,16175128801),(1461,7121276478999942758446),(1462,7158178974345274146950),(1463,34155069322960336895287313),(1464,911196412064095052748571549750),(1465,8302034753247350349977),(1466,999917878626623689),(1467,1974479),(1468,1085495068646342850),(1469,53199119357155448965939336),(1470,12550643851),(1471,810742502202146832),(1472,8117508750867732578449),(1474,133603750527158),(1475,123709823844512),(1476,12952477745),(1477,1121520017173348512),(1478,8781523980229606236330),(1479,1693474414291255352),(1481,534854175943384603354314457224),(1482,123705729687694),(1483,1013431976714739872),(1484,1843407),(1485,34155991687204313848217632),(1486,1121523865061171383),(1487,1085498367248285900),(1488,123709823844560),(1489,837755302798958625),(1490,122059884716167),(1491,123709823778976),(1492,1071986468854669517),(1493,1949855),(1494,11843318655411108053024),(1495,1974492),(1496,118761349963929),(1497,121509458231453),(1498,8892380098803105546409),(1502,9150449851754151936057),(1503,132506655146185),(1504,134702725243034),(1505,9150688575523778945178),(1506,122060287369351),(1507,16712098018),(1508,8966180596343327277250),(1509,133606837903561),(1511,1085498367919333575),(1513,918843188655153305),(1514,702640711069343775),(1516,8191075032088930623630),(1517,8265006119719660691487),(1518,133606502359242),(1519,869296444452053046),(1520,16309305557),(1521,8265069192107898028065),(1522,999917877821104281),(1523,8486322008206566809616),(1524,71939794040102617791955082),(1525,5030639293410752728487730053922972),(1526,1121502422369714342),(1527,1071983720075436198),(1528,873796744672108682),(1529,878307482668359705),(1530,999917878022430855),(1531,123708011577489),(1532,133605830910133),(1533,1589832798117167152),(1534,1802445),(1535,4929105909737559610537468450955402),(1536,29319845682366284873023505),(1537,123160135016604),(1538,130855441146029),(1539,1288114707726852110),(1540,106115221397649),(1541,136902151168160),(1542,121510599155912),(1543,8781650092566125297679),(1544,96723215973969593341706272),(1545,73450729886136376067539078),(1546,8892402627796627038377),(1547,8302034751047320739985),(1548,1818670),(1549,1949903),(1551,74962256325246109492125894),(1552,1085488470704062658),(1553,111225640025575109828288529),(1554,34155991763780352463994912),(1556,1094493470600011923),(1557,8966158058001943421085),(1558,7969714102104837218440),(1559,999911280952418439),(1560,8302034746649475563680),(1561,123709286842562),(1562,123709622485186),(1563,8966135548799832473751),(1564,9187491980683265982624),(1565,16926990841650492131713038),(1566,16309256373),(1567,16309387445),(1568,123709890961602),(1569,34155991763778153507848224),(1570,8191178615430451503246),(1571,8191286701821508370577),(1572,207),(1573,7626800096939443895885715120914528),(1574,8191196629279070863495),(1575,30225064149931420949954570),(1576,74962367014717750802571417),(1577,6715331001493094449206),(1578,123708346933398),(1579,1116992773347090489),(1580,16926990787607296603275286),(1581,102816284008602),(1584,16174882992),(1586,102816283836555),(1587,73450766946278602568122524),(1588,14942159955973921529862),(1589,1013431425616593053),(1590,68010268680583500262817949),(1591,74962293182695013323702466),(1592,15839535317),(1593,1117025214175707330),(1594,12550791322),(1595,8781695141208057569449),(1596,1013412731167154318),(1597,601711705654972182874864230557),(1598,869291496448450713),(1599,869287647553724561),(1600,106115020095641),(1601,106114483224721),(1602,133603213394067),(1603,990879889489027212),(1604,14765400237),(1605,1049465169229701263),(1606,1040428282691272873),(1607,12550750355),(1608,1008911880251637793),(1609,1288047087694618638),(1611,1071971074416189575),(1612,1103514961828012178),(1614,8191228169869826711706),(1616,1117025214175502509),(1617,616567590035904236775317979292),(1618,66498483964537087903039633),(1619,44131105699797611298676765),(1620,8966135548799832473746),(1621,1121496924475826326),(1622,8486502188486216564870),(1624,4827693860812459306241722286162054),(1626,71939609680756518627426438),(1627,86441110935733452277014553),(1628,72542670417323005469524112),(1629,11142297321521979711502),(1630,102815075917971),(1631,5866749245605387747352),(1632,106114617417873),(1633,1040448075846967490),(1634,614091710621429776427463065794),(1637,102815008792729),(1638,128108004450454),(1639,1445686270402904102),(1640,122406174417886809864421391),(1641,8191228173170173534365),(1643,127008761045127),(1644,7158165463547197513866),(1645,8486511180284925698087),(1646,557140121215843507535409840285),(1647,14765629613),(1648,999886538719502471),(1649,136903762010316),(1650,130857051988138),(1652,927828394320977935),(1653,13577312602188029493265),(1654,716156463526002742),(1655,8191196629828961018006),(1656,130857051840685),(1657,12322934001327489499150),(1658,5801363412875189371982506428325920),(1659,7600923336362504347663),(1660,1089968428347293712),(1661,133052987965608),(1662,8929093425371431690386),(1663,58640023505268317957251218),(1664,102266662387880),(1665,8781460923787441963176),(1666,87971601793174),(1667,8781523980229606236333),(1668,133055739748507),(1669,810742502202261534),(1672,7084337941660231131200),(1673,1085464278964977830),(1674,36574286124867380446691360),(1675,7084391984856363483200),(1676,1094505566838505638),(1677,121509793718447),(1678,69521425977622534049824962),(1679,1071958427885191337),(1680,16175136944),(1681,1860043827621675046),(1682,195611453197931742172597706777),(1683,130857051742381),(1684,15168037037),(1685,1818799),(1686,102816753819818),(1687,1080977169931051089),(1688,1008893738108371040),(1690,1094506116325793975),(1691,36574175471427282584936465),(1692,123157785837661),(1693,1094496219781619895),(1694,100617260753031),(1695,999887088878067859),(1696,8302034744997255028884),(1697,73450730043775005798588550),(1699,8855473083357954695207),(1700,1017926778034184330),(1701,1974497),(1702,36890255539784608810526375036708798598),(1703,999901932352168075),(1704,869297544567840928),(1705,55617118610871343442477204),(1706,87971601793166),(1707,56523185741243413871771672),(1709,36574175493945280184918033),(1711,1013426478418247825),(1712,1071953480082710663),(1713,1004399485672153223),(1715,129756399468738),(1719,12987016787981905813536),(1720,133603213631661),(1722,55617266144289887205113992),(1723,8966135545502237212850),(1724,1121528814205984944),(1725,16712040629),(1726,136902151110825),(1727,72846082666534655126831298),(1729,75264524673627466696597649),(1730,133606166700233),(1732,16712098023),(1734,1080981022584717456),(1735,75263823598263028034232470),(1736,1103483076057931942),(1737,133605830836371),(1738,106115221545133),(1739,1071953480082833547),(1740,8929061902373466046630),(1741,941344690761965702),(1743,586850075887736166076705276042),(1745,15503441950),(1747,1071984816164249742),(1749,842266599411122314),(1750,136904298733721),(1751,896308694488260742),(1752,1657445616735354928),(1753,11806208971939774726173),(1754,8855364996965891448886),(1755,7121262966551994310710),(1756,7600878300365559554063),(1757,106115154485424),(1759,7121276479000077000876),(1760,828762948898119827),(1763,74962293209700666021634215),(1766,75264635363083714307678358),(1769,7084252339176946802713),(1770,7158160953349493571718),(1772,8191183131674529751187),(1773,8191075032089131860107),(1775,106115221414045),(1776,8265069165717538734161),(1777,828762948898177171),(1778,1117025763930808425),(1781,711654513434615946),(1782,16175055023),(1783,6715326496793754263686),(1785,101167352135833),(1786,16175038637),(1788,130304678707373),(1789,1013431426757443741),(1790,124806650757288),(1793,1089984369185923153),(1794,914333540103209116),(1795,13872496542763753201720),(1796,106665178693807),(1797,1843375),(1798,7121285486199533084817),(1799,101167352037511),(1800,133603213631658),(1801,106114684526737),(1802,102816686727315),(1803,1094477526137757831),(1804,6899911046515666509959),(1806,1094498966681591986),(1807,136355684122804),(1812,124258371362986),(1814,1040432681274720431),(1817,1121521114201645228),(1819,810742502202212376),(1820,824254950418882710),(1821,98967590625448),(1822,927840490828922958),(1824,8486430115490425069607),(1825,14899937475),(1828,4665414770292676692494976507306016),(1829,9150620988537844391975),(1830,279803768724178316658479456278),(1831,106114684543121),(1833,873792346222944394),(1836,1062956177238188213),(1837,8265069139324829949967),(1838,23878056036510077672480790),(1841,8855301948225745174700),(1843,71937986182620551457398954),(1845,1099011913835569335),(1846,136351187296376),(1847,8117382631936224346265),(1848,1071963376492871855),(1849,130855776919722),(1850,1013428677307007121),(1851,68010268680575800996765841),(1853,13577312602188029632529),(1854,106115020071065),(1855,1085473625216540847),(1856,7158165463545855164550),(1859,8302034753245873905809),(1860,16712098012),(1861,123708011618457),(1862,299615645461932311582263738393),(1863,16712097965),(1868,136902151151776),(1871,15839207605),(1877,11142189240628413808657),(1878,11806461178467179749408),(1879,53198639728292136364368008),(1881,8117409660680814100507),(1882,14206428078128464511811598),(1884,136905506840755),(1887,122406174417886809864495119),(1888,995398333932773533),(1889,8781492448434943303822),(1890,58639506973898111863349386),(1891,8781474434036165386382),(1893,136903694655641),(1899,6899893026069574566044),(1906,9187564045974891733137),(1909,23878683284360327426474001),(1910,792356585258722879859044245536),(1915,279807093454708262015361998880),(1917,134702188167317),(1919,1080949679992332315),(1920,279803768724178326555694850080),(1921,842272098311569576),(1922,102816418201768),(1926,30225396249871542810591260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c5f584451139 0x319c0fe889b1a3a 0x44407288971806 0x228444a85711a56) (w 0x24c2072c809111e 0x2c9c44e83b10bde 0x30bc29c8cc50fd6 0x2ccc3d2889b17ea)) (q (w 0x16242c28bb3112e 0x223c020857101ca 0xb8469140e59142 0x17bc3aa876b184a) (w 0x31cc44e84b91ade 0x300c63385bb1136 0x22542b8880908c6 0x20940f886c11142))) (q (q (w 0x3942c688970b2a 0x17b45844235911e 0x24ac316889d0e1e 0x10ec5e48bcb18a2) (w 0x163444b88950082 0x37cc33a85328497 0xe6c1d887eb026e 0x2b546628bcf0186)) (q (w 0x225402085710c62 0x20940f886c11142 0x9862c688970b2a 0xe6417c83511d89) (w 0x277c2dd85cf04b6 0x444316897f0186 0x285c17e8307161e 0x1dbc61287c91206)))) (q (q (q (w 0x35bc2f783670ed6 0x92c44d8261113a 0x7c411a85891766 0x16342ca8897104a) (w 0x228444780e50d82 0x3960208571112a 0x3940488d3513b1 0x5140ae40918082)) (q (w 0x57636a8567151a 0x37cc1e080071825 0x346c0ae81370302 0x2446018c670b16) (w 0x3946b88d3b069e 0x4fc41a40918082 0x33a424989811066 0xac29c80d91922))) (q (q (w 0x2acc5468e63004a 0x51470b82a90222 0x5e40c481a1034e 0x30ac56080631c22) (w 0x18bc04885851a56 0x9602080e51ae2 0x277c559826d1825 0x189c72c82bd1dae)) (q (w 0x162c24784831a36 0x35c469d846318ce 0x16542c686c10082 0x9b41ad83de8123) (w 0x51470b8ab30c1a 0x9404880631c22 0x2b7a012c04101ca 0xc846508dc71b7e))))) (q (q (q (q (w 0x96c56f40e58c62 0x197c2e7839b05fa 0x227425c85ef1266 0x319c2dd889b01ca) (w 0x240c360889508c6 0x167c3b78a170ed6 0x4643f581eb0e1e 0xfd445080550222)) (q (w 0x163444b8595104a 0x15c4020802500ae 0x1a45c4851e81cb 0x39463d88c91982) (w 0x225c02a81110232 0xfd402b86c10b1a 0x14ca034c041004a 0x2ccc34a40e58ace))) (q (q (w 0xd3c1f282b90d86 0x2d9c0a28a188233 0x2447608c2b00c6 0xf946b882b90232) (w 0x1040128069069e 0x209448f8a04804b 0x227408b8143060e 0xf143018ccd1746)) (q (w 0x26cc4eb86ab0736 0x18e44786831882 0x18c6018c670125 0x10469581110d06) (w 0x2a7c6804063804a 0x3a3c5d987671592 0x328a034c6830b12 0x94191874b0aca)))) (q (q (q (w 0x4cc7198a6a8123 0x44448f87550966 0x20243188ee50122 0x319c44b86c108c6) (w 0x10401280690b1a 0x1f241178595104a 0x20941cf817f1802 0x165444b8c0318ce)) (q (w 0x1a440480630b1a 0x1042b88895111e 0x275a031c0250d06 0x39ac6b88e3310ae) (w 0x1a63418afd069e 0x2d843b3848f1671 0x94341806900c6 0x252449b40258082))) (q (q (w 0x390c46189750a72 0x21a4360864304c6 0x2f744f6862307f2 0x2b4c4208417114a) (w 0xcfc004800f0026 0x106433b867f0cfa 0xf6a020c8cb0836 0x2b9a031c5510b5a)) (q (w 0x18c2c5856702c2 0x10942108e4313d6 0x1b0431140638846 0x1acc341804100c6) (w 0x224c5fc8ad30cee 0x9420d8419082e 0x1065ea8800804b 0x18e1cc8d3d1ba9)))))) (q (q (q (q (q (w 0xe34122802905f5 0x17840884069869a 0x24e20d83588123 0x2ab208cce4910f1) (w 0x98c16041338836 0x5763428aca827f 0x1aba0c0c02b0501 0x322c17b41a78b56)) (q (w 0x22c0e0422f9a26 0x92e12d8a0a846b 0x1dca130c9e9093d 0x7640ea810100ba) (w 0x14f42a0868c8503 0xb861b983d48583 0x7640a0813b0ee5 0xc8e2ca820b1bb6))) (q (q (w 0x1aba1a8c99f0b45 0x8c21acc3b91b22 0x27f4679435b9be6 0xdee5d683fe86d7) (w 0x9921bfc99d0b45 0xff41b183ad059e 0x9963a086df07fe 0x39e28180e71451)) (q (w 0xe764b3853f02a1 0x14c00e82891455 0x6fc17482e701d6 0xd8c37f86df0382) (w 0x14e3228ae4803b 0x14a075c68f1669 0x32b2029cb4d05b6 0xff21cfc00510a6)))) (q (q (q (w 0x763a083ff003a 0xf063a086df0af1 0x33840ea81850ee5 0x2743b943c58a8a) (w 0x1dc49643cb8146 0x8141e287da87d7 0x80c3fe81fd1032 0x4c40ee81f1106e)) (q (w 0x7c410188370ffa 0xfe609887fc878b 0x109649c87db0402 0x49e09681270ee5) (w 0xf1445883cb0645 0x49c3fe82010fb6 0xfe2096c13b084a 0x4b6096881903ee))) (q (q (w 0x3642f4832b19f5 0x4ee0ab8159021a 0x33ea0abc18d113d 0xcac0bb83f9878e) (w 0x3640db8565064a 0x1096463813b01b6 0xcac67d83c71509 0xfe2222c81900ea)) (q (w 0x115620183f9879a 0x8c2128075088a 0x3e40ab87730052 0x20643ed87fd1162) (w 0x4d4095877282af 0x6b2212c81900de 0x4ee40c84250276 0xcac67d810d0359))))) (q (q (q (q (w 0x17a2212c4550192 0x4ec212807506ca 0x1ff43ed881902ae 0x20dc0f581ef03ca) (w 0xf1445881dd025a 0x12244bb842c825b 0x6b428a816301c6 0xc9403a85e90366)) (q (w 0x2bfc67d413b918e 0xd961fc8157821a 0x100a212c1ad0276 0x10941b2816d01a6) (w 0x1f6c40c813b07f2 0x75441b81ef03ca 0x4b41e288b103ba 0x10c73e8cfa8277))) (q (q (w 0xfe40ab83f902da 0x1745e2877282af 0x58c085816501b2 0x5bc2b280e281b3) (w 0x58c0b5853082c7 0x17a406c81b71a12 0x231c0ab832500ea 0x7bc0f287db1032)) (q (w 0x4b41e288b103ba 0x62444f40d98276 0xf2c0c7889e82af 0x55c40c81fb0fb6) (w 0x4ec06c883703b2 0x76206cc12d03ba 0x7540c2813b8796 0x7dc41b87db1032)))) (q (q (q (w 0x3643fe81eb0402 0x31aa06cc1dd025a 0x6da096c5b3182e 0x60c07740d581aa) (w 0x2d94549812c82c7 0x36446e81dd118e 0x231c6fd85b4825b 0x5ae06c88dd03ba)) (q (w 0x61c0e681c70ee5 0x2a4c24681b3030a 0x36446e81dd0646 0x15943fe81e7106e) (w 0x4b43ed88c702d6 0x3642c288dc825b 0x6165ce805682d7 0x774096816b0b65))) (q (q (w 0x16da096c0d911ba 0x774463816b8ab6 0x2e5a0e3c0d911ba 0x231c0e38d5f0afa) (w 0x1f6c06c88dd03ba 0x1ff4096881903e6 0x16cc503816e825b 0x95c06781c78aa2)) (q (w 0x4b40ee81d504a6 0x73606c88dd1312 0x231c0e68995071d 0x4b406c88dd03ba) (w 0x31920e6c12d0262 0xfe420343238322 0x73609681dd039a 0x1f6c0f0811b1031))))))) (q (q (q (q (q (q (w 0xf1c0e68837064a 0x36446e81dd07f2 0x774204812d07a2 0x1f6a08dc1dd080e) (w 0x20642b081f90452 0x237446385851366 0x4b608d88b101b2 0x36446e88c71d0d)) (q (w 0x81c41b412d825a 0x1f6c0fc881903da 0x55c08d88b1025a 0x7b441b81f91032) (w 0x46c458812d0fb6 0x16cc0d28c6a825b 0x7d42c2881882af 0x46c458812d0ffa))) (q (q (w 0x1ae20e6c0d911ba 0x16d46af82078a22 0x1f6c40c8157039a 0x7a40ff81f5106e) (w 0x46c458812d0ffa 0x231c0ee80d911ba 0x2af431888ec8237 0xc1435d811b0c5a)) (q (w 0x82415c87db10ea 0x21b416683e911ba 0x231c66988b10312 0x193c15c8a68825b) (w 0x4b629c812c82af 0x227a0e6c4b906a1 0x121435d412d825a 0xd964638a9306a3)))) (q (q (q (w 0x191c43a870d11d9 0x194425788e90caa 0x20423985390236 0x23c44a8811b0382) (w 0x24b43fe842d08a6 0x2e3a1c7c8c7090a 0xe4a1e2c6f91242 0x1ae43c9850b06e6)) (q (w 0x47444584530a6e 0xec41e2838f022e 0x23c409688370a72 0x24b43fe8207085a) (w 0xe3e46386bb090a 0x54c00c804f01cd 0x1bd44c181bd02a2 0x34543d9847b0dfe))) (q (q (w 0xea408e869f126a 0x15c35c888b0cfe 0x111c3fe838f1162 0x1aec242842d125a) (w 0x231447188c711e2 0x81c29c811b10b2 0xd9446e812d106e 0xd941a8876686cb)) (q (w 0x18bc4764351918e 0x1d9c5e186b886cb 0xff21c7cbfd118e 0x1ce417483ff1e1a) (w 0x260437d89050e3a 0xf2e183809b037e 0x23b458c88d51832 0x231c2168a8b08b2))))) (q (q (q (q (w 0x5e408d885911c6 0x62c3b98bfd071e 0x6740968837071e 0x21d21a8c20706a2) (w 0x193c46a88ed0796 0x238c1a8864d0c86 0xe3c0bc811b10b2 0x674103812d106e)) (q (w 0x157c07f88dc825b 0x21d45768a5f11fa 0x10b4361864f0c2e 0x22c435d86b90c6e) (w 0x227c10388c7025a 0x81e5be889e825b 0x15dc2cf412d825a 0xec44b3873f133a))) (q (q (w 0x82410788190ffa 0xd46055811b03b2 0x14041b484bf1655 0x1a7c2d1859f0be6) (w 0x1cfc490899d0d42 0xec44b3839d0e76 0x75c0c8889e86d3 0xda43fe820f024e)) (q (w 0x23144718351022e 0xd4643a80ab0236 0x83c0978dd90275 0xe941d8888b0ffa) (w 0x1dd43a089670736 0xd4446a84b90b46 0x4ee43a88f10236 0xa040408b5b0a5d)))) (q (q (q (w 0x4c41078ce103b2 0x46c25c869913ea 0x311c46a4281860e 0x1ff4098820f0502) (w 0x23c409d85390a86 0xf2c41b413b90ea 0x2164471819d0312 0x15b44c0428182f2)) (q (w 0x119c08d897b0552 0x15b40df43518c5a 0xd4432e879f0dfe 0x30d21a8c49d0236) (w 0x2c7a1c7c547118e 0x168c3b78a171616 0x1443fe439d8972 0xe7406c83d18406))) (q (q (w 0xda21cec2df0b32 0x1c344748af5022e 0x14e446288e311e2 0xda6463876711ba) (w 0x197426184bf0ea1 0x1dbc3a08a1714ce 0x15dc316859f0eea 0x4b447888190d7a)) (q (w 0xda43fe80510aba 0x216446288e3118e 0xb7c28384fb0856 0xe7446a8599060e) (w 0x4b629c85110a1e 0x4b406c81f10969 0x144429c839d11aa 0x2a4c46e40d98a1e)))))) (q (q (q (q (q (w 0x36621588c701b2 0x143c06c8a5b11d9 0x2044fd40d98a22 0xda624084a2825b) (w 0x359a1cec3c11115 0x23b2201c74b18c2 0x231c17e8307083e 0x231c2708d66883f)) (q (w 0x15c458d88f0884b 0xca467d8baf1af6 0x18c4212874b065e 0x14e4463843e888b) (w 0x111e4638766887f 0x231c35d85651359 0x231c31b876688ab 0x111e223846d08aa))) (q (q (w 0x22c222ac3091201 0xb9c17e83071c26 0x193421a84af0102 0x1b7c22a87db09a2) (w 0xaa415c88750eea 0x12bc05387da88c7 0x118c2d084b3098a 0x10e408d864d11ba)) (q (w 0x62c3b9836508f3 0x231c5d985850ae2 0x2f0470f4365857a 0x121631884cf0d6e) (w 0x4743fe821b02dd 0x10fc47482631d6a 0xd2407a8cfb008e 0x46c46383e714aa)))) (q (q (q (w 0x222c3ed812d10ea 0x90c5b684b3098a 0x11e4590859f0b42 0xd9424288ed08c6) (w 0x161c2c482a90ae2 0x231c5d9858511ba 0xae415e82b30c9a 0xe5a096c5930236)) (q (w 0xae4133839100d2 0x1e6c23943658c9e 0x20142cd89ed1a36 0xd92231c6c10c72) (w 0x2cbc1338d1f0e06 0x11e615c86c1118e 0x27b42e084a71401 0xae431c863f08c6))) (q (q (w 0x2372231c89f08f2 0x83467743d187a2 0x27e04f8ec288f3 0x22a2242c9550939) (w 0x26c048405580aa 0x31ba048c6c10102 0x10ac26b87c50bf6 0x2ed45bc448d884e)) (q (w 0x128e2418472891f 0x129e00680071961 0x130e6478af70325 0x12ba267cd2d10e1) (w 0x191c3348bcf01a2 0x17dc322886e89a3 0x13b662b8bbc89b7 0x13ee2c282230b65))))) (q (q (q (q (w 0x13fe10b81a51289 0x14062c2820d0b65 0x2d32281c9a51289 0x16bc5534507955a) (w 0x3ac283450b9366 0xf74483873e8a0f 0x23345f1831710d6 0x141c6bc84b30fa2)) (q (w 0x38f431e80531b06 0x191443780eb114e 0x2cd43488b490bee 0x10b20bdc17b0736) (w 0x2d346fe863b086e 0x1a440bd84ab00a6 0x17dc322886f1692 0x359a029cb3501d6))) (q (q (w 0x30a075c6311296 0x23520bdc6230902 0x2ce42e04437978e 0x14c5bb8631086e) (w 0x4740f489bc80a7 0x1a4469686ae886f 0x141e2c884fe8903 0x2b7a287c1e91211)) (q (w 0x2e6a288c3c304ce 0xc4432e451f860e 0x14fe1dd87348a7b 0x365429f85db0809) (w 0xa2403587048a83 0x31432e836307e2 0x1e544b383fd05d2 0x27d43a086df0dd2)))) (q (q (q (w 0x1c12035c1f90ebe 0xb4616883ff06c6 0x126653c8c6b0931 0xf5a2a2c3cd15cd) (w 0x6fa1ebc6a706e6 0x42c0d74559923a 0x95412b83348abb 0xab41898b8c8abf)) (q (w 0x1aac17086b08af3 0x259c04d891485c3 0x60417a4583860e 0xac141418185ee) (w 0x10de18384368507 0x1422cdc2131361 0x13142d045a58b22 0x8a62b082288b57))) (q (q (w 0x133a2e4ce871366 0xb4e16982db1672 0x1f0a13bc277147d 0x1ada2e6c67f0c5a) (w 0x3a7c70f45db95da 0x126610f84988be3 0x199417e85ed1249 0x15945a445f38cd2)) (q (w 0x95431886bb1c3e 0x17de2e085fb131a 0xbbe2f382ef095d 0x179e0558597095d) (w 0x35da300c6311d3d 0x183649585bf08a2 0x221a307cb7110f5 0x1b82309c88d149a)))))))) (q (q (q (q (q (q (q (w 0x102420386158536 0x19162df81668c7f 0x9d464780650eed 0xae413988c30ef6) (w 0xa32328c39700cb 0xc55986550ca6 0xa3603287030016 0xa3417d805d0ef5)) (q (w 0x19415b80031186 0x2b7c2bc814e851b 0xd3467f80570d82 0x2cdc46180650686) (w 0x2cfc5ac414f80ca 0xbf41ff8739120a 0x2e4469839b05ea 0x1f6405a883503da))) (q (q (w 0xd0c03285e1014a 0xa341a687770ca2 0x193c15c814f115e 0x1b2a032c0650732) (w 0x34b20a7c59d0536 0x18c696428d856e 0xe2c461814f051a 0xf92031c0650712)) (q (w 0x1941c48063055a 0xbec02e806880c7 0xf941f4864f071a 0x1dda034c0651186) (w 0xadc364414f9c2a 0x1a403280631186 0x194139814e80cb 0x18e0348063056e)))) (q (q (q (w 0x19609e81450eed 0x1a645083a5111d 0x22c447883a512cd 0x18d4454414f9116) (w 0xade18382e4851b 0x399a1a6c3b50a81 0x1b046ca8313055a 0x14e5458052855b)) (q (w 0x10fc4748de5003d 0x1c243838593047e 0x238c462853b0dfa 0x12e446a84bf0896) (w 0x37200fc4b311e2 0x11e216804708b2 0xaee23882bb1c51 0x231c4d9850b0f55))) (q (q (w 0xe2e242865c8713 0x10fe193832d19f5 0x101c14d837319f5 0x2b84272444b8812) (w 0x1d2c14f898c88e3 0x12fe10f8ab6890b 0x18fa272c427185d 0xfa41058ddf144a)) (q (w 0x185c361450b8312 0x14ee44f818907d2 0x4e41e1826d072d 0x353209cc2431932) (w 0x2ecc09c80050aa6 0x38ec35d8a7118ea 0x8241f482b306de 0x227c0c483e70a76))))) (q (q (q (q (w 0x240098b068273 0x327409c86b68a83 0x227c0c4853b0a82 0x23544f8883c8273) (w 0x35bc00e87748a77 0x31ca2a0c09b060e 0x14467d8d7b1666 0x2a9c3a587fd0652)) (q (w 0x14ec2128445090a 0x107c00e875f0eea 0x238c462885905be 0x166446a809b118e) (w 0x5e44c044258c62 0xdbc17e82a907ce 0x17c470f84050bb6 0x109445886b709ce))) (q (q (w 0x235404d889f0c62 0x6fc2b68cf2884b 0x1dd43b586ff13ea 0x26c21288ed1ade) (w 0x8b43ed442591aa 0xaa415984550896 0x1f6a222c6b712f6 0xb9c22a82fd17ee)) (q (w 0x101c70684ce88ab 0x231c1168d5f01be 0x1f6c701866281bf 0x64c02c805d01be) (w 0xaa41f483e5191e 0x227c222862d08aa 0x285c46a809b0372 0x37e2be85850e3a)))) (q (q (q (w 0xfbc1628289189d 0xff41ff82e705d2 0x11ac06f88b1083e 0x26c471885908ce) (w 0x1ce437d871d11aa 0x37e2c28819120a 0x1c44155804d1b55 0xfbc16282890d9e)) (q (w 0x241439c83fd07fe 0x216444f8c9305d2 0x6e420f82a911c6 0x1dca144c81903c6) (w 0x12bc0508439191e 0x163446a8d5f0c9a 0x204044809b0fb6 0x26cc2be82a9113e))) (q (q (w 0x25ac14442c5918e 0x20640f182c51926 0x2a6433042898b0a 0x231c4d9857d16f2) (w 0x10e61c785b0858b 0x75c06d819105b1 0x85c63c846101c2 0x26c5138837034a)) (q (w 0x260216cc4270102 0x124c222c81902fe 0x2a9c2c2822b106e 0x46c2d885b7132a) (w 0xaa4463842715d2 0x227c15c8111144e 0xa3c16844558452 0x31406383ff0cba)))))) (q (q (q (q (q (w 0x11a437387390f2a 0x269c775871f125e 0x61447b88b105ce 0x12cc26e845b11da) (w 0x216446a8a2708aa 0x109c574811b11c6 0xaa411487db118e 0xa3e44f82b90222)) (q (w 0x107c40c817f15e5 0x166c458821f106e 0x4441478adb1362 0x231c44f82a90572) (w 0xa3e11487db0236 0x31432e846905a1 0x238c42c8e03134e 0x1c7c37387db1dd6))) (q (q (w 0xb9c49787950e72 0x1ac24e40c5944e 0x1f6c4718859144e 0x34ac43a42d19c06) (w 0x25ec23382d108d3 0x84c4c242d191aa 0x2d6412a8049106e 0x31d47388179067a)) (q (w 0x2ba4214889f0c9e 0x1263ed88c7084e 0x353c01b812702e9 0x289c2ea80c70426) (w 0xffc1cd80490222 0x1e7c3a086ff0dd2 0xb4431686390cba 0x2ba408d889f1162)))) (q (q (q (w 0x20643ed88c7084e 0x23b470188d50b0a 0x15c43840498452 0x49e44f8e8b1b5a) (w 0x17540bf80df1585 0x16dc7018219106e 0x206408d838f182e 0x231c4d988d505b2)) (q (w 0x37e1c488ed113e 0x8a60bf82891301 0x31449783ad08dd 0x13bc1ce428985ce) (w 0xfa43cf81c50e82 0xaa4168862d0cba 0x20dc10b8e030512 0xe3c20f85b70452))) (q (q (w 0xb6447680df1162 0x46c44f88d50712 0x37e46389b31032 0xb142428b530e95) (w 0x26c5cc88d4858b 0x206420f811b0452 0x8a61c785b10b0a 0x26543fe8b9901bd)) (q (w 0x16144d98229106e 0x22c4463838f0b62 0xec435888f08453 0x1e7c3a089670736) (w 0xaa4168862d0cba 0x235420f811b0512 0x1ce439342d1944e 0xb9c062888b125e))))) (q (q (q (q (w 0x1ff402482a9051e 0x1f6c46a8a2705a2 0x20646af819708b6 0x16142be89b30aca) (w 0x22c420f811b118e 0x12611484b311da 0x12fc37f82130ba9 0x2ba4216879f0b66)) (q (w 0x1aec31686370cba 0x107c46385c91b1a 0xfa2062c4b311da 0xb4415488190502) (w 0x116c26f8a270512 0x107c08d889f08b2 0x13a2140c8d50966 0x1d7c1a8428997fa))) (q (q (w 0x231442c809b003a 0x20da147c11b11c6 0x357c14780d909fe 0x3143fe82810512) (w 0x23b420f88c711aa 0x8a40248b990966 0x137407540499162 0x134416240c58c86)) (q (w 0x16c42db89b30712 0x12431880c5071e 0xbba024c2df118e 0x133c6f2864d0c36) (w 0x23c402b897d01be 0x16144d9853908a6 0x30e417e839b0d52 0x102420385b50b6e)))) (q (q (q (w 0x231c2e4822d0ffa 0x227c024862f11da 0x130c1f440c58c5a 0x20640bf89810552) (w 0x20dc326889f0236 0x1ff406f843881b3 0xaa441b812719a6 0x1b7c37f82e7037e)) (q (w 0x19741c5879f0ada 0x2e6446a8e03144e 0x18b406287db0612 0x18bc476811b118e) (w 0x49a062c89f0092 0x1dc406f87fd08aa 0x31435d85851366 0x17c2062c049118e))) (q (q (w 0x101c225818505a6 0x15942d7845b0812 0x231c35b86bb1ace 0x37e062889f0092) (w 0x16bc6af8cb90811 0x270c2ea41278afa 0x1f6c184865d044a 0x1ae4225822d0432)) (q (w 0x37c3168639024e 0x18bc47680c50966 0x11a446382df0092 0x231c73840498b1a) (w 0x37e44f80c58c9e 0x2064103836510e1 0x23b43ed84c50eaa 0x33ec68f831d0636))))))) (q (q (q (q (q (q (w 0x193c02488dd118e 0x37c644889f0572 0xbf41d2855881bf 0x39c4478888b02f2) (w 0x95c4318b2f07d2 0x193c46380df04aa 0x23740f8889f0572 0x26ec4ba40df8092)) (q (w 0x222c19f8185874a 0x218c59783e511e2 0x12446e81f104ae 0xae417b82fd02ae) (w 0x2044ad825b0c9e 0x21c2103c89f01be 0x81c2538d2702fa 0x231c06f808102ae))) (q (q (w 0x37e44f82b90c9e 0x2bc05a8c8f0499 0x227c15c88c702ae 0x5f64028cfa815f) (w 0x2bc0be8aed0d71 0x227c15c80df106e 0x37e5368ef6815f 0x15dc06f877111a9)) (q (w 0x165408d81391032 0x2bc088804911ba 0x37e44f82bd106e 0x37e06f8baf11d9) (w 0x235432684b50d85 0x285c6d8817d8972 0x107c02488dd0ede 0x2ebc47680af0222)))) (q (q (q (w 0x1240be88dc840f 0xfa20becbaf11da 0x5f42d042298312 0x20642bb81fd040e) (w 0x227c41b80df0452 0x23b206fc04911ba 0x5f631686310cba 0x12e4103cc4911a9)) (q (w 0x2374144c8ed0503 0x1aea147cbaf0092 0x44420f879f02fa 0x81a147c28f015e) (w 0x7c4147801d0136 0x2bc088841f01be 0x237447188c510b2 0x20c16040af8092))) (q (q (w 0x1ff43ed81bf037a 0x142c10e8221106e 0x15ac2ba85771032 0x1e744ce85a10b46) (w 0x238c462885902fa 0x77435d804911ba 0x22c440286b90896 0x2592041c89f015e)) (q (w 0x222c2c98057077e 0x5fc0de8ac5022e 0x89c40c88370ffa 0x1f6c46a8221042a) (w 0x237404184c50972 0x7745d788ed0092 0x22c440286b90896 0x1972041c89f015e))))) (q (q (q (q (w 0x20c37d8a170502 0x1aec316804911ba 0x1f6a041cbaf11da 0x15dc26288190442) (w 0x23c42a18d15126a 0xdcc3fe8cfb1afa 0xbf4202839b07f2 0x19fc22581dd0106)) (q (w 0x2ebc35c880511da 0x12446e80af1162 0x12cc3a582888107 0xbf4057c04911ba) (w 0x2c442f28de481bf 0x150c316861b11da 0xa544788e1f1a42 0x15c412a8d7d0546))) (q (q (w 0xacc1fc87fd01be 0x12446e80ff099e 0x44420f88b1080a 0x227c17e8083018a) (w 0x2b147278836840f 0x68418488190fb6 0x10143008a2511da 0x387a140c2fd0812)) (q (w 0x33ec6be82070c2e 0xacc1fc87fd0502 0x101407f888b099e 0x314088841f1162) (w 0x37c2d087750dfe 0x12446e889f05fa 0x5f206fc0830ae2 0x387c0bec76f142e)))) (q (q (q (w 0x23740578d7d0b42 0x37c04185710092 0x5f42d0420784aa 0x20c2b8804911ba) (w 0x4b4222417d81be 0x12b404080ab106e 0x12cc26287db0b26 0x23b477b88d502fa)) (q (w 0x18b4318861d0c2e 0x15c402488dd113e 0xaa408880df0106 0x120c60789808503) (w 0x300c2c5817f1ace 0x109409685931032 0x12446e88c7113e 0xaa408880df0ae2))) (q (q (w 0xa2604186b70a26 0x1ff43ba83a304c9 0x169477b8f011ade 0x17dc2e58b3311da) (w 0x235425186230b82 0x216414488371892 0x12446e88c711c6 0xaa408880df0ae2)) (q (w 0x20c140889f057a 0xfc423a870484cb 0xff440c858b07de 0x12e441b8bad0272) (w 0x23b446a84251dee 0x99436086430c9a 0x238c42c86b70a26 0x20c2b8804911ba)))))) (q (q (q (q (q (w 0x227c15e811101be 0x22c409cc281050a 0x81e44f80c5040e 0xec40a783b30ff9) (w 0x2374463837b175a 0x23c41fa80df0092 0xa2409d8836829f 0x1f6c46a864d0b26)) (q (w 0x23740a784c50972 0x227c15e81110092 0x100c476413b8502 0x1adc74f836f0276) (w 0x31446382811af6 0x227c15982071c76 0x2bc0be8e9e8277 0x38ec09d88b1080a))) (q (q (w 0x4ee44f82b3040e 0x240c4ce801f0b3d 0xfca00fc7390e7e 0x197432f82cf0522) (w 0xd8c0ce8c6111da 0xff41ff858b085a 0x1d0450b84830a26 0x1dd43b7897b0d6e)) (q (w 0x216405785a102fa 0x12446e88c711c6 0x4ec06f80830ae2 0x3ae63080ea815f) (w 0x22c420280ff099d 0x314088813b015e 0x2be02488dd113e 0x19342c98e050959)))) (q (q (q (w 0x1f6c46a821501a2 0x23b425984c50972 0x101c318817d0342 0x237443884cf0bb6) (w 0xfa405780830092 0x21d209dc89f1162 0x4ec07f8a1119fa 0x2bc02488dd191e)) (q (w 0x2cca09dc89f1162 0x257451388e90b26 0x16ac3ba86df05ce 0x38ec476832b0fb6) (w 0x37c0418571087e 0x222c15982a9015e 0x4ec15c811101fe 0x22c402488dd113e))) (q (q (w 0xea42a18d14829f 0x23c411381a18ffa 0x1adc6bd867f0896 0x222c15980830ae2) (w 0x4ec15c811101fe 0x22c402488dd113e 0x4b441b4207829e 0x12b404080ab01b2)) (q (w 0x12cc25c88d50b26 0x81c30e861702fa 0x12446e8657066e 0xacc05780df0106) (w 0x227c09d82b90222 0x68206cc14f04aa 0x101c41b867f0422 0x180414486b711e2))))) (q (q (q (q (w 0x23b4321863109ce 0x3fc445814f01b2 0x22c409d82b90222 0x15c402488dd113e) (w 0x2d7c44540d98106 0x17cc0c783a50486 0x1a443a683e711e2 0x19fc289837306de)) (q (w 0x4e435b83331c76 0xfd40578083118e 0xaf4318864301b2 0x190c1448837113e) (w 0x17dc6fe412d8c62 0x227c09686610bb6 0x290a096c631118e 0x30143ed805308ce))) (q (q (w 0x4b4194872b1096 0x12446e88c70c86 0xfd405780830ae2 0x1092029c11101b2) (w 0x8a441b812d9892 0x25ec28984830b16 0x227c15986390d6e 0x20c2b8804911ba)) (q (w 0x4b446e413b8222 0x44404185710092 0x21c40c88cd8825b 0x4e4096883707d2) (w 0x398c2af88c7113e 0x14c09d83350526 0x14e05780d907ea 0x7e39f801f0e65)))) (q (q (q (w 0xe9444584631a55 0x12446e801f07fe 0x36406f80830ae2 0x387a00fc05311e2) (w 0x7c47686310bb6 0x7e44f80530572 0xc7418b85db19f5 0x36644f82b90c62)) (q (w 0x170425182770ee5 0x193c4b789ed0f36 0x111c24040df8572 0x33ec4ad8d2d1686) (w 0x1f6c46a831b015a 0x1acc0be84c50972 0x36447680df0c72 0xae400f8c75191e))) (q (q (w 0x237444f805305be 0x7e05780830092 0x7dc41b850b1031 0x14445887fd03d6) (w 0x12446e889f07a2 0x33e2029c01f0236 0x21c2041c2030402 0x8a440c40ad9902)) (q (w 0x22c40f881fd106e 0x118c04187fd015a 0x46c02982b9018a 0x12446e801f03ba) (w 0x7a461d401f913e 0x14e2f78b9a8093 0x2602024c3a30091 0xf9c1f281790552))))))))) (q (q (q (q (q (q (q (q (w 0x2b603083688107 0x1ae2041c3070105 0x9c29a40af8b02 0x3665fd85a0818b) (w 0x35206fc11d14c1 0x26c25040d581ae 0x14d462a805081af 0x4b62c685c88237)) (q (w 0xc1404489b907b9 0x4ee3cf865e8273 0x20ba0a7c22701c5 0xd3c00f417d9612) (w 0x81e0f4828c8343 0x99641087f5105e 0x20d213bc52b0bd5 0x2b4440b417d82fa))) (q (q (w 0x26c419428191b6 0x34bc6f088da8513 0xa3e52083e8851b 0xa461a68267116d) (w 0x295442880ff0e15 0xe4c5af829113ba 0xefc5f6829193b6 0xa441c842c18342)) (q (w 0xab478142918342 0x2daa156c3bb076a 0xeec1da866d01fe 0x264c2ef853281ff) (w 0x159c08089571566 0x300c30c8deb1496 0x387c35d86891d82 0xef416b89dd0d6e)))) (q (q (q (w 0xed41f3863f0392 0x68415680ff07ca 0x189207fc2c10522 0xe4471682ed0b82) (w 0x1a2c74f8dbb06de 0x920e4c6b70d82 0x29c4148c6c11836 0x72635b86bb0392)) (q (w 0x16745bf8d5b1c6d 0xbf4190831f077a 0xab63608d03116e 0x362160c3b51c1d) (w 0x2a8405980d99a5e 0x77431682c11d02 0x378c6dd831f05fa 0x15c40e489ef16ce))) (q (q (w 0xb061da839114ca 0x20469789a90381 0x20d40328aa10166 0x36ec18f81dd0582) (w 0x2d9c1cb81cb022e 0xe44532857113de 0x2ce07f8893076a 0x1b0420d84170c55)) (q (w 0xddc3598d9e8583 0xe4c11880f901e2 0x3a041a28dc112be 0x16c0da835a81e3) (w 0xdd42e08e291482 0x72c36086b90d16 0x554118405b8726 0x16c35983770352))))) (q (q (q (q (w 0x36202dc3930396 0x29942e085710576 0xbf40ee805b068e 0xbb416080f104ea) (w 0xc7c059827313de 0xab45b383b51b76 0x22740e4862d0a7e 0x18b415683b513de)) (q (w 0x18e407f81c90a7e 0x3fc450405b8392 0x2ce088805b80b6 0x36602d83bf1b29) (w 0x225a078c9330fd5 0x225a06cc0ff01b2 0x373402d40f981fe 0x3e41c98e7f06de))) (q (q (w 0x16c07c4155876a 0x16c291806c80b7 0x14fc45b405b82aa 0x36416f80b3077e) (w 0x225a02dc05b01f2 0x165402d81110246 0x1fc6cc405b81fe 0x85c198407f8526)) (q (w 0x36625e849e8167 0x4443e386531d85 0x3e6040809b0116 0x48e02b854f1b1d) (w 0xd620aac2251815 0x2ccc16341a98a9e 0x36ec1a183b501fe 0xcc0188ab28393)))) (q (q (q (w 0xce01587c08063 0x90c123841915a5 0x8c67088a550397 0x255c32785dd1825) (w 0x1452a83991582 0x35c46fe4247869e 0xa54361861f1a5a 0xab61a783990726)) (q (w 0xe6414a8d71000d 0xd3c1c9867906e6 0xaec04c82408577 0x10641cc86c3048e) (w 0x9061a782ad15a6 0x91e1ef861f1c39 0x90404c81450461 0x90666789668463))) (q (q (w 0xe42156c09b0039 0x9b41e182bb8342 0xc445b18b588583 0x209c0f087ca858b) (w 0x28da020c0411016 0x1a0c33b42d18b2a 0x81e0a4820685a7 0xc0a16bc00516a1)) (q (w 0x16440d242d98b2a 0xbb63298c76834b 0x4e207ece4301f9 0x390c4da413983da) (w 0xc0e0028b4485df 0x15ca18bc1ef1801 0x1924117433583ba 0xcde12c84a6845f)))))) (q (q (q (q (q (w 0x2aaa19ec58d1861 0x10a430343438b1a 0xd1e1fa86da868b 0xb121a6c42908e1) (w 0x7c42a042c5897a 0xd662c8850086a3 0x31321adc6970f49 0x7b41e443638b2a)) (q (w 0xda63218b9e86cb 0x20ea1bac4230919 0x13841a243778772 0x4f609e839e868b) (w 0xb121a6c42b0699 0xf1c00342c583da 0xdac0e04389879a 0xe2e060803486d7))) (q (q (w 0x24d21c7ca5d1045 0xfca1cec4b914b2 0xffc1af82cb050e 0xb2e2b48316850f) (w 0xe0218bc4cb192d 0x241436c8739050e 0x143c0de8c590df2 0x24b40b74287823a)) (q (w 0x87431f435f80ee 0x8942d9439f9cfa 0x163402d8056875b 0x45c125405780ae) (w 0x1fa125c3930722 0x1fe12a8057077e 0xefc2ff8a3304b9 0xefc45b425580ae)))) (q (q (q (w 0x95403f425d80ae 0x365450f8a9680ff 0x275c14f8d9904ba 0x16342a786b100da) (w 0x15a036c057077e 0x97c02b42559816 0x9746ca8a968767 0xefc5ab807f06ee)) (q (w 0x292c581407f80ae 0x9743708d9507d2 0x2d0c14982190d22 0xecc03f82bb1816) (w 0x55602b8155077e 0x16b436185d70d61 0x8b43b186bb0b52 0xaec605829304ea))) (q (q (w 0x1b40aa8057077e 0x2cca036c05704be 0xecc036807f00b6 0x1b840d083e480ff) (w 0x3fc36182f10392 0xefc15d829300da 0x1b603f80570766 0x40a02dc05b0c5e)) (q (w 0xefc1638ad909b6 0x1b4190805b00ae 0x15c1c681a880ff 0x16c196832704ba) (w 0x48a07fc07f00da 0xdbc0d380ff0342 0xc9c196825d00fe 0x16c12a8057077e))))) (q (q (q (q (w 0x15e02b825f00da 0x1fd202dcb27112d 0x20ca036c9790296 0x20b40be85ef0f6a) (w 0x18b431888351072 0x3a2441c85430d76 0x1f844178979105e 0xa442c685950b26)) (q (w 0x3524523815680ff 0x19a4376866481ff 0x40e672863302f6 0x48e0ee81b11505) (w 0x52e360828f02cd 0x66c0ca8059036d 0x1fac1d888a082ab 0x5f610e89c882af))) (q (q (w 0x6560ee83db1041 0xbb414f8a031381 0x1b0436b41a784d6 0x7262a1839c8353) (w 0x12dc21680ff1969 0x164c3608cf10352 0x14ca0d4c34f17c2 0x10b4339843b183e)) (q (w 0x95614886c10d72 0x108420c841501c9 0x51c5f0858d0352 0x3962ca8353069e) (w 0x24c0d4c6a30a65 0x1b0420c841510de 0x6a60d4867684bb 0x6a428d86730d5d)))) (q (q (q (w 0x178c13d857907aa 0x9744a1881f0d82 0x16541a9834f028e 0x6a429282d28353) (w 0x12c11940e581ca 0x15e4158809f06da 0xb4c20c852712e2 0x250c2fe8557103e)) (q (w 0x1445f085950d82 0x341a04fc58d01ca 0x1b0400786bb05b6 0x207c2c680510522) (w 0x10546fa894c8353 0x207c0d489710842 0x27c07282910d82 0x1b040728051034e))) (q (q (w 0xa7c646409f8b1a 0x266c10340e585da 0x2b1453d88130892 0x69e41787f5023a) (w 0xe8c17e84051151 0x1c741be82e90736 0x69c37c86fb0db2 0x220c3fa809b023a)) (q (w 0x29ea0d3c82f119a 0x4740f5833f137e 0x5e403a81b48353 0x2b140de8ce91022) (w 0x182439789cd1306 0x16542c9811d0352 0x1b042f5825b0522 0xaa432241a983d6))))))) (q (q (q (q (q (q (w 0x81e37d871d05d6 0x324c0df8eb3100d 0x6a444080f9040e 0xd3c148859303d6) (w 0x3e636085eb04b6 0x11240d4cc0707d1 0x6fa119c07505aa 0x6d40db817903ba)) (q (w 0x324c3ef41b58466 0x26c10381b512f2 0xc14880f90fe6 0x69c1a98be10226) (w 0x17ac12d8271103e 0x14408886c10886 0xcfc1a7809f19ae 0x1ed42c985950b1a))) (q (q (w 0x37e435d409f8b2a 0x17ac14c8a4f01f3 0x27c33e85250bc6 0x293a04fc2910d82) (w 0x178c2f58299100a 0xa44360867d0a4a 0xad431c89f2834f 0x106413c83871d02)) (q (w 0xd542f5826f103e 0x27c0d3852509ee 0x283412a41b58d82 0x18f43208611071a) (w 0x1a0c35d82530d82 0x9dc1cb42078522 0x81c40f83d304de 0x19dc0d38be10d82)))) (q (q (q (w 0x1c3c4fb4207836a 0x77444b8895113a 0x121c04080bd01c6 0x5ec5ee8da708ce) (w 0x17ec152829f00ce 0x207c15281730f52 0x19e2f28683170a 0x19c12981030c21)) (q (w 0x2e145f7842d0d06 0xa8c66f881e80cf 0x17ac216852100ce 0x164c3608bef0bca) (w 0x2f84148858d0b2a 0x3d40058005170a 0x27c1038ca901f6 0x19e0da8677034e))) (q (q (w 0x19120b9cbbf1841 0x5ee129826b057e 0x5ec40f8cdf04a9 0x164c341806702e6) (w 0x2e1433b8be10522 0x81c65480fb0016 0x19e0d3809f036a 0x45204fc2af0301)) (q (w 0x227207dcefb1b26 0xb0471d41738972 0x13dc1a9867c82f7 0x44c07a8d928303) (w 0x14409b8e3881eb 0x6cc09441138b1a 0x149c61b413783ba 0x237c4878c4a834f))))) (q (q (q (q (w 0x11dc45941b591b6 0x8ce1c78838840f 0x23ba034c06910f1 0x95644488af074a) (w 0x9764198e071071 0x14e4387822702e1 0xd9c0f28a510f92 0x34e440485ef0972)) (q (w 0x3ec412889b113a 0x19fc44a81a717c2 0x16542c680670bb2 0x46408840fb8b26) (w 0x101422482fd0632 0x20145738c09096e 0x46407d88a08233 0xa442c685950b26))) (q (q (w 0x34a425b40fb80ce 0x22820d3c051079a 0x1fac44d825f9266 0xf6c0ee889d02e6) (w 0x225407d839b034e 0x3ee2c9858d00ce 0x2c3c0b385ef1cd9 0x1aec3e4862d0ed2)) (q (w 0x259c17e83110222 0x285c44d888f07fe 0x59e3d987af0e82 0x1a444e88950e46) (w 0x3ec33d85d90cfe 0x19c2ca82910b26 0xda207dc58d112e 0x59c35041038206)))) (q (q (q (w 0x223c0ab870f0bde 0x59e02b8895113a 0x226a0d3c3b11265 0x15c44b882102ce) (w 0x18e425b81131142 0x1b042c981030186 0x3ec5fe85950b1a 0x164c08180670522)) (q (w 0x3a22061cbc70d82 0x37c3ff40fb8522 0x37e44688ef1166 0x1420b3c2910d71) (w 0x164c061858d01fe 0x165430c426b8d82 0x22ba137c0c30302 0x22b445987ed1d1a))) (q (q (w 0xf12138c8a9114e 0x6fc13bc8ef122e 0x1fca13cc09b0b06 0x233c4268881050e) (w 0x9e6276827104f2 0x442143c19517b5 0x1ea147c27901fe 0x94c31d842d068a)) (q (w 0x1f840e48834854b 0xa3c416882f1072 0xa1c41741c989da 0x67415281c9032a) (w 0xaa41f381790d76 0xea469b419587ca 0x1f8441a87bf0393 0x20bc41988231072)))))) (q (q (q (q (q (w 0x244c4938e06850f 0x2dba147c9351222 0xa3c3ff87dd0596 0x245c49a42a5850e) (w 0x34bc04b82a511de 0xa4c14e838a812f 0x119459142a58632 0xa8469082af89d6)) (q (w 0x88415284050546 0x2774126819507b6 0x9ac07a826f0d76 0xa442c685950d82) (w 0x6042c9806717c2 0x149c20c80fb0186 0x6560b386730a4a 0x19cc0ca89471565))) (q (q (w 0x59e061852702ce 0x10b40cac48b0d75 0xa9615e814a84df 0xa944b8843d1645) (w 0x164c5f08415054b 0x220a158c0c30cfa 0xa1c674809715ba 0x45c0bc8deb0442)) (q (w 0x24461d42b583ba 0xe6c46688830fea 0x2b743aa8806857f 0x235c49987f28583) (w 0xb0404888d111a6 0x13ac5c0807f057e 0x18dc21684650966 0xa442c68595056a)))) (q (q (q (w 0x19c061859317c2 0x44408b862d0736 0x3ec1ec83db03ba 0x2409a8d610206) (w 0x19f419f85930d82 0x19dc0618ad30cfe 0x2b7215ac2b10a66 0x21044e980910bea)) (q (w 0x51c4288737109e 0x164c2c68595056a 0x2b4c33e833f0302 0x14cc08b839b0186) (w 0x1440a340918562 0x14cc04880030e06 0xa8c15086bb0562 0x16342ca829b052a))) (q (q (w 0x2b4c12981810522 0x236a048c0c302ce 0xa8e41788cd0b06 0x234c4448d250ff5) (w 0x9c41518347106a 0x52c15483e10246 0x17b435d862d0206 0xbe415384ed0222)) (q (w 0xa442c686c1080a 0x3ec33e833f0b26 0x2f8407a809100ce 0x51c0118029005e) (w 0x6040b38ad304d6 0xa02017c5950186 0xa8c1bd807f122e 0x119413884b301aa))))) (q (q (q (q (w 0xaa41f0842d0246 0x40c0a586370672 0x164c033858d0d82 0xbf45f080f50186) (w 0xa4435d85950222 0xaba048c0fb09da 0x1aec048832d0656 0x164c5f082910b1a)) (q (w 0x8c004852b022e 0x604569826b028e 0x19f4017829f0186 0x1b0407f859502ce) (w 0x3fa017c0c30b26 0x24606185930d82 0x30c2c98be10549 0x19f414886bb082a))) (q (q (w 0xbe0b3802f0a66 0x1ec04b89c71dfd 0x13b4138828719d2 0x9e42b58d1480f7) (w 0x20e204bc4ed01be 0x67404b883311f6 0xa8c03d80dd00fa 0xa9c138825b0506)) (q (w 0x94c1ec84ed0246 0x44402886bb0c5a 0x12e40dd81be80f7 0x25a436f86ff0e62) (w 0x1a7c49a8d150f66 0x1ffc08e813e812f 0xafc04b888d11d6 0x204060822100fe)))) (q (q (q (w 0x7741cd8295006a 0xaf403d83db080a 0x52c1548b1307c2 0x14e42c986c1142a) (w 0x19fc19f85210a46 0x19c0618ad30cee 0x146c33e81110522 0x108449480f50b2a)) (q (w 0x159c230845f084e 0x3ec5f0809100a2 0x9c203dc02f0b1a 0x13b409187391822) (w 0x304173832b125e 0x2c4c1f080350102 0x444028814b0552 0x1ec545829305fa))) (q (q (w 0x159c210842708c2 0x2b4c048805101ea 0x146c29185210cfa 0xa442c68595005e) (w 0x30c2c9806717c2 0x201440f402f81f6 0x19c07c84b680cf 0xa442c980c3005e)) (q (w 0x1654036807e805f 0xa4440240678b1a 0xbd2036c02f1bfa 0x3b1c4ef839917fe) (w 0xbc20d86c104ce 0x9a203dc06d0636 0x1aea048c31b0d82 0x1b0417a80978c36)))))))) (q (q (q (q (q (w 0x1b418d802f0522 0x227412f87ea8187 0x226c132889709da 0x37609589e281ab) (w 0x227444a84b901a9 0x174c29940d5912e 0x18dc540892d1136 0x4a44d086bb0df2)) (q (w 0xbda06fc12b01ba 0x37c04086bb0c36 0x20942dd841b01aa 0xa442c685930d82) (w 0x24412684f70b2a 0x348414b825b0836 0x30c14c82951466 0x1da403d802f0b7e))) (q (q (w 0x106c704806d0636 0x1ee036831b005e 0x8ba061c21b1859 0x1b04396866b0c36) (w 0x37e4968c2c81ab 0x20e207ac54902b9 0x14e413823300a6 0x2cf407a8ac91645)) (q (w 0xbc20d82910d06 0xc441bd40f580da 0x223c44b889d00d2 0x19c430d83e50f92) (w 0xa4407a86b90d76 0x16342ca8c91005e 0xa6c57140f980f6 0x1ab207dc2670d96)))) (q (q (q (w 0x38cc2888391053e 0x3fe13382530836 0x55c44d80f11139 0x225c07f888f1142) (w 0xa3407c811301f6 0xbc2df806d0b26 0x16342ca807b1922 0x2b7c30d8a6e81e3)) (q (w 0x106c360826709f2 0x294473640f9863a 0x1c6433f85330a72 0x1654648829114b6) (w 0xb42f688970b1a 0x188405e86671ac6 0x365c17c82b90c36 0x16542c986c11a26))) (q (q (w 0xa6469040bd8b1a 0x1b4078831d017a 0x3d4259807b005e 0x3c418e80f901aa) (w 0x1ee01785bf00da 0x220c3fa8cdb0ea5 0xa445d740bd919a 0x3c672d882e81ab)) (q (w 0x1fcc46b898f0e19 0x14a07cc8d111a6 0x20cc3c88835060e 0x3c407c809b00a7) (w 0x3ee13284ed04e2 0xf2a029c053105d 0x1d5411d856b0b8a 0x12e42c18f011736))))) (q (q (q (w 0x9dc67a40ff860e 0x14c05e80f901fe 0x3d4276827101f6 0xbc2df82910b26) (w 0x1ec02882650222 0x14e06a85950b1a 0x22741e282e3037d 0x1fec47789170762)) (q (w 0x26c07f40bd8136 0x92c1a7815681f7 0x2f418380fb0736 0xa442c980f90136) (w 0x163402a859504ca 0x3c41a78082817b 0x164c05e88db112e 0x144132802f0b7e))) (q (q (w 0x1634029805501aa 0x3d42ca807b0222 0x1f840d388388107 0x20bc4198791106a) (w 0x16fc2c980f50106 0x3540288265005e 0x4442c6805300aa 0x234a029c59500f6)) (w 0x2ac8350136 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,71946493676246668789299004826024402958),(15,242),(18,16309264590),(23,133605831205044),(24,1094484123408851079),(25,1094477526070321287),(31,65289410570967669760229511),(32,864778000343892001),(35,4401807832231444413006250855481484),(36,2398324455051618361358),(40,123160269013145),(41,133605629624500),(42,8855364983772758269967),(43,1581239),(45,1008911882130751521),(49,1080966727188471920),(50,1080964526017429616),(51,1094497315467755553),(52,1116998273187889209),(53,455997149047937053395895111328681188007950),(54,133605629526184),(56,6383294111765882896523),(63,1094497315467755550),(72,1004398935513636999),(73,16376553667),(75,15235514539),(76,133603213631627),(79,71939572589096243238903976),(80,999913480378261643),(86,14027415695),(87,16376406221),(88,74962256289212361784475745),(89,1013410532143808657),(96,927837191354318991),(97,7969700589106529181832),(98,999917874599501959),(103,114910240563337),(107,12322780866295170981919),(108,12322933991431280402446),(110,6789108968389117878408),(111,61662374857708949526962312),(114,1040455770481967273),(115,16617236399593237087901235419493253126),(117,132507124768944),(119,2435204432949642608646),(122,136905506939060),(124,41210936217151951820151936521968410656),(126,999917877820973194),(131,16309199026),(136,1425454),(140,2564890627888475844846837829080347573249884317),(141,972886382841372822),(144,869297543158374545),(146,195611453197918226425913270294),(147,594279229088738094409980428460),(148,1008911880251736097),(150,123708078497937),(153,1085492319867273425),(155,67707963330589666195898401),(156,2398328957002448101393),(157,1945617168411000880),(158,8486502186285650002067),(159,31131869222130632009891854),(166,106114483216529),(167,62871263855890825760309384),(170,66497782988262836763000978),(171,1116994972370346041),(177,2435204432949911183366),(181,1013431975909277856),(185,1080966171660525647),(189,75262532177551932897190023),(190,869290946961055897),(192,133605830910099),(194,36572404367797585294180384),(202,14765662413),(203,1013426478418354370),(204,1121529909959033000),(207,8264983604474263158880),(208,12550856883),(210,1013428676904345745),(211,299615645461932312132623532057),(212,10552379876752817905678),(218,7626800101776549316084055187292256),(227,557140119702958263322039992456),(228,36574175471427282517827601),(229,73449143448125039587704966),(230,11843318655411645177888),(259,9150593972440189042721),(276,102815747006621),(280,133605562474679),(281,9150449851754554531870),(282,10551893412126692392977),(286,8154420235271450837128),(287,2900067),(288,279794095989347741577211330592),(289,873792345753075846),(290,873796743799586950),(291,5030639292805109064914716025225368),(294,873791246241448070),(295,873793445264703622),(296,873797843311214726),(298,9150666030035837517881),(300,107214464712872),(302,931005871429635980159749652510),(304,100953497265011768407810062),(306,1008911880251703329),(308,8781442908838773792903),(311,990908480281444546),(312,41210936217157393979016444960349552672),(317,71939609680754869359984774),(318,1035927981531660455),(319,477896845173195353846318374943),(323,5030631862445970836599073125040158),(324,8486213898727913283599),(325,8965982411567752462400),(326,1080987069696835665),(327,2765605501616831640790767390939725244993568800),(328,16309280989),(341,163830185680906),(342,71946493708433412669367604883407241247),(347,11142342363015744405542),(349,102816686727334),(354,34156139256653302219358225),(358,8191228169869826711709),(360,133605159592083),(361,136905506963666),(363,1035930730914758803),(364,87421443252366),(366,34155991682700714220716049),(368,75264192533143952200892568),(375,8486502191785020342472),(377,1076466425558990991),(383,614090802155988457352766619792),(384,299615645461932318730632953888),(385,69521425806464304645660819),(390,11806461178465904492561),(391,255039526444008785631066185753),(395,8781605056019222896775),(401,102816283877515),(408,824246703410528401),(410,68008977151764571309482017),(411,8781460923237484789902),(412,1080969475564880016),(413,136903694032953),(414,1013424279059447968),(416,168228769128466),(417,1013424825862111377),(422,72543740504141109051113629),(424,18777373921610477701906416211834716191),(427,1008893188419747873),(428,123709554942109),(429,8486502173637977514081),(431,3935183651376979183115802397221000),(433,842260552029945991),(434,34155069282441684479819793),(436,132506319438028),(437,279803768244540444497489870862),(442,1117025213840203945),(447,1932097572362125344),(452,869296444452053127),(458,614091106047866521319976272066),(463,106114348982425),(464,871584749913088801011032358944),(467,932347937874485393),(470,8302034753247350628509),(480,1072111387911702669827462397966),(487,1121515067424448672),(491,9039881982802352586920),(492,1116998273120780440),(493,9150454355355659141272),(494,11806208971939372072977),(501,8006760712639586902157),(512,869290946692645017),(526,16175014089),(536,999913480378753222),(537,299605367821352953635194265625),(539,34154552728566677006180377),(548,1008893188151312417),(569,113263389532298),(572,8302034735101583270038),(575,4021809089018348453932),(576,1121515067021893802),(578,16174940329),(583,8892344070006086582441),(585,1080969473349263407),(587,8264961087019841667105),(588,8892344075502973329561),(593,121509860958346),(594,8818557095910674391200),(597,1085484072456282306),(600,4868367632043137990955483775762574),(608,106114214731921),(611,8302012229201295851673),(612,132505044336841),(613,954878033860771985),(626,122059280818311),(629,1080987069898670224),(630,1116998272919207993),(631,96718234826095207838384153),(632,554664238849610735929219137632),(634,122060086124691),(637,1013431976445845649),(641,8892344075504450027680),(643,1013428676434583697),(645,106115422740637),(646,65289853522512868277403784),(651,810742502202245148),(652,133604958249113),(655,34155991687204313848209440),(660,8855446047466539458593),(670,13577312604387119996945),(674,106114214764697),(684,19647110820264355939172366),(685,8302034751597546324128),(686,66496823744058005826723980),(690,121510599205058),(695,711654513233231905),(701,10588867991458904539150),(703,75263934301253165546471581),(723,8264843986837359870045),(725,12987016787981905428497),(734,1071970520835145863),(737,8486367051903113371681),(742,7627097208897392872371151748735037),(744,13208413754460270542886),(749,129754922918058),(755,8781587041620981964945),(756,869295894763380881),(762,58034269170230913495998497),(764,58035339135439730027274273),(772,1396214294466838550),(773,74961665957367710313808022),(774,73450803871285350174834866),(775,911196412064140109638250856502),(776,74962256325246109491724454),(777,931005871429744064899861381174),(778,101716906614955),(791,1974494),(799,106114953076896),(813,13577348635934797389872),(822,1008905284121591904),(829,864793393640513569),(832,11437823592292419944470),(835,1121529912375124149),(844,1020099166546597742856454406176),(846,1035942827086372998),(866,58035339139943329654644769),(867,1116998270905163831),(870,14647012050793696149510),(871,14315123789751604543522),(876,3449143),(878,279805883901640785041268457489),(879,3547439),(880,98967926169768),(882,3481873),(885,3318037),(889,3514649),(891,130307363135666),(895,3547423),(898,32946918275615548856664098),(902,299615645461891771488432029721),(904,3186987),(905,594269252609454745176567570470),(908,1094507215367856330),(910,3481903),(912,34155991687194967395319822),(916,3383607),(920,3547447),(922,106115221545129),(923,711649014735487006),(928,3547457),(930,1085491220019953824),(931,2941263),(933,16174940336),(935,55616491349509745386070151),(939,711652310518341665),(941,3481935),(942,3514703),(944,999905230819901593),(945,8855504605810728960144),(946,8929224049554183823561),(948,96768768483467),(952,1818831),(955,1080944184179867760),(956,702641815480746012),(960,3579082724901046706193),(961,133606502310101),(965,133055806841033),(967,819754099772031030),(969,136355885244595),(972,9150427321111833264248),(976,1360184397399375886),(977,222109201236019),(978,9150621010532305518689),(979,3579064710499651502097),(982,7464483870335431241857682461565031),(987,67103352927907751042203800),(988,1945606171684102158),(1002,8782877617357913024862267493269518),(1010,684627416971264024),(1026,1802413),(1039,98968060395688),(1048,1008889889078911009),(1054,106397794988021754976534542),(1056,819735405792378934),(1058,102264380407942),(1060,864771402066083904),(1063,927821796849270862),(1064,1008886590141939808),(1069,74962293218733705947357384),(1073,16711909557),(1081,6288141257870824840332470433357874),(1083,864776900026572833),(1109,106114684493969),(1148,12322934001327489499206),(1150,8929300622291043270836),(1151,71939277558301698507194507),(1154,3383583),(1157,132504104575136),(1158,711654512695975969),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,69518842983037269615321177),(1163,9150666047626010296409),(1164,999912930488230030),(1165,1589806406348177440),(1167,927843788423290895),(1168,3449209),(1169,299615645461891771489036132384),(1174,119310703411353),(1175,3383599),(1180,999886538987937931),(1182,1013431976244854934),(1184,614076899472173896322188918918),(1186,8302034751047253639328),(1188,3088695),(1191,1071975472530317447),(1193,102265050619931),(1196,28110477140893886669078542),(1198,11142297321521979711530),(1200,12549709851),(1201,1080966174814380079),(1203,11806425149669892284448),(1206,999911280751091847),(1208,8965991420966902775942),(1209,1008911879848984609),(1211,122059818082454),(1217,10551974489564368805902),(1224,132507124908234),(1227,87971601784974),(1228,7416311780993062305928),(1230,3514721),(1232,10552375365456609140750),(1233,1085473625417785504),(1237,1013423729303634080),(1239,1013431976714305689),(1240,1013423728632266905),(1241,123709890822338),(1243,120959232483488),(1247,1292563332980850710),(1250,2547999),(1251,34154552733070276633559054),(1253,15503966383),(1254,3514655),(1255,9150593972441799458873),(1256,8191286716664982528139),(1257,869297544836251801),(1258,8191196629278802469009),(1260,1949921),(1264,1589797059895279630),(1266,7084265876919165763648),(1267,8191178609932020826246),(1269,14899765398),(1273,133606502359210),(1274,3383631),(1279,106394327265865868990152736),(1282,19647110820264355939139598),(1283,121508115734677),(1287,74962293218737005958398120),(1289,34155991687204313848086545),(1291,3481969),(1293,1035929631336022183),(1294,122060287795350),(1297,65289669010057027776749704),(1302,87421308977176),(1303,13872496542762679066649),(1304,279803768576604378913216659487),(1306,8117346603139205382289),(1308,133606166577322),(1309,13208332681418425950255),(1310,932333094467453063),(1314,1035937327380496551),(1316,4192877697313248009864706784587014708876558364),(1317,86871888846983),(1319,98967590600871),(1321,8781546492180361756807),(1329,8191300236812263563411),(1334,1802349),(1337,1085491220020134095),(1339,1080959577744744497),(1342,999917878425231510),(1343,123708951306390),(1344,3449191),(1345,864778000343957537),(1347,8781650093663489179783),(1349,132505715441858),(1351,122059885191318),(1352,1103501219409232066),(1353,123709622419650),(1358,549710667111534226756569497735),(1361,8486326530506415587462),(1364,7121280982050149761170),(1367,8191075032088930558091),(1368,1042418959786412277015595376678),(1369,1094477526070509718),(1370,999887088877969543),(1371,1013431976714641568),(1372,12953518113),(1373,100616656593031),(1376,133603213631642),(1379,1013412731167121555),(1381,136905573990569),(1385,1094498968359362743),(1387,8302034753246612430993),(1389,1013423728632537241),(1395,106115221397657),(1396,1013429226861772953),(1397,8302034738949739716753),(1399,29319698112917294823981070),(1400,9187573055923462873301),(1403,8781650092566124912779),(1404,130857052004557),(1406,1121529913046163639),(1407,869295894494970001),(1408,12550660235),(1415,13577312604388730871887),(1418,106113543643278),(1419,67103352927907749632868498),(1422,842272097908900008),(1426,932333094467477639),(1428,1067476821644869837),(1431,842273747176341672),(1432,130304208887976),(1433,1892574),(1436,16712098028),(1438,136905507045596),(1443,1022417731398590602),(1447,44131105699797613446176793),(1450,999887088878010507),(1458,1013431975707648145),(1460,16175128801),(1465,8302034753247350349977),(1466,999917878626623689),(1469,53199119357155448965939336),(1474,133603750527158),(1475,123709823844512),(1477,1121520017173348512),(1481,534854175943384603354314457224),(1482,123705729687694),(1484,1843407),(1485,34155991687204313848217632),(1488,123709823844560),(1490,122059884716167),(1491,123709823778976),(1492,1071986468854669517),(1493,1949855),(1495,1974492),(1496,118761349963929),(1497,121509458231453),(1506,122060287369351),(1513,918843188655153305),(1516,8191075032088930623630),(1519,869296444452053046),(1520,16309305557),(1522,999917877821104281),(1523,8486322008206566809616),(1524,71939794040102617791955082),(1527,1071983720075436198),(1528,873796744672108682),(1529,878307482668359705),(1532,133605830910133),(1534,1802445),(1542,121510599155912),(1544,96723215973969593341706272),(1545,73450729886136376067539078),(1546,8892402627796627038377),(1547,8302034751047320739985),(1549,1949903),(1553,111225640025575109828288529),(1554,34155991763780352463994912),(1556,1094493470600011923),(1558,7969714102104837218440),(1561,123709286842562),(1565,16926990841650492131713038),(1566,16309256373),(1567,16309387445),(1568,123709890961602),(1569,34155991763778153507848224),(1570,8191178615430451503246),(1572,207),(1577,6715331001493094449206),(1578,123708346933398),(1581,102816284008602),(1588,14942159955973921529862),(1589,1013431425616593053),(1590,68010268680583500262817949),(1591,74962293182695013323702466),(1592,15839535317),(1596,1013412731167154318),(1598,869291496448450713),(1599,869287647553724561),(1600,106115020095641),(1601,106114483224721),(1602,133603213394067),(1603,990879889489027212),(1607,12550750355),(1608,1008911880251637793),(1609,1288047087694618638),(1611,1071971074416189575),(1618,66498483964537087903039633),(1619,44131105699797611298676765),(1621,1121496924475826326),(1622,8486502188486216564870),(1627,86441110935733452277014553),(1629,11142297321521979711502),(1630,102815075917971),(1631,5866749245605387747352),(1632,106114617417873),(1633,1040448075846967490),(1637,102815008792729),(1640,122406174417886809864421391),(1645,8486511180284925698087),(1646,557140121215843507535409840285),(1648,999886538719502471),(1649,136903762010316),(1652,927828394320977935),(1653,13577312602188029493265),(1654,716156463526002742),(1656,130857051840685),(1659,7600923336362504347663),(1664,102266662387880),(1666,87971601793174),(1669,810742502202261534),(1672,7084337941660231131200),(1675,7084391984856363483200),(1676,1094505566838505638),(1679,1071958427885191337),(1685,1818799),(1688,1008893738108371040),(1695,999887088878067859),(1696,8302034744997255028884),(1697,73450730043775005798588550),(1699,8855473083357954695207),(1700,1017926778034184330),(1701,1974497),(1704,869297544567840928),(1705,55617118610871343442477204),(1706,87971601793166),(1707,56523185741243413871771672),(1711,1013426478418247825),(1715,129756399468738),(1719,12987016787981905813536),(1720,133603213631661),(1722,55617266144289887205113992),(1727,72846082666534655126831298),(1730,133606166700233),(1732,16712098023),(1741,941344690761965702),(1745,15503441950),(1751,896308694488260742),(1753,11806208971939774726173),(1754,8855364996965891448886),(1755,7121262966551994310710),(1756,7600878300365559554063),(1769,7084252339176946802713),(1775,106115221414045),(1782,16175055023),(1783,6715326496793754263686),(1785,101167352135833),(1789,1013431426757443741),(1790,124806650757288),(1795,13872496542763753201720),(1797,1843375),(1800,133603213631658),(1803,1094477526137757831),(1804,6899911046515666509959),(1817,1121521114201645228),(1819,810742502202212376),(1821,98967590625448),(1824,8486430115490425069607),(1825,14899937475),(1829,9150620988537844391975),(1830,279803768724178316658479456278),(1831,106114684543121),(1833,873792346222944394),(1838,23878056036510077672480790),(1847,8117382631936224346265),(1849,130855776919722),(1850,1013428677307007121),(1851,68010268680575800996765841),(1853,13577312602188029632529),(1854,106115020071065),(1859,8302034753245873905809),(1860,16712098012),(1862,299615645461932311582263738393),(1868,136902151151776),(1877,11142189240628413808657),(1878,11806461178467179749408),(1879,53198639728292136364368008),(1882,14206428078128464511811598),(1884,136905506840755),(1887,122406174417886809864495119),(1893,136903694655641),(1910,792356585258722879859044245536),(1920,279803768724178326555694850080),(1922,102816418201768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0419680eb0909 0x1cd203dc05300da 0x1b42c68051079a 0x15ec4d0408380a6) (w 0x1cd402940bd8972 0x25c68f40d580da 0x1b414886c101aa 0x26c05e406d805e)) (q (w 0x1fc44e8895112e 0x1634041859300ce 0xa3c450406780f6 0x225c14681190736) (w 0x88433f862d113a 0xf6c35c86bb03ba 0x20c148859300ce 0x16fc07a807b0b1a))) (q (q (w 0x14c02b8111005e 0x1bda029c06d0b2a 0x14c35c86bb0ce2 0x3a32017c02f0522) (w 0x4ac08240538752 0xa4461e802e80cf 0x1b60aa81b0805f 0x207a03dc3730d71)) (q (w 0x26dc20384090536 0x20e73e835680ff 0x25e24f87470ba1 0x204c45481f90fa5) (w 0x9400f40bd90ee 0x229a075c77101ab 0x3aa078c8af0972 0x5ba075c01f005e)))) (q (q (q (w 0x3a2207ac039041e 0x235a07dc01f01d6 0x197425c88d10cb6 0x40e07d88a081ff) (w 0x50c3f083b11071 0x4161cd83931be6 0x10d425588ff0991 0x385c60941138c8e)) (q (w 0x48e1a5801e8233 0x52e6af84e30699 0x161427d8ab71521 0x2a4c26a814a82ab) (w 0x1de20a5cb65067a 0x3c009882b194e 0x15bc4d8815d8012 0x943c5833c82cf))) (q (q (w 0x59c4d985810b1a 0x1eea0aec58502ba 0x2ce400f41679abe 0x2dca0ddc2db033b) (w 0xdc40b7422f8b22 0x6ec1ed424b82ea 0x6ee02b82570812 0xf6a12fc6831595)) (q (w 0x1e0c247426780ae 0x7b43e3426b8c62 0x97c0cc427790f6 0x20d40f188168333) (w 0xa0625e853c84f3 0x350a141c3070cb9 0x14c2147c005005e 0xa4601784f30a96))))) (q (q (q (q (w 0x10ec6c280fd17dd 0x3f632585bf005e 0x1f7c3fa81fd0fd9 0xa5e0fa8812852b) (w 0x22c214cc44d01cd 0x192c68c42a39582 0x338c31b8b3c854b 0x12f439085ef1166)) (q (w 0x21ec457849304c6 0x20444780330c5e 0x279401582a5115a 0x1f2c05a8111000a) (w 0x14d405b80250146 0x16545d2802d0052 0x1c64056874a816b 0x70c1ae8162815b))) (q (q (w 0x1c7c36c89cd0706 0x98c175813f0e36 0x58e0178d2a827f 0x273409f89610385) (w 0x4741c1872f111e 0x1fb445182630d8e 0x4fc145887a827f 0x5c04081630222)) (q (w 0x315405a8827115a 0xbc01485350a9e 0x4fe015802d054a 0x223c6a4867518b5) (w 0x1f2c45387a702f2 0x209c00180a50172 0x14d429c8ba5016a 0x4fc454802f0052)))) (q (q (q (w 0xfac09b40b9805a 0x9c209bc8a504ca 0x1dc056896d09da 0x2d40608ba50192) (w 0x4fc01780250172 0x326015802d054a 0x34427680ad04e1 0x3a2406481b30436)) (q (w 0x5e40bf880b026e 0xa429a8ba5104e 0x2d4060813f005e 0xa9401980250172) (w 0x2b2060c02b005a 0x1bec078871d0f42 0x209c04081bf15de 0x14d429c8ba5016a))) (q (q (w 0x4fc454802f0052 0xcc43d8263004a 0xac01682a5115a 0x2b606080b90222) (w 0x2b41328bfd1259 0xbc0148535114a 0x9405a802d027e 0x2a2c45740ad911e)) (q (w 0x229425984c50862 0xba416182aa8183 0x1dd438b86df05d6 0x2bbc2d1818318d2) (w 0xcc43d82630182 0x29c3e58c91111e 0x22a405c8111015a 0xbc29a8539027e)))))) (q (q (q (q (q (w 0x5c42388a30102 0x2d441388ad0052 0x5e015802d054a 0xda2014c02f0c5d) (w 0xae32186311752 0x124a016c02f003d 0x20d2017c4d509a6 0x2b645787d903da)) (q (w 0x25b205ac2771045 0x7205cc0a514a6 0x7a060c3050112 0xc1c62140298052) (w 0x346522811a8193 0x46e2c683430b6d 0x4de42481e30ef1 0x26ba09fc1cd12cd))) (q (q (w 0x131c2d941638b1a 0x943b241cd8b6a 0x61c04e81d283c7 0x181460a86b0830f) (w 0xa2e5ba82ee84ef 0x34fa152c209030d 0x82e10582af8b2a 0xfa20a5c2230295)) (q (w 0xa7420542b1873e 0xafe1cf83e2856b 0xb0618489e10b55 0x18fa161c02d1665) (w 0x11f438242c79d32 0x163c11581cc8597 0xb6e01686c285ab 0x9ce139827506b5)))) (q (q (q (w 0x216a13ac64f05b5 0x22c13042e3884e 0x345c1514235846a 0x285c3d6426180ae) (w 0x1a840ee87af0b6a 0x30ca151c5ef1246 0xbb62a3854d0fe2 0x16c46bf84f30515)) (q (w 0x1f92145c58d14e6 0x191c4a78c290226 0x26cc2be85af004a 0x1fc42818b690516) (w 0x44e00f82ed0b1a 0x362168c2d1003d 0x1fcc25e808d00d6 0x1fdc3f1842f0882))) (q (q (w 0x163429a87ed060e 0x1f9c17681130ff6 0x1f940c487df1c16 0xb42035ca2d031e) (w 0x2f143f242d185da 0x163403581db05a2 0x355a035ca2d05da 0x1ac3dd8217156a)) (q (w 0x1b64304406b8b1a 0x76e174871b07da 0x1ae3f58b0100d5 0x2a0c168c5850b65) (w 0x2e6401242ef83ba 0x13cc3db42f1803e 0x1fc40cb8231020e 0xbc42d887eb00d6))))) (q (q (q (q (w 0x59a17ac2ed0b1a 0x1edc08b810706ca 0x44c3fd87f10a62 0x16c403587e10fda) (w 0x13b417a87f30b1a 0x41e17682f11d12 0x17bc31b860d0ff1 0x2e6c35d87930bda)) (q (w 0x357c3dd83110d72 0x1fc4276810709e6 0x12cc03582ef0fda 0x163408987fb0b62) (w 0xbb41788e890ffe 0x384430b86ba80d7 0xbc43f5806b0d86 0x1c82035c01f0b1a))) (q (q (w 0x17bc04584bd0612 0x1fe43f987e704c6 0x16345998b991a56 0x1fec03580570fd2) (w 0x2512045c7ff0226 0x16343f8822d182e 0x49a083c06b05da 0x16dc0dd83db1aa2)) (q (w 0x22c3f082190b66 0x16343f881070f76 0x1ac02b811305da 0x6ec2408f048117) (w 0x23f2083c2c7079e 0x15c35d8e8910c6 0x1a1c59883e88227 0x30a453f81471496)))) (q (q (q (w 0x15c0128b3904be 0x86408989b3003e 0x1fc43618107044a 0x22c03582ed0b1a) (w 0x16543ab408b8fd6 0xabc3f241078fea 0x179a089c939156a 0x49e265842d086a)) (q (w 0xfd414a81070225 0x77441887f50eae 0x44e02b82fe820f 0x1be415486d90d01) (w 0x59e13181c11d6a 0x7a0ddc11d0115 0x16345c5425f8cfa 0xb1e56b8a92852b))) (q (q (w 0x3a1a147c28f003d 0x154473a858d004a 0x7742a8858d1c86 0x960948a830082) (w 0x342a083c1070fd9 0xc5419b42ed84fe 0x1eea177c6c10636 0x1f8217ac7bf03d2)) (q (w 0xbd617a81ff03da 0x7a17bc9f3003d 0x16fc00f42ff8d16 0xc6e4b8801e8633) (w 0x7a18ec675003d 0x13dc00f43218d12 0xcde339801e8657 0x7a1a2c353003d))))))) (q (q (q (q (q (q (w 0x2acc00f434795a6 0xd36578801e8697 0x7a1a7cbe1003d 0x30a400f43538a32) (w 0xd9657e801e86ab 0x7a1b3cc85003d 0x35c400f43699c2e 0xdbe5fc801e86db)) (q (w 0x7a1bbce89003d 0x28e400f437b9b12 0x26604c801e86fb 0x7a1c3cab1003d) (w 0x3ae400f438b970a 0xb4e169801e871b 0x7a049c093003d 0x91c00f42318462))) (q (q (w 0x72e0e5801e848f 0x7a1c7cac1003d 0xc400f40338066 0x6660cc801e8063) (w 0x7a135c26b003d 0x60400f4391987a 0x46608c801e8303 0x7a07ec0fd003d)) (q (w 0xa4400f4017802e 0xa2e145801e8523 0x7a1cecc3f003d 0xb244ae401f804a) (w 0x14742308034804b 0x2eaa01ac60b0ace 0x3542d9439f8c9e 0x66e0cd81b28763)))) (q (q (q (w 0x6ea0e1c9bf0385 0x2ad427843b38456 0xeee09687c6876b 0x161c5d984cb03c5) (w 0x7940f788070f8e 0x208c43f85651106 0x78c096815c83c7 0x2e4a0aec87f03ba)) (q (w 0x11744cc852f01ee 0xd644d9857d08a2 0x14d207bc1310aca 0x4c443f856508a2) (w 0x33c58a887a83c7 0x8f40fe81710542 0x2ecc21688070a2a 0x4c407b888303c6))) (q (q (w 0x21fc2b281dd02ba 0x7dc44140cf8912 0x21fc5d989b3100e 0x82c49c884081ef) (w 0x1f1c4038595156a 0x8040fb882310f6 0x5760ee81eb0406 0x1f1c4118c410349)) (q (w 0x161440381f303be 0x1fa407b815d1106 0x2f7c20340f790fe 0xeec441415d829a) (w 0x21fc0fe81f9034b 0x7940f081a483c7 0x160419e41a590fe 0x1f1c06781fb1106))))) (q (q (q (q (w 0x694411815d0b2a 0x77443f81e310f6 0x142c43c420b81ee 0x7bc102882310f6) (w 0x82c40385851106 0x61c2728840847b 0x165409885550186 0x1bc67640c3808a)) (q (w 0x2eca0c3c1d301b6 0x53a061c87f0186 0x2f7c6db8075019e 0x33042038051078e) (w 0x114061849710f6 0x2ecc2c2823d0f8e 0x21fc07b820b100e 0x20145ef404583ba))) (q (q (w 0x77424b887b080e 0x30e43f812d008a 0x28c629855d1081 0x32e5ec80cb013a) (w 0x32e0658ce118a5 0x5b435c829b07ad 0x314c0d18ced01ea 0x38406d818700de)) (q (w 0x6ba065c0cb02ba 0x314c420810b06be 0x32c04e80a319da 0x39bc3c740cb90fe) (w 0xe40218c53146a 0xbbc7578cec819f 0x3860548e6f03a2 0x3d61778b7b0f1d)))) (q (q (q (w 0x24407a807b1ae9 0x2a40708c53039e 0x30c06780cb00a2 0x21fc096804503ba) (w 0x21ec0ae882280a3 0x14440381e3034a 0xb1c283405183ba 0x21ec41188830b1a)) (q (w 0x201c0fa81df03ee 0x1443f4804510fe 0x393c03d8db68123 0xb3443c407b9bbe) (w 0x21ec10188830b1a 0x1140ee887f00f6 0x1ee04880510fd2 0x16345b281550d71))) (q (q (w 0x1ec41181eb1106 0x21fc02887e90122 0x3502028c04503ba 0x101c2c68ae902ca) (w 0x7bc3f48883170e 0x21fc41180b503ce 0x1443e3804503ba 0xdcc0b2826680f7)) (q (w 0xeb435c8d410d4e 0x1fa44db8bde8123 0x220c2c680908153 0x1140ee80a90402) (w 0x1ec6ef80510f8e 0xeb454886b88123 0x2a205ac58d156e 0x24405a88830402)))))) (q (q (q (q (q (w 0x1140ee887f1bbe 0x24603d80510f8e 0x220c3f4855106b1 0x24443d820503fe) (w 0x1ee02887c700f6 0x220c048c551045d 0x7840fd87e91046 0x1f1c03d880703e6)) (q (w 0x2102022c04500a2 0x52a028c09d0146 0x2a643f807b8b1a 0x35205ac87f1bf5) (w 0x133406a40c38afe 0x32e2d985b718d6 0x88c73b40cf90fe 0x222426b8c6e81c3))) (q (q (w 0x21fc43d84ed0546 0x21842158887111a 0x8943a2811281eb 0x2a443f8d2b01ea) (w 0x2d42a68a930a72 0x2d62c68b3310fe 0x33e1068591019d 0x33e06785510169)) (q (w 0x30c2d940f58a9e 0x83443f80cf01ea 0x33745c340cf8b22 0x24144fa823481eb) (w 0x35fc1a6828a81ef 0x21fc2c6854f01aa 0x9dc30182e08227 0x191c2a7849918da)))) (q (q (q (w 0x18dc574414b89a6 0x8941d683db0d76 0x30a0a7c5850b1a 0xbc40b140c390fe) (w 0x57606a8b8682ab 0x5560aa8b99016a 0x30e0aa80c30529 0xf740aac0f70e71)) (q (w 0x272c2d888610966 0x11443f858d0516 0x2d4276888105e2 0x1f1c06788231732) (w 0x87c112887b0152 0x44e08981638186 0x58c089858f0295 0x44e061822510fe))) (q (q (w 0x11405a81551821 0xc4410f80cf1046 0x12f4061822510f6 0x44c4448b991102) (w 0x2d62c680a90f8e 0x1e541ff833b0c1d 0x2d42a780f70e72 0x33c41180450b1a)) (q (w 0x30c112887b0622 0x22245cc8881097a 0x2a605487c70226 0x223c44b82050f91) (w 0x30e0fc8014816b 0xb6c35d864701a9 0x7f444b40cf8c7a 0x1fc207bc88f1012))))) (q (q (q (q (w 0x44e452880f03ea 0x2400785f51175 0x37e00980de8297 0x556194807501c5) (w 0x58e1e383cd0019 0x59642881ef0029 0x9ea0c3c4011a15 0x68e001800f1986)) (q (w 0x101c14d83710019 0x1934093400d8812 0x24e455a8848824f 0xa5a0d2c595055e) (w 0x374c45441af8406 0x2ec20d7c107035e 0x1841be41cf8aa2 0x18600b884900be))) (q (q (w 0xfb4656838d1165 0x76c2ca85ef022e 0x18445682630e26 0x17c249826110f6) (w 0x5c4248d17013a 0x34444f28865092a 0x2ad2030c0810cae 0xf40b641d18b2a)) (q (w 0x74e1cf8110807b 0x19620edc59108f1 0x17d442841df8966 0x78e2db826483c3) (w 0x65a0f7c1650e6d 0x8ac16a85b70a12 0x165c4e841f78832 0x1b606a806c83f3)))) (q (q (q (w 0x6b20fec21d031a 0x3c4968073043a 0xc0a3815b03fa 0x2b9a039cc4900ae) (w 0x15c001814702be 0x5dc038816282b7 0xc0a3821d02b6 0x2b9a038c07300ae)) (q (w 0xc0a3807102b2 0x564036407180ae 0x1c40c6821d15ce 0x15c00181471892) (w 0x1c61e689a280db 0x11ec0a8829902a5 0x5f473e818680e7 0x386415d4159843a))) (q (q (w 0x28ea0adc2570772 0x13ba0afc413081e 0x31e43f7880d03ea 0x20a445c87cd05b2) (w 0x35c47c8081011a 0x1d0436f875d05d2 0x98c0af87890f0e 0x192c32688bd116a)) (q (w 0x228c1838411081e 0xb6c01488c110ce 0x8b42ad850682c7 0x23445c84b30f9a) (w 0x20a425088f90936 0x1034208840f01ae 0x57c32588bc81af 0x1b0406b87591502)))))))) (q (q (q (q (q (q (q (w 0x22d206bc0291182 0x58c16d80d70c9a 0xb4695889110ce 0x394527861081af) (w 0xae41bd836f19e2 0x8c2072c3190ca6 0xb6c06b887d0d82 0x56c0bd40d79122)) (q (w 0x57e06a837682b7 0xe6413682470d85 0xda40d0802d028a 0x15c15981cb02b6) (w 0x2aec1db8e3a82b7 0x72c159836902b6 0x7a41d1812482b7 0x58e30f86c2824b))) (q (q (w 0x10b20bbc2891c81 0x5ee31b861b069e 0x90a0adc2d702b5 0x394c27285310656) (w 0x6020bec427125a 0x18fa0b1c02d02c6 0x3ad445781dd0722 0x234c02a80d5024a)) (q (w 0x49641a87fb0552 0x5044448d471892 0xae40888117028a 0x90c016817d01fa) (w 0x60646182bd02c6 0x3ad432680810b79 0x20d408e81eb024a 0x236c0be87fb0552)))) (q (q (q (w 0xb40c085351526 0x109c0b18243087a 0x4446a388891186 0x49615e80fd0572) (w 0x2de32680b70b79 0xa3438f820106fd 0x20405182eb0fb2 0x11c11b418791b6)) (q (w 0x9f403e8293080a 0xd40ec83631436 0x351c09280b7030e 0xae408882b30552) (w 0x5f43fd80fd0852 0x14d46718a930a72 0x90c21e81810a6e 0x58c01688c3057a))) (q (q (w 0xaf407e815b084e 0x35435d40358572 0x3124461803502f6 0x11e129809e806b) (w 0x1fb43e581e7104d 0x2fcc3f8407d85ea 0x4c0a5409f9056 0x81448d85aa816f)) (q (w 0x70475f81bc81fb 0xac5d7412581ae 0xe044e281bc8057 0x19404c889c8297) (w 0xd41b68b2e80cb 0x18c1a58aa304da 0x227403282c30342 0x19601a83e480c7))))) (q (q (q (q (w 0x39ca04cc4cb0141 0xd3c0d140a18c9a 0x39417b83190c6e 0xcdc65640e58c96) (w 0x5e40e186b9022e 0xb441a805507d2 0x18c6a3833f1112 0xb6c32781111602)) (q (w 0x18c461824501ca 0x1941a280d5006a 0x27fc46d40e59892 0x338455a8217122e) (w 0x2224016818514ee 0xcd20adc8ef00c6 0x26740ad85290122 0xd411488730e5e))) (q (q (w 0x18c1cf81111a8e 0x864305409191de 0x1fc19b83210422 0xddc04888af0d72) (w 0x35401688c317e2 0x31240328123067e 0x1fea048c0e50006 0x7746a3821d0866)) (q (w 0xfa403f81110326 0x1fe41a88891a56 0x4b446d81f10351 0x1243ec89cd0ff6) (w 0x351c02a81390e5e 0x2224461811110e6 0x20d4032833f00c6 0x2a1a024c37711de)))) (q (q (q (w 0xc3278d49063a 0x22bc12a804880ab 0x18c1bb88ef00fe 0xd1409180d511a6) (w 0x19407280550006 0x24401680351892 0xa840b840358586 0x42c2a8821f185a)) (q (w 0x7342b08c6a8093 0x5aa02ac21f01ea 0xd444e40638b1a 0x1961958066806b) (w 0x2033c0d70d99 0x35c668400181ae 0x24606b847e80ff 0x72072c0d701dd))) (q (q (w 0x35c073401d81ae 0x3be06b835081cf 0x30207ac0d70559 0x35c03940c181ae) (w 0x35e0c7836680e7 0x2aa2005c00b00d9 0x1b142fc406d80ae 0x11e32780468247)) (q (w 0x8c209cc0571281 0x9d4088415b805a 0x236c57587fa82c7 0x9e405681f103d2) (w 0x2b645788351186 0x113400c857501cd 0x54c0a8859f0b46 0x13c39786f3133a)))))) (q (q (q (q (q (w 0x7ac61d83810296 0x60c03940e7823a 0x260c2cf85a30032 0x27344ce8153037a) (w 0x6608e81eb0de6 0x141408486eb0f45 0xd840f5815101d2 0x60c00d80e480e7)) (q (w 0x1bbc48281bd1306 0x28bc1c1836100e6 0x39c00c87b10e5e 0x662a181eb023a) (w 0x242c73e807105d9 0x6e2cc844903ba 0x14e41c289490d35 0x1c64f58e43022e))) (q (q (w 0x185c039c0eb0d75 0xc4c64840e785b6 0x9fc0ac40e9862a 0x102418f80e9121a) (w 0x92a074c1dd0802 0x99a084c1350072 0x31240ee80d50722 0xb41da414b81f6)) (q (w 0x2abc4284151855e 0x7440168cbd1a62 0x205a0acc89702a7 0x10220b5c7d903e6) (w 0x340d6417b83ba 0xb1c2d9400d80de 0xe440a7417d805a 0x7dc2528c1a829f)))) (q (q (q (w 0xb42a885b301aa 0x60e0ee814b0303 0x5842f48e7d04b1 0x2bfc01689eb1c86) (w 0xb44f58e4302c2 0x77463f814a82c3 0x64e455814a830f 0x68e19286e11639)) (q (w 0x320d4c1350e9d 0x4340d48251031a 0x7740b081a3078e 0x52c0c98325030e) (w 0x441a482be801b 0x61c0a5800d0316 0x352006c193064a 0x24b464381a39232))) (q (q (w 0x3740b880cd01a6 0x34e086802d0256 0x334496802d0345 0x1bc0b8816d036e) (w 0x6a406982510016 0x3468083c7021a 0x61c0ee814b02c2 0x19b2006c193064a)) (q (w 0x33628b8d0b03ca 0xb45c9850d0a61 0x130464180cc81a7 0x340c1814b03ba) (w 0x341e38ab8801b 0x60c041800d8296 0x59441540838296 0x336004800f0026))))) (q (q (q (q (w 0x4d41c4803d000d 0x4ac00581ee807b 0x60c00683570296 0x24b4062816e8017) (w 0xb409a803d00f2 0xf3415a816c818b 0x37c6d78a6281bb 0x40406e801100f2)) (q (w 0x164062800b03de 0x77401681b1036e 0x3406683570296 0xad202cc0830306) (w 0x4d401f4079879a 0x115c29a403f8aaa 0x12a062c02d0aaa 0x52c0ee80c500f2))) (q (q (w 0x2ea025c00b001a 0x19b203cc4b115ee 0x6e1ab83270036 0x12440d6819f112d) (w 0x164066816f125a 0x774005804b06ae 0x2ee0c1800d0296 0x354016864d00f1)) (q (w 0x5ec00d80bb01d2 0x15946068491035a 0x5bc1e68555125a 0x774005804b02da) (w 0x3406683570296 0x2e02c80830306 0x159401684410861 0xb42208535125a)))) (q (q (q (w 0x33402c80d5026a 0x52c0058183001a 0x5ec196801a8017 0x6e0c1800d0106) (w 0x3c141588a07136d 0x20c00588970a8a 0x340ee814b06ae 0x1d8c039400b8306)) (q (w 0x7742038409079a 0x3400580e90036 0x14da005c14b0306 0x2c9425480150656) (w 0x360988997005a 0x21440fd85890ef1 0x3429b8bd30656 0x265c02e8b250952))) (q (q (w 0x27ac0c082db0ec2 0x52c016800b0262 0xbca006c0d503ba 0x377c08a401b83ba) (w 0xf6002803d0712 0x6c01e8771017d 0xb6c00689b70722 0x265c02e81310522)) (q (w 0xb4005876103ba 0xf346a9400d8296 0x2114079801118fa 0x340e88121029a) (w 0x265c02e81311902 0xb4005876103ba 0xb40e3400b8296 0x2f466580b4801b))))))) (q (q (q (q (q (q (w 0x34008c00b0146 0xb40a081d50042 0x1544008400d83ba 0x5040ee800d0496) (w 0x77401681d90042 0x1840b5400d8282 0x6240458745066a 0x7640ea897301aa)) (q (w 0x77401681d1147a 0x50400480050016 0x7740e84011801a 0x1f240ff888e8037) (w 0x25cc04580110043 0x3600d800b001a 0x10b4003843d1445 0x46004807700ea))) (q (q (w 0x2a7200dcbc501b5 0x31aa025c1dd005a 0x12c64885b909ca 0x2400581dd005a) (w 0xec00d404b801a 0x99403e85b918d6 0x2c0ee802d0096 0x78a00dc00d0012)) (q (w 0x3400581dd005a 0x31ac0d5803e8077 0x4201fc0090b72 0x4240ba816f021e) (w 0x4d401f8c910072 0x2c0ee801b0076 0xe40694011801a 0x445418041026a)))) (q (q (q (w 0x34002800b03ba 0x6e2e188d88023 0xcbc003810d036d 0x77401c80e302aa) (w 0x4a4004892d00ee 0x3400885511922 0xcc0cd40078016 0x77406d80050006)) (q (w 0xee648812900ee 0x5c17483870e35 0x5e04085ef04c6 0x11400b82c30035) (w 0x35400380ad0076 0xbf42ab8207005a 0x29c052811101c6 0x1dc0ee803901b6))) (q (q (w 0x32440948009125a 0x3400885510016 0x2a0c03d807c800f 0x2c00382650023) (w 0x16ca003c00d0012 0x3244020855118d6 0x2c0ee802d00fa 0x1c22e800d0012)) (q (w 0x99449e8d5e802f 0x9c01180170072 0x34004800b005a 0x2c0084017800e) (w 0xbea00dc00d0012 0xec2011c2f90c2a 0x24016810f032e 0x154409a816f000e))))) (q (q (q (q (w 0x34c00b81dd0036 0x77400d81350aa2 0x9ba002c017000a 0x4d40b7810f09ca) (w 0x240948265002e 0x774005802d000e 0x132c06a800d000a 0x77409a816f021e)) (q (w 0x32440948265002e 0x24005800d000a 0x19ec44b4017800e 0x24b42b281948037) (w 0x99400b80070012 0x16005800d000a 0x10b2003c4cb0959 0x3601689eb151e))) (q (q (w 0x27ac0e781ff197d 0x106400788a50f9e 0x5e002800b005a 0x4c42a881dd0235) (w 0xe6007807a804f 0x4ac61680491b35 0xee2a8800503ba 0x1cdc00a81ed1091)) (q (w 0x1260168536807f 0x42025c02d17c9 0x2c1328059813e 0x1ce095828e80bb) (w 0xd0c54981430715 0xb42da85b309b2 0x161408989aa80eb 0x8403a858101aa)))) (q (q (q (w 0x17400581dd0116 0x49a010c00b00b6 0x16e01680ab1232 0x1cc42282a501ed) (w 0xb0c4f580b500b6 0x14005802d0522 0x8ba02dc0210262 0x154450e89b101aa)) (q (w 0x774016813100b6 0xb4400f405b8042 0x16c00581dd005a 0x16c00d80210aa2) (w 0x3540d9401b8016 0xb40c6809900de 0x192010c01b03ba 0x78418d818b0216))) (q (q (w 0x4a4132801b000a 0x8202dc00b016e 0x4a402d8c91016e 0x43c0d640218016) (w 0x63413281dd0042 0x4a402d806f0036 0x16da010c00b1922 0x390c0ee84f51abe)) (q (w 0x4da02dc551005a 0x390c02d873701c2 0x1544002800b005a 0xec2db405b8042) (w 0x154402d8041007e 0x1400581dd005a 0x8400580590042 0x840a480108077)))))) (q (q (q (q (q (w 0x46005803b001e 0x7c01080390075 0x1544065401f8016 0x1ac00f8041005a) (w 0xec00780210022 0x6a008c00b03ba 0x6440eb805f07d2 0x6c00881dd005a)) (q (w 0x7fc5ca8e36803f 0x2fc128824d049e 0x21241cf8017002a 0x77400d8011197a) (w 0x4200ac0050016 0x8a419a4017804e 0x21240738015002e 0x32f4002800b003e))) (q (q (w 0x5600d801103ba 0x76c1d38b4f1459 0x32f400a81f91092 0x2c0ee801b0022) (w 0x5c061401f800a 0x212400f83350ef2 0x14005801503f2 0x77400d8011197a)) (q (w 0x54c09181d4802b 0xb40d780bd0262 0x44002800b03ba 0x692002c0150036) (w 0x41c4b981510406 0x4400a80051996 0x160ee800b0036 0x11a005c4cb01a9)))) (q (q (q (w 0x171c5874011862a 0xadc42a40158b8a 0xc4407e40178472 0x197c16782ca8037) (w 0xeac1d783f70cb6 0x18b40ef401f8bde 0x19fc29c86b50b62 0x248450b8e070d42)) (q (w 0x17bc1fd873b0e7a 0xdd41354021805a 0x1aec2e686b8804f 0xb413983968073) (w 0xec73780228077 0x86c05282730c9e 0x69c3e481110fd6 0x51425c878101de))) (q (q (w 0x31243d2889501aa 0x210c44c889b0206 0xd544224023805a 0x193464b80990aaa) (w 0xd4c06a8bb30016 0x2924756400b805a 0x1db418587411242 0x22646b78c250eea)) (q (w 0x329406f403b9086 0xc5c04c88450216 0x10c01d88950c9a 0x39bc51a8d01050a) (w 0x1f241a9821b0016 0x1a400c801b0fd6 0x5fc0bc802310f2 0x17bc42188991126))))) (q (q (q (q (w 0x15ac2b68029113a 0xb0c44d810312a6 0x3043cf400b805a 0x9d444a81111cf6) (w 0x1f2442188991892 0x40c2f7889300f6 0x2c44b82c31136 0x2e4a98029113a)) (q (w 0x1f24239832917d1 0x12cc25d82e30cd2 0x31241ad883d0006 0xe01686310c86) (w 0xe5420e80d51afd 0xc44b8c710266 0x1bec482875b0ed6 0x37b4088891f037e))) (q (q (w 0x6e432186310056 0x312444a88a11126 0x25640774003805a 0x210c44c81b9123e) (w 0xff200cc8950972 0x24143cf8739003e 0xc1c0df801d0ab2 0x22746958111123e)) (q (w 0x22640dc8c490006 0xb444d88a11086 0x340417f86be8007 0x211405c82690c6e) (w 0xb432780110ed2 0xc443e480d500e6 0x1fac5cd811105fa 0x21e402984b90032)))) (q (q (q (w 0x228444e85ef0006 0x16c2008c8951136 0x2a4c21687c909be 0x18b431b8321058a) (w 0xb406a86bb0d72 0x224c44a8011112e 0xe1c39d4011913a 0x4200dc9670033)) (q (w 0xc03480291892 0x2eba001c2c30016 0x29f4216400b81aa 0xc4474011925a) (w 0x2252001c0fb000a 0xcac0a3401d82e6 0x8e01685350a5a 0xe141c1835d01c9))) (q (q (w 0xae0278263012a 0x258a008c02d0021 0xbac4ae8081000e 0x16ec2e787890dbe) (w 0x11b40508af90552 0x17bc449864d0022 0x98c07d88a1113a 0xb0c44d82750222)) (q (w 0x21e408e87eb0522 0x1e016811700ae 0x46518856d15dd 0x10bc29a803b8a72) (w 0x225400e891f012e 0x225c0dc8117000e 0x98c44e80fb1142 0x15c43c82750222))))))))) (q (q (q (q (q (q (q (w 0x1e01682c31136 0x1cc40de802b0381 0x15a41b5401d8dfe 0x225448f802b9c9a) (w 0x225c0dc80071892 0x1413a8111113a 0x6ea003cc490016 0x21e4449800715b6)) (q (w 0x15441d8403f80ae 0x1c0dd83b3007e 0xfe016805710f2 0x1fac36c83a90705) (w 0x1df40928adb0df2 0x743c485cf047e 0x1c695811104c6 0x15c43c88431126))) (q (q (w 0x226c07d88a10bde 0xb4161889d007e 0x258c09687ea803b 0x4441318e5d0866) (w 0xfc00e889504ea 0x226c43c80fb1142 0x1c16180571126 0x15c2c2814e803b)) (q (w 0x9c1ce8d00807f 0x740038631019e 0x105c4c8400781f6 0x7432180070836) (w 0xb45aa4007800a 0x1e0038824803b 0xa44680803d0499 0x1cc09889b7003a)))) (q (q (q (w 0x14c3f58c8101aa 0x1c44a889d1136 0x2ccc44b81031892 0x76016862f005a) (w 0x7401ec05710f1 0x106c036825e803b 0x7600e80130832 0x205404683091975)) (q (w 0x10640888170f7a 0x1f2445081c91135 0x1c10a82110fd6 0xb0c07d8035003a) (w 0x76016862f112e 0x25da021c02d0a69 0xb44f34047805a 0x14e0168b28809f))) (q (q (w 0x338202cc02d162d 0xb4058405b805a 0x17e016830280bb 0x4f2032c02d13a9) (w 0xb4622406d805a 0x1ce01682cc80df 0x1c202ac02d00a9 0xc2436e402d805a)) (q (w 0x225408187c90bde 0x12cc44d8263006a 0xe2c5d3817d0222 0x2764075864d0c9e) (w 0x74003821900ae 0xb7c19940078052 0x1c616f8338803b 0x1b202fc2df00bd))))) (q (q (q (q (w 0xb7c08c406d85be 0x1de16f80d080eb 0x1a03cc0291111 0x1e01e82c3000a) (w 0xde4034801b111d 0x98c45085ef000e 0xa3450987d28037 0x1a6003888e807b)) (q (w 0x22740b1801b1135 0x2e624800b000a 0x22543e485ef05b9 0x2a00dc89b113a) (w 0x2a4a005c2c301f6 0x85c283806309b2 0x2e005887880c7 0x209203dc12f0781))) (q (q (w 0x74c001c0070006 0xe6c03b839680fb 0x32428f8abb0a72 0x12e40d385ef0fd6) (w 0x312444a889b0206 0x2c0a1805d00d2 0xb0c07d807d0006 0x1f2202ec897113a)) (q (w 0x228444a889b1846 0x23403d40779892 0x6c3e4879f02ae 0x2274450889500ee) (w 0x124c00580031892 0xcc2003c00700fa 0x2c001821700be 0x1a4003805d00fa)))) (q (q (q (w 0xa400282c301f6 0x1e06a8ba08007 0xa005c31b0005 0x63c001401b8322) (w 0x17e1f2800280bb 0xa034c1a10005 0xd1c001407793a6 0x1f6563800280f7)) (q (w 0xa040c34b0005 0x323c001408386ca 0x2561f480028117 0xa04ccd170005) (w 0xdb4001409f997a 0x19603280028143 0xa051c7990005 0xc8c00140a59996))) (q (q (w 0x2ae2ed8002814f 0xa056cb010005 0xe3c00140b182b6 0x2de7828002816b) (w 0xa019c0330005 0x1d400140318062 0x1ce039800280eb 0xa05cc1670005)) (q (w 0x7e400140bb8242 0x1860308002817b 0xa05fcb2f0005 0x54467400381ae) (w 0xb9c4ae8176802b 0x2ea060c307056e 0x5c42340bb844e 0x1c5c15540178476)))))) (q (q (q (q (q (w 0x3161d58db28187 0x22ba039c20900e5 0x3fc0da406180c2 0x1ae435d867f0c5a) (w 0x285c39d8921060e 0x13b413889670e7a 0xb0c06a816304ca 0x326014815f006a)) (q (w 0x21ec453830f1159 0x1a7401140cb904e 0x390421b40239742 0x2bc33f825d196e) (w 0xb0c29c8a930c26 0x1cec4908739120a 0x2be0b1800512ce 0x2e842598a6d0505))) (q (q (w 0x259c39e8a17015e 0x1403580cb01aa 0x57c27680c90586 0x2ebc01a406b82c6) (w 0x1ae05880d500d6 0x1401482c304e1 0x3260af84ed015f 0x74403080991aa9)) (q (w 0x17bc3898217013e 0x58c16188ad04c6 0x21ec453806b115e 0xa40af88b30192) (w 0x38cc5a380748133 0x58c05080830586 0x2ba03ac069014e 0x1ac0a183930736)))) (q (q (q (w 0x20e0af809900d2 0x204059825b0e25 0x229c0b1814300da 0x22bc16188ad0bde) (w 0x20c03a88b31a96 0x2232041c06b0132 0x113c4898091004a 0x3fc5cd891109fa)) (q (w 0xc1c1d084b9027e 0x1cf450b8739125e 0x964b3873f133a 0x236446f890f070d) (w 0x2460b1888319b6 0xb0c048802501f1 0xd400289670e76 0x57c276808302c6))) (q (q (w 0x37f431440258052 0xdc23380ab054e 0x127415485ed0c5a 0x3aac6758281018e) (w 0x96c5f384bd011a 0x17a01bc163060e 0xb9412082a9067e 0x27d44978307006e)) (q (w 0x1cf43728a170e72 0xde402816312ce 0x234446b80390041 0x24840318071006e) (w 0x259c39e8a170e76 0x3541618163006a 0x94041806b0052 0x140af83d909da))))) (q (q (q (q (w 0x14e425980068043 0x58c2f7870d0a3e 0x1e444687e9008a 0x13b401082c3110e) (w 0x1e012808302be 0x2fc49782a9056d 0x259c12d826d0e72 0x1b401a804f0102)) (q (w 0x6e40b18143020a 0xb0c0508069014e 0x1c041806b00ea 0x1e6248029000a) (w 0xa3457780b911b1 0x292c110828719d2 0x3429c81171bde 0x22c0bc833700b2))) (q (q (w 0xc84133809500be 0x1ae41c886370c2e 0xa40b180d50d76 0x15c16d864b02be) (w 0x150c008400d800e 0x1fa444688831b6a 0x344118db91102 0xa401a805702c6)) (q (w 0x8a006c00702be 0x185c54980951496 0xfc06a86bb0c6e 0xb6c325815f00ae) (w 0x36624800d000e 0x122008c08d0581 0x93421e81c5066e 0x2dc216809500be)))) (q (q (q (w 0x18dc30b832104ce 0x2b435c8391100a 0xb6c07580030d76 0x1400680fb000e) (w 0x66431c819c8007 0x155c003c0031d96 0xec021400d8006 0x25c217802b022e)) (q (w 0x312467b88a701e2 0x22cc0b188ad04c6 0x34161887b1152 0x392c72e88d68043) (w 0x1ca472083828047 0x259c50287390136 0x8e1838023074a 0x3ba012c1631892))) (q (q (w 0x26c25c80f50f72 0x239442e88df11ae 0x15ac077402b860e 0xc1c4e385591c82) (w 0x259c39e8a17002a 0x23c03f80c2802b 0x30407f82c9002a 0x24bc0488a17002e)) (q (w 0x259c39c873b0e7a 0x58c183802b074a 0x34012811f1892 0x4ea00ac0210586) (w 0xc1c4408db501ea 0x17bc6248885107e 0x544418887111a 0x3416181630042))))))) (q (q (q (q (q (w 0x98c2f78018802b 0x8cc419883912ce 0x3400a88271046 0x2c401a81630586) (w 0x158c003400d8052 0x5600680078006 0x18c4013801d141d 0xc09681630c86)) (q (w 0x17bc38940178586 0x33c00b4019915e 0xc453812d0032 0x22b413180151166) (w 0x58c43d800d0586 0x124c017874a802f 0x1bec38e82e905fa 0x154044880b1926))) (q (q (w 0xc0b1812d0f96 0x21ec4568263002e 0x5e00682c302c6 0x11c27480531acd) (w 0x2e8401a8023022e 0x58c2a880d50516 0x34001812d0586 0x128a00ec017002a)) (q (w 0xaac35d8627009a 0x222438886430c62 0xc34154801f0d9e 0x1f1c1f88eab07ba) (w 0x1ce40968eed018a 0x1bec4828a170e3a 0x36e444088071926 0x221444680a9110e)))) (q (q (q (w 0xc0b1801d107e 0x5c00a800d0586 0x92415540159892 0x19c39287150682) (w 0x21c04280ed0002 0x1ca4174895d0706 0xf740c28739125e 0xc1400382331072)) (q (w 0x34001812d0f7e 0x20cc1318827103a 0x58c00a88231b46 0x3c02000c0050162) (w 0x28c1d2884f0b4e 0x3414030809d00a2 0x4c401a815905b2 0x19402d820f02c6))) (q (q (w 0x403980030002 0x98c00c400781f6 0x21ec45688b3114e 0x273c487803c801b) (w 0x1f742bb8010802b 0x4672588d71036 0x15dc4ce8d6f11a1 0x2e6c020873f0bde)) (q (w 0x1a6449783a512ce 0x221c2bb8300802f 0x4400b8881100e 0xc0528035002a) (w 0x3414684930002 0x3ec00381630586 0x1e01480051892 0x84c001855102b9))))) (q (q (q (q (w 0x360018001000e 0x2f4005824300bd 0x84c03e800d164a 0x1e0018001000e) (w 0xc403781690095 0x6c02e81390066 0x4bc05a83931956 0xc000800700d2)) (q (w 0x101c4db80768003 0x2f9a003c0010006 0x1f544fa8e4101b2 0x1974217879f0f2a) (w 0xa740bc82fd08ca 0x10b404a8405053e 0x185c03b80b7125a 0xe44190862d0c6e))) (q (q (w 0x3ac35c86bb100a 0xa414684eb006a 0x33a400282db00ae 0xc00080bb02c6) (w 0x35400340058586 0x400180050422 0x8ac0c040059892 0x60008003000a)) (q (w 0x2400040038836 0x1e20c8000800b 0x2004c00f0001 0x17bc016400b8026) (w 0x98c33f833f1196 0x21fc049825f05a6 0xb0c45f877700f6 0x2400380030002)))) (w 0xa40b180050016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h45 h55 h61 h94 h95 h107 h109 h114 h117 h123 h126 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z795,Z1649,Z2683⟩,⟨⟨Z300,Z4038,Z300,Z300⟩,Z967,(R u98 Z1932 98),(R (R Z2990 u57 57) u62 62)⟩,⟨(R u65 Z450 65),Z1186,(R u34 Z2134 34),Z3488⟩,⟨(R u45 Z631 45),(R (R Z1364 u31 31) u59 59),(R u126 Z2369 126),Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3963,(R u65 Z115 65),(R u65 Z115 65)⟩,Z817,(R u98 Z1730 98),(R u117 Z2745 117)⟩,⟨⟨Z330,(R Z4063 u29 29),Z330,Z330⟩,(R u82 Z1010 82),(R (R Z1984 u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨Z529,Z1217,(R u107 Z2201 107),Z3543⟩,⟨Z701,Z1399,(R (R Z2459 u47 47) u64 64),Z3847⟩⟩,⟨⟨⟨Z177,Z3984,Z177,Z177⟩,(R u82 (R u65 Z859 65) 82),(R u107 Z1790 107),(R u126 Z2799 126)⟩,⟨⟨Z350,Z4095,Z350,Z350⟩,Z1076,Z2026,(R u127 Z3260 127)⟩,⟨(R u107 Z556 107),(R (R Z1260 u29 29) u57 57),Z2241,Z3619⟩,⟨(R (R Z749 u31 31) u47 47),Z1428,(R Z2538 u114 114),Z3898⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4017,(R u65 Z233 65),(R u65 Z233 65)⟩,Z934,(R u98 Z1840 98),Z2895⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,Z1135,Z2056,Z3341⟩,⟨Z601,(R u18 Z1297 18),Z2267,Z3726⟩,⟨Z779,Z1490,Z2639,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3945 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2693⟩,⟨⟨Z308,Z4046,Z308,Z308⟩,(R u18 Z972 18),(R u98 Z1942 98),(R u126 Z2997 126)⟩,⟨(R Z484 u2 2),Z1192,(R u98 Z2148 98),Z3495⟩,⟨Z647,Z1370,(R u126 Z2375 126),Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3967,(R u65 Z125 65),(R u65 Z125 65)⟩,Z821,(R u98 Z1736 98),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,Z1023,Z2003,Z3117⟩,⟨Z541,Z1224,(R u107 Z2211 107),Z3572⟩,⟨Z710,Z1404,Z2465,Z3858⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u18 Z894 18),(R u34 Z1801 34),(R u127 Z2841 127)⟩,⟨⟨Z382,Z4099,Z382,Z382⟩,(R u18 Z1083 18),Z2040,Z3319⟩,⟨Z565,Z1267,(R u107 Z2252 107),Z3635⟩,⟨Z754,Z1433,(R u34 (R u18 Z2561 18) 34),(R Z3902 u29 29)⟩⟩,⟨⟨⟨Z244,Z4021,Z244,Z244⟩,Z949,(R u45 Z1854 45),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4155 u57 57),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1154 u31 31) u55 55),Z2060,Z3399⟩,⟨Z610,(R u18 Z1308 18),(R u61 (R u45 Z2284 45) 61),Z3756⟩,⟨Z783,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2645 u123 123),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,(R u34 (R u1 Z1666 1) 34),(R Z2699 u114 114)⟩,⟨⟨Z315,(R Z4051 u29 29),Z315,Z315⟩,(R u18 Z985 18),(R u98 Z1949 98),(R u126 Z3004 126)⟩,⟨Z501,Z1202,(R u98 Z2157 98),Z3517⟩,⟨Z658,(R (R Z1389 u95 95) u123 123),(R u127 Z2418 127),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3973,(R u65 Z129 65),(R u65 Z129 65)⟩,Z825,(R Z1768 u43 43),(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨Z341,(R Z4076 u57 57),Z341,Z341⟩,Z1057,Z2010,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u107 Z545 107),Z1228,(R (R u107 Z2219 107) u123 123),Z3579⟩,⟨(R Z720 u94 94),Z1413,(R Z2482 u128 128),Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4000,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z903 82),(R u98 Z1826 98),(R u127 Z2849 127)⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,(R u18 Z1095 18),Z2044,Z3324⟩,⟨Z588,Z1277,(R u107 Z2256 107),Z3642⟩,⟨(R Z771 u95 95),Z1439,(R (R Z2619 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨Z281,Z4028,Z281,Z281⟩,Z953,(R u117 Z1894 117),Z2947⟩,⟨⟨(R u65 Z434 65),(R Z4165 u57 57),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1162,Z2064,Z3434⟩,⟨Z614,(R u82 Z1328 82),Z2329,Z3762⟩,⟨Z787,Z1514,Z2655,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3958 u57 57),(R u1 Z89 1),(R u1 Z89 1)⟩,Z813,(R u98 (R u65 Z1694 65) 98),(R u117 Z2732 117)⟩,⟨⟨Z319,(R Z4057 u29 29),Z319,Z319⟩,(R u82 Z1000 82),Z1971,Z3091⟩,⟨Z513,Z1213,Z2166,Z3536⟩,⟨(R Z669 u109 109),(R (R Z1393 u95 95) u123 123),Z2435,Z3829⟩⟩,⟨⟨⟨Z172,Z3979,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),Z1779,(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z345,Z4085,Z345,Z345⟩,(R u117 Z1064 117),Z2019,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z550,Z1232,Z2223,Z3614⟩,⟨Z724,Z1424,(R Z2487 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4011 u57 57),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R u82 Z1114 82),Z2052,Z3333⟩,⟨Z594,Z1286,Z2261,Z3683⟩,⟨(R Z775 u95 95),Z1443,Z2630,Z3914⟩⟩,⟨⟨⟨Z293,(R Z4034 u29 29),Z293,Z293⟩,Z963,(R u34 Z1912 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z443 65),(R Z1180 u95 95),(R Z2115 u109 109),Z3463⟩,⟨Z618,Z1341,Z2342,Z3769⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),Z2679,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3942,(R u65 Z24 65),(R u65 Z24 65)⟩,Z796,(R (R Z1653 u94 94) u95 95),Z2690⟩,⟨⟨Z302,Z4041,Z302,Z302⟩,Z969,(R u98 Z1936 98),(R u126 Z2992 126)⟩,⟨(R u65 Z452 65),Z1187,(R u34 Z2135 34),Z3489⟩,⟨(R u45 Z633 45),(R (R Z1366 u31 31) u59 59),Z2370,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3964,(R u65 Z116 65),(R u65 Z116 65)⟩,Z818,(R u98 Z1731 98),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,(R u82 Z1011 82),Z1988,Z3111⟩,⟨(R Z534 u43 43),Z1218,(R u107 Z2203 107),Z3555⟩,⟨Z702,Z1400,(R (R Z2460 u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨Z184,(R Z3985 u29 29),Z184,Z184⟩,(R u82 (R u65 Z862 65) 82),(R u107 Z1792 107),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z351,Z4096,Z351,Z351⟩,(R u18 Z1077 18),Z2028,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u107 Z557 107),Z1262,Z2242,Z3620⟩,⟨(R (R Z750 u31 31) u47 47),Z1429,(R u34 (R u18 Z2551 18) 34),Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4018 u29 29),(R u65 Z237 65),(R u65 Z237 65)⟩,Z935,(R u98 Z1841 98),Z2898⟩,⟨⟨Z405,(R Z4147 u57 57),Z405,Z405⟩,(R Z1150 u31 31),Z2057,Z3378⟩,⟨Z605,(R u18 Z1299 18),Z2268,Z3729⟩,⟨Z780,(R (R Z1494 u94 94) u95 95),(R Z2641 u123 123),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,Z806,(R (R Z1657 u95 95) u128 128),(R Z2695 u114 114)⟩,⟨⟨Z309,(R Z4047 u57 57),Z309,Z309⟩,(R u18 Z973 18),(R u98 Z1943 98),(R u126 Z2998 126)⟩,⟨Z486,Z1197,(R u98 Z2151 98),Z3496⟩,⟨Z650,Z1375,(R Z2377 u109 109),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3968,(R u65 Z126 65),(R u65 Z126 65)⟩,Z822,(R u98 Z1739 98),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z335,Z4071,Z335,Z335⟩,(R (R Z1048 u29 29) u53 53),Z2005,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u107 Z542 107),Z1225,(R u107 Z2214 107),Z3575⟩,⟨Z715,Z1407,Z2468,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3992,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z383,Z4100,Z383,Z383⟩,(R u18 Z1087 18),Z2041,Z3320⟩,⟨Z573,Z1268,(R u107 Z2253 107),Z3637⟩,⟨Z757,Z1436,Z2594,Z3903⟩⟩,⟨⟨⟨Z262,Z4022,Z262,Z262⟩,Z950,(R u45 Z1867 45),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),Z2061,Z3418⟩,⟨Z611,(R u82 Z1316 82),(R u61 (R u45 Z2286 45) 61),Z3758⟩,⟨Z784,(R (R Z1498 u94 94) u125 125),(R Z2646 u123 123),(R Z3924 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,(R u34 (R u1 Z1669 1) 34),(R u117 Z2727 117)⟩,⟨⟨Z316,(R Z4052 u29 29),Z316,Z316⟩,(R u82 Z997 82),(R u98 Z1950 98),(R u126 Z3010 126)⟩,⟨(R Z509 u66 66),Z1210,(R u98 Z2160 98),Z3519⟩,⟨(R Z666 u109 109),(R (R Z1390 u95 95) u123 123),(R u127 (R u107 Z2425 107) 127),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,Z827,(R Z1770 u43 43),(R u117 Z2782 117)⟩,⟨⟨Z342,Z4077,Z342,Z342⟩,(R u117 Z1058 117),Z2011,(R u126 Z3220 126)⟩,⟨Z546,Z1229,(R (R u107 Z2220 107) u123 123),Z3582⟩,⟨(R Z721 u94 94),Z1418,(R Z2484 u128 128),Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4006,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z906 82),(R u98 Z1827 98),(R u127 Z2850 127)⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,(R u82 Z1103 82),Z2045,Z3325⟩,⟨Z590,Z1280,(R u107 Z2257 107),Z3644⟩,⟨Z772,Z1440,(R (R Z2620 u55 55) u59 59),Z3909⟩⟩,⟨⟨⟨Z282,Z4030,Z282,Z282⟩,Z960,(R Z1900 u109 109),Z2948⟩,⟨(R u65 Z437 65),Z1165,(R u107 Z2093 107),Z3437⟩,⟨Z615,(R u82 Z1329 82),(R u45 Z2330 45),Z3763⟩,⟨Z788,(R (R Z1525 u29 29) u62 62),Z2664,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R u98 (R u65 Z1695 65) 98),(R u117 Z2733 117)⟩,⟨⟨Z320,(R Z4059 u29 29),Z320,Z320⟩,(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨Z517,Z1214,(R u107 Z2197 107),Z3539⟩,⟨(R Z670 u109 109),Z1394,Z2448,Z3830⟩⟩,⟨⟨⟨Z174,Z3981,Z174,Z174⟩,(R u18 (R u1 Z836 1) 18),(R u107 Z1780 107),(R u126 Z2793 126)⟩,⟨⟨Z347,Z4086,Z347,Z347⟩,(R u117 Z1065 117),Z2020,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u107 Z551 107),Z1233,Z2235,Z3616⟩,⟨Z735,Z1425,Z2488,Z3895⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4012 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,Z917,(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,(R u82 Z1115 82),Z2053,Z3335⟩,⟨Z595,Z1288,Z2262,Z3684⟩,⟨(R Z776 u95 95),Z1444,Z2632,(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4035,(R Z296 u66 66),(R Z296 u66 66)⟩,Z964,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z446 65),(R Z1181 u95 95),Z2117,Z3464⟩,⟨Z619,Z1349,Z2344,Z3771⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),Z2680,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2691⟩,⟨⟨Z303,Z4042,Z303,Z303⟩,Z970,(R u98 Z1937 98),Z2994⟩,⟨Z455,Z1190,(R u34 Z2137 34),Z3491⟩,⟨Z645,(R (R Z1367 u31 31) u59 59),(R u126 Z2371 126),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3965 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,Z819,(R u98 Z1732 98),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,(R u82 Z1012 82),Z1990,Z3112⟩,⟨(R Z536 u43 43),Z1222,(R u107 Z2207 107),Z3559⟩,⟨Z704,Z1401,(R Z2461 u64 64),Z3849⟩⟩,⟨⟨⟨Z185,(R Z3986 u29 29),Z185,Z185⟩,(R u82 (R u65 Z864 65) 82),Z1795,(R u127 Z2837 127)⟩,⟨⟨Z377,(R Z4097 u57 57),Z377,Z377⟩,(R u18 Z1081 18),Z2031,Z3317⟩,⟨(R u107 Z558 107),Z1264,(R Z2247 u43 43),Z3632⟩,⟨Z751,Z1430,(R u34 (R u18 Z2557 18) 34),Z3900⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,Z941,Z1850,(R Z2906 u128 128)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R (R Z1151 u31 31) u55 55),Z2058,Z3395⟩,⟨Z607,(R u18 Z1303 18),Z2269,Z3733⟩,⟨Z781,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2642 u123 123),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,Z807,Z1659,(R Z2696 u114 114)⟩,⟨⟨Z310,Z4048,Z310,Z310⟩,(R u18 Z981 18),(R u98 Z1944 98),Z3001⟩,⟨Z497,Z1199,(R u98 Z2152 98),Z3498⟩,⟨Z652,Z1381,(R u127 (R u107 Z2414 107) 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,Z823,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2753⟩,⟨⟨Z336,Z4073,Z336,Z336⟩,Z1051,Z2008,(R (R Z3119 u123 123) u128 128)⟩,⟨Z543,Z1226,(R (R u107 Z2217 107) u123 123),Z3577⟩,⟨(R Z718 u94 94),Z1411,Z2474,Z3861⟩⟩,⟨⟨⟨Z194,Z3993,Z194,Z194⟩,(R u82 Z901 82),(R u34 Z1812 34),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z385,Z4105,Z385,Z385⟩,(R u18 Z1089 18),Z2042,Z3321⟩,⟨Z574,Z1273,(R u107 Z2254 107),Z3639⟩,⟨Z761,Z1437,(R (R Z2615 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4025,(R Z272 u2 2),(R Z272 u2 2)⟩,Z951,(R u117 Z1881 117),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4162 u57 57),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,Z2062,Z3424⟩,⟨Z612,(R u82 Z1322 82),(R u61 (R u45 Z2296 45) 61),Z3760⟩,⟨Z785,(R (R Z1499 u95 95) u125 125),Z2647,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3955,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z811,(R u98 (R u65 Z1689 65) 98),(R u117 Z2729 117)⟩,⟨⟨Z317,(R Z4053 u29 29),Z317,Z317⟩,(R u82 Z998 82),Z1958,(R Z3015 u114 114)⟩,⟨(R Z510 u66 66),Z1211,(R u98 Z2161 98),Z3521⟩,⟨(R Z667 u109 109),(R Z1391 u123 123),(R u127 (R u107 Z2427 107) 127),Z3826⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,Z828,(R u107 Z1777 107),(R u117 Z2783 117)⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,(R u117 Z1059 117),Z2013,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u107 Z547 107),Z1230,(R (R u107 Z2221 107) u123 123),Z3602⟩,⟨(R Z722 u94 94),Z1421,(R Z2485 u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z907 82),(R u98 Z1828 98),(R u127 Z2852 127)⟩,⟨⟨Z395,(R Z4111 u57 57),Z395,Z395⟩,(R u82 Z1108 82),Z2046,Z3327⟩,⟨Z592,Z1282,(R u107 Z2258 107),Z3651⟩,⟨(R Z773 u95 95),Z1441,Z2621,Z3910⟩⟩,⟨⟨⟨Z287,(R Z4031 u57 57),Z287,Z287⟩,Z961,Z1905,Z2958⟩,⟨(R u65 Z440 65),(R Z1177 u95 95),(R u107 Z2094 107),Z3439⟩,⟨Z616,(R u82 Z1334 82),(R u45 Z2331 45),Z3764⟩,⟨Z789,Z1606,Z2665,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,Z815,(R u34 Z1723 34),(R u117 Z2736 117)⟩,⟨⟨Z328,(R Z4061 u29 29),Z328,Z328⟩,(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨Z518,Z1215,(R u107 Z2198 107),Z3540⟩,⟨Z671,Z1395,(R (R Z2456 u47 47) u64 64),Z3831⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,(R u18 (R u1 Z838 1) 18),(R u107 Z1781 107),(R u126 Z2794 126)⟩,⟨⟨Z348,Z4091,Z348,Z348⟩,(R u117 Z1069 117),Z2021,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u107 Z554 107),Z1234,Z2236,Z3617⟩,⟨(R (R Z747 u31 31) u47 47),Z1426,(R (R Z2513 u53 53) u57 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4013,(R u65 Z231 65),(R u65 Z231 65)⟩,Z922,(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,(R Z4138 u57 57),Z402,Z402⟩,(R u82 Z1121 82),Z2054,Z3337⟩,⟨Z597,(R u18 Z1290 18),Z2265,Z3686⟩,⟨Z777,Z1445,Z2633,Z3916⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4036,(R Z298 u66 66),(R Z298 u66 66)⟩,Z965,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z447 65),Z1182,(R u34 Z2128 34),Z3465⟩,⟨Z620,(R Z1362 u31 31),(R u126 Z2367 126),Z3773⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),Z2681,(R Z3937 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2692⟩,⟨⟨Z306,Z4044,Z306,Z306⟩,(R u18 Z971 18),(R u98 Z1938 98),Z2995⟩,⟨Z459,Z1191,(R u98 Z2145 98),Z3493⟩,⟨Z646,Z1369,(R u126 Z2374 126),Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3966,(R u65 Z118 65),(R u65 Z118 65)⟩,Z820,(R u98 Z1735 98),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z333,Z4067,Z333,Z333⟩,Z1021,Z1999,Z3113⟩,⟨Z539,Z1223,(R u107 Z2209 107),Z3560⟩,⟨Z706,Z1403,Z2463,Z3854⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,(R u82 (R u65 Z866 65) 82),Z1799,(R u127 Z2840 127)⟩,⟨⟨Z378,(R Z4098 u57 57),Z378,Z378⟩,(R u18 Z1082 18),Z2039,Z3318⟩,⟨Z559,Z1265,(R u107 Z2250 107),Z3633⟩,⟨Z752,Z1432,(R u34 (R u18 Z2560 18) 34),Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,Z948,Z1852,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1153 u31 31) u55 55),Z2059,Z3397⟩,⟨Z608,(R u18 Z1306 18),Z2275,Z3741⟩,⟨Z782,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2643,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3948,(R u65 Z30 65),(R u65 Z30 65)⟩,Z808,(R u34 (R u1 Z1663 1) 34),(R Z2697 u114 114)⟩,⟨⟨Z314,(R Z4050 u29 29),Z314,Z314⟩,(R u18 Z984 18),(R u98 Z1948 98),(R u126 Z3003 126)⟩,⟨Z498,Z1200,(R u98 Z2154 98),Z3500⟩,⟨Z656,(R Z1388 u95 95),(R u127 Z2416 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,Z824,Z1746,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z340,Z4075,Z340,Z340⟩,(R u117 Z1053 117),Z2009,(R (R Z3120 u123 123) u128 128)⟩,⟨Z544,Z1227,(R u107 Z2218 107),Z3578⟩,⟨Z719,Z1412,Z2476,Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z902 82),(R u34 Z1813 34),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,(R u18 Z1094 18),Z2043,Z3323⟩,⟨Z585,Z1274,(R u107 Z2255 107),Z3641⟩,⟨Z763,Z1438,(R (R Z2616 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨Z275,Z4026,Z275,Z275⟩,Z952,(R u117 Z1888 117),Z2946⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1161,Z2063,Z3432⟩,⟨Z613,(R u82 Z1323 82),(R (R u45 Z2298 45) u47 47),Z3761⟩,⟨Z786,Z1512,Z2652,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3957,Z88,Z88⟩,Z812,(R u98 (R u65 Z1692 65) 98),(R u117 Z2730 117)⟩,⟨⟨Z318,(R Z4056 u29 29),Z318,Z318⟩,(R u82 Z999 82),Z1959,Z3071⟩,⟨Z512,Z1212,(R u98 Z2163 98),Z3524⟩,⟨(R Z668 u109 109),(R (R Z1392 u95 95) u123 123),(R u127 Z2428 127),Z3828⟩⟩,⟨⟨⟨Z141,(R Z3978 u57 57),Z141,Z141⟩,Z829,Z1778,(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,Z1063,Z2016,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨(R u107 Z548 107),Z1231,(R (R u107 Z2222 107) u123 123),Z3613⟩,⟨(R Z723 u94 94),Z1423,(R Z2486 u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z910 82),(R u98 Z1829 98),Z2859⟩,⟨⟨Z399,Z4112,Z399,Z399⟩,(R u82 Z1109 82),Z2051,Z3328⟩,⟨Z593,Z1285,(R u107 Z2259 107),Z3680⟩,⟨(R Z774 u95 95),Z1442,Z2627,Z3912⟩⟩,⟨⟨⟨Z288,Z4032,Z288,Z288⟩,Z962,(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z441 65),(R Z1179 u95 95),(R u107 Z2106 107),Z3460⟩,⟨Z617,(R Z1337 u94 94),(R u45 Z2333 45),Z3765⟩,⟨Z790,Z1617,Z2678,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,(R u34 (R Z1729 u2 2) 34),(R u117 Z2739 117)⟩,⟨⟨Z329,(R (R Z4062 u29 29) u57 57),Z329,Z329⟩,(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨Z524,Z1216,(R u107 Z2200 107),Z3542⟩,⟨Z681,Z1398,(R (R Z2458 u47 47) u64 64),Z3832⟩⟩,⟨⟨⟨Z176,Z3983,Z176,Z176⟩,(R u18 (R u1 Z840 1) 18),(R u107 Z1789 107),Z2795⟩,⟨⟨Z349,Z4092,Z349,Z349⟩,Z1070,Z2025,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z555,Z1235,Z2240,Z3618⟩,⟨(R (R Z748 u31 31) u47 47),Z1427,(R u117 Z2525 117),Z3897⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4014,(R u65 Z232 65),(R u65 Z232 65)⟩,Z926,(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1129,Z2055,Z3339⟩,⟨Z599,(R u18 Z1293 18),Z2266,Z3688⟩,⟨Z778,Z1446,Z2636,Z3918⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4037,(R Z299 u66 66),(R Z299 u66 66)⟩,Z966,(R u34 Z1922 34),Z2965⟩,⟨(R u65 Z449 65),Z1184,(R u34 Z2131 34),Z3467⟩,⟨(R u45 Z622 45),(R (R Z1363 u31 31) u59 59),Z2368,Z3774⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),Z2682,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
