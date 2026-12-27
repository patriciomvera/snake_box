import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577883 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16174817449) (lf 5973385241) (lf 86871082516496)) (node (lf 10134659219) (lf 12550758555) (lf 827491) (lf 126454441230366)) (node (lf 120409073885339) (lf 127008023109831) (lf 7449927759) (lf 12483117114)) (node (lf 1482925) (lf 7583965257) (lf 16242131130) (lf 1876074))) (node (node (lf 11476770955) (lf 1089973376418857106) (lf 1794139) (lf 9664692240)) (node (lf 117108525703317) (lf 103916399599773) (lf 127558852821190) (lf 15436374118)) (node (lf 121508719730843) (lf 15638143177) (lf 531487984525656114) (lf 136352327729216)) (node (lf 7046766601) (lf 102157552558725185994768402) (lf 576525630872207422) (lf 1015914))) (node (node (lf 774704907479523466) (lf 65424767508531) (lf 8389369941) (lf 131951596797976)) (node (lf 117658348609682) (lf 4228243487) (lf 128108608430249) (lf 119858445107246)) (node (lf 18144022470681) (lf 6241787981) (lf 1117027413064843444) (lf 16643981379)) (node (lf 837764100167843978) (lf 14564368595) (lf 3178789) (lf 837764100167843978))) (node (node (lf 113811198697611) (lf 94300641436780481642561560) (lf 6376087583) (lf 10469851164)) (node (lf 972878684850651272) (lf 1859779) (lf 1941613) (lf 827446)) (node (lf 4362346521) (lf 4058707078566841466894) (lf 66528305946681) (lf 126458199326806)) (node (lf 11745419407) (lf 119311441748167) (lf 3277139) (lf 11745419407)))) (node (node (node (lf 1335443) (lf 1080969475363537064) (lf 103972048106303450790821912) (lf 102264245534736)) (node (lf 10403111059) (lf 35738222026781) (lf 1876195) (lf 136350046027806)) (node (lf 120407194820747) (lf 5436416071) (lf 62129856946257) (lf 12483264570)) (node (lf 1368103) (lf 132505178595529) (lf 576529479565541436) (lf 16643981413))) (node (node (lf 13624270987) (lf 7852236853) (lf 423388398255423514) (lf 95667712540696)) (node (lf 1237015) (lf 864795044787683484) (lf 127008761233574) (lf 16241680498)) (node (lf 990878240020267148) (lf 1663051) (lf 16309313747) (lf 14362001475)) (node (lf 1515689) (lf 118211795902611) (lf 8658067521) (lf 136355683172466))) (node (node (lf 25840603766799) (lf 4353710855362368126998) (lf 8389369885) (lf 86871887822876)) (node (lf 101715094462613) (lf 576496490592567328) (lf 136904835670185) (lf 11677810734)) (node (lf 35736342749209) (lf 15906480331) (lf 8121147447) (lf 117661569302606)) (node (lf 1548461) (lf 14832836821) (lf 3309863) (lf 1548461))) (node (node (lf 927837191354318991) (lf 106115288604825) (lf 6241853473) (lf 10469998620)) (node (lf 50031738724379) (lf 1745091) (lf 68726792233005) (lf 16107044918)) (node (lf 1368227) (lf 113813078204559) (lf 4722911483302723125304) (lf 136353804124246)) (node (lf 11745468561) (lf 118761685926086) (lf 3309923) (lf 11745468561)))) (node (node (node (lf 92919001391241) (lf 32439284441139) (lf 119311441666201) (lf 117657408552976)) (node (lf 14161240211) (lf 68723570860077) (lf 1892455) (lf 1335350)) (node (lf 8043618172539944263826) (lf 5436416009) (lf 576522882093219920) (lf 117660629778496)) (node (lf 88859811084653856798556166) (lf 132505178546321) (lf 1056863) (lf 15435907174))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 14698504347) (lf 10201096216)) (node (lf 47832447049751) (lf 4362592311) (lf 108807456308923179341512744) (lf 1335420)) (node (lf 990895282651824268) (lf 113813212455051) (lf 112434528969722038816768052) (lf 1876163)) (node (lf 15637749897) (lf 133605092909203) (lf 1056881) (lf 15637749897))) (node (node (lf 87420906365067) (lf 35737953558581) (lf 121510666338460) (lf 102265050841116)) (node (lf 119309428007063) (lf 1597507) (lf 61030211084363) (lf 11677958190)) (node (lf 4362346527) (lf 15906611405) (lf 7986798679) (lf 126457662455886)) (node (lf 15906349229) (lf 14832803989) (lf 3350935) (lf 15906349229))) (node (node (lf 14026940559) (lf 864792845361676440) (lf 576512435256164384) (lf 102265185058846)) (node (lf 87421711769747) (lf 1876173) (lf 130307430383788) (lf 105565599039546)) (node (lf 434221) (lf 114363102445710) (lf 136905574121656) (lf 126458467762266)) (node (lf 16174669993) (lf 118211594469526) (lf 3309933) (lf 16174669993)))) (node (node (node (lf 109962438312073) (lf 133602810945683) (lf 1117012018962530504) (lf 9664544784)) (node (lf 99516071190675) (lf 106115557187765) (lf 4353927053985891008550) (lf 1597603)) (node (lf 1286173) (lf 15638012103) (lf 64329148424243) (lf 126456722931776)) (node (lf 126455515504802) (lf 1080978823225868432) (lf 974911) (lf 15436054630))) (node (node (lf 112710479093899) (lf 12685058197) (lf 6241869901) (lf 119856968712216)) (node (lf 118208171532435) (lf 4228341807) (lf 132506789404873) (lf 11677491246)) (node (lf 10671571094) (lf 981896882577490058) (lf 134706483601589) (lf 1597546)) (node (lf 102815948431499) (lf 8929206032956583854226) (lf 3187075) (lf 102815948431499))) (node (node (lf 113810124972175) (lf 66524816023607) (lf 778319) (lf 117658213859356)) (node (lf 972861642219094152) (lf 811075) (lf 495455339820105802) (lf 1597494)) (node (lf 2214830097) (lf 1695823) (lf 2039929) (lf 136353267253326)) (node (lf 495430047025643534) (lf 4353854988144777773126) (lf 3293509) (lf 495430047025643534))) (node (node (lf 936828446616682632) (lf 279256166205636634) (lf 106993846205060452603936802) (lf 113260301500446)) (node (lf 102814874558611) (lf 56630687948871) (lf 7584210991) (lf 117660227125306)) (node (lf 1482915) (lf 7583965263) (lf 1121530463204868280) (lf 136354072559706)) (node (lf 12953428113) (lf 8120901719) (lf 3187075) (lf 12953428113))))) (node (node (node (node (lf 1204363) (lf 16174620817) (lf 8120901705) (lf 10939924496)) (node (lf 10403094675) (lf 846779546229620890) (lf 860261) (lf 10604068894)) (node (lf 102815008776339) (lf 963883583378350274) (lf 7449927727) (lf 131953878499386)) (node (lf 1876141) (lf 7583965201) (lf 68727329366109) (lf 16107044965))) (node (node (lf 13624254603) (lf 7852171315) (lf 423388948615282762) (lf 85772107743256)) (node (lf 117110136348821) (lf 106115557138589) (lf 127558852821158) (lf 868387)) (node (lf 103914386137229) (lf 14564270217) (lf 16443662563) (lf 12885917760)) (node (lf 1384615) (lf 102158438002440724053245970) (lf 8658067577) (lf 133057014022256))) (node (node (lf 918828891648401546) (lf 65424767508519) (lf 6241820701) (lf 133051108442136)) (node (lf 1253401) (lf 1581121) (lf 136905372803273) (lf 11677769774)) (node (lf 35736342749213) (lf 7315529805) (lf 8121147507) (lf 16644595832)) (node (lf 7315365933) (lf 14832804051) (lf 3195173) (lf 7315365933))) (node (node (lf 113811198828687) (lf 106115288703129) (lf 6376054815) (lf 131951865233436)) (node (lf 1269787) (lf 11953940565911115726914) (lf 68727060930667) (lf 1876022)) (node (lf 4362346513) (lf 4058707078016750108686) (lf 66527500640313) (lf 14362165334)) (node (lf 96218744414351) (lf 119311441748119) (lf 3211609) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 1080959579624636560) (lf 136903762043093) (lf 105562780467216)) (node (lf 12013723795) (lf 68723839311931) (lf 1908965) (lf 10604216350)) (node (lf 120409073901723) (lf 7047028807) (lf 4722875450107926216784) (lf 12885450816)) (node (lf 30239724216359) (lf 114912858284177) (lf 576529479028670524) (lf 16644874360))) (node (node (lf 11476885643) (lf 12416622771) (lf 14832853203) (lf 10200989720)) (node (lf 30238650343447) (lf 864795044787617948) (lf 1908841) (lf 16643981347)) (node (lf 990895282651873428) (lf 58829979639883) (lf 1099011914909499570) (lf 14362894422)) (node (lf 1384585) (lf 120410819158163) (lf 8658034801) (lf 16241361010))) (node (node (lf 43432789811215) (lf 4353710855362368028694) (lf 121510733455517) (lf 10940022812)) (node (lf 119307280507029) (lf 576496490592534560) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 2214846489) (lf 13758980237) (lf 7986896999) (lf 119860592590926)) (node (lf 1417357) (lf 16443449557) (lf 3277107) (lf 1417357))) (node (node (lf 1187857) (lf 136902151184553) (lf 576512435524665424) (lf 10940039198)) (node (lf 32437673615379) (lf 1679561) (lf 110016382146554406048989228) (lf 16241279030)) (node (lf 1400995) (lf 114363102478534) (lf 136905641107641) (lf 14362312790)) (node (lf 16174669997) (lf 972895731106496662) (lf 3211625) (lf 16174669997)))) (node (node (node (lf 110511187435657) (lf 63225878470707) (lf 136903762043033) (lf 119856431841296)) (node (lf 14161436819) (lf 68723570860061) (lf 61029808365639) (lf 12483584058)) (node (lf 8043618172539944263818) (lf 7047159881) (lf 16175145169) (lf 119859653066816)) (node (lf 127005338443943) (lf 941365585509941392) (lf 1056831) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 12685090997) (lf 990912328639266970) (lf 13087473688)) (node (lf 87421443301523) (lf 4362592303) (lf 108807751456828358694338600) (lf 11677384750)) (node (lf 1302559) (lf 120410282221707) (lf 112434676543674628493180980) (lf 15435874371)) (node (lf 58827831894059) (lf 8929206034056162730178) (lf 8657969217) (lf 58827831894059))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 121510666272924) (lf 105563585773596)) (node (lf 119307280490633) (lf 581699) (lf 61030211084331) (lf 12482723894)) (node (lf 35736342732825) (lf 14832738445) (lf 7986798647) (lf 13825294414)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3178821) (lf 1433647))) (node (node (lf 9731940489) (lf 1116998273120764072) (lf 576511335744536608) (lf 105563719991326)) (node (lf 87421711769739) (lf 1876181) (lf 7584211051) (lf 12482797626)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 136905573990584) (lf 14630600794)) (node (lf 12953444497) (lf 1777753) (lf 3285391) (lf 12953444497)))) (node (node (node (lf 5033517067) (lf 837768498751226002) (lf 977398781112287384) (lf 131951059927056)) (node (lf 117108257235091) (lf 106115557187757) (lf 128108608643271) (lf 13825761358)) (node (lf 86322065875085) (lf 13490512009) (lf 531488535422451794) (lf 12885770304)) (node (lf 3825541159) (lf 1728595) (lf 909407) (lf 16107044970))) (node (node (lf 95118293082253) (lf 16443220149) (lf 8389369947) (lf 15369175064)) (node (lf 86871620378770) (lf 4228341791) (lf 132506789404841) (lf 13087653934)) (node (lf 10671571086) (lf 981897982089117834) (lf 136905641074869) (lf 16107044931)) (node (lf 102816082649227) (lf 8929206034056095482002) (lf 3285391) (lf 102816082649227))) (node (node (lf 113811198713999) (lf 66524279136297) (lf 778271) (lf 119857237147676)) (node (lf 972878684850667668) (lf 1630403) (lf 495455339820105770) (lf 13825065014)) (node (lf 4362346525) (lf 44535523139655) (lf 66528440393817) (lf 13825441870)) (node (lf 4058562945234340462606) (lf 4353854988144777773078) (lf 3342661) (lf 4058562945234340462606))) (node (node (lf 1204243) (lf 279256166205571098) (lf 106994141352965631956762658) (lf 117658348077086)) (node (lf 120407060603027) (lf 118211393167559) (lf 7449960551) (lf 119859250413626)) (node (lf 1417385) (lf 5436465169) (lf 1990875) (lf 14630748250)) (node (lf 16174817453) (lf 5973401625) (lf 3219847) (lf 16174817453))))) (node (node (node (node (lf 1335435) (lf 16174817425) (lf 5973286937) (lf 95667175669776)) (node (lf 12013707411) (lf 1548349) (lf 893029) (lf 131951999451166)) (node (lf 120407194820755) (lf 1035941177416278210) (lf 7449731119) (lf 133053390143546)) (node (lf 1876149) (lf 132505178595533) (lf 576529479565672540) (lf 16108003440))) (node (node (lf 10403045515) (lf 4094107701) (lf 423388948615282714) (lf 86871619387416)) (node (lf 954862087250813074) (lf 106115557073053) (lf 1044962122311188646) (lf 1335402)) (node (lf 121508719730837) (lf 15638012041) (lf 16443662547) (lf 13825065027)) (node (lf 12416524455) (lf 120410953392339) (lf 8658067569) (lf 136355548954736))) (node (node (lf 918828892453732493) (lf 65424633258023) (lf 8389369933) (lf 136349643374616)) (node (lf 3246879176145877778440) (lf 576496490592567352) (lf 136905372803241) (lf 15369355310)) (node (lf 2214846493) (lf 14027432139) (lf 8121147495) (lf 1015875)) (node (lf 1417387) (lf 16443416787) (lf 3260709) (lf 1417387))) (node (node (lf 783713206245908618) (lf 136902151184565) (lf 6375989279) (lf 133051376877596)) (node (lf 32437673631771) (lf 1646787) (lf 68726792478797) (lf 15435874358)) (node (lf 319523) (lf 114912858300615) (lf 4722911483303528562776) (lf 131955757547606)) (node (lf 96218677297294) (lf 119311441649815) (lf 3318163) (lf 96218677297294)))) (node (node (node (lf 106663500726410) (lf 1080969475229286544) (lf 119311441764505) (lf 13087408144)) (node (lf 14161207443) (lf 68723570860085) (lf 1941733) (lf 11678277678)) (node (lf 120409073868947) (lf 5973352521) (lf 576522882093252712) (lf 13087801408)) (node (lf 30239724199943) (lf 132505178595473) (lf 1056887) (lf 1015909))) (node (node (lf 13624369291) (lf 12685058227) (lf 14832853147) (lf 102264782405656)) (node (lf 47830836387863) (lf 851282596235411612) (lf 66528037642343) (lf 16644333688)) (node (lf 990895282651873420) (lf 99739700883462732043010058) (lf 2007157) (lf 14630469699)) (node (lf 1908905) (lf 133605361377491) (lf 1056889) (lf 16644014200))) (node (node (lf 43433863553039) (lf 4353710854812276670486) (lf 121510733389981) (lf 95667980976156)) (node (lf 101715094462601) (lf 12953559225) (lf 9150634525732254580904) (lf 133052584837166)) (node (lf 35736342749201) (lf 14832771277) (lf 7986896983) (lf 13825253454)) (node (lf 1941677) (lf 14564368533) (lf 3211577) (lf 1941677))) (node (node (lf 9731956877) (lf 136902151184537) (lf 576512435524665376) (lf 95668115193886)) (node (lf 32437673615371) (lf 1745097) (lf 132507057627309) (lf 16643981366)) (node (lf 1466531) (lf 936862535504150670) (lf 136904835801273) (lf 14630559834)) (node (lf 12953444521) (lf 118761685926038) (lf 3309929) (lf 12953444521)))) (node (node (node (lf 110512261177481) (lf 92487031319405306755432466) (lf 136903762026649) (lf 15369109520)) (node (lf 7748434236364146507923) (lf 35738221912093) (lf 4353927054535982596166) (lf 12885426211)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 132506990739664) (lf 12885729344)) (node (lf 95668787273890) (lf 1080978823360118928) (lf 974959) (lf 133056342933606))) (node (node (lf 112709673787531) (lf 12416622741) (lf 1810525) (lf 113259898847256)) (node (lf 118207768879251) (lf 4362592287) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 87421510402190) (lf 120410416439435) (lf 136905641320661) (lf 15436636262)) (node (lf 102816082665643) (lf 8043744303020015894674) (lf 1056833) (lf 102816082665643))) (node (node (lf 113809185431691) (lf 35737953558569) (lf 778331) (lf 13087506460)) (node (lf 119309428007061) (lf 614467) (lf 61030076801099) (lf 12885426230)) (node (lf 2214830105) (lf 15906480269) (lf 7986667575) (lf 131955220676686)) (node (lf 495430047025676326) (lf 1761367) (lf 3195205) (lf 495430047025676326))) (node (node (lf 14026940557) (lf 1531963) (lf 1859683) (lf 10603749406)) (node (lf 102815008792731) (lf 1026937276964864194) (lf 7584211047) (lf 13087752250)) (node (lf 1384611) (lf 1712209) (lf 1121530463204868280) (lf 131956025983066)) (node (lf 16174817455) (lf 5973401685) (lf 3309941) (lf 16174817455)))) (node (node (node (lf 9597722763) (lf 1089973376486105250) (lf 1117012018962432152) (lf 133050571571216)) (node (lf 99516339626131) (lf 106115557187741) (lf 128108608413863) (lf 14362632278)) (node (lf 103914386186389) (lf 14564335817) (lf 531488535422451762) (lf 131954281152576)) (node (lf 7046766631) (lf 63227757764691) (lf 909375) (lf 16241279082))) (node (node (lf 112710479126669) (lf 16443154581) (lf 6241869853) (lf 126454038577176)) (node (lf 117657945956498) (lf 4228309039) (lf 136904835915977) (lf 113261375242286)) (node (lf 10671538318) (lf 1679437) (lf 1117027414004498644) (lf 16107724912)) (node (lf 837765199746654370) (lf 7852466261) (lf 3326211) (lf 837765199746654370))) (node (node (lf 96217938911371) (lf 66524279136281) (lf 6376087639) (lf 15369207836)) (node (lf 7969822186296669536392) (lf 1663171) (lf 495455339819909162) (lf 14362001462)) (node (lf 35736342700049) (lf 4058707078566841499718) (lf 66528440393785) (lf 119861129461846)) (node (lf 11745452199) (lf 4353854988144777674774) (lf 3162443) (lf 11745452199))) (node (node (lf 5570256915) (lf 279255615845777434) (lf 1035953273856082082) (lf 119857371365406)) (node (lf 102814874558603) (lf 127007486189767) (lf 7449960527) (lf 15369453626)) (node (lf 1482921) (lf 62127843434513) (lf 1990843) (lf 15436914790)) (node (lf 16174653585) (lf 66526426882073) (lf 83572547584016) (lf 16174653585))))) (node (node (node (node (lf 1597579) (lf 864786797510852752) (lf 8120901657) (lf 9664118800)) (node (lf 14161191059) (lf 35738222026797) (lf 958565) (lf 133051511095326)) (node (lf 102815008776331) (lf 1035945575462789314) (lf 1974385) (lf 136351925076026)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 576529479565672508) (lf 16242221170))) (node (node (lf 11476787339) (lf 7852204085) (lf 423388948615217178) (lf 10939990040)) (node (lf 954862087519248530) (lf 864795044787683500) (lf 127558852591782) (lf 16107462768)) (node (lf 846763051944411276) (lf 8560262142083443769480) (lf 134706483716307) (lf 13826023502)) (node (lf 15637749927) (lf 133605092925651) (lf 1056893) (lf 16107143280))) (node (node (lf 1171471) (lf 4353710855362368127014) (lf 6241755165) (lf 10201563160)) (node (lf 84122774184073) (lf 4722659250934311747616) (lf 132506789159081) (lf 126455514972206)) (node (lf 18144022437905) (lf 14832738507) (lf 8121147479) (lf 1597564)) (node (lf 12684992683) (lf 14295916693) (lf 3326245) (lf 12684992683))) (node (node (lf 927837190414786698) (lf 136901614280857) (lf 6376071249) (lf 136349911810076)) (node (lf 50029859676187) (lf 1679555) (lf 68726792478765) (lf 868406)) (node (lf 811043) (lf 114912858267791) (lf 4722911483303528431672) (lf 133055269191766)) (node (lf 12953444525) (lf 118211661586583) (lf 3162467) (lf 12953444525)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 136903762043081) (lf 113259361976336)) (node (lf 12013756563) (lf 33539064438813) (lf 2007269) (lf 442403)) (node (lf 120409073868939) (lf 7047094345) (lf 576522882093252688) (lf 113262583201856)) (node (lf 56628540203047) (lf 132505178579089) (lf 1056879) (lf 1876092))) (node (node (lf 13624500363) (lf 12148170901) (lf 14698569931) (lf 105563317338136)) (node (lf 47832447000599) (lf 4362592315) (lf 62129454243913) (lf 1015843)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 68727597867123) (lf 14631329882)) (node (lf 15637881001) (lf 120410953375891) (lf 8658034753) (lf 15637881001))) (node (node (lf 43433863667727) (lf 1515577) (lf 121510666338508) (lf 10469425180)) (node (lf 119307280507017) (lf 12953551032) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 2214846481) (lf 14027432077) (lf 7986896951) (lf 15369617486)) (node (lf 12684992653) (lf 16443482325) (lf 3277113) (lf 12684992653))) (node (node (lf 9731956873) (lf 136901614182553) (lf 576512435524599840) (lf 10603642910)) (node (lf 50031738740763) (lf 1745101) (lf 131957302001836) (lf 1015862)) (node (lf 1859747) (lf 114363102478478) (lf 136905574121688) (lf 15369715802)) (node (lf 11745435793) (lf 118761685827734) (lf 3342697) (lf 11745435793)))) (node (node (node (lf 109962438246537) (lf 102816485367955) (lf 136903761928345) (lf 126453501706256)) (node (lf 86321931657363) (lf 68723839311901) (lf 4353927054535982366758) (lf 12886237248)) (node (lf 8043618172539877081226) (lf 14564270279) (lf 1990771) (lf 15369502784)) (node (lf 126455112851618) (lf 1080978823360086160) (lf 974943) (lf 136354877866086))) (node (node (lf 95118293049483) (lf 16443187381) (lf 6241869909) (lf 117657945423896)) (node (lf 118208171548823) (lf 4228341815) (lf 136905372803303) (lf 105564793733166)) (node (lf 87421510402190) (lf 927853687049044106) (lf 136905641320629) (lf 868419)) (node (lf 96218878664843) (lf 8929188018558074372242) (lf 3162371) (lf 96218878664843))) (node (node (lf 96217938927759) (lf 35737953558553) (lf 778327) (lf 113260167282716)) (node (lf 828746454143238280) (lf 680003) (lf 61030076604459) (lf 548918)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 113038991888536552793096246) (lf 133054732320846)) (node (lf 495430047025676302) (lf 65426915254355) (lf 3260741) (lf 495430047025676302))) (node (node (lf 14026940553) (lf 279256166205636650) (lf 63229100089443) (lf 13087522846)) (node (lf 120407194837147) (lf 1630279) (lf 7584211023) (lf 113262180548666)) (node (lf 1417379) (lf 5436465225) (lf 136904768684216) (lf 133055537627226)) (node (lf 16174669969) (lf 5973401673) (lf 3162487) (lf 16174669969)))) (node (node (node (lf 10403029131) (lf 1089970077883973778) (lf 1117012018828214424) (lf 136349106503696)) (node (lf 99516339658901) (lf 103916399665309) (lf 127008828350631) (lf 14631067738)) (node (lf 103914386186381) (lf 15638077641) (lf 531488535422320690) (lf 133053792796736)) (node (lf 7046897705) (lf 63228026216531) (lf 778303) (lf 16643981418))) (node (node (lf 112711552966797) (lf 9002857885867424759956) (lf 68725718605853) (lf 10201415704)) (node (lf 117658348617879) (lf 4228309023) (lf 136904835915945) (lf 117659421818926)) (node (lf 87421510402190) (lf 5436448843) (lf 1103514964915290292) (lf 16241942642)) (node (lf 783720904639398026) (lf 7852499029) (lf 3350935) (lf 783720904639398026))) (node (node (lf 113810124955787) (lf 66524816023577) (lf 6376087631) (lf 126454307012636)) (node (lf 972878684850667656) (lf 1728707) (lf 495454789460115498) (lf 14630469686)) (node (lf 2214797329) (lf 4058707078566841499662) (lf 66528306077785) (lf 15369683030)) (node (lf 11745452175) (lf 4353854987594686316566) (lf 3162451) (lf 11745452175))) (node (node (lf 5570453523) (lf 12685107371) (lf 1089996469384528034) (lf 15369224222)) (node (lf 120407060603019) (lf 127008023060679) (lf 7449960495) (lf 126456320278586)) (node (lf 1876137) (lf 7583965261) (lf 1794235) (lf 868453)) (node (lf 12953395345) (lf 8120901717) (lf 85771570872336) (lf 12953395345))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ebe27a84f70ea1 0xdba3d8c31d05e9 0x1b1a3d9c373062a 0x1b2a3dac79309f2) (w 0x1ed63da84f50a06 0x1ede3d284070c81 0x1ee602d838706dd 0xbd23ddc2570595)) (q (w 0x15142b247bd8822 0xac435947bf895a 0x116c23847c18566 0x185a3e2c1510f87) (w 0x133a3e3c7930706 0xd143d847c9834e 0xbd23e6c3710f97 0xbd23e7c3870716))) (q (q (w 0xbdc1ec47d18662 0x1f560c781d48fa7 0x1f5e3ba843d0cc5 0x11c23ecc4ab0ac9) (w 0x19ca3edc38302be 0x1b4a3eec6d5057e 0x1e4a3efc2af0562 0x1d723f0c4f309f6)) (q (w 0x1afa3f1c45508ae 0x1bb23f2c6cf0a8e 0x1b723f3c5470aaa 0x1f9e3f387690a92) (w 0x1b923e6c7cd06e5 0x1e5a3f4c5450a92 0x1fae3f486ed0aa6 0x1fb622a845b0cf9)))) (q (q (q (w 0x14423f7c1b303ad 0x158e16584710ac6 0xe143f8c33106d5 0x1fd614582c48fe7) (w 0xfba3fbc2370a81 0x125a3fcc315063a 0x1fee2a284fb095a 0xb1a3fec22b0435)) (q (w 0x169c0a887ff8516 0x200e20985769003 0x61a402c2b50591 0x2dc09e480784c6) (w 0x202e05b81389013 0x4ea406c66d0d7e 0x1a74006480f80c6 0x18c36d48118e56))) (q (q (w 0x17400648138d66 0x1acc36c8691102b 0x1d1c40a86d0902f 0xabc16448158d62) (w 0x206e22d846e9033 0x3240ec2b70ce1 0x1a4c37d80fb01fe 0x1a7c006481f8dea)) (q (w 0x3e407e869f8e5e 0x32080c81f0202 0x3240fc6b10e8e 0x3234bc70d0d2e) (w 0x3cc410c6f50d26 0x724156482381e2 0xc041b54825859e 0x201e1348806904f))))) (q (q (q (q (w 0x1d2a3dec40d0f79 0x32414c69f00be 0x1a743a4882b80be 0x20b622c84570e56) (w 0x44608980030221 0x1b6a089c2130499 0x1b52417c7590a92 0x32418c7110aaa)) (q (w 0x1da2419c6d90d22 0x20d638886dd04b2 0x1bb241bc5550ddd 0x15ca41cc6dd07f2) (w 0x17ec2e1483b8826 0x61a2e1c1730b9a 0x1a44359829903da 0x17360e486d30dc6))) (q (q (w 0x61a41ec05f0275 0x1e3c35886d103ce 0xaf40f386b4907f 0x1a4c37e86d3100e) (w 0x8542dd85ca8d27 0x7b436842158b8a 0x1a740c345bb907e 0x174c17145c58ebe)) (q (w 0x1e3c35881868b97 0x1ac613182690d3b 0x201e37782bd0b75 0x20fe33785490d11) (w 0x210627c85030961 0x16fe0b985bf0b8d 0x4ea2e3c2b10cdd 0x41c35b884380ba)))) (q (q (q (w 0x1bc436a8697057a 0x211e0598138908b 0x1bc442288498206 0x1a44424800c908b) (w 0x1be2425c6d30db2 0x40c34f484d88ae 0x4fa427c10b020e 0x214e083885180ba)) (q (w 0x215616d82df07e1 0x18c42bc2bd0d6d 0x204a42cc70f0daa 0x216642c82b30562) (w 0x40c34b82b11065 0x18c09f485b820e 0x1c842a1871e90bb 0x1b542a4872090bf))) (q (q (w 0x218e082813890c3 0x1e9a432c39f0849 0x29a433c6d103ea 0x29e11c83d1024a) (w 0xdc41b5802900c9 0x49616d830680cb 0x1ad2434c081014d 0x19c2435c66d0576)) (q (w 0x21ae43582c10572 0x21b635e84650cd9 0x21be34284f30d05 0x21c633c84fd0d05) (w 0x21ce14582890cd1 0x15f4389839f0e3d 0x141438748758afe 0xad416548778d6e)))))) (q (q (q (q (q (w 0x1a3435d800c90f3 0x1c9c34d800c90f7 0x115c22d867a8d37 0x21fe22d868090fb) (w 0x116c34384770d05 0x220e22d867e9103 0x4a2442c45b0cd5 0xb040ec4887889a)) (q (w 0x10341d483ec9113 0x13ec27a879a9117 0x122c2478570911b 0xc741a28398911f) (w 0x1b2a448c37106e6 0x1b22449c79b09fe 0x224e44984f909e6 0x225635f83f90d9d))) (q (q (w 0x225e17682ef0731 0x92a44cc52f0acd 0x6cc13d489b815e 0x604139489d8526) (w 0x101c2b3427382f6 0x22862718584913f 0x4e2451c2130a39 0x2e400648a581e2)) (q (w 0x22a61ba8370914f 0x162a455c48d09e1 0x6cc0ed48ad8526 0x22c62cf859b115f) (w 0x762459c52f0d11 0x1bc06b48b5831e 0x22e61428588916f 0x1c6a45dc323002d)))) (q (q (q (w 0x1a2a45ec79f04b2 0xa4c2c448b39166 0x16dc00048bf8892 0xc5409245b78b72) (w 0x2306142858a8b73 0x162244fc25d113d 0x138c2c548c38a5e 0x231e297851e918b)) (q (w 0xdba464c59f04f5 0x7022dcc3730b72 0x96432248cb838a 0x11dc26f48cd84ae) (w 0x1acc12c86b6919f 0x234e22c875691a3 0x1d6a46ac4590db5 0x11643a548d788b2))) (q (q (w 0x9742b348d988aa 0x23761c482f491b7 0x22fa46fc18f03b5 0x115c3a448bf8b22) (w 0x238612c82ca8e93 0x238e22c845b0cf1 0x19ca123c213048d 0x116c33748e584b2)) (q (w 0x23a6109852091cf 0x1d22475c4590e4d 0x166c46f474988b2 0x116c33b48df8b3e) (w 0xfaa442c885001a 0x23b600587bd016a 0x1a0a477c45b0cd9 0x116434d48f188b6))))) (q (q (q (q (w 0x1a4441588d491e7 0x115441446918db2 0x1452414c8d906b2 0x11543b8482b89c2) (w 0x23d622c875091ab 0x174c2efc5f90bbd 0x174c2fc85dc91ef 0x21ea196c2e3065a)) (q (w 0xa4c46245d380c6 0x23e60d981d48bbb 0x143a47dc25d0e41 0xc041b948fd89c6) (w 0x2406149865291ff 0xfb4481c3c905e9 0xdba3fcc34d0ff2 0xbec1b5490580c6))) (q (q (w 0x242618b83ec920f 0x832485c105027d 0x6b4266490d8302 0xc8c17a44cd8a2a) (w 0x14bc28d490f8796 0x15dc11b853e9223 0x42409d49138ade 0x15cc1278248922b)) (q (w 0x24661498276922f 0x15bc2b981af0995 0x24760d685769237 0x142a48fc5910b15) (w 0x18c1b9492189c6 0x18cc313800c9247 0x7fc00c80788c4f 0x8b4167463380a2)))) (q (q (q (w 0x1502492c7fd0436 0xa9409349278476 0x5d40064929806e 0x24ae028813a82eb) (w 0x1962496c1c9059d 0x162a497c75d01d2 0x11f2498c4e3087e 0x5417a447d8912)) (q (w 0x11643a9401582fe 0x169c2da87229267 0x24de18b8302926b 0x114622882ef08a5) (w 0x4f2229c38308e1 0x6bc2b9493980be 0x24241f841af8ade 0x85610a81729213))) (q (q (w 0x168244fc549113d 0x169c2d0493b8a86 0x16bc163493d88aa 0x13c61a884f0927f) (w 0xf4a4a0c5b30b41 0xd7a4a1c3e707ca 0x13624a2c4f706f2 0x109a4a3c4f309c6)) (q (w 0x39c213494981de 0x734278494b8656 0xcac26f44f18a2a 0x253e1bd8470929b) (w 0xfc24a8c4070ad1 0x10ec21349538602 0x255e0d181e492ab 0x2566016802506dd))))))) (q (q (q (q (q (q (w 0x12be25783810a15 0x4d24adc0f70275 0x2a41ee413580a2 0x12c1bd835e92bb) (w 0x258605883dc92bf 0x19324b1c43d08d9 0x52c0aa866d01e6 0x259e21d846c92cb)) (q (w 0x18a24b4c4ab0929 0x1124236496b8296 0xa74167496d828a 0x176e2ed82e292df) (w 0xb1a4b8c2bf0d65 0x10ec235497382c2 0x25de0a7847092eb 0x11aa4bcc16108d9))) (q (q (w 0xc141f4497b86ea 0x181402c866c92fb 0xc1e183836a92ff 0x11aa4c0c3790a1d) (w 0xfcc236498387e6 0x261e22a8422930b 0x262635a810b0cd9 0x17d24c5c3290845)) (q (w 0xb8c29985d90bca 0x1adc10286048a67 0x263e0a8814f131b 0x15da4c8c37908d5) (w 0x69625f84a3034a 0x12a24c9c3030941 0x15ba3e4c4a10f92 0x11544ba4995896e)))) (q (q (q (w 0x266621d846e932f 0x229c05a896b0cd9 0x229e35d868d001a 0x25ae15b82bf1311) (w 0x9f24c4c5530b41 0x1764171499b81de 0x15142d585648bb3 0x67425a499d895a)) (q (w 0x25fa0cec4950932 0x3225ac15102c6 0x19b432680f301e2 0x1a340a8815b101a) (w 0x1682346c3d50d76 0x25a428a497f8b52 0x23de47b82e2933f 0x109a4d0c9690add))) (q (q (w 0x25c433649a381d2 0x269e15b86b4934b 0x11b24d4c0a107a5 0x56423649ab82a2) (w 0x26be18083e8935b 0x1aca4d8c4b70a29 0x5bc23e49b392d6 0x6560b4819488fb)) (q (w 0x14f20ccc1690331 0xb7c1da453d891e 0x14fe247853e876b 0xc0a23fc16f08fd) (w 0x5b410f430385b6 0xee616f83b8843f 0x7020dec16b0379 0x5ac0df41c182d6))))) (q (q (q (q (w 0xece16f83b2837f 0xeea1dbc2df076d 0x5a40cb43bb85be 0x8860b68220832f) (w 0x872182c2db0609 0x5b410d421d82da 0x1fde24787f68437 0xce22a0c48f0a81)) (q (w 0xb7419b433985ba 0xcee16e833a866f 0x132a3e5c2dd0f95 0x122c26744cb8916) (w 0x13be24684ee899f 0x1fb23fec16d0ff9 0x17c2e948299052 0x243e247890e8ba7))) (q (q (w 0x24da465c16b1195 0xf3c493493785b6 0x25ae15e896a924f 0x1f12258c4830961) (w 0x120c25947c58b6a 0x14c624385308967 0xe82242c48509d5 0xb5c1d143a185ae)) (q (w 0x6460b281908747 0x11e223dc16708f5 0x20b443e416782ce 0x13ae241884088f3) (w 0x227a416c0b51115 0x1a4447348418b5a 0x222e22a89548d23 0x1fd23edc5b10fb5)))) (q (q (q (w 0x5b449247f5855e 0x114e2d88452913f 0x1f723fcc8550ff1 0xad44004845908a) (w 0x249615b824c9003 0x922451c54f1145 0x115c1ee4955857e 0x26de2da846c936b)) (q (w 0x259a4a7c465129d 0x16c428549b988aa 0x26f627a850a9377 0x25824dfc4550849) (w 0x15542d049618aaa 0x158e2d785629383 0x5ca000c5bd0001 0x175417141738b82))) (q (q (w 0xb8e2eb82e28b7b 0x179a2abc5f70aad 0x17e42ab45c18bf2 0x16f62fd85bc8aaf) (w 0x1762171c5f305c5 0x174400045d58bca 0x5a60b4800c8003 0x320bcc1790019)) (q (w 0x5ac006416f82de 0x5b60b6800c82d7 0x320bbc1770019 0x1a8400645d18cd6) (w 0x1766354800c8baf 0x322f2c6a70019 0x1ab400645e78c96 0x17de352800c8be7)))))) (q (q (q (q (q (w 0x61a006c6030019 0x240c34005800a 0x61e34c81868013 0x59a23dc2d908f5) (w 0x120423d416785b2 0x59e240816688f7 0x11fa23ec2e108f9 0x123c493447f8912)) (q (w 0x5be170816e8903 0x17420c3c731030d 0x1cd42eb45d18cee 0x176639f85d88baf) (w 0x179a2f2c73d0bc9 0x1d0c2f945e78caa 0x17de39c85f68be7 0x1fd2006c60d0019))) (q (q (w 0xae444e45f98b52 0x180e22c89448bf7 0x253a325c4611291 0x169c4dc4655829e) (w 0x118e23189608cd7 0x22aa34cc45d10c9 0xadc35946a1839a 0x1a9e002816c8d4b)) (q (w 0x1b24354c4fb0b41 0x108a398c5450d5b 0xa2c40c47f58656 0x22ae198887a913b) (w 0x2552493c32f060d 0x13f42d049458162 0x253e44985a09293 0xdac4b0c0290671)))) (q (q (q (w 0x1a8428a49c386e2 0x271e12f82c6938b 0x272636489470d95 0x16824e5c9490d91) (w 0x14d44ca49cd8fca 0x4ec00e8128939f 0x10fc4a549d181e6 0x274e04683b49297)) (q (w 0x16824eac0e30259 0x2443d49d78a92 0x7ec4edc00513b3 0x1b14167826904c6) (w 0x277e25b84f093bb 0x276a4f0c57b0d81 0x278e362826504d6 0x1ad2352c6a50d69))) (q (q (w 0x174c09d49e581ea 0x27a627b85a093cf 0x17c24f5c52d0a35 0x70e0e184850baa) (w 0x26724f6c02910f5 0xcac1ae49ef8a5e 0xa8c4ec49f189fa 0xb3c0ff81c913b3)) (q (w 0x8044ec49f38d8a 0x276636282cf03f6 0x27d616781c90415 0x27de084810510f5) (w 0x161a4fcc57f0d81 0x15342d044d389a6 0x10924fec6bf13f7 0x2924ffc0e7087e))))) (q (q (q (q (w 0x2806098812d0106 0x280e36785431395 0x26da4edc6c513b5 0x7244ed4a0582b6) (w 0x23de47b83a2940f 0xfb2258c19f0961 0xe6c2114a09816e 0x2dc18283ee9417)) (q (w 0x283e0d880de941b 0x18a2508c52f0b09 0xe6c1f44a138d1a 0x2341dc4a1585ee) (w 0x1ada50bc3ef07d2 0x20aa346c68d13ba 0x5845094a198956 0x286e17f84a09427))) (q (q (w 0xfba03ec07d0745 0x1f421143a3816e 0x139417185e11116 0xcac35c86c30b0a) (w 0x156c36486d100fb 0xffc1fc84031396 0x26441ffc6cf1406 0x81450986b689cb)) (q (w 0x11ac1bd860508da 0x139436589cb0fca 0x10ec36843ff87fe 0x12c42b343ff87fe) (w 0x16f42f584b18aca 0x146c03f83a089cb 0xa8c00243a18a3a 0x150c2bd86cc8a37)))) (q (q (q (w 0xffc36086cf1396 0x14762df85ee87ff 0xb1a2adc28b0b11 0x14bc45045eb82a2) (w 0xde40a587c28bdf 0x6462e481909407 0x172625483190945 0xb1a50ec37908e1)) (q (w 0x2d443d4a1f849e 0x288e19089c49443 0x3822b0c5610b11 0x21a616780df10d2) (w 0x289617682ff142d 0x12e617584b91389 0x11ba513c32b06bd 0x38c13c4a298892))) (q (q (w 0x28b607b864c9457 0x28be226844b05e9 0x26360ad81591319 0x1812518c37908dd) (w 0x229c314805102be 0x19b409c880d0276 0x160c26c4a338d7e 0x28d62a786b28b07)) (q (w 0x15ca51bc1950945 0xf043e54a3987e6 0x103c20582f49477 0x28fe1f987c4947b) (w 0x286a520c4bd0941 0xc5c4c944bd897a 0x105417a4a1b8942 0x2c43594a43882e)))))))) (q (q (q (q (q (q (q (w 0x291e1e78912948b 0x1ec2524c4b7132a 0x15da3d8c3c9069a 0x69451b4a4b84da) (w 0xd6c2c183a0834b 0x14fa0cec19d05f2 0x58c23742f98476 0x132c0be853e86b7)) (q (w 0x160e1bc89208997 0x26da490ca350d99 0x81435b816107e6 0x1b2c30284130c52) (w 0x28d6235837906f6 0x4e2526c9211395 0x138c4dd4a4f81c6 0x1aca528c3791377))) (q (q (w 0x25e435b4a538aa6 0xdec3658605040a 0xffa4bcc46b06f2 0x28d61f9843b146a) (w 0x12e252ac28b0591 0x15543594a57863a 0x28d452dc6bf14b3 0x1aec4be4a358da2)) (q (w 0x130c21d8a0b06b2 0xffc2c186cb096e 0x12ac364832b0b2a 0x228621d88a08b07) (w 0x9bc276c4ed13b5 0xdd431489c50a2a 0x10ec1ff846b12f2 0x100403e49798da2)))) (q (q (q (w 0x10ec5268517080a 0xdec0fe860480fb 0x2824336815108de 0x28dc4ed86b70a4e) (w 0x1f4314826f04da 0xf5421d86c712f2 0x228436585770a6e 0x1b442c1856f0a5a)) (q (w 0x1f61ff8a4d0d92 0x1f21ffc57d0d69 0x278451a8a5b14a6 0x20aa03ec9cb149a) (w 0x10ec235858506ea 0x20ae02c813a8b07 0x19b451980f50c99 0x1604335814b02aa))) (q (q (w 0x18a41ea86c10da2 0x1b344fe83f30826 0x224c25b86c692f3 0x28ca4e5c6c909f6) (w 0x52c0aa866d145a 0x104c314846d13c3 0x27ca505c3f307aa 0x1adc326860513a2)) (q (w 0x57c1e483cd0cda 0x106c0a5816102aa 0x12dc4a749d18c52 0x105417a892713e7) (w 0x1af436286bb13a2 0x11b4190856d00fa 0x15341f9846b06ea 0x272c4bc8a0b0d7e))))) (q (q (q (q (w 0xc0425049798d9a 0x164453813c93a3 0x19b4519860512ca 0x19ac4b2c14b02be) (w 0xfcc1ea84130c52 0x282e03e86bd13fa 0x193430280f71055 0x52c0aa815f0cda)) (q (w 0x15c417c82ce945b 0xdbc25a86b704da 0x105c20a82f5065e 0x1b1435d8a2d0c52) (w 0x11b403e86bd082f 0x282c360846b06ea 0x282e1f986cd0da2 0xf6200dc01b0659))) (q (q (w 0x2914336432d873e 0x27141a4843313ee 0x27de362851509e2 0xcb436084171309) (w 0x1afc36683f305ee 0x128403e86bd13a2 0x13ec36386bb08fe 0x105e50585950d92)) (q (w 0x181420a815f0c51 0x105c1c2838d05ea 0x224c3638a57130a 0x25e43648a0b09f6) (w 0x1f435e86c50d76 0xdac18b8306882f 0x25961ea896492f3 0x104c505c62908da)))) (q (q (q (w 0x15ca519c07d0d7a 0x27443634a358a76 0x1b2423f89cb09f6 0x12fc0ca84a8949b) (w 0x293252ec30113a2 0x144c5254a4d8d76 0x57c0b186290d6e 0xdd41c6860508de)) (q (w 0x13ec0d286c694bf 0x1b2423f8a619396 0x105c35d89210b42 0x209c4f68370882f) (w 0x1aa436349218602 0x27b63de8a0a8d53 0xfba505c7d306d5 0x26bc1808921011a))) (q (q (w 0x260e1ba89829243 0x160a531c8a707dd 0xbec50b45838fb2 0x69c0ca4a6585da) (w 0x27441808a678952 0x1af435d847f14d3 0xe7c4c54a6b80fa 0xe7c03e86bd1416)) (q (w 0x262e4bd85430d82 0x2772536c543129d 0x12d431486b71172 0x1b44297846d145a) (w 0x1f435e836f14da 0x22e636686bf1316 0x1b444e2852f0fb1 0x26c04a4a6f8a86)))))) (q (q (q (q (q (w 0xcbc5378a6c8137 0x262c03e86bd1172 0x22544bd86cd0d7e 0x22e620b86cf14d6) (w 0x108c453839b07e1 0xdac1b883290052 0xcd43de8a62914f 0x1b1435d836b065e)) (q (w 0x262e1ea89e10c52 0x1b2436785430d51 0x105e20b88b90d9a 0x14bc23585090b09) (w 0x278605989e69173 0x14c24f3c32906dd 0x253a531c5d50bea 0x14dc4ed4a6b94b2))) (q (q (w 0x15cc16781c9035a 0x1adc209826d1496 0x1afc4b28a130c52 0x1b3c03e86bd14d6) (w 0x240a535c41708da 0xdd44534a6d868e 0x1af4180846d08d6 0x15644e648a780fa)) (q (w 0x15144a749cd9126 0x27344538a6f8d8e 0x29ac20b857b0d82 0x26bc2948a5c914f) (w 0x15bc29181a4939b 0x273435f8a5913e6 0x1b3c03e86bd07e6 0x1b1c529894e834b)))) (q (q (q (w 0xef453141a5834a 0x8a62c585850452 0x69645381a5082d 0x138c2c2855f0a15) (w 0xdd436586c91126 0xfcc03e86bd1242 0x29bc3688559112a 0x14520d2c1a5114e)) (q (w 0x12dc41383bd8692 0x28cc52d455f870a 0x18141c689c4914f 0x18a420d815f05de) (w 0x1adc4f189d8939b 0x19b41b7805f096a 0x14544c781cd0692 0x273420a82f5070a))) (q (q (w 0x295c236898d0c9a 0x1f435e86c50d76 0x27360d284b71466 0x57c2e980b30c51) (w 0x1ab635686c693e7 0x1ab246ec38511b9 0x2742453c8a7139a 0x12dc4ca89af0a4e)) (q (w 0xe2426189c4939b 0xe244834a3385ea 0xa9410089da94a7 0x1a3432686b70546) (w 0xfb24c6c98d1426 0x26343144a138762 0x1af40d2846d12ca 0x6a4276496580fa))))) (q (q (q (q (w 0x15dc28a89c50a6e 0x1b2435484b7132a 0x25ec276c6bf14b2 0x69420b88a712ca) (w 0x1b244e686a8914f 0x1f435e86cf07e6 0x263604587fc92cb 0x1b1c359855312c9)) (q (w 0x1af436783f3139a 0x1b3c1f984ed00fa 0x105c45383f314be 0x694367807d0d7a) (w 0x254c1d8887a89db 0x1fce18087f31442 0x138423688c10d19 0xbbc20f87f3099a))) (q (q (w 0x1af40d286c505d6 0xfcc276855900fa 0x25841b8468d882e 0x27b23f9c301104e) (w 0x1af436286bb0d1a 0x25ec36883f300fa 0xbbc20c468d87e6 0xbdc4ae48a785d6)) (q (w 0x234410280169183 0x15a412788c101ae 0x271425584bb1386 0x23062bd807d0d7a) (w 0xdcc468c02d0275 0xf344c188c092bb 0x1ab452b8419083a 0x1afc1f981a5082e)))) (q (q (q (w 0x156434688a70fca 0xe9c46e468d89da 0x1b1435d89af1242 0x1ab439886c68d5b) (w 0x1a82356c07d0d7a 0x27409346a18692 0x19344ed85d30546 0x3a425d81fb0cda)) (q (w 0x109c28a80e301de 0xca41a4834b0d6e 0x1cc61b8836b096a 0x15043fb823b059d) (w 0x4e4078864c9183 0x19b41b781590ba6 0x8144c783490c0a 0x27cc1b749218a2a))) (q (q (w 0x81449083490c0a 0x8b450349218a2a 0x7ec4ed4961859e 0x14ac4b0c9610456) (w 0x230449084bb0936 0x2cc45548c185de 0x12d4314836f027a 0x19b446086b702c2)) (q (w 0x1ad42ac8731131e 0x22ae2bd86c10afa 0x4ea2c1c52d0b05 0xdbc336833912b2) (w 0x258435b84b502a2 0x12ec24d85830a56 0x11b445589c51386 0x22543f2807d0d7a))))))) (q (q (q (q (q (q (w 0x15ec36086d10ab2 0x1b0439889c28b07 0x160c1cd846d0fa6 0x1af42be857b0d6a) (w 0x22543f286bf00fa 0xef44e245838ab2 0x133635084cc877b 0x1b1435d8583060e)) (q (w 0x25ec2ac807d0d7a 0x27122c1c559112a 0xbac2bd89c30632 0x1a3435685830712) (w 0x1f435e81a5082e 0x12bc00d41a589da 0x1b0c23b89c909b6 0x138c449807d0d72))) (q (q (w 0x1af200dc6c90d96 0x1b1c4fe807d14d2 0x111422088930036 0x274220bc1a50876) (w 0x1b3c36384af896e 0x2712276c5430a96 0xbdc19784950956 0x10ca2c1c37106de)) (q (w 0x1682346c3f106d2 0x105c350c4ed149a 0x1b3435d86d108fe 0x2742356c07d0d7a) (w 0x168427d86c70fb2 0x1b2435686cf0a5e 0x1b4423f841709da 0x1f435e86cd0d76)))) (q (q (q (w 0x1aec23f86a08d5b 0x1a8603e86bd0d9a 0x274425484bb0329 0x11dc1d044bb8602) (w 0x172c2ef84bb0d8e 0x1a84367852f0806 0x1b0c35f84ed0d5a 0x1af422284410d72)) (q (w 0x11fc20b86c900fa 0x1b3435d81a50876 0x27ec36643a18da2 0xbdc52289b48807) (w 0x13ec4e586c70942 0x1aec23f86c90806 0x22a2201c6cd0a9a 0xc2c4da44bb85ee))) (q (q (w 0x1ae436184e50aca 0x1bc00b430b8a0e 0x13ec522830a89db 0x100c367852f0b42) (w 0x105c36484450882 0x1b4435d81a508fe 0xc2e36683a10a9a 0xfcc44a8a6113f5)) (q (w 0x11fc1d083d50616 0xc2e36686bb0d92 0x11c42b2830f09c9 0xebc34643a18a5e) (w 0x3dc09d85d30172 0x105e2a6894e8807 0xe6c09f836713ed 0x15341ee83d90152))))) (q (q (q (q (w 0xf7617b84b70d9a 0x1282272c05f13b1 0x1aec23f84b707ba 0x100c35f80f7082e) (w 0x1124326830b0cda 0x1b0403e86bd086a 0x1b440d2843b0d9a 0xf741d086ce87bb)) (q (w 0x153435c86c30922 0x100c35f84170a0e 0x1124326830b0cda 0x1b0403e86bd086a) (w 0x10ec22084450d9a 0x1b2435486d1034a 0x19b420186bf0a9a 0x10d4224864d0616))) (q (q (w 0x1b34360807d0d7a 0xe8636881a50876 0xfec31489e10271 0x10d420186bf0742) (w 0x19b407b807d0d7a 0x193421d86c10616 0x15ec0d286d10892 0x694368843b0d82)) (q (w 0xe861e083b88617 0xc041f7808d135d 0x244044895287bb 0x128419087c88807) (w 0x12fc1378576882f 0x1a3617e8a408bbf 0x1afa0cac1a30329 0x150c2a686cf14ba)))) (q (q (q (w 0x1aec23f894f0d43 0x1aa603e86bd0d9a 0x19b2356c3011315 0x73c4c780431056) (w 0xbd405081290256 0x1aec2198335065e 0x1ae651686290d8a 0x1b0e4ac80fb10f5)) (q (w 0x1ae41cd842f1415 0x12e435686bf0d86 0x11243268469086a 0x1b3435d847f0d42) (w 0x1b4421d86c10616 0x1aa403e86bd034a 0x1ae404685d288d3 0x19b407b813b0272))) (q (q (w 0xe341c48605029e 0xc2c21a86a908d2 0x10ec36084490c9a 0x1f435e81a50da2) (w 0x19b413484e488d3 0xa8c152898f13b6 0x12d625a86b713ba 0x18140a7895b0cd9)) (q (w 0x13ec25a8583071a 0x1b1c2a5801b08ee 0x111422086c908d2 0x28b431484490c9a) (w 0x69421d86c10616 0x1b44366807d0d7a 0x1b4421d86c10af6 0xe7c1ed401b834a)))))) (q (q (q (q (q (w 0x6963de83a280fb 0x236a185c0f1026d 0x153419643a38a5e 0x11a62d386d0865b) (w 0x108a25ac43d084d 0x11a400d4423873e 0xbd41a885148037 0x1396109892488d3)) (q (w 0x244a350c4b70941 0x9ac2bb46a98af6 0x276c14c86a48d5b 0xb3c0d681c90d6f) (w 0x133a35cc01b0ada 0x1ae635c8321035a 0x15c4361c3cb0a7d 0x1b1e11d85708d8b))) (q (q (w 0xa7432684491359 0x276c0ff86050d4a 0xfcc36885930392 0x1622398c01b0d8e) (w 0xa7435247d38892 0xb3a3f2c64d0fb3 0x181235cc6b90e62 0x9b431481f90fb6)) (q (w 0xfcc36586b913c6 0x1cc63ec801a8d73 0x1cc432684490b15 0x6c2c986c909c6) (w 0x1b2636582cf050a 0x2262398c9710035 0x93c1f985990b26 0xadc1ff47d98036)))) (q (q (q (w 0x1f64366801b0d66 0x1f662c988c287ff 0x1b2244cc0590279 0x1b4435c86cf07fe) (w 0x1ae61a5804287ff 0xe0c30281ff0d6d 0xb3c0e4859308d6 0x11243f246b78036)) (q (w 0x18141c1846e8d93 0x276c32681ff028a 0x19b44358299053a 0xb3c36481c90b26) (w 0x24744ed47e58036 0xb3c0e485730476 0x22a603789f490d7 0x2dc06f813d0356))) (q (q (w 0x1b3c44a84070c52 0x1b2435b87e510d6 0x1ade365801b059e 0x1b423f2c4ab0a21) (w 0x19321ffc3ff0d6e 0x1acc0aa82b713ca 0x4ec4ed82630c52 0x1af4302805903f2)) (q (w 0x11b423583790706 0x164c0d487310cda 0xa6c4f146b78036 0x72c096486b8d4a) (w 0x82a44ac9e31366 0x256c09681cb00da 0x6a4398866d01ee 0x112436486c10c9a))))) (q (q (q (q (w 0x6c35b84350876 0x57c23746b78d96 0x18a430283830d93 0x164c4f1826d03f2) (w 0x41c43d46058036 0x19b440688490e63 0x1acc15b82bf0d6a 0x1b3c20383f90c52)) (q (w 0x1b0444a864c8cdb 0x181421a843b0892 0x6c35b866d10d6 0xffe36883ff0d96) (w 0x1b6a302c08d02d1 0x26da336c6e709fa 0xc043f546b78876 0x3c4419480d8fce))) (q (q (w 0x22ae22489b6912b 0x18aa12fc25f0dd9 0x56432748c1816e 0x20e420388c091b7) (w 0x101c37648c18dda 0x249620384529243 0x22524a7c4f311f9 0x3b4000489581e6)) (q (w 0x14419400181d6 0x181a4b0c6e30012 0x2714374496586f6 0xc8417586e709e6) (w 0x13cc3734971863a 0x7840ca497b8dd2 0x260e1d88952832b 0x1b6c1b881950951)))) (q (q (q (w 0x1b9c27d86e509fa 0x270a4c5c6d908fe 0x22724c7c2ef0af6 0x1bbc369814d0b1e) (w 0x262c0fa86d50afa 0x204c02d866f0c0e 0x1ba427f86b306e2 0x1b9c27e86db09e6)) (q (w 0x26b621e89be9317 0x25da4bac9750ddd 0xdd42cd858f07e6 0x13cc374838d0c0e) (w 0x1b9c27e86db1316 0x248c46883389367 0x10844d9866f1026 0x1ba41c284ff0d66))) (q (q (w 0x1b9c27e86db09e6 0x2e441949b39316 0x2cc09f49c987e2 0x273641989cb820a) (w 0x12844ecc57b08fd 0x27244e6841d096e 0x1acc4098923066a 0xf0427d86e509fe)) (q (w 0x13cc374838505ea 0x1b6437189711316 0x13f436d89b30dbe 0x25dc337441d8dce) (w 0x166c1c68607083a 0x1b6c1ba858f07e6 0x1b9c27986e909fa 0x1841b9441d9316))))))))) (q (q (q (q (q (q (q (q (w 0x112450286d492ef 0x3fc32786ef03ea 0xe1417a83c10866 0x1ec44b8859b07e6) (w 0x1b64371806106de 0xfcc4ba498b92f6 0x25d636f859b0b1e 0x65c0f249b386ea)) (q (w 0x26cc1b749c992ae 0x27124c5c98b00c2 0x1ba437281e5093a 0xbc37384f309f6) (w 0x1844c583650662 0x13fc373498b883a 0x7924c5c98b0d66 0x271424e88cb9196))) (q (q (w 0x13cc37484ff0d66 0x262c37384fb0dca 0xcbc20e836506d2 0x65425149b38afe) (w 0x10641c284b706de 0x1ba44b886e305ea 0x15ec23f830109e6 0x1b9c27d86e51366)) (q (w 0x193a4e6c6d9083a 0x41407d866f12da 0x1bbc4e683c10866 0x166c2c783f31366) (w 0x10624b6c98b1066 0x26ce1e487b113be 0x25c437186d912da 0x1b9418084f30dd2)))) (q (q (q (w 0x25b620e86e709f6 0x25c437186d91365 0x1b9418084f30dd2 0x26ce20e86e709f6) (w 0x13ec3728301114d 0x1bba4e6c41d0dce 0xfcc23689dd8876 0x25b436f859b0b1e)) (q (w 0x19bc0fa86d502a2 0x262c4e68339120a 0x13cc37484ff0d66 0x25d24e6c96d0dce) (w 0x4ba4b6c37512da 0x264369864f01f2 0x106c52a8285052e 0x25c42ce858f0592))) (q (q (w 0x26cc4c588330602 0x7ac20e81f112c2 0x5341aa82ef0dde 0x27141a489050cde) (w 0x1b540fb86071362 0x13ec37284b703ea 0x13fc359896d139a 0x26637384f30dd2)) (q (w 0x19b21a4c1930945 0x18c1b840998132 0x25b61e089d2883b 0x20ca4b8c3450671) (w 0x25824bac1070206 0xb3a4c5c2a50546 0x16824d9c2a304c6 0xa8c16749cd8572))))) (q (q (q (q (w 0x4b4041813093a7 0x27960d3819693c3 0xde422c85b108d5 0xa6c14c896093db) (w 0x204c02b896493e7 0x169c4b348138d66 0x1f62a6807c92cb 0x259e374837d0c0d)) (q (w 0x20ca4fbc32b084d 0x25824fdc08912b2 0xbd24fec26304d2 0x944424a0785fa) (w 0x21f4201830106e6 0x5643244a0b91c6 0x1f244f7887e9443 0xfa41f98a3d0d12))) (q (q (w 0xe9434288e306ca 0x1a2c43e888305ea 0x1fb42bd847f0d0e 0x1efc43f4a2d8cee) (w 0x10cc34488b31416 0x16441f987b1147a 0x19dc3f6887d1106 0x14b445188e68f7f)) (q (w 0x26f425686891236 0x1efc4d7887f1102 0x23c434384e3145a 0x15fc2bd868b0ce2) (w 0xe3417a8685074a 0x16441ba83870716 0x1fb4471887d1106 0x224442438b8cee)))) (q (q (q (w 0xf3c02a87bf8866 0x1fb4441891b06de 0x21f41f688e3104e 0x267423389bc945b) (w 0x1a2425685911166 0x26762bd868688cf 0x119e47884e308ce 0x238c413887f0fda)) (q (w 0x28b4342887d0716 0x220c17a868b0716 0x28f423349bd8cee 0x238c413887f137a) (w 0x1a2c342887d0716 0x119e44187ed0cee 0x232407d82930c91 0x256433881b3110a))) (q (q (w 0x10cc2bf88f101c6 0x23c2464c8e30fda 0x16442bf86710bba 0x10d451786490fda) (w 0x119c3dc88ef1192 0x19dc3f688830d16 0x241c471838b0d0a 0x119e1c588e310fa)) (q (w 0x13842eec1b309b5 0x238c02a836e9193 0x22044b449078716 0x166c2bd843309e2) (w 0xbdc413887f0b2e 0x1fb443e88e306d6 0x17ec47849699106 0x43407d86710c92)))))) (q (q (q (q (q (w 0x23bc345896901c6 0xebc233836f00b6 0x21f41c588e30fda 0x119c483888488cf) (w 0x165c2cd858288cf 0x21fc2bd88810b07 0x238c1c583710602 0x12a2483c7ed10fa)) (q (w 0x19c426688b10312 0xbd44c7847f0afe 0x23c4511832f0cee 0x28f402d88ef008e) (w 0x220c197867707d2 0x22141d7890706d2 0x119c19a887d0716 0x7621c5c8e30fda))) (q (q (w 0x22044a344cd8312 0x21f4180887f0af6 0x1a2c47187ed0652 0x119c478838b0d0a) (w 0x1a244f7899c9163 0xebc1f483f3147a 0x21f444188850cee 0x238c3f68335065e)) (q (w 0x1a2c1c5868508ce 0x276420b49079162 0x220c44283dd147a 0x263e3f688e310fa) (w 0x22c44c7890710fd 0x119c19783350716 0xe2e33b87ed11c6 0x228a233c7bf0fd9)))) (q (q (q (w 0x1a1c44086711166 0x1fb4473857b0afe 0x220c43e83e9147a 0x9421947bf8cee) (w 0xcd41b583730f62 0x21fc3d8846690ff 0xfc43df832f06d6 0x238c43e888307d2)) (q (w 0x11ca233c6770fda 0x72c020447386ea 0x138448f404186ae 0x56422484730082) (w 0x164430086490526 0x11ce45988be8083 0x1a1c3248041147a 0x15fc2bd80fb0ce2))) (q (q (w 0x19dc3f688830866 0xfcc442868b0716 0x267c342404190fa 0x15fc3388293118a) (w 0x19241a8857b1102 0x1fe41e48a2f05ea 0x16441f28041086a 0x1fb444185970b36)) (q (w 0xbdc478868b0cee 0x238c43e846705f6 0x14b448b88b28083 0x15fc33882131146) (w 0x239c2bd86871102 0x167c02083ed0152 0x10643e87ed0b2e 0x11cc1a8ca470add))))) (q (q (q (q (w 0x166c1f284950956 0x192417b868b0b2e 0x21f447182fb145e 0x1a1c33b88830fda) (w 0x25a434244739102 0xa4c23987f9118a 0x16442bd857f0ce2 0x192421a88f10d16)) (q (w 0x238c23382fb145e 0x19dc44187ed10fa 0x23ba216c7ed085a 0x12640c481e50bf6) (w 0x19c417b85970b36 0x192434587ed0afe 0x3fc01580251102 0x10b4219857b01c6))) (q (q (w 0x119c47887ed0082 0x1fb42c188e28083 0x10b44a38684885b 0xd941b4857b1102) (w 0x238c23380410652 0x106478868b0fda 0x10b648984cb1235 0x23c43458591129d)) (q (w 0x1a141c586010706 0x23bc46483568717 0xdbc4428061003a 0xe2c52982f5070a) (w 0x15fc215842f0ce2 0x19dc47188830b36 0x22041d283af11e2 0x21f43f68041075a)))) (q (q (q (w 0xe2e118821e8083 0xfba215c9eb0add 0x1592233c3e90c0a 0xfcc51e86891166) (w 0x128425484ab08ce 0x165c2c8868708fe 0x1a0418086771106 0xcd4197887d0082)) (q (w 0x1fb42bd88e30fda 0x22141d7843288e7 0x1fb444184670f62 0x21f418088270cee) (w 0x1a042398a0b11c6 0x11fc25444cb8082 0xc0433b84cb0b07 0x104340857b11c6))) (q (q (w 0x160a265c87d0fda 0xc043f6857b0cee 0x238c020868110fa 0x19c445788f08b07) (w 0x11c2cd859f0afe 0x132c03088ef0fda 0x21f4180847306e6 0x62447180410d02)) (q (w 0x22c0b640418b06 0x132e0d984de88e7 0x242a020c45b0081 0x5ec0e044df8172) (w 0x65e46589c9032e 0xdc20e0c9c90056 0x1646491858392e2 0x232a24cc4770931))))))) (q (q (q (q (q (q (w 0xfba3dfc1e50056 0x27223f6c3711476 0xb401589230602 0x42447947f98276) (w 0x236402084df0276 0x2e4431487d8e92 0x21f402e88f310c7 0x21fe3a488d90082)) (q (w 0xfc41f683170609 0x42408288f29103 0x10ca441c8d90082 0x1fec3814337866e) (w 0x21fa3fdc7010e0e 0x932442c041101e 0x5a40f248a38312 0xb7449148af82d6))) (q (q (w 0x41445748b185b6 0x22c403188850212 0x65a442c04110fe 0x213c016869f0806) (w 0x115c3ae8063027e 0x10443f8455110a 0xc0442781c0832f 0x18c09f81971246)) (q (w 0x22143ae804110fe 0x27220cbc45708aa 0xbc4e441c18056 0x22fe1b8836f0602) (w 0x65c05c87f90d3d 0x21fc03188850eba 0x65e020845708aa 0x1a7a3fcc05f12b9)))) (q (q (q (w 0x100c414487f8172 0x1fe443f813d0272 0x1f8c46c83010082 0x20a653384a08fc7) (w 0x22d2442c1610c71 0x11c360859b0b3e 0x1b7c3f188d5032e 0x1bec47c87729193)) (q (w 0x63c464813b109e 0x1b043f188d50dbe 0x65c020859b0b3e 0x2e409c47e388aa) (w 0x235605c86269193 0x208246cc3010951 0x165c09d810b09ca 0x239e17f82f491c7))) (q (q (w 0x4ec08481051021 0x28bc48c865891df 0x20a41b482fd0866 0x23410988df0ec2) (w 0x11e408281390dba 0x11fc0d988ef008e 0x21343b187670ed6 0x1d243af872b0d7e)) (q (w 0x115c0cb80410b3e 0x11e63f1857b0afe 0x237c3a4ca690bad 0x5bc02381970d22) (w 0x20842e985f70366 0x11e4431857f00be 0x220c2e9c0410fc6 0x28bc48c8656909b))))) (q (q (q (q (w 0x20a41f382ff0866 0xa410988df11ea 0x213409c869b0d22 0x234c46b847f0366) (w 0x23ac35e86f71266 0x167c02385d30e9e 0x15ec2bf8459032e 0x1043f1847910c6)) (q (w 0x238c0c785d68ba7 0xdcc41985d90602 0x42421880a910f6 0x174c43e813b027a) (w 0x1f8c2bd847910c6 0xe62020c1970082 0x27443be4197869a 0x254a218c4890916))) (q (q (w 0x11e618088ff0fda 0x9da2e9c301094d 0x24c1f646918366 0x1f8e00180bc8d7b) (w 0xdc23f6c37513cd 0xe261c489c50632 0x9da426c4b70945 0x84615b8211051a)) (q (w 0xce226dc47709b5 0x3cc09d487d868e 0x13402786009107 0x19e4024860e91a7) (w 0x21b400d48d391a6 0x1f0442b86d490db 0xb0415e866e8f83 0x235e335871290af)))) (q (q (q (w 0x182a46fc5b11439 0x1d72471c673029e 0x12d2475c6df0aaa 0x7cc38f44b58b3e) (w 0x142ec48ef8c3a 0x1441048f18f0e 0x207433748f38dfa 0x23d60828846903b)) (q (w 0x109a47cc2bd134d 0x276a483c32b0b3e 0x242e4f9829b057a 0x244e15f82bb0da5) (w 0x1aca48bc00911e5 0xadc15c89fd03ce 0x1740b682829233 0x21240c3813b03be))) (q (q (w 0x18c483869a923f 0x179c21f88af0bee 0x3d408380e3109e 0x12d619584b4920f) (w 0x61c4248907123d 0x242e8490783ce 0x241c48fc67f000a 0x79c4b086b1057e)) (q (w 0x1a4c166826904c6 0x215c4d246b19232 0xa0c2be821e90af 0x212442b8731120f) (w 0x1cc642b89db038a 0x1b9c375843f0bdd 0x193c2c9857d100e 0x241c08580f50dbe)))))) (q (q (q (q (q (w 0x7140fd86e91092 0x1cc415e89fd0dda 0x246434986b110ae 0x9a41368263059a) (w 0x17be489881c859b 0x1f742e3c2b50b8d 0x147e1cf851e8d27 0x1a5a358c37d129d)) (q (w 0x1cc638b80050012 0x1a4a358c5930d61 0x40c09f47dd859a 0x1740bc49198166) (w 0x257602e86969267 0x1a5a4b4c37b08dd 0x21124b8c103020e 0xb3616686d5056e))) (q (q (w 0x167c2ce837b144d 0xc0e2e48302908b 0x1b524c7c8450e25 0x10fc3ec499d856e) (w 0x26764ce86f08fb3 0x21624cfc2f70951 0x1f72422c047108a 0x205c09d49a58272)) (q (w 0xacc3ee89a50166 0x1b4a4d2c2cd0562 0x26943ee82af12ea 0x1d52166c2cd0562) (w 0x19a24d2c37b0706 0x1bea4d3c43b087a 0x1c0437b8651096a 0x38c0838109137b)))) (q (q (q (w 0x40c08289bc93b3 0x12d442749bd81c6 0x17dc34d85e71042 0x26f607189d9137a) (w 0x10924ecc43d0d31 0x3a44d649e78b3e 0x27ae3ed8702935b 0x25824cec7df1339)) (q (w 0x79c479c8f3056e 0x27be4ce826504d6 0x1bf2505c43d0ca1 0x28760048961056e) (w 0x99413589ef03ce 0xae436949ef933a 0x27be4f788f90d4a 0x167c511c4070fb5))) (q (q (w 0x7cc30386e90dda 0xb34315899d03ea 0xadc15c86b313de 0x167c0fa89ea945b) (w 0x101c36988f9133a 0x28b431689ef0e0e 0x3c446449eb859a 0x22061d8888093df)) (q (w 0x23e44f581f30c11 0x23e64ce8a2d0da6 0x3415881f312e1 0x4ec05c810712ea) (w 0x23224f5c8f9027a 0x17400648c98206 0x23244f58a2d80ae 0xac437349eb91f2))))) (q (q (q (q (w 0xac440b4a3b8e36 0x4ea40bc1d312ba 0x216e464881710b6 0x3d445788b11379) (w 0x232413a813b020e 0x1ac42f249bd91f2 0x27ac40f85f703ea 0x26f402e80630d36)) (q (w 0x23e442d88f91192 0xa0c115890690b7 0x27ae15886de937b 0x278a520c85b0f81) (w 0x9ac1328961057a 0xf042be83b893c7 0x21ea522c3f107de 0x241c0838975057a))) (q (q (w 0xa6c13288c9038a 0x290447c885b13c6 0x1b0415e86de948f 0x20ca526c57f0d83) (w 0x1dea43dc87b057a 0x269e4d3865b0892 0x1b4436787d90d99 0x1f643754a558c9a)) (q (w 0xaf432786ed0dde 0xa1414e87d994aa 0x1b042be8a471482 0x26f442d88f90afe) (w 0x21ec083813b004e 0x216e47c885b1192 0x8ac0c081bf0505 0x16642c983a290f7)))) (q (q (q (w 0xaf436543a387fa 0xaf435f43fd8dd2 0xe7c4f346cb8dba 0x193c37786eb087e) (w 0x1b441d186cc937b 0x26f415e86290d9e 0x42c07a86c10afa 0x1f04132887b01c6)) (q (w 0x216c16687e30d96 0x193421f89e68747 0x193636880e301ea 0x1934367c4730505) (w 0x6a41cf89db038a 0x1b2c35d857d0d9a 0xb341d1885b0fc6 0x10fc43246bb949a))) (q (q (w 0x193c2be86ef0dd6 0x1b0436780e301ea 0x6a44b081c50afe 0xe8c35d82bd0db2) (w 0xb343f186cb0b3e 0x22c48343a390b6 0x11dc37246bb8506 0x21ee4ba885690cb)) (q (w 0xa74142857d0fb1 0x4e41d1829b13c6 0x293442b87c110f6 0x1b341cf864c8fb3) (w 0x216c36582bd0afa 0x1f644b586c110ae 0xa742be8a548c9b 0x4e41d1828510d6)))))))) (q (q (q (q (q (q (q (w 0x1f6415e88570f82 0x1f6415e89f90c9a 0x1f0414c890a8747 0x193c49886e68c9b) (w 0xaf41ff47d98b26 0x201c10083fd0fb2 0xa1414e82990c9a 0xe8c3e0859f059e)) (q (w 0x181a1d1c57f0d82 0xa6416743fd809a 0x17362e682ce87ff 0x247a326c62b0fba) (w 0x1f740f681e707fe 0x1b0634983a30c4a 0x1a4c36082bf0c99 0x19361d181d304ea))) (q (q (w 0x4ea360c05d1095 0x9d41d186c112ea 0x1f660d580d68d83 0x1b0632686c10c55) (w 0x22ba3eec1070275 0x7b40f38299030e 0xe8c3ee8697059e 0x17da403c2cd1232)) (q (w 0x7d42f288150d62 0x18c34d8a2d03a6 0xe8c40b884b80ba 0xa0a403c8071092) (w 0x7b40048299042e 0x40c42bc1df03ce 0xe8c02e86270c76 0x1b0415888070c5e)))) (q (q (q (w 0x40c09d485b8c9a 0x201c3ee862690d7 0x216c32686c10562 0x1936326885b10d6) (w 0x1b0648f82bf12c1 0xe8c3eec8170275 0x212c09d480781ea 0x201e1d180f5100e)) (q (w 0x1f7409d884b0745 0xac434b47dd8746 0x205e3ee810712ea 0x212e3ee81070bed) (w 0x22bc45884b50e4d 0x1a6c3588814896b 0x342f284b500c6 0xe8c0e981f303ea))) (q (q (w 0x179c425881701c6 0x41c085869f100e 0x1ac43a744b58fba 0x1ac630a87850f02) (w 0x1f7630382b10c15 0x27aa403c86b0969 0x2164023898f108a 0xe8c40380570fba)) (q (w 0x215a3eeca3b0afe 0x74c0fa85bb0d62 0xc00586cf0532 0xe8c403806300ae) (w 0x12d408181390fba 0x12d61d1880703be 0x16ee37482bf0d09 0xe8c0e982750b99))))) (q (q (q (q (w 0x173615f84b50d26 0x1bb4326859f1249 0x16ec0f9860704ca 0x12d41d1869303ea) (w 0xe8c0f98607028e 0x1a4c2e682bf0c9a 0x7b436045cd896a 0x1a4c1d185cd03ce)) (q (w 0x288c34445cd896a 0x1b0414c82cf04ca 0x7d42dd81e703da 0xe8c34981f30c02) (w 0x12d42e6859f0c9a 0x12d60dd816a8747 0x16ee2be847f0945 0x1442326c43b0b11))) (q (q (w 0xbac1cb46b189f2 0xbbc1c94395872a 0xe5e00980d88727 0x19ba360c5b512e5) (w 0x16d43dd46cf8a9e 0x201e1c882f48fbb 0x1ada40bc4b70d01 0x10ec33e46b78082)) (q (w 0x212e25f84a2908b 0xaaa42bc02d022d 0x1932154c2a90302 0x16b43d642ab8b4e) (w 0x5843ee464d8b4e 0x216616680da8fbb 0x8ec0d681c912c1 0x23e42b98577059e)))) (q (q (q (w 0x9d415786d507e6 0xc7c26742af856e 0x18ac157892090b7 0xfec32242af856e) (w 0x101c31b486b87f2 0x414084816890f7 0x21ac43d876891f3 0x242e19587a090f7)) (q (w 0xc661f4831912f9 0x190a48cc3fb0c7d 0x15cc460492187f6 0x258411c823b10b2) (w 0x79c0f682cf07e6 0x9d4359899d059a 0xabe15782b70572 0x9d415782bb1039))) (q (q (w 0xa94151891e855f 0x207603088be8577 0x216610081fb123d 0x19bc41f8553102d) (w 0x9ac132891e902f 0x230605c88ae917f 0x22721c4c2eb0711 0x242fb492582b6)) (q (w 0x994498c781000a 0xac4388496b84d6 0x9b44b749738dba 0x26f618d8016931f) (w 0x276e0a881630c01 0x8044f1c1fb12c1 0x258e0a2896293cf 0x27ae37483790db5)))))) (q (q (q (q (q (w 0x2582358c5b10d61 0x16824fcc1f903fe 0x39413c4a238fce 0x27c0704a3b8526) (w 0x291e02786da9483 0x1fba526c4ff0b41 0x56c16447ef89fe 0x99c5204a558512)) (q (w 0x2cc4194a579486 0xbac177841a94b3 0x11fe170847e94b7 0x25b2302c2df0c09) (w 0xf3c17c496d87c6 0x17362e6891285f3 0x238a35cc0230d71 0xb7453648e393b6))) (q (q (w 0x276e2d4889c9227 0x1a9a4a7c5a5129d 0x168c46146a78012 0x23162d288c49187) (w 0x23ca03ec45d00f9 0x11844ff48f3943a 0x252e22f894a88c3 0x23da4ffc5b11461)) (q (w 0x16cc44e48f785ae 0x1eee15887ba913b 0x295a455c15b1155 0x168c49d4a1d830a) (w 0x249e17589269463 0x16224f4c5b113d1 0x16b44e34a578b52 0x297622e8428938f)))) (q (q (q (w 0x1f4a52fc45508dd 0x13cc4dd47d38b4e 0x126627d84989377 0x1f72530c5ad08e1) (w 0xacc16547dd8562 0x166e2cd88b894c7 0x1a9a215c54f0855 0x117419646a7830e)) (q (w 0x103e2078a64865b 0x27fa45cc57f1489 0x13fc2ee49ff88b2 0x291627e8a508bbb) (w 0x1eea46fc45911bd 0x13f44a64a518b66 0x116622c89e8929b 0x28a24f4c45f1291))) (q (q (w 0x5844e34a298b4e 0x16460318590938f 0x108a24cc54b0931 0x16d4492442388ba) (w 0x24962d98a6288bb 0xb222cdc58f0b35 0x5143344a638b6a 0x245e37e891694cb)) (q (w 0x262a533c43f1185 0x193c16682cf03da 0x11c40af81590c56 0x2674157859f0b26) (w 0xae435980570c0e 0x29ae15b82750bde 0x193c4ad89dd0dbd 0x262c46d49dd82aa))))) (q (q (q (q (w 0xb3c0f981ed0c0e 0x11c44ee862b059a 0x167c2c98a6b08d6 0xae4359899d055e) (w 0xabe15b82750bde 0x26740f981f512cd 0xadc13a82b90d66 0x12744f242cd855e)) (q (w 0x4f44fd813a91b7 0x9d42f782cd0db6 0x204c1578375056e 0xae413a85ef055e) (w 0xdec31042af856e 0xdec32b42b78eb6 0xca452e42b98bfe 0x55432942cd86de))) (q (q (w 0x128c2e484ce9027 0x259e02e8882899f 0x1f4e149852f0fa5 0x12ca4eec43f1189) (w 0xe7c52e44b38a3a 0x279603085d08a3b 0x22ba4fdc2bb059d 0x29760c380050012)) (q (w 0x17ca535c1e703da 0x29b63c580050012 0x26d2181c3030951 0xd544e24a6f85ee) (w 0x10ec39143558a2a 0x29ce19584dc94e3 0x29d615783a30ce1 0x29d253bc3250031)))) (q (q (q (w 0x10fc34c45cd8b9a 0x253a53cc0e714eb 0x14bc3c74a7b86fa 0x23c253ec78b0f0e) (w 0x242f9881f0a5e 0x5ba53eca7d000a 0x29fe24480050012 0x14fa540c00902d1)) (q (w 0xdf43ab4a83878a 0x10fc3bc4a858c3a 0x14bc3764a878cce 0x10b61e7842c9513) (w 0x25e64bc82db06d5 0x27fa545c43b1189 0xa5c4624a8d8892 0x9c017836e951f))) (q (q (w 0x15c436185769523 0x161a361c26b097e 0x161e27185a50a5e 0x15c244dc25d1135) (w 0x99453f4a9384d6 0x18b2549c5711526 0x189a54ac2af0746 0x2a5e31d80050012)) (q (w 0x1a6a0b5c00902d5 0x2a663a78009000a 0x1e4213dc2af04f5 0x6a54dc50309fe) (w 0xabc3f746a58d4a 0x2a7e25b8a36953b 0x1372348c2af0d21 0x1b4a26ec1b309fe))))))) (q (q (q (q (q (q (w 0x192a550c2af057a 0x154c3ca4aa38656 0x2c40558636954b 0x84c2a78248954f) (w 0x1b4c0d986e69553 0x2ab62d685a09557 0x2abe2f381590019 0x2ac60ac81550bf9)) (q (w 0x4c4095801f0085 0xabc2a782468087 0x18ac05686dc848f 0x289c36d40ad954e) (w 0x6cc5394a278dce 0xabc0eb4a7389fe 0x2ace002800c954f 0x175a55ac04108d5))) (q (q (w 0x2ade3be80050012 0x2a9a478c00911e1 0x1042d040498092 0x13fc0d980489573) (w 0x119623283628093 0x1fda55dc2af04f1 0x5241634abd8796 0x12fc3564abf84ae)) (q (w 0xc13380ba9583 0x141402788889587 0x2b161e5853c9113 0x4ac093803d089d) (w 0x153c2aa8766958f 0x28e62968a389593 0x123e247848b0add 0x1fbc373818f0f21)))) (q (q (q (w 0x17e438d47ef83b2 0x13fc3a94acb8f42 0x6a41044acd8a0a 0xabc1d186f68413) (w 0x2b4622085d4959f 0x2b4e09d80f31021 0x2b5622284410bb5 0x11ea568c44515a1)) (q (w 0xc4c238447b8bd2 0x165c2ca83810a16 0x128c0d684ce8a17 0x96c12985be8b2f) (w 0x96e07a882a84a7 0x49a2f4c3290c95 0x3c44234ad78066 0x2b6e02b813a95b3))) (q (q (w 0x24aa51bc1a3146d 0xcd43024add81e6 0x16242ae82c695bf 0x15419a836e8abb) (w 0x2b8e081881095c3 0x15c2076c0ed0b6d 0x64c42545b7896e 0x2b9615782c69097)) (q (w 0x1712573c28b0b52 0x2ae2574c1f103d6 0x2bb62d48aeb855e 0xa2c2d481511031) (w 0x90413c48198e22 0x1be440c867a8483 0x18dc56c865884f3 0x1844408815d02ae))))) (q (q (q (q (w 0xc2a0abc05700ba 0x964573415d8166 0x19ac51c85889033 0xb1c12788350876) (w 0x196241ac7110b52 0x224408815b01e6 0x20d40ab813d0276 0x1d74388828b055e)) (q (w 0x20d613c86f90af6 0x1c4251cc2af14c5 0x28ac09d4aef93b6 0x1d9c1098aef02ae) (w 0x1c441458279106a 0x55e37c86dd055e 0x1d9213cc2a50b89 0x20d63b184f303ea))) (q (q (w 0x9e2515c2131575 0x27743b142798546 0x1964149857b0eba 0x7d43b286f91366) (w 0x55c0f681e70b8a 0x1da443d8a609577 0x9942b9487b8082 0x21ec1f98aef8a6e)) (q (w 0x2aec020838308a6 0x79c2e281f30c22 0x55c0fa876503da 0x20d641a815690f7) (w 0x2b2441a85a51571 0xabc0fa876510f6 0x20d60ab86f90dba 0x21ee4d981590cb1)))) (q (q (q (w 0x2aee308815f0c6d 0x79c30885c510f6 0x20d40ab81ed03e6 0x20d61578a3a82af) (w 0x116e2d3845b1331 0x1d8a43dc1cb024d 0x29524ccc76109f6 0x9041634a3b8b6a)) (q (w 0x29562798aea8483 0x65e3d9819706dd 0x15e20abc1570ed5 0x13fc3b144c98992) (w 0x16a41578a1e8af3 0x138c5394a1f8516 0x2bce2bc86be95e3 0x25fe157897f0ed5))) (q (q (w 0xabc2fc824303a9 0x25fc3b181b303ab 0x1b7437c804115e6 0x1c443b581570d7e) (w 0x9de157827692ff 0x288a579c15715e5 0xabc020876b0b4e 0x3b2511caf30df2)) (q (w 0x6cc3b140eb81d6 0xa4c0728a2a81db 0x2bd64a7876295e7 0x168257bc2931455) (w 0xb3a57cc2af0af2 0x9e42e28afb84ca 0x23143b2820103f6 0x15ec3ae892f0876)))))) (q (q (q (q (q (w 0x10d436442798ec6 0x1d9409686110706 0x17140fd81cb03f2 0x994136826b0c6e) (w 0xa1414982cf0cb2 0x25fc37c80e304f2 0x288c3b585a70082 0x1afc076827a84f3)) (q (w 0x18441c18af481db 0x17140fd81f90eca 0xa14167826504d6 0x55c37c827901da) (w 0x3b6511897f0ed6 0x2be213cc2af1499 0x3b402085a71592 0x55c35f86dd0df2))) (q (q (w 0x17040b340ed8ed6 0x59e056867a82af 0x17aa2e0c2851455 0x10ec46145eb8b6a) (w 0x16f42f184088d93 0x16f61c788068813 0x178e3f0888d0f21 0x1d5a3aec259058d)) (q (w 0x1c8a3f0c79d09fa 0x964327480791ae 0x1eb421d8778925f 0xb4c16b83de92ff) (w 0x11b41eb84249447 0x10964ff879a87af 0x1dd2526c5551289 0x8c42b94af589e6)))) (q (q (q (w 0x13f4279875495f3 0x1b9425b86e895fb 0xc96192801695ff 0x269430783790c35) (w 0x2c0625f84a6934b 0x15462aa85510dc9 0x19ba581c37b0e95 0x97c3154a47948e)) (q (w 0x23ec317425f919a 0x2bc31248fb919a 0x18fa582c3d5015a 0x5aa583c63509fa) (w 0x1f20b5c187000a 0x140c45a4b098162 0x251612c8944916b 0x1682585c2f70659))) (q (q (w 0x1e1c47843d787ae 0x2c364d2846e91e3 0x1d52587c4351309 0x181a588c50509f2) (w 0x1a0a589c61f04b2 0x10ec52f4b1593d2 0x188421d861294bf 0x2116422868a962f)) (q (w 0x110e22384430bb5 0x111e337875d0d11 0x15921ebc0ef07ad 0x199a243c4870906) (w 0x15da3aec64f0a92 0xd0c0e14b19896e 0x12820e1c5850b12 0x207a58dc2e105b6))))) (q (q (q (q (w 0xfe43354b1d8876 0x2ace0048ab2963f 0x1b4a590c66b0ddd 0xf40944b2381de) (w 0xd5c4f08856964b 0x2ca60508128964f 0x90c444444b8896 0x2cae15a82cb0487)) (q (w 0x1e2596c5af11c1 0x2c9c0964b2f8066 0x56c0b185fe964f 0x99c29b85729663) (w 0x2cd62a689e89667 0x2cde150829f123d 0x2ce63a984e30ea9 0x1d62497c92f0ccd))) (q (q (w 0x29b259dc6db04b2 0x1daa59ec96104b2 0x154c36e4837906e 0x27fa2a8c5510ec2) (w 0x242f34761887a 0x3cc09a4b3f800a 0x1400485e4826b 0x2d0e0ad86569683)) (q (w 0x1dca5a2c0f30bed 0x4a25a3c7a10876 0x9820e7c2a7039e 0x21842d045c38b86) (w 0x2d2e29b85709693 0x194a5a6c07d0e25 0x6cc4cd4b4f828a 0x2d46194888a9337)))) (q (q (q (w 0x5aa5a9c0fd0d2d 0x153c2ec41c5838a 0x2d564b080050012 0x1b925abc6cf0d0d) (w 0x1baa5acc54f0a96 0x29fa552cb59154a 0x15245364b5b83f6 0x2d76131826913fa)) (q (w 0x2d7e3bc85490dbd 0x2d860a2814f0bfd 0x2d8e03b807306ad 0x2d962d885a70f4d) (w 0x1eb2532ca650d15 0x18025b3c6ef0a92 0x1a92510cb611442 0x1c1a550c3a31542))) (q (q (w 0x25925b4c6d30a92 0x58438e4965829e 0x52c3174b6b8c82 0x5843124b6d82a2) (w 0x15243d24b6f82a2 0x154c31e4b718dd2 0x1434f4b738c56 0x5143114b758012)) (q (w 0x5543244b778296 0x2d025bbcb770c4a 0x101c3ac4b418f0a 0x1dbc5ba4b798c6a) (w 0x187c20385fc96eb 0x11b42378b7906f6 0x2df630a8ab296f7 0x2ac4311815f0bfd)))))))))) (q (q (q (w 0x2a5c0aa8b3e8bff 0x2dfe22486669563 0x2e060fc82051681 0x1dd25bfcb7f0f59) (w 0x57c3124b8393fe 0x52c2fe4b85829e 0x184a5c2cb850c02 0x1d6a5c3c74b009a)) (q (w 0x55432b4b899672 0x10ec3234b8b8c6a 0x2e3658b815f0c72 0x2e3e32081550cc5) (w 0x2ac454b81550cb9 0x1d6c59c858a9563 0x4b41e880a49723 0xa8c4784b93824e))) (q (w 0x2e5e1c1894e972b 0x26fa5ccc43b13fd 0x2e7621d8b9b81de 0xfba5cfc2a510f5) (w 0xd342274ba1882e 0x2e96177841e9747 0x2e9e2a185450f29 0x5d4c2a50a35))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100291544634567647238),(2,1026919682631073931),(4,1026919682631073939),(6,80274013634576),(10,7822338328240803946633),(13,95663820357678),(32,95),(33,66498447197157976588845200),(36,481917598876033041),(50,7674777888649368551568),(62,517963990832963606),(76,14563532854),(77,64383048328715367900954771),(83,121508719665298),(86,117657944973335),(117,117570471193471488694116358),(118,14362820694),(128,86322065391674),(136,981886983952629915),(137,35667554709024130031992854),(146,126458200129735),(154,716158662482206859),(171,213862125977699),(174,716158662683549838),(179,963857191877132311),(180,106663836270730),(181,1026919682631098536),(182,106664641577098),(183,15234908298),(185,14315123789751604543522),(186,106663970488458),(187,106664238923914),(188,106664775794826),(195,107214464712872),(200,14905428604010761609222),(202,1368207),(203,8855432564711244300430),(204,15436464295),(206,1213336651434709854225462877293230616804341222807568832172872042143816),(210,68916704736828746720600217),(215,136905573990569),(222,102266259734699),(223,95669055742090),(224,1035924131965681803),(225,174245343403991477236379598329606440550466),(226,125356406562984),(231,544751652698615851515485831316),(234,309520979423055066573893394474),(260,1080969476101750956),(264,562982392705753130),(266,2312442300355490579888528234397714),(269,102266662445202),(270,133053390684339),(271,133052988022930),(272,133053390676114),(276,174245343485126068015606331356558073069634),(288,2596443078644095970021955156049946),(289,4390680905253208317983),(291,517946396499173414),(297,123617129618052973334986786),(301,932347937874485393),(303,136349642924089),(313,136352328261805),(315,32989308665898),(316,4722897966455855734831),(317,32989308600346),(340,105565801365660),(341,68727262109756),(343,516155),(347,113259362353233),(348,927827294809628700),(349,7121294485151041167390),(358,62871780211568413543907354),(369,14794739153262386675778),(380,134706416558269),(385,1040455773099507878),(386,126457663258823),(387,69521130771167260737863874),(389,716158662482223246),(396,70428415467721786926940354),(402,128104380104841),(406,517963990832963654),(411,66499000698578074529382538),(412,119860459298954),(413,119860593516682),(420,1044962122311000233),(424,9187568547375831818456),(426,132506722107533),(429,4722789871817522159633),(452,132505044328590),(453,134706416214162),(457,959381633421082768),(458,131955422773392),(459,7969898747490334834833),(464,1089990971155439762),(465,1531967),(473,1089990970954121427),(474,981902380739747986),(475,1089988771796639890),(476,1089990970819895442),(477,1089990970954113170),(478,132506722107595),(491,21269879230375591687409443985720344607),(494,1040450275608486035),(510,648561780674912271),(511,106115422945461),(513,1040449725315375251),(516,2434136767347830231678982132613144),(519,9187568539678377894089),(523,74962256293719262833090758),(526,936862535235526815),(529,517964540790104138),(530,1080922190859853856),(533,75264192533101615365374007),(534,5050926655077383331691285249196232),(536,125908511481958),(545,15052993575241854238749),(547,614066016778082645136678060062),(549,8080633257327412322444),(552,14832844956),(553,508958440845213713),(556,64878769987646),(557,562999986569347103),(558,68723839295517),(560,562999986703556637),(561,396364600662482975),(562,4058639521273291726862),(563,7969961822627082592394),(564,596757225045801650684908077250),(569,106664641618058),(572,8523422700980246069390),(573,222109000056931),(574,1884387),(575,1982691),(576,136355885326525),(578,13429734148749316948012),(579,576527280676577368),(583,16711983320),(588,517972787932479526),(599,9187564043226314367183),(600,7301984406539018407394448899768392),(601,2434149150677748454006948261855266),(602,873801143792525458),(604,132506654998729),(605,113808983597127),(606,1121523315976626377),(612,9187577545777181294761),(613,4058765635257266298927),(614,752161615071535118),(615,9150666051479267508390),(617,38690238436165147829960747),(621,4243246592293017018410),(622,486447588594638895),(623,986406526565638286),(626,4353949547791886106646),(629,13282155690358707970088),(630,109962438238345),(631,16108069036),(632,1085495068847743184),(645,4722902473354957627424),(653,68915893012521213693763723),(654,517963990765748250),(655,4353954082180255375410),(664,13724918087124272185396),(665,2515308503280075497729613917339700),(670,136355885498580),(671,134706416484532),(672,136355885252788),(680,15436791927),(683,117572463712091412198244406),(685,4722929496600915484731),(686,2596457950851631942132952361041952),(687,9187564043225576104141),(688,38690238458672699398389817),(689,299615645720173218365675388960),(700,117655193960495),(705,8043712772873949134986),(707,4612231017211802509372),(712,8043712770123626700938),(715,1117024664487215270),(717,37783396492999086425473112),(731,1121530463808970936),(732,1035945575932575886),(733,1044962120163614886),(734,8892357580805304238225),(735,15089887040847405711394),(736,851243555451494426),(737,2434136759790973803798492227059736),(738,963869287847886934),(739,10603733055),(740,127008761258150),(741,14315123807345938333762),(742,1294399),(744,86871217618974),(745,1044962121573064870),(746,14942313105852063088706),(747,126453636218982),(748,133050705985650),(749,15052993570294320398402),(750,486447590205251631),(751,1121523315305160857),(753,16108011631),(754,131951194357872),(755,85771705991196),(756,914281307998478367),(757,292768064666533919),(759,12483543103),(761,136349240868984),(763,9799024746),(764,68723839295544),(765,4612167936026263920666),(767,85772108693537),(769,62127709175822),(770,116009685147786),(787,83572682735640),(793,515043509754858294182025461899),(805,414381198463688735),(806,2031745),(810,576509136116899857),(821,68725584363552),(822,13825335350),(838,1121523315976560841),(840,481918149437308975),(841,12886196287),(843,105562915291200),(844,517964540790104090),(845,113259496685646),(846,98967590600828),(847,119856566452314),(848,1121528813870399686),(850,102266259095598),(851,1026919683100868776),(852,9187523509179930837204),(854,1121523865061171369),(856,62129386946607),(859,562999987106488352),(860,111611974123661),(861,6936818043812565958807),(862,972895729025728659),(864,292768064666533913),(865,9187568546823726858409),(866,9187568547375093317812),(867,1121523863249158325),(868,563016481593057340),(869,117659421818943),(871,86869405491230),(920,864790096045736000),(932,68312241840519033654427750),(942,136349911801884),(944,508956790973792285),(983,126457662546031),(984,1026942225639678146),(985,113813011112078),(986,131956831797359),(987,1117024659184681049),(988,932357836364963985),(989,576496490122575897),(990,8412692696941886718105),(991,837765749099683982),(992,12886327359),(993,576509136184016927),(994,48383880863775),(995,1080990364070625361),(996,74962256293719262832951494),(997,1026940026280878283),(998,68916778559838786648817806),(999,8412670175645416308881),(1000,68916594069877852527411339),(1001,563016481592795165),(1002,4058747601066272350250),(1003,1080983767806247005),(1004,828755250437603476),(1005,508958440845156369),(1006,4362526745),(1007,12482781247),(1008,133054732320879),(1009,117657945956491),(1010,1049409089505706064),(1011,16644751479),(1012,15436030071),(1013,16644882551),(1014,113808983597131),(1015,8485997703954224766990),(1016,936862535705477259),(1017,8523377664984039940300),(1018,3948026620722459328591),(1019,136355885252793),(1020,113812742332555),(1021,74962256090988549654396966),(1022,102266997989522),(1023,38690238206454625577926688),(1024,562985691509096479),(1025,1121523864993988761),(1026,576496490458120223),(1027,981890277789138976),(1028,118208171548814),(1029,118208171557017),(1030,136353335009399),(1031,113811198828698),(1032,117657543196758),(1033,864776894657339417),(1034,716152614698319918),(1035,1085495613905100830),(1036,4612230989720387510304),(1037,576511335207272479),(1038,968388282986913931),(1039,9799024764),(1040,102264380407866),(1041,837756952402681914),(1042,869296995013394588),(1043,1040449725382910154),(1044,127008761233582),(1045,113810125045905),(1046,118211795427475),(1047,136353267245134),(1048,117660630048832),(1049,9799024694),(1050,562982392370028573),(1051,14362312823),(1052,136353803870262),(1053,1121530462063755417),(1054,113810125045899),(1055,136350046019614),(1056,66528238559257),(1057,96217939001483),(1058,119857371389982),(1059,87421510426771),(1060,102815008759955),(1061,1121523315976298665),(1062,1121528813870399654),(1063,102815008776282),(1064,788217356300238987),(1065,842269348257251467),(1066,14430003350),(1067,8043694749126906568850),(1068,1085473625149259806),(1069,1117024664621293736),(1070,932341340804694166),(1071,1117025761380720704),(1072,136352327721024),(1073,120410952949907),(1074,1035891143395270710),(1075,106111194497070),(1076,8154433764214355206280),(1077,136349643120727),(1078,927837191353647150),(1079,131951999442974),(1080,113260301770782),(1081,85766269542459),(1082,864793938631483456),(1083,927847088032440384),(1084,576496490189684767),(1085,846771848238809236),(1086,121510666264714),(1087,8043748777478558138458),(1088,8966153565948462940307),(1089,87421711663243),(1090,981868287690809377),(1091,8080597228530393317516),(1092,43433863725087),(1093,68725584248858),(1094,16107036775),(1095,16711983288),(1096,8855414550312466382990),(1097,16107552879),(1098,87421711769654),(1099,131955691233424),(1100,113810125013137),(1101,36574359866791184122036249),(1102,563012080190840864),(1103,106115355795602),(1104,4722929496602325114971),(1105,6161743979463571816470),(1106,87421711728787),(1107,136354006221005),(1108,72542670448848202592542857),(1109,563001636373930013),(1110,4722929492202868924445),(1111,873794544776364170),(1112,113812541137055),(1113,1116979576859156510),(1114,463904850170994702),(1115,6789090952341408063631),(1116,968382784086392978),(1117,119308287082633),(1118,1116998267818156087),(1119,9187347845151808798750),(1120,64986920929204273545330826),(1121,563016481593065532),(1122,563012083009683516),(1123,4612231018861203963954),(1124,118210050646163),(1125,837765749099577482),(1126,1116976274834137143),(1127,4243246591742992531498),(1128,111611101692043),(1129,927828394320977935),(1130,7932816107608877383704),(1131,8043645175991202480160),(1132,1040455773166624934),(1133,15637995687),(1134,8892357580805304344770),(1135,62128313196576),(1136,4722911454162846146592),(1137,105563720646689),(1138,7084261359569871495198),(1139,69823878766432928203858114),(1140,4353949569234174959671),(1141,119861129699418),(1142,68916704763853643288092819),(1143,1089967324742025232),(1144,1089970077414260850),(1145,837768498281513023),(1146,120407194804371),(1147,282280555275775397087943393298),(1148,986394982230515867),(1149,1116998270905163831),(1150,4722929494952856346704),(1151,1040449725315760270),(1152,7084252354570109820987),(1153,8412710712439907877058),(1154,936862535503962271),(1155,6936818043812565958802),(1156,118211594494102),(1157,68175828475979),(1158,1080969475833266320),(1159,1103501219409182857),(1160,4612231018861204095058),(1161,1026942225639629000),(1162,120407194714251),(1163,837768498281513018),(1164,83569997979735),(1165,75264635363109006095352008),(1166,136903694680233),(1167,810742502202261534),(1168,1089954680358510679),(1169,932356186829086879),(1170,508942495779250208),(1171,69521315265630145689002178),(1172,7121222421509420777611),(1173,87421510361227),(1174,12953518253),(1175,1116978473857392668),(1176,98967590600810),(1177,7158151948349799022735),(1178,1572993),(1179,119311374598343),(1180,113810125013131),(1181,4722911481653858385982),(1182,563014831990071358),(1183,4464404833902378024992),(1184,4353940568632795340862),(1185,73752592532275843088703636),(1186,36574359866792833389576223),(1187,563012083009732682),(1188,4722897966455855898686),(1189,4612167953620597465117),(1190,481939042305957930),(1191,68727060914256),(1192,4722911483302722863129),(1193,1040449725517127830),(1194,4353683833214512390166),(1195,96218677321870),(1196,114363102093451),(1197,120407194837134),(1198,7084337941660231131200),(1199,4058707078016749789201),(1200,98967590600758),(1201,4722789871268302938141),(1202,4612109406826045628433),(1203,96217939026059),(1204,4722789871817454780433),(1205,1121502422503882858),(1206,119861331779735),(1207,106115422945437),(1208,864793943463911488),(1209,117660629778495),(1210,102815008776246),(1211,932356186829086859),(1212,8486479672687237652682),(1213,16107036726),(1214,69521204589670402503540930),(1215,136354072559709),(1216,576522882093252687),(1217,8966158069548157419667),(1218,977351494192562208),(1219,50583642456138),(1220,4722861935459813539895),(1221,869298643206905910),(1222,102266997989527),(1223,1121502422637977753),(1224,4722875441310759321679),(1225,70126220951341723301773506),(1226,1121530463808970968),(1227,576529477887787088),(1228,126458199400534),(1229,32342123261368361407602719),(1230,12886425663),(1231,127008760971335),(1232,616567892008640794358029500486),(1233,3468402267055859392541),(1234,131955220938833),(1235,14631010397),(1236,73752592536779443454320793),(1237,4722789871818059030559),(1238,50033282474013),(1239,1040450275608510671),(1240,1121528814205984976),(1241,106115020071065),(1242,531473140380385302),(1243,423388948413816864),(1244,576529477887787040),(1245,563012083009781840),(1246,109412682432649),(1247,50583642456090),(1248,4722861930511541452855),(1249,981899081869263046),(1250,132506722107596),(1251,544971293200973849),(1252,126455582638222),(1253,986375739837407374),(1254,4722897968105123176495),(1255,9187573055923462799573),(1256,1044962122311327951),(1257,106115221594269),(1258,990895282651758619),(1259,4722911478904005312567),(1260,517963990765379610),(1261,68723839295520),(1262,4612194984015260254237),(1263,9187564043226448634064),(1264,990895282651816076),(1265,1085473625149341750),(1266,7637740263321761865758),(1267,132504104632374),(1268,4722897966455654572094),(1269,131955220422710),(1270,62128581705807),(1271,118208171581587),(1272,3948026620171965292614),(1273,869298644482064438),(1274,8855306451275415355536),(1275,3948026620722459303962),(1276,106114952863798),(1277,7121271967152904314910),(1278,869296444452053046),(1279,62128581632032),(1280,66498742345067553988214924),(1281,4722875438011351556121),(1282,423388948413816861),(1283,69823878752919380542677186),(1284,972895731106177177),(1285,837755298839748666),(1286,69521204589668203077296281),(1287,8597155617034575487126),(1288,4722929499351238410332),(1289,1094493471136465043),(1290,118761684885575),(1291,8929206035155875692742),(1292,132505110683753),(1293,70126220951343373106135234),(1294,75263159416390583672053896),(1295,833234654902837280),(1296,86871888756769),(1297,531476438915244054),(1298,8929264583050610270409),(1299,62263738417238016719765518),(1300,563001635836788765),(1301,517946946456313882),(1302,788217355763310608),(1303,8412710713539151020189),(1304,4612231017211601076286),(1305,75264524628591471295561922),(1306,1121515068766748853),(1307,1044962122310992039),(1308,35738154917920),(1309,35738289135645),(1310,9187505488733838868674),(1311,119302380855327),(1312,7969822201690302128264),(1313,9187505488733100589209),(1314,563012083009781839),(1315,927828388281180175),(1316,75264561580636860640370904),(1317,1121523865061171353),(1318,391843957598208031),(1319,10671538203),(1320,508942495712018457),(1321,1085485721589465289),(1322,576525631073640507),(1323,563013731270271036),(1324,716156463526002742),(1325,119311374590104),(1326,8412526041763293757582),(1327,576529477887721504),(1328,544987237864570912),(1329,35738289143840),(1330,86871888592929),(1331,4612231017210325729309),(1332,1040455773166624942),(1333,1026926829993582734),(1334,1116991675178483832),(1335,896281202939060246),(1336,105559358136384),(1337,3984978655114472939567),(1338,4612203982418153283610),(1339,128104380170377),(1340,4612203982418153299997),(1341,563012083009576977),(1342,9150675030637351862389),(1343,124806650757288),(1344,68915929865476964466614410),(1345,134706416476340),(1346,8929151952371149840465),(1347,9150566931049000927325),(1348,1116961434917298230),(1349,563012083009675324),(1350,563012081130143773),(1351,4612194984015327404061),(1352,114363102224523),(1353,9187577554575019221164),(1354,10201063448),(1355,810742502202212376),(1356,927840490828922958),(1357,15435948079),(1358,58827831894030),(1359,9187564043226314031272),(1360,11677712447),(1361,3948017612972643278879),(1362,16242229367),(1363,495428397758234638),(1364,4243030392569445408790),(1365,102258205646891),(1366,545000433480613950),(1367,702641815883431969),(1368,6641602578040793268257),(1369,8412526040113757683728),(1370,70374918914128),(1371,1035926881885814886),(1372,70376663924798),(1373,963853892805378081),(1374,136355885293753),(1375,38688024583653881769353241),(1376,1121523315305357481),(1377,9187311814154826997899),(1378,136355885498585),(1379,65894279435247594815783057),(1380,133055269232695),(1381,105560230289464),(1382,13825335343),(1383,13825065023),(1384,14942425704639981224002),(1385,7895922622209901838422),(1386,15053106169082238533698),(1387,6936682921528617214091),(1388,87421711753363),(1389,96217939001489),(1390,87421711687819),(1391,8080624277619236724887),(1392,986402681496150155),(1393,7896048724099583787094),(1394,4722659249834733010976),(1395,562985691509096480),(1396,1085485170021490774),(1397,70376663924795),(1398,563014831989858363),(1399,1121529912375124149),(1400,37783101309053013278023727),(1401,4612203964823819771933),(1402,1080983764786307162),(1403,4612203964823819755546),(1404,1121515066820567219),(1405,136902151209141),(1406,131955220668523),(1407,1121524407836917814),(1408,1121523314097201318),(1409,981897974504890385),(1410,711652309847171095),(1411,113259899117592),(1412,4243161012903638130719),(1413,896279553872953431),(1414,72543149884024840212152352),(1415,995414823251197984),(1416,131955220668463),(1417,1116971876787626000),(1418,47757292772735511156998174),(1419,119856431865872),(1420,1121528813870317752),(1421,15571148995),(1422,80273610612827),(1423,563016479982411808),(1424,50033685086240),(1425,837719562094108699),(1426,8117490716677812420753),(1427,39216688545572550453213186462703657100),(1428,8117526745474831425676),(1429,316948618515069213453735690271),(1430,544971293200932896),(1431,7674552679528794251400),(1432,85771571175457),(1433,1121529912375025817),(1434,38689869460740280534294590),(1435,6973711525362110013470),(1436,1080977168656080974),(1437,1117005962520567865),(1438,9150395803062139101241),(1439,8412526040113757782044),(1440,1080962878159519856),(1441,927827290380312609),(1442,716158662817759338),(1443,14630600797),(1444,74960484942352545051312190),(1445,1121529913448792245),(1446,65893541236683935987531798),(1447,864776894657339423),(1448,111608819572762),(1449,7084391983756851953728),(1450,8929251051358054056055),(1451,133051511136286),(1452,15436013683),(1453,1085492317719527592),(1454,9150454357004389654647),(1455,136354072551514),(1456,85771570913311),(1457,8707854107422428897417),(1458,1966209),(1459,16644014199),(1460,136351925067834),(1461,1080969473886650401),(1462,105563317084191),(1463,86871619674145),(1464,136355548946544),(1465,126454038716440),(1466,981883686357368922),(1467,86871888822305),(1468,1117005967486820430),(1469,614080524773717556881561190432),(1470,810742502202146832),(1471,136349911810141),(1472,869293695404482672),(1473,8855418990682926866464),(1474,86871620321313),(1475,8043708236831480209423),(1476,131955220652110),(1477,927827295346475041),(1478,981868291314917409),(1479,1080949682677350433),(1480,8855364967278741930044),(1481,56826155056903920744022156),(1482,73147133381172415805235314),(1483,68727060914193),(1484,563012081935835168),(1485,414381199000559647),(1486,562999986703786015),(1487,869289846375661716),(1488,614090803558148201128545271958),(1489,121510666338513),(1490,1117012018358452376),(1491,133056342990967),(1492,8412584596254762442891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577883,get4 s2577883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca5d5c54b0f51 0xd942194bad81fe 0xc042188ba0975f 0x1c240d987a09743) (w 0x289456f88269763 0x105c3e4885b135e 0x1244180843113a2 0x12445d04417899e)) (q (w 0x2e9c5d58796899f 0x26bc1e28a168f93 0xc041f74a258602 0x2e860d9827a95bf) (w 0x2a0600281871501 0x23fc3e6c2dd0f99 0x282c37d4ba78602 0x24de1f289369417))) (q (q (w 0x2d8430a89b31565 0x20d43314ab3829e 0x1f363e68372906b 0x1a12300cb970c01) (w 0x7fc59f4b61918a 0x2cfe32e8b3e9757 0xb3c14c829b1755 0x1d924b7c96f0cba)) (q (w 0x1dd21fdc64107f6 0x24643b14bab918a 0x2ece079883c9233 0x13ba48ac0511229) (w 0x1444684bb5839a 0x2ede079813891a3 0x279253bc1b114ed 0x2dc46a49e580c6)))) (q (q (q (w 0x2d761368b5c91ab 0x9f25c0c1ff1701 0x123c354427d855e 0x27c622f89f08d53) (w 0x1b0a493c2e7124d 0xac455f46c382fa 0x120e24184b2957f 0x142a259c5491135)) (q (w 0x11544b2450b8b62 0x7562ca81d49137 0x258a4b2c5051301 0xaf445a445588aa) (w 0x258e15e8b2c916b 0x75a2b3c5ad0acd 0xabc3f741d78a0a 0x1fbe15888e08b5b))) (q (q (w 0x15724c0c5450ad1 0x163c4c2455d8b1a 0x233e27d88ce965b 0x2a82223c5cd088d) (w 0xabc554459f8b3e 0x117e22f89f69543 0x266a2d9c5b312c9 0xabc51d4965855e)) (q (w 0x16b654d85ac9337 0x17aa2d7c5af0fdd 0x16642ae45eb856a 0x115e22b8b2c8abb) (w 0x18b21c9c2ed0725 0x10ca3f7c60902be 0xa6453649f78782 0xa644784a3b8536))))) (q (q (q (q (w 0xfe437c4aa98536 0x1e4c28087548df3 0xfe403e47af8f5e 0x1e7427d8794965b) (w 0x1e8427d87989773 0x2ef61fc876a9777 0x1bfa5dfc3830c31 0x19825e0c70109f6)) (q (w 0x1dca5e1c65f09f6 0x2c5a5e2c77109f6 0x69c20b4bc78706 0x69e4e888d9099e) (w 0x1d4220bcaf116e9 0x3f414144cf89fa 0x1e941fc876495e3 0x1be637c87069793))) (q (q (w 0x75a5e5c43d0ef1 0x24cc4414bcd809a 0x12b62568980979f 0x26065b68b6f0ce5) (w 0x28b25b6c15f0c15 0x18b24aec95d02c6 0x271a5e8c6f102c2 0x15c09e49c78516)) (q (w 0x2f5656e85e497a7 0x22ba5ebc28b1515 0x3e45a94bd99162 0x25c433981450ca6) (w 0x40c07a85e692e3 0x2db65b6862e96a7 0x19ca5edc09701ad 0x5443244b4f969e)))) (q (q (q (w 0x19e25a7cb4f02b6 0x1a025eec70f02a2 0x35a5efc71902a2 0x174245dc0db1176) (w 0x25c407c8be182a2 0x2f8434b4be3969e 0x2f96009807897c3 0x14aa3e4c57d0f91)) (q (w 0x41c2f94abd957a 0xe140224be78206 0x1c6427d871a808b 0x175c27d85f697d3) (w 0x133e267879097d7 0x562638015064d 0x1bc2263c8dd06d5 0x295a2e3c2af0b8e))) (q (q (w 0x14043a94bed8892 0x184a267c4cf09f6 0x13ec3414b039606 0x5842fe4bef8d02) (w 0x56c5a94bf182c6 0x2f8a4b8c971020e 0x179a5f1cb4f01fa 0x5643054bf382b6)) (q (w 0x1c5a5facb310ca6 0x2b8238bc67f02a2 0x18c5ec4ae1871a 0x2fde014837097b3) (w 0x2fe616d82dd06d5 0x2fee16f82db07d1 0x2ff6245848d0a29 0xf74233816f11b1)))))) (q (q (q (q (q (w 0x22419b43dd8602 0x2ac55043378006 0x59e582816697ff 0x284a216c42d1235) (w 0x1fdc1674a138172 0x1ff429544818902 0x1fde29a83a70ae6 0x6140bf8271111d)) (q (w 0x193c2fd86d28ffb 0x12dc0d184a2960b 0x14aa601ca9f1803 0x1792602c3c3079e) (w 0x2722603c103020e 0xa2c4624c098376 0x18b40a986509817 0x303e2a486e6981b))) (q (q (w 0x18843ad8bb11799 0x304e22f87009823 0x193a47dc8fb0da9 0x305637786e70bf6) (w 0x305e239816f1809 0x306657e84f70f35 0x75a5d5cbab0ee5 0x22d437f41d78366)) (q (w 0x2a8c3bd4c1b8da6 0x307634587a10eb6 0x307e2d185a50f49 0x19f433c89f10d05) (w 0x1fdc0458c049843 0xfa42be856f0936 0x19e23fbc3c307da 0x188258ac67d162a)))) (q (q (q (w 0x15244f44c238096 0x1b542a98718984b 0x1fd602087f4984f 0x30a63fa89db0e35) (w 0xb1a5d1c3931745 0x1c3c0b1828b1676 0x30ae49a82af0c1e 0x17dc34f8c250be5)) (q (w 0x4e41d880f3112a 0x18ba612c0b71412 0x218447d872112a2 0x254412f85f892a3) (w 0x11446158c2d984a 0x2ff427884ab055e 0x18144654c2b926a 0x81c4998bcf027a))) (q (q (w 0x283413849338302 0xec429285731266 0x277c26284c30632 0x13c4228857d1856) (w 0x57c236493397fa 0x104307863516f2 0x3014240852a941b 0xc6424d80b9113e)) (q (w 0x12062be83e907da 0x10437389d70f3d 0x1fd45af85a093af 0x2b341578a0d13ae) (w 0x309454c49d78082 0x12041cd89d71366 0xabc22884350c9a 0x169c2a989e88903))))) (q (q (q (q (w 0x2a645ba8ab713ce 0x14942b9826512d6 0x1a9424089df0632 0x24cc0fd820103ea) (w 0x2ff427882af0afa 0x2cec2fc44818082 0x19341578c2d0e1e 0x7542d049338956)) (q (w 0x1d4c38786db0366 0x25ae02084cf055e 0x25ac2fb87f50d3d 0xe6c1d881f70d4a) (w 0x24d449989df0632 0x13c42408add040a 0x11442be843517fa 0x2e460b44818082))) (q (q (w 0xe4c1e18add07da 0x1144240834d089e 0x1c8c49a835a8727 0x3044433435b8082) (w 0x10d431082b706b6 0x284c40f435b8a0e 0xe4c1ad848195ba 0xd6e15784510afa)) (q (w 0xe4e1458b3b0bd5 0x277c26789890ea1 0x2ff415786db0726 0x24d433c870f0082) (w 0xa2c32584468727 0xabc27e832b1692 0x9642fc48678082 0x1b9c38d879f1267)))) (q (q (q (w 0x25243b9486790ce 0xabc433896b96be 0x1045bd48678082 0x276c38949898c9a) (w 0x277c18c839b1852 0x13c421a839310ce 0x238c49a8ba317fa 0x1a244e3862493af)) (q (w 0x19ca4e3c2af0ce6 0xd6c4eb49e793b6 0x28360d98aa693af 0x26225a4c2011262) (w 0xa8c4d982cf04ca 0x234c56681fb1692 0x262615781f510da 0x2e144d98ab310b1))) (q (q (w 0x275c0fd89890402 0x21661ad8451086a 0x188427e832b12bd 0x1a2c3d0875b0ef6) (w 0x2166020835b10b2 0x2544145825f0bd5 0x29dc03c4951938e 0x8cc5638117004a)) (q (w 0x15cc1a98271046a 0xec41e18525089e 0x25444ef84c50632 0x24d442c84510afa) (w 0x2ff427884ab06b6 0x219e49a886686a7 0x99c49887f516e9 0xe6c29281fd0ae6))))))) (q (q (q (q (q (q (w 0x219c4ef84c50632 0x2ff4278839306a6 0xd4e42c835b086a 0x25aa1c9c45b0e95) (w 0x1fdc610839308b6 0xf3c1f4897d05ee 0xd341c8844f0786 0xd6c157835306ea)) (q (w 0xd4e020893510b2 0x19cc33789330d11 0x1fde0a8871a8727 0x2a8c433c1510e25) (w 0x2f741c989338fee 0x205e40b8b148727 0x21b440b804f0b59 0x13c41c989df03ee))) (q (q (w 0x2164157843517fa 0xd6c1a98bdd126a 0xbdc4998c20902f 0xd3422783c307d2) (w 0xd4c5ee881706ea 0x81460e835b086a 0xd4e21a835b10b2 0xd6e387828b1721)) (q (w 0x1045864817926a 0x2b744ff85e490b3 0x216649a881710b2 0x24ce38781630c1d) (w 0xa2c0b188c50c35 0x25444a7871c92a3 0x25ae0b1861892a3 0x25464d289510e36)))) (q (q (q (w 0x179434b8c0b0bed 0x284c42c895115ba 0x21661a98451086a 0x1ffa4a8c04108dd) (w 0x2a8c34247ff855e 0x271e4a883791313 0x24d440b84251706 0xa2c0a88b60884b)) (q (w 0x205c3258672902f 0x219c33e48178656 0x1fde3fb868290cf 0x10945ee8867102e) (w 0x10961a9843510b2 0x54431084810d15 0x1c8c1bc895102c6 0x24d4212875b0f4e))) (q (q (w 0x10961a98451086a 0x2b74240c9a5129d 0x205e3a987550d36 0x21661bc8bd51349) (w 0x275e02085a708dd 0x205c2d3885908dd 0x2bea237c0411426 0x2b0454c8a778546)) (q (w 0x154c2a487510eb2 0x116c4d281f90db6 0x1d2c2d38afd0b42 0x10415786790ea6) (w 0x271e21a89c695f7 0x271c3ba837913ad 0x116a4e3c5a7086a 0x1a0c3b9879b06f2))))) (q (q (q (q (w 0x10d42378afb138e 0x284c40b446f88a2 0x441348868938f 0x26cc0fc8a9910d3) (w 0x52c0a786350c1e 0x19024e3c9c70cf2 0x4e430d80b702be 0x275e2f280f315ba)) (q (w 0x186405b815f0c7d 0x17dc0798add0272 0x169c42c89d711fa 0x1a1242ccc191426) (w 0xde447e4afb8c96 0x169c1958afb11fb 0x2bec47e877495f7 0x21a449848fd8b4e))) (q (q (w 0x18fc30c89b303f2 0x23f4341814b029e 0x11bc4e38c1910b2 0x2052237c451086a) (w 0x207c56e88831822 0x1a2a42cc57d1426 0x1dec19588590c96 0x109423787a10eb6)) (q (w 0x114421a82af06a6 0x109656e882086a7 0x11be1bd816312a1 0x10962be8a130849) (w 0x152437f89df0e0d 0x27a436986fd0aa6 0x171c0a8895106ea 0x11bc30484250ce2)))) (q (q (q (w 0x1bec22884350de2 0x1c242d387010dee 0x245a212c57d06a6 0x1fbc0fd89b30402) (w 0x814304837b12a2 0x1bdc2288435084a 0x15f41a987090b4e 0x11be1bc894e884b)) (q (w 0x1c2421285c78e06 0x15f41a986f70e02 0x18bc0a0867286a7 0x52431141418ca6) (w 0x1fbe02089a2884b 0x274c4d9856d083d 0x10449a8b0e8adb 0x1a9454e85f690b3))) (q (q (w 0x11c07980f112ba 0x10405b813d0272 0x2dcc0b08c2690d3 0x2216442871291fb) (w 0x268e38d81610c7d 0x277c26788fd0b41 0xabc42c8869083e 0xbc449a82eb08a2)) (q (w 0x1041e4844f069a 0x216602089848b43 0x16861a9857d0b41 0xd6e49a835b0eb5) (w 0x2eaa434c04108d9 0x275a4c2c7130516 0x4e402380f10c06 0x2daa4e3c0b7027a)))))) (q (q (q (q (q (w 0x10419589c71322 0x2dc45285f6938f 0x58430c863f15ba 0x26144e3871b02c6) (w 0x1e9a4c2c3f310b2 0x16841ad89851322 0xd4c22883f3086a 0xe4a1adc041126a)) (q (w 0x24d443489810826 0x54442c439387e6 0x10d41c987230d16 0xd6e1ad893506a6) (w 0x140d98bcd0019 0x15b454c89310012 0x7ec0d681f50d4a 0xabc2be820509e2))) (q (q (w 0x113c1a682f105d6 0xe4e02084510792 0x16860208b6508d9 0x2dc09c80f1102d) (w 0x7fc54c4817883e 0x183c0fc8a7710b3 0x205c209863502be 0xfcc21a875b0b42)) (q (w 0x26cc5c048178792 0x29dc0ff8b40930b 0x26940fc8985083e 0x303c3cf498586f2) (w 0x205c4c2846a938f 0xfcc21a839316ca 0xf2422782eb08a2 0xe4e020835b06a6)))) (q (q (q (w 0x26cc20f89df0b59 0x21b456688d31692 0xabc10281fb03ea 0xd3417882eb08a2) (w 0xd6c1a983c9089e 0x10d42d0441f8726 0x26cc42c446b87e6 0x52c307863503f2)) (q (w 0x114433c846b029e 0x16864c4877488d7 0x168240bc041161d 0x271a2d0c0411322) (w 0x52c22c863f0826 0x205c2d086830f36 0x11ac15783f3086a 0xd6c1c9841f16ca))) (q (q (w 0x3c4410435b86a6 0x2dc3048139026a 0x11b43788bd102c6 0xd4c1f9843508a2) (w 0xd6c38486f10b52 0x26aa1c9c0410afa 0x16a41a983f3086a 0xd6c33887090de2)) (q (w 0xe4e020857d0726 0x7ec48b856d08a1 0xf242788321035a 0x171c2be86fd0f62) (w 0xe4c2be87010e12 0xd6c2be83530dee 0xba4173844e86a7 0xbb422742e986a6))))) (q (q (q (q (w 0x1044b4435385d6 0xe4e29b899486b7 0x107e38784fd0e35 0x10423685610bd5) (w 0x11b6102860688d7 0x11b42a982050c2d 0x15862a986de89e3 0x15b639085450e31)) (q (w 0x168657e8c190ea5 0x1b6a2d4cadd0bed 0x1b9a2e3c7510aa6 0x246a2f5c7910aa6) (w 0x117c2fb4817891e 0x1e4c2a986e890b3 0x246e135891c90db 0x109248ec5530c0d))) (q (q (w 0x13400641438286 0x1d2c1bc8774884b 0x7fc0fc8ab692d3 0x1dc24c2c61714ee) (w 0x154c37745618ac2 0x25c05a80d88ee3 0xa261448ae49313 0x25324c8cbf116d9)) (q (w 0x7cc5c2494d8366 0x274e5a1870e9357 0x50c31281530c91 0x16942c241418282) (w 0x1044af414389c6 0x7f4101891682a7 0xcc01d81be8c4b 0x257e07a880a837f)))) (q (q (q (w 0x1a6a4ebc1931601 0x113a572c0fd01f2 0xd6a178c2f105e6 0x10455642f3829e) (w 0x2bee0ad8662955b 0x19ba57ec1510d11 0x3f40934b0182a2 0x15242a787a8961b)) (q (w 0x1bac2a186ec961f 0x13f43cf4b15961e 0x13f43d04b438eb2 0x1041ec4b498eb6) (w 0x11c6020847087b3 0x109a3edc0410fb5 0x1041ef44278082 0xf6e02083da87bf))) (q (q (w 0x158a214c0410851 0x1041af45638082 0xd86020836086bf 0xd8a1aec04106b9) (w 0x1044db43638082 0x114e0208452936f 0x2702518c0411461 0x10449d49c18082)) (q (w 0x28a60208a289277 0x22aa00dc0410035 0x1044e648ab8082 0x29860208a60939b) (w 0x289a502c0411409 0x1043524a278082 0x9e602082788d4b 0x288a1ebc04107ad)))))))) (q (q (q (q (q (q (q (w 0x1044a44a238082 0x10602089409293 0x109a4a0c5a70f55 0x13143564b618652) (w 0x28d61328a348d5b 0x131413586c50d59 0x59c337426b82fa 0x10fc3f740ad815a)) (q (w 0x1ab605689b482cf 0x1b6a0b3c32b02cd 0x1b7c37786e71296 0xa4c37f46c58c9e) (w 0xcbc41347ef8cbe 0x12ac0c484a69297 0x11fc23388d896db 0x1cfc3c3832f147a))) (q (q (w 0x21e45ab4b798602 0x95c23f8829083a 0x104c3e5864302c2 0x2c3c2c687870816) (w 0x1f2e5528ac90602 0x2dee2ca858d0a21 0x11fc4e88b838956 0x2c3c51289950f46)) (q (w 0x285c17789c306ea 0x2a9456483010f96 0x1cfc3e583dd066a 0x2de23e5cac9154a) (w 0x78446c4a25866a 0x2e9c23f882916f3 0x1cfc3c383dd0816 0x28d45354b918602)))) (q (q (q (w 0x11fc51e82f51052 0x103c5c883310052 0x1e1c3e5871f144a 0x2b241808b0f0e7e) (w 0x1f6c30e47cb954a 0x131c32183870f46 0xfcc2058413147a 0xc04587873f0f0e)) (q (w 0x2b2455287cb104e 0x25dc23f8a68944b 0xc043e58a2507ba 0x1f2e5528ac90e7e) (w 0x1442121c2431249 0x1f2c2ca858d150a 0x1d5c1bc8b7a924b 0x1e8c52584ab0f96))) (q (q (w 0x2b24209826d1632 0x37a512cb0f154a 0x104c05b88091152 0x11243d548a984da) (w 0x16642c68240946b 0xa5c4af86648483 0x16344ed82c90e0a 0x2b24512871f0b32)) (q (w 0x2c6411b8a82950b 0x16341654b91932a 0x93c2cc8a250e3e 0x2d540f480169747) (w 0x2e8c06f85750362 0xfbc17f87871506 0x2e443d182430036 0x2a94564841307da))))) (q (q (q (q (w 0x2d5c512871f161e 0x16643e58757150a 0x36c11e85728aeb 0x2b24209857504ce) (w 0x1634163423d961e 0x2bc438245758b32 0xa1414b828b0cca 0x1c1401b8b0c9507)) (q (w 0xa1414b828b0cca 0x9bc0648b550aea 0x2c3c3c3824f04ce 0x2d42ec8a250e3e) (w 0x1aea01bcac9047a 0x6ec07e8a8315f2 0xa5c14586650e0a 0xcc0944575850a))) (q (q (w 0x6c2ba88049507 0xdc58c87a30486 0x163411e80b50bb2 0x1f2c3ab8aa50b32) (w 0x1c7c5878ac90826 0x1eac5428b57144a 0x24401285d8806f 0x2dc504813d0272)) (q (w 0x8f65878ac90826 0xdc11e815116ad 0x21e201bca250e3e 0x190c0a482570b1a) (w 0x1c1211ecb57006e 0x8dc13842438ffe 0x95c0a488788aeb 0xbdc23f84a08293)))) (q (q (q (w 0x1d5c2ca837b06c2 0x2a9458784b70f96 0x1ffe3e587570096 0x1ffe3ff82050c39) (w 0x2d541328b830aed 0x2c3c560878703f2 0x1ffc3d18379154a 0x1c7c30e87cb0eae)) (q (w 0x280a402cb57047a 0x1d5c2c6880507e6 0x1e8c01b86430f96 0x2d5c11e871f0ffe) (w 0x79c53b8b54900b 0x275c4ff8a350cca 0xbdc5528b0f0f0e 0xdc321814706c2))) (q (q (w 0x1e8c402837d0096 0x2d5c11e871f0ffe 0x51e3e587570b2a 0x1b344928b6d1111) (w 0xdf41b082f7028e 0x1e8c402806b0096 0x165411e871f0ffe 0x2d5c3e58757154a)) (q (w 0x1f2c4ff8756828f 0x218c5c9423d946a 0x10ec1ad436181ee 0x18740e583610eee) (w 0x1b0c5aa81f9054a 0x2a942c687870f56 0x2b2401b87cb0eae 0x51c11e866514ee)))))) (q (q (q (q (q (w 0x294438f423d961e 0x8f601b8643047a 0x29dc0ff81f916a9 0x57c0aa861d0cca) (w 0x1e1c11e81610e3e 0x8f601b8643161e 0x11fc1b0c1f5153d 0x8f43d18aa504d6)) (q (w 0x7dc30e426b961e 0x10ec23f8a9f06b6 0x1e8c3e587570b1a 0x5845528b0f047a) (w 0xdc321826b0e3e 0x15fc12147cb8f56 0x16343d587cb0eee 0x9ac38f816104ae))) (q (q (w 0x16ea01bc0370c86 0x3002121c4b70346 0x1e8c587803708fe 0xdc201bcaa5047a) (w 0x10ec551423d80aa 0x1f2e03a820c84d7 0x254a3ffc37508e1 0x16344344805875e)) (q (w 0x24960e689b09113 0x1d9a501c0f50271 0x67c2414a2595be 0xde01b86ea833f) (w 0x4e4241c0f10bb1 0x1762542c13514a3 0x13e455c4aa580a2 0x58c542861c95e3)))) (q (q (q (w 0x544343815b0cca 0x2c3601b8ab895f3 0x2be40598add0bb1 0x1a1c32186650c3a) (w 0x5440b0815b02c6 0x22d4361879495f3 0x29dc16781c911e2 0xdc55687a904da)) (q (w 0x190c282859f0dd6 0x17c0af86cd0eae 0x220c30e804700ba 0x1e5657c871f15ba) (w 0x1762587c0b30bb1 0x1b40934b6d8f2a 0x2e8e0ff88f09707 0x2e0c5d5c2a50546))) (q (q (w 0x2db404080890276 0x2c3c321815f0c3a 0x1e5657c871f0f2a 0xabc2d8c5b115e1) (w 0x16c43664af1806e 0xabc10287a303e6 0x14409d81070e0a 0x564321861d161e)) (q (w 0xdc3ca866502aa 0x2e8a3cacaf90e3e 0x1e8a5b6c09f03f2 0x1b3438f820515e2) (w 0x187407e870511de 0x9a413188f091df 0x22447785d895e3 0x25bc11048ef8cca))))) (q (q (q (q (w 0xf2429e823f0116 0xa8c50e8a410256 0x7fc03988f1013e 0x1cfc01d803d15e2) (w 0x2eac093453d8cca 0x14f6332853d16da 0x25be09487b101c1 0x190c30e88ef0a79)) (q (w 0x1a1c0a5814f028a 0x14f657c871f0f2a 0x2e523cac09f1745 0x2db406b81270022) (w 0x35a477c1f915e2 0x2bc4477879500e6 0x51430e866503f2 0x1c7c09c8687029e))) (q (q (w 0x23c2477c53d15f2 0x2bc406b80111366 0x187433281f90f2a 0x2be438f814f028a) (w 0x9424147958a7a 0x11643d14483827a 0x40c38282af040a 0x187402c8aa50eae)) (q (w 0x4f4241866502b2 0xdc47787950d0e 0x120e29e8af90e3e 0x1a1c30e8a850cc9) (w 0x190c0a5815f02aa 0x4c2241c53d0906 0x141455c453d80ea 0x1d5e02a8b2e8c3b)))) (q (q (q (w 0x1e5601980f30251 0x1dda020c2b30081 0x13e402048ef8cd6 0x5b6030816c8083) (w 0x78c50ec58306e5 0xdbc0228030950b 0x2a9617b83de808b 0x2bc615783a30de1)) (q (w 0x293257cc0b90d2d 0x71c0b54b2f8426 0x71e2b98233035e 0x2db6137826702d5) (w 0x2c6a5c1c1a90aed 0x97c47d4b95896e 0x2e8e51586d491f7 0x2a825d5c04b06bd))) (q (q (w 0x2fec3954bcd84ae 0x12dc58d8992979f 0x10a607784289327 0x2ae22d6c5ad1835) (w 0x3a45b04bd5926a 0x1f063e0801a96c3 0x1c3a5fec99d17a9 0x1a4c55c4b3b9676)) (q (w 0x21244084693926a 0x56c3884c0195ba 0x18dc600867a980b 0xa0a600c16102a2) (w 0x8d41158127037e 0x52c32c867b01ea 0xb3c131863702aa 0x6fe076829903e6))))))) (q (q (q (q (q (q (w 0x7e40df81ff0b89 0x19622e2cc05037f 0x3b438885c51802 0x57456941bf837e) (w 0x56432c814f0cf6 0x17160df8abb0c22 0x3b4569c29d120d 0x17144088025004e)) (q (w 0x53c33d8ad91366 0x58c38881590cb2 0x9e0df8abb0c22 0x1daa0dfc7e71571) (w 0x26cc48345c58b4a 0xcac27e81528c23 0x196604b812882a7 0x20463b185550dcd))) (q (q (w 0x15ba363c2330d8d 0x16345954abb8936 0x2d2e1328b4a9657 0x3b436e857d1591) (w 0x15bc2ba85769593 0x30062798ab88aeb 0x1b2c602cac91571 0xdc41978a068d97)) (q (w 0x87a503c7cf06de 0x13d455c421f8126 0x1d8c2798c049817 0x30141d180ec980b) (w 0x41c57145c58b8a 0x7740a482830cf6 0x99411589350e22 0x2ba413386370d8e)))) (q (q (q (w 0x1da425b84a30ae2 0x2b8e11b8ae88cf7 0x2ba61de819506dd 0x2c6450d83cb11ba) (w 0x1cac076867b15c6 0x12dc251875f0dba 0x19ee2e287650ed2 0x9c0fa85af0e21)) (q (w 0x19ec2e287650dba 0x25cc4cc8ab88cf7 0x7d433d8ac9126a 0x171623f85c50eca) (w 0x1b2a33dc259127d 0x171435f85790b8a 0x17160ca83708af3 0x1daa35fc4ff1571))) (q (q (w 0x3b42be85790b4e 0x162c26884268af3 0x1b7628187d48d97 0x1dae15783a30da5) (w 0x176e1fa83f70bb5 0x1f5616781a90389 0x244a4b9c2c317a9 0xc5e1b78371062e)) (q (w 0x26942d0832b1755 0x266630d879b0eaa 0x179250dc5e31571 0x261a564c0f901fa) (w 0x96437849878736 0x134c13b4ae38e0e 0x134e2a78aea84ef 0xe622d2c5a51815))))) (q (q (q (q (w 0xfe4434431d863a 0x2f5605883de9757 0xc9a602c7e11571 0xc8c48144c18982) (w 0x49a191c0d701b6 0x180c3ad490381f2 0x1a9e0f586a69817 0x18f6340814b0c79)) (q (w 0xda607c2850555 0x2d343884c118a9a 0x2ae41598af08e23 0xf141dc42b3926a) (w 0x238c07e8a828773 0x133c55c43c5969e 0x305e0a9870e969b 0x1b6a1ebc43b07ad))) (q (q (w 0x2e5439e4c1b9732 0x4cc2e68ab88e7b 0xabc1d186fa983b 0x42408288209843) (w 0xabc2bf880f184b 0x299c2958704984f 0x1c1c070870912da 0xa14363823b0472)) (q (w 0x98c157889f059e 0x23fc05e82b115e2 0x272400b88db093e 0x7b40f98a6b03ca) (w 0x22bc441802b0ca2 0x2bc4407813d0112 0x18c3d988b10562 0x1bf46138c211246)))) (q (q (q (w 0x25b61d185cd055e 0xabc407802d1041 0x203c044813c94cf 0xe8c5338c2180c6) (w 0x25b656785cd12da 0xaf415783a30d69 0x112437746b592da 0x1ad635a876a92db)) (q (w 0xdca533c9a710d1 0xdc2567c2db05ba 0x22421a2c373068a 0x7ec54c4c27893a) (w 0x2386470879e9853 0x192615c3f90acd 0x24542fb4065847a 0xd6460c423d91ea))) (q (q (w 0x51e2a781469833 0x1b725a9c10716a5 0x2fec23342bd857a 0x1b762a188c688cf) (w 0x25f2463c55517a9 0x2fe4183497d97f6 0xd462478350860f 0x76a18ccbfb0631)) (q (w 0x23419b41db8582 0xafe15f824a8583 0x2ae20ebc2af03ad 0x151c55643378a9a) (w 0x561768014955b 0xb2a13bc58f04ed 0x123c216458f8b6a 0x11ae2da846a885b)))))) (q (q (q (q (q (w 0x167a15ac2b514c5 0x2e541214bd583a6 0x12b62d584ac8487 0x1af20e3c48f038d) (w 0x168c508408b8116 0x561c880148b57 0x4e21c8c04f0035 0x239433746bd81ee)) (q (w 0x28461cd88c691cb 0x2e4a3eac9b30fa9 0xe7c36e4bf9803a 0x6a616c67d0d12) (w 0x308c34544cd899a 0x30be026861a9847 0x4c2618c45b0c25 0x44608b8111003e))) (q (q (w 0x2ae20e7c1cf0255 0x6b41a44c338a92 0x19c44f3868a8693 0x26664cc877493cf) (w 0x45a48ec91d0c2d 0xa419d4117804a 0x242e485877a986b 0x302e3ad87a71816)) (q (w 0x2d3a3b8c7710f31 0x2bf43904c37825a 0x2396472868895fb 0x1e92571cae30da5) (w 0x30e6374871d04b2 0x15023ffc7ff06ad 0x154c37f43cb8796 0xa2c55f46ff8da6)))) (q (q (q (w 0x1b6c37b870f0c6a 0x26044f34c3b926a 0x30fe05a8bda987b 0x191a4c4c7bd1311) (w 0x1d6a620c6ef0292 0x14b46074c438876 0x31161f9866a981f 0x1c22623c0b50129)) (q (w 0x21ce4398651052e 0x1d2a088c1110255 0x29c43894c439886 0x1a9e0f886a694e3) (w 0x2e220b6c16d03c9 0x1436288850d06f2 0x2e145c4c9b31441 0x42408286969893))) (q (q (w 0x11c2625c0630276 0x13d438c4c4d82be 0x290c5254c4f8e3a 0xf243d8846898a3) (w 0x1c741bc870e88d3 0x31561bc870298a7 0x294a62bc9a508e1 0x294e17d88dd17ee)) (q (w 0x240a5fbc1f3169d 0x14b40a14903812e 0x12dc2348a4898b3 0x1c0c279870088d3) (w 0x1c6c47086e69493 0x37c11a80d891c3 0x2c8e59186de98b7 0xf721bec37d0a1d))))) (q (q (q (q (w 0x143e41383710052 0x2c0a62ec57b05d1 0x21a423882b9087a 0x153c2be80368573) (w 0x317e13283fe9607 0x31861d3840d07d9 0x24d43458c410e45 0x191c3ee86ee9883)) (q (w 0x2d6e1008b5a8fbb 0x24d416585f917a1 0x6cc0ea827898c7 0x16162d3858483ab) (w 0x3196311815b0c5d 0x2722432c8650dcd 0x2d434b4c6780c6 0x2fd44ad88e298d3))) (q (q (w 0x4e4078869698d7 0x6c60d8832498db 0x4b2192c57b14e1 0xc01980a50472) (w 0xc961928ab494e3 0x2a3a637c3f914c1 0xc7c4e14a8f8892 0x16ae21d85aa98e3)) (q (w 0x49a639c57d08fd 0x7241534c7580ea 0x30260308c0898ef 0xcc401a8a910061) (w 0x222201ac05512b2 0x5f4486488987e6 0x2a462798660921b 0x26ee34589bb0d09)))) (q (q (q (w 0xda63cc0b90be5 0x11e263dc54f0af6 0x117c3cf4c7d80b2 0x3cc07885f298ff) (w 0x23fc63f87589903 0x31e4640802d150e 0x2d7c09d813d01c6 0x1fac5b3854918f6)) (q (w 0x17ca543c5550af2 0x260e02f8c791306 0x1d642c6897f06b5 0xdc3f58a871306) (w 0x15242aa85790a9e 0x38c4054c7f98f6 0x25fc0af84270c8a 0x260c3ac832b18fe))) (q (q (w 0x153c01b87eb150e 0x15243cf85550af2 0xd8a63fcc7b16be 0x17cc1d883f105ee) (w 0x187c1b1c05118f2 0xcac023859518fe 0x1fac54389830eb2 0x15542bc854f006e)) (q (w 0x31ec5af85490f3e 0x11c2ca836298f3 0x2a1c4c187590656 0x15e42a780370fd6) (w 0x31ec5af879f0aaa 0x31e434443638a92 0x57c00649838a92 0xd7a543c0b911aa))))))))) (q (q (q (q (q (q (q (q (w 0xd642ca8507134a 0x253623a894c86bf 0x153c01b858d0649 0x13844d883750bf2) (w 0x148c2db824f09b2 0x153c01b859503ea 0xc9623a832b07e6 0x1664192894d0035)) (q (w 0x65449b813c864b 0x12dc19284a30942 0xadc626419586b2 0x1c8a192c58d0c42) (w 0x191c19282050fba 0xd6420983f3032a 0x65663c85550af2 0xc964d186b70e35))) (q (q (w 0x8045a581fb1261 0xfcc0ca87a1064a 0xdc63c84b70826 0x6562aa85790a9e) (w 0xc96389888513b5 0x8045a581fb16e9 0x6542bd877b064a 0xdc63c84b70826)) (q (w 0x6562aa85790a9e 0x12dc1008b4b1851 0x1c3c0b086b6864b 0x15ec3a5875b064a) (w 0xc9620983f30c6a 0x2e542af84311479 0x17e40ca83248bf3 0xdc2aa85790aa6)))) (q (q (q (w 0x15d20cacc790a9e 0x26545ad85271412 0x2c640d484b70726 0x300c0f58a80864b) (w 0x2c640d483250946 0x65424784b70726 0xdc2aa857918f2 0x29fc42641958a9e)) (q (w 0x148c60143259502 0x123c0d4832503d6 0x1ade58c89950726 0x13c5958a0d0e35) (w 0x26046208c3d1876 0x166400d82750b2a 0x1f745a58b5a8fbb 0x12dc2a985f90826))) (q (q (w 0x153c01b81950d6e 0x128a3eec5550af2 0x1f7625b87dd146e 0x22163898c170c15) (w 0x16642c682cb1596 0x16dc1278c3d0af6 0x2e143fe83250a6e 0x7dc0f881eb03ea)) (q (w 0x1adc20985f90fba 0xdc2aa85790aa6 0xb2e0ca82750a9e 0x274446c85130b89) (w 0xa2c12045c58602 0xcac4458b668483 0x3bc5af85490f3e 0x1524165868916be))))) (q (q (q (q (w 0xd1417a45f9832a 0x17e663d85f88d6f 0x17e43ac8c45135d 0x2d7c2aa85790a92) (w 0x1f761658b6718f6 0x53c30f820515f9 0x152416586890fba 0xca421447dd832a)) (q (w 0x17e43ac8301098e 0x2d7c3ee839b074e 0xdc2aa857918f6 0x1d0c0ca86890a9e) (w 0x6562a482cb0f16 0x1a045b984131411 0x15e42a9814502aa 0x1c622fcc7eb0aaa))) (q (q (w 0x7ac0fd801b03aa 0x6542a985990b1a 0x15cc4c6852a8fbb 0x25365cd86808ffb) (w 0x154c2f587dd0f31 0x13145c147dd832a 0xa2c3608b72898b 0x15cc38c824f04ce)) (q (w 0x131455b853715de 0x153c01b87990b32 0x16660ca85530fd6 0x57c47e89850cbd) (w 0x154c3f585f90d83 0x26e42b045f996e6 0x1e641f9858d0af6 0x6542a9854f006e)))) (q (q (q (w 0x15542bc84130bf2 0x22222fcc1950fd6 0x17e41d685610876 0x16642a780370f32) (w 0x154c0ca85550af2 0x57c27888fc8bf3 0x16642098b730bf2 0x6543f585550af2)) (q (w 0x13c609a85d6832b 0x25f20cac7dd0329 0x1666176840b074e 0x4c22fcc43b1299) (w 0x2adc13681cb014a 0x1c623eec91b059e 0x10ec2a9858d0ab6 0x156e2968c7b0ac2))) (q (q (w 0x1f7448d82a5156d 0x15842fc8a130ab6 0x31ec17487990b32 0x14dc2a985550af2) (w 0x156e3f5854f006e 0x1e5448e815f13fd 0x28242eb8b73014a 0x1d440ca886d1426)) (q (w 0x1e642b0843b0b32 0x14dc2a98c7b05d2 0x15e42ad839b0fd6 0x2962a780370aaa) (w 0x116c31e8c5117bd 0xc6417580a50d02 0x1df42ad839b12fa 0x31ec3cc85610e6a)))))) (q (q (q (q (q (w 0xde43f585550af2 0x154c3a8819510da 0x2943f78588814b 0x10ec13a858d0a5a) (w 0x154c63d87990ac2 0x1c64136883a814b 0x27fc0aa815b16e6 0x15542bc85530cbe)) (q (w 0x10ec3f5819510da 0x1f722adcc7b0ac2 0x2adc18c82a50762 0x166457781af0ade) (w 0x2dc27886168633 0x2f7c47e81631426 0x2942ad83190e32 0x15e463d82e90f32))) (q (q (w 0x1fac2a780370aaa 0x10ec4ff85530ea2 0x15840ca886d0f32 0x29663d85530ea2) (w 0xfcc63d89970ac1 0x1d440ca886d06f2 0x2962a980a50b1a 0x2dcc2a981550d81)) (q (w 0x15542bc87eb0826 0x29605287708633 0x16341f983191371 0x154c3cc8c7b0ac2) (w 0xbac17d8c708633 0x15e418c88170ade 0x31ec3f581950aaa 0x163445040a5814a)))) (q (q (q (w 0x31ec2b0819510da 0x154c052852d0f32 0x16344a840a58bd6 0x5bc05c89528633) (w 0x18c53484f18a52 0xc0421887cd00be 0x15be2c68a668ab7 0xfcc2ccc58d18ad)) (q (w 0x260c205855b032a 0x153c01b80a50266 0x17e62a985550af2 0x5bc2fc8add14cd) (w 0x15e405c83f30b1a 0x153c01b857b0aaa 0x20a40f98c568bf3 0xfcc0ca858d0bf2))) (q (q (w 0x4cc4c1840b0ab6 0x154c2a78037014a 0x185e2aa857907ca 0x18f63a788df0f09) (w 0x14ac1f081690951 0x4e407980f10436 0x23c295421b90aa 0x4f401281150762)) (q (w 0x9d410d86c18272 0xdc05286170af6 0x86e2aa85790a9e 0x13bc1ab80710729) (w 0xb3c61a82a5023e 0x15ac2b78139027a 0xba442a8a3d0436 0x6541f9863d0af6))))) (q (q (q (q (w 0x260c205855b0c2e 0x15e42a980a50266 0x47e2a780370aaa 0x47c29b8a770d81) (w 0x4cc4c182750af6 0x15e42a780370c2e 0x14a41f8411f8aaa 0xfcc2b7421b8936)) (q (w 0x4f407980668937 0x126c0f381f90272 0x102c2ad85231526 0x47c10d857b0aa6) (w 0x29409989830c2e 0x15542bc854f006e 0x2e9c02f84f0823f 0x2b7462b421b8912))) (q (q (w 0xfcc0ca858d02de 0x102c10d857b0936 0x15e405281331306 0x13c62a780370aaa) (w 0x4d42adc1950b31 0x86c2bd849b07e6 0x29409989830816 0x153c01b85550af2)) (q (w 0x7443ff456b8bf2 0x4a4096809d054e 0x9d42c6855b007a 0xcec174811f07e6) (w 0x15ec24d80f10ad6 0x86c1708489147a 0x29409989830816 0xdc2aa857909e2)))) (q (q (q (w 0x15c62b41d18a9e 0x137c078856e85c3 0x15e405c83f3027e 0x2e44a982e10aaa) (w 0x153c01b858d0762 0x15e41f980a5032a 0x18c5d342e18aaa 0x2f5c40f433b8862)) (q (w 0x17942fb869f0d2e 0xcec2b7855b15ba 0xdc2a982e10af6 0xfcc05281950a9e) (w 0x15e409989830816 0x1a5a170c11f0aaa 0x24dc452881f13b6 0x2942b78add1052))) (q (q (w 0xb840e8811f07e6 0x2942bd82e114d2 0x15e42a7803703a2 0xb845348c570aaa) (w 0x2940ca858d03a2 0x47e2aa857907e6 0x15c56e88c10279 0xc0421886b683a3)) (q (w 0x15c195835e85c3 0x1226457869f008e 0x1744ff8883134d 0x47c5098bcf0912) (w 0x15542bc854f006e 0x207444b82e08913 0x310c0e883dd00c2 0x22b432b41d1934e))))))) (q (q (q (q (q (q (w 0x163440e89a515ba 0xdd40ca85550af2 0x126c51688ae8937 0x12240e883190706) (w 0x2f3c0ca855309c6 0x260c25e811f1426 0xdc052857b0266 0x7462aa85790a9e)) (q (w 0xc664d783a705c1 0x15d40db849d03c9 0x282429b8a6b14ba 0x212c1f683e90ffa) (w 0xcac4c3805d091e 0x10ec02e83190eaa 0x154c0e887750bca 0x12f45098bcf032a))) (q (q (w 0x153c01b82750af6 0x47c05285550af2 0x19a20e8c1331306 0xc643ad87611106) (w 0x1e9c3bd881f102a 0x284c0ca855303a2 0x260c25e857b03a6 0x47c5e780a50266)) (q (w 0x153c01b85550af2 0xc644ff875283a3 0x1e6c5a385f700ba 0x2f3c509855303a2) (w 0xdc2bd84bd032a 0x2942aa85790a9e 0x7460998983023e 0x14a42918abb07d1)))) (q (q (q (w 0x294099898303a2 0x15e42a78037023e 0xa9400441d18aaa 0xe8c4ce43198546) (w 0x126e1ba8a188913 0xabc380846f0d69 0x11bc0fa870288df 0x11be244859f055e)) (q (w 0xc0454244898746 0x307c55c44df91b2 0x1e7c27982af0a0e 0x1842f944f18e0e) (w 0x15ae24489e88ab7 0x2c342b7c4890f55 0x2ae427f879c8b1b 0xa0a2ccc56f006e))) (q (q (w 0x16322fcc29d0faa 0x166436646179282 0x2c3c52845999282 0x1eaa31ec59912ce) (w 0x2484241857f11de 0x176458780b90ece 0x41c42185988d6f 0x171406046b78d6e)) (q (w 0x11fc5dc84f30f46 0xdd43f246c18f3a 0x171440e89d10f46 0x1b0423f80c11812) (w 0x250435b80030b32 0x25042b78037180a 0x2aa4531871e8d6f 0x7c40448283050a))))) (q (q (q (q (w 0x13cc3d185d908e6 0x16642b7873f0b1a 0x21322c6c79d1282 0x2eac3d485d983ba) (w 0x1ddc26f843b0ece 0x13cc3d187ab0afe 0x11fc4a087e11772 0x1664241858d0f3a)) (q (w 0x25042b78ab90d6e 0x7ac47844df806e 0x1e7427987a303e2 0x28d4332456f8b32) (w 0x1ade133823e8b1b 0x2c62360c0b10dd5 0x24841fc87a904ce 0xbc50e46cd87e6))) (q (q (w 0x1634502473f86e6 0x171438f87670d9a 0x13cc2b787a303ea 0x11fc3ce87e11772) (w 0x46630b85990232 0x7d437587bb0e3d 0x16643ce84f30f46 0x190c30b89410906)) (q (w 0x46608c86650c7a 0x1f841f986cd1449 0x13cc3d18bb90ade 0x11e22b7c6170f3a) (w 0x267c4da458d96f2 0x1b042b7803703c2 0x1f8426f858d0ece 0x1a1c3c3859908fe)))) (q (q (q (w 0x18f630b8bb90232 0x18f44da84bb08e1 0x15bc2c687670d82 0x166401b878709be) (w 0x46434389410906 0x185c5dc87e108fe 0xad414587aa806f 0x1c7c08c86870906)) (q (w 0x1e7427987a303ea 0xdc38285990c2e 0x6b40d184a6806f 0xb0c49a8abe8233) (w 0x120e5fc813a8347 0x12ee29785a30ac9 0x294a26fc57b006d 0xc0428742ed85da))) (q (q (w 0x16662a78ab88adf 0x18a42d1c4ff0c7d 0x4f404486268c2f 0x185c4b38adb00ae) (w 0x10dc21c85ca8c2f 0x2b744f786268b97 0x190e16182b28c7b 0x18da332ca710f29)) (q (w 0x2a54315863d1382 0x319430b8b6f0b6a 0x16d65f88b6f0586 0x2a5a30bc54f15d9) (w 0x7cc314463783fe 0x18b431f82790d0f 0x169c2bd857f028e 0x18bc315863d0c8e)))))) (q (q (q (q (q (w 0x169c2cc41478b6a 0x15ec2828647006e 0x17c42186350c52 0x218c4ad80f70c4e) (w 0x2a543158147170a 0x24544318626828f 0x51e0a38b770bfe 0x2baa2bdc5a70c8d)) (q (w 0x117c31a88ff16e6 0x1a1a2ccc0510c7e 0x41c31685990b46 0x144468813b01c6) (w 0x18e421e857b0c4e 0x180c195863e8b33 0x18ac4e681950c82 0x18d428280470af6))) (q (q (w 0x4f402b80590c52 0x166446480b90c5a 0x16d4317862316ee 0x1b6a02bc1470c72) (w 0x181a2bdc6070096 0xd6c36d459988a6 0x53c30f45a38c0e 0x99411f46238d12)) (q (w 0x18e61278a4c8c53 0x1a1e32080af0dd1 0x2ec2360c07d0ef1 0x145c2c046cd8b4e) (w 0x1bae2d3869c8b03 0x24d40fd820118be 0x1b363668b650c9a 0x1e62382c57d006d)))) (q (q (q (w 0x169c377471f8b4e 0x1d4610089348b4f 0x12dc6018b4b08fd 0x1d8415e871e8ec3) (w 0x1b3449a864d03a6 0x7ec37542bd8b4e 0xaf615e89350ea2 0x169e601876116b5)) (q (w 0x2d92326cb1b0e69 0x8145c242bd857a 0x6c0fa89348d9b 0xaf65b28593057a) (w 0x27e41fe41bf837e 0x30043cf43fd8db6 0x1bb42aa81f50f4a 0x228c0b64593857a))) (q (q (w 0x1c7e60087a48dd7 0xc042f9802d12ed 0x164c2bc47518806 0x1e7a2c9c5cd0ea2) (w 0x1ad455c876789f6 0x199a3bbc2bd06b2 0x1f243bb4787828a 0x276438247998922)) (q (w 0x1e643cb84030ed2 0x3e408686670ef2 0xa5410a479981c6 0x954128839f00fe) (w 0x1c8412683df0592 0xbdc05882bf0b26 0xdcc37687e70312 0x1e1c3bc866703ca))))) (q (q (q (q (w 0x3f4030802d0ed2 0x17cc3a88689021e 0x9d4355878917ce 0x1fe15e83590d6a) (w 0xbdc01b84990f3d 0x7944bb857d0312 0x17cc3cb8061005a 0x1ad4164421580fe)) (q (w 0x28ec390828506b2 0x7ac3d24295857a 0xd6435a8ab909e6 0x1e7c10b8a6d057a) (w 0x1d0c37582950506 0x83c37683590d6a 0x272214ac2950506 0xa543cc81e100fe))) (q (q (w 0x1fc2ad81e480ff 0x286a03fc2950f32 0xd6435a87430b76 0x78415e81ad03e2) (w 0x2c403f429592ae 0xc0414f87690f0e 0xa540e48a1d14da 0x16343b442bf8afe)) (q (w 0x53403f80a90162 0x1bb415f805b0c3e 0xa543c58a3b0e42 0x1e5c2be847f0006) (w 0x2bf403f414d8eee 0x29b43b481e70162 0x11cc049821712a6 0x1e5c0a682830dda)))) (q (q (q (w 0xc14a87430eee 0x1a22049c1330f32 0x24e3cc8093101e 0x144c42d414d842a) (w 0x1a2210ac4a106e2 0x1fc05480b110a6 0x7d430f872102c6 0x253c01887a500ea)) (q (w 0x1da4376837506ca 0xa5423f82150602 0x17cc030814d1812 0x1eb42be879f0126) (w 0xdbc1de871e80ff 0x302410a88db00fe 0x11fc2f9806103ca 0xa54049857d0f3e))) (q (q (w 0x1fe15e83590d6a 0x1fe03f857d1629 0x15aa049c2bd1571 0xaf44a4414d857a) (w 0xa564408036842b 0x2baa15fc86f0d25 0xe4c19242c9857a 0xaf436543bd924a)) (q (w 0x156e15e861c8933 0x189a2b5c5b50c5d 0x11bc384457d82be 0x2acc48f42af855e) (w 0x163615e89c088df 0x8cc098834f0085 0x15ec513434f846a 0x164e1458a2a8af7)))))))) (q (q (q (q (q (q (q (w 0xd6a30ec2bd1839 0x28bc5d6435b857a 0xaf4269462f866a 0x1a4e15e8a5489a7) (w 0x1b2e5ba81f9170d 0x40c08384250d35 0x109a212c0470276 0x2d4c07186eb887e)) (q (w 0x1a74498832b120e 0x10940fc8a990012 0x7160e2857f0d96 0x38c07a86eb167d) (w 0x4ec195878f0306 0x1d3c3c0857f0d96 0x2cfa0e2c047038a 0xa1414e842593ba))) (q (q (w 0x1a744988b81038a 0x7160ff86cb03f2 0x1b2c0e28a73122d 0x2e0449884e31532) (w 0x7160fc81ff0d3a 0x38c08585fb122d 0x7144ad8b3f0276 0x7fc34e80471262)) (q (w 0x30bc3aa41c583f2 0x1d4c240875a8bf7 0x1b2e0fd81f90bf6 0x13430c84810c41) (w 0x7e40fd85fb0d96 0x183c3ed86348903 0x7fc1f984130bf6 0x1d52365cac10402)))) (q (q (q (w 0x2d2c2db84ab0a1a 0x1b2c54c82650a6e 0x171c41785550af2 0xaf42ca84810db6) (w 0x12ac2ca850c8d97 0x47a286c2bd1696 0xa6441d8703171e 0x29dc2aa82cf0af2)) (q (w 0x13c28686850dd2 0x2bbc29b82650d96 0x81425b891c8a1b 0x1b2c0268b4b0a1a) (w 0x25d45828b668a1b 0x4ec07189c7112a 0x11c2868983107e 0x1882286c6cb009e))) (q (q (w 0x26942fd8619129e 0x1342408b7d0402 0x247a2fdc50d0d96 0x14342fd81ff038a) (w 0x71624086cb009e 0xc8431983750d61 0x1b1c00f85730956 0xb3c04488330476)) (q (w 0x2024374813b027a 0x9943038b57040a 0x1b6c1fe804d009e 0x2c54608854f0af2) (w 0x13602381c5006e 0xda0e2c2bd1865 0x86401b4321875a 0xeb629b80368433))))) (q (q (q (q (w 0xda1fec539006d 0x145c29f44818a56 0x11fe28b847e8a1b 0xda294c529006d) (w 0x149c01b45238a46 0xb1615e82c48a4f 0x21a2238c2bd08e1 0xaf42b4452b857a)) (q (w 0x14e615e85648a6f 0xeca1d3c3a7006d 0x145c1db43b38a2e 0xeee28b83ba876f) (w 0xda1d8c3b1006d 0xaf42c545258a4a 0x159615e89508a7f 0x16222b4c2bd1569))) (q (q (w 0x145c1104589857a 0x87628b821c8443 0xb1a29ac535006d 0xaf428842c7857a) (w 0x162e15e881a8a23 0x21e22fdc51710bd 0xaf432a4633857a 0x1ac615e87c28cab)) (q (w 0xda365c517142d 0xaf425846eb939e 0x1c7e15e89e88963 0x8a23a8c2bd1275) (w 0x145c2074229857a 0x1da615e87ba881f 0xbe21a8c51706a1 0xaf44e642f98a2e)))) (q (q (q (w 0x1e1e28b8a7c8eef 0x9e2361c5170d85 0xaf42234279857a 0x115615e8454888f) (w 0x70a243c2bd090d 0x145c5aa41c3857a 0x69e28b81a68f33 0xbca3cecabd006d)) (q (w 0x145c58a42f3857a 0xba617480368f47 0xda1c9c393006d 0x145c21647a99426) (w 0x1eae28b8b90885b 0x52219bc2bd066d 0x2bbc01b4149857a 0xe2e28b838a8f77))) (q (q (w 0x2cd2144c2bd0511 0xaf45d547c3857a 0xf5e15e83d68f93 0xe823edc5171589) (w 0xaf45a643a18a2e 0xee628b83b88fbb 0xda15cc2bd0571 0xaf41be47e198ba)) (q (w 0x1f9615e88e086fb 0x11a23f7c2bd14bd 0x86c01b44698a2e 0x1ff663080368437) (w 0x75210fc517043d 0xaf435f41d5857a 0xaf615e85a28a2f 0xda1dec3bd006d)))))) (q (q (q (q (q (w 0x2c4c30540379666 0x1640788bf48b47 0x11e2305c13d0272 0x1fac04946bf80c6) (w 0xac61588af08fff 0x1c1440ac54f0125 0xe8c42188c91066 0x24a40dc1f50b42)) (q (w 0x1dc4049481d8b42 0x216e296858890a7 0x207a40dc80f1035 0x25d442fc54f029a) (w 0x2f6434d85f7109e 0x1c1440d8103020e 0x21a65ac80929037 0x175c436c5530125))) (q (q (w 0x25d442f870490f3 0x213c5ec869b0bee 0x85242fc103020e 0x2f6434d881b0562) (w 0x133a40dc8c90bee 0x206a440c5a1096e 0x10ec1ad481b9606 0x206c464883286b7)) (q (w 0x217e42f88429037 0x7a4002481b9036 0xdd42b241ef83de 0x1bdc27e87009113) (w 0x2296158858e9143 0x259c05b82471819 0x17440d88a5027a 0xac42142478312)))) (q (q (q (w 0x91e02e824703ca 0x13dc40d82c317f9 0x214405b82570c82 0xb0c12382570c6a) (w 0x18b2428c851016e 0xac405480b70226 0x95c0c4813d0a9e 0xb0c02e82470946)) (q (w 0xac42841139036 0x9340c481e511b2 0x1740898213096e 0x95c47d86270c5a) (w 0xb0c05b80b90152 0x44e2a7881b0fbe 0x44c1238aa11041 0x206c16180b90152))) (q (q (w 0x91e04c83368227 0x4ba313c3f90ef1 0x77425147df813a 0x22963d1809290a3) (w 0x6a051c0a3025d 0x6a2cec59d09fe 0x24a368c6d10912 0x2bd43b948ad832a)) (q (w 0x23462f180929183 0x1b6a46dc1610b69 0x26404948e191be 0x23c6449809291df) (w 0x14aa47ec3f30a55 0x104c315815512da 0x23ba490c64f07e6 0x23be49087a30ed6))))) (q (q (q (q (w 0x248636987a30591 0x20ca49ac2eb1749 0x91a48ac8f5122a 0x23bc123c5790ed6) (w 0x24ee2f7809291df 0x250604c8a310dd9 0x23f24a4c0d300f1 0x9b4167494d886a)) (q (w 0x52c0a8862b0daa 0x25b615189f892a3 0x53c4a886d50c0e 0x19bc477894d02a2) (w 0x25363b58099114a 0x20ca4a8c1f913f9 0x181a4bec9ef15ba 0x2b7452c498582b2))) (q (q (w 0x1e40198a58930f 0x53c337498d826e 0x26760b186d4932f 0x1b4c4dcc0e91829) (w 0x27f435982cf13e6 0x193c0fc81ff03e6 0x18aa48ac9150dbe 0x2614327891502aa)) (q (w 0x51433749158c9e 0x1b5248ac64f122a 0x2456327891502b6 0x2c0436a89b313f1) (w 0x245406b8a59130b 0x273658086d49383 0x27c08d89f9131a 0x245403c80331382)))) (q (q (q (w 0x263604b88328237 0x1b54580879514b1 0x35c3d8853d12da 0x245436c86e301c2) (w 0x2c0444a813a8f2b 0x27c4fc896d8daa 0x46e48a811b0f2a 0x1f823cac0511065)) (q (w 0x940608129129a 0xc028803300aa 0x245407080d71382 0x27e44e6494d8236) (w 0x25c3ca8915013e 0x46e48a811b129a 0x82603c85bd0411 0x2f4c10489ef0f29))) (q (q (w 0x254436a82731602 0x103420987bd007a 0x34448a86d90dc6 0x8cc63b42738236) (w 0x34450180f1024e 0x46c48a8b0101aa 0x72429e494d8daa 0x1e5403c82090f62)) (q (w 0xbbc4a68b0117a6 0x34448a86d90dc6 0x35636a811b01aa 0x354104ca43037d) (w 0x2643b586d90dc6 0xf410440d584e6 0x1dac36c86e301aa 0x25441398099122a))))))) (q (q (q (q (q (w 0x261c58040d58236 0x46c4a886d5122a 0x82409e8b008413 0x9cc3ca8b0084e7) (w 0x35410480d9012e 0x254408d40d5922a 0x1bc06ac0d50daa 0x24544c5896c8237)) (q (w 0x82608d80d50022 0x4dc0638ad714b1 0x46c06a8915112a 0x35648a89850412) (w 0x46e06a899d0c0d 0x82644a883d1065 0x181c0a7866f15b2 0x1b9a139c91501aa))) (q (q (w 0x262c10086e914f6 0x220c00e81270a7b 0x53c33786ef01e6 0x245408d82730db6) (w 0x2b6441980d50c0e 0x181c48a814f0cde 0x24544c6801d81aa 0x3540b186068237)) (q (w 0x1b5429e82ce84e7 0x3cc09c80c904e6 0x181c48a86ef0236 0x265c36d801d01aa) (w 0x19ba08dc0d50c0e 0x25c08d814f0412 0x245406a8607003a 0x57c4fc8606803b)))) (q (q (q (w 0x7431581610daa 0x15e43b58aac81ab 0x19bc53b86ed12fa 0x13e448a80d50296) (w 0x81437481f30d66 0x58436a815f0c0e 0xba206ac01d0c56 0x2da208dc7e70f46)) (q (w 0x2a6c0494209832a 0x14f6255853684e7 0x1de2315c4350a55 0x1c82074c66701d2) (w 0x13a429f49158b1e 0x1b9427d809289d3 0x254662488e2929b 0x26224b6c00717c1))) (q (q (w 0x9a400249858016 0x9e42fb498784c6 0x53c00649899042 0xace2ce82b2931b) (w 0x247a4cbc86f0125 0x239c414499d83da 0x8d400248e7800e 0x18724e0c2cf0352)) (q (w 0x167404949cd89f2 0x27bc56e8696939f 0x18ec0af861493b3 0x15ac0b0881293bb) (w 0x2df40ac8b3e9027 0x27362a789cc93d3 0x1ac24f9c54f0b61 0xb2436949fd86ea))))) (q (q (q (q (w 0x1b0c4fc89f49407 0x106c20c826d1366 0x136c36a86e5104e 0x1b9c55584e313b6) (w 0xbbc175809901aa 0x1b4c37785070d66 0x106619788ef0afe 0xe146018827114d)) (q (w 0x10cc07d883289b7 0x136c49383e10c5e 0xcbc1c284c708fe 0x1b6417582ef089a) (w 0x25021f0c8ef0dc6 0x136e37186d9147a 0xca4467857f1555 0x1b9c37284db12f2))) (q (q (w 0x12c21f0c1d307c2 0x14e418785d50bda 0x14ac23883410882 0x300c37687a31512) (w 0x35436b86e10922 0x12c623f86e907e6 0x12c41f0837508e1 0x74c1f980d50dd2)) (q (w 0x1e8c51e857887c3 0x24c37186d90a9a 0x2d6226dc76b0132 0x23be23f88cf94d2) (w 0x1bbc3598bd51281 0x136c20c88e0924f 0xdd4377866b0dbe 0x10661f980d508e2)))) (q (q (q (w 0x106437784b110c9 0x12c40ce86e490cb 0x219449385590dce 0xb8c2f08ad10bda) (w 0x10641f086db06ee 0x11c433586df0d66 0xfcc29584410dc2 0xcf4377809901aa)) (q (w 0x1bba0cec6d709b6 0xdde0ce8b590962 0x6742a688ef0af1 0x3541f9837711c2) (w 0x7dc303419d8ed6 0x1b6c1bc837b0dd2 0x3ec07f883286ef 0x3541f98b2087c3))) (q (w 0xdd44a583768833 0x136c0ce824708e2 0x1b7c5ac83f301aa 0x1dac04c80930832) (w 0x33b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123615100291544634567647238),(2,1026919682631073931),(4,1026919682631073939),(6,80274013634576),(10,596752388456989396940082192529),(13,11677450286),(14,10268098593),(19,14362001441),(26,936862535705043083),(27,1121515066619011186),(32,64878769872943),(33,66498447197157976588845200),(34,40047192331988312521137636160897663115),(36,481917598876033041),(38,927847634096742415),(43,7932802596809591758872),(50,7674777888649368551563),(62,517963990832963606),(63,9150517408498885935224),(69,118761685672083),(73,7919747134),(76,14563532854),(77,64383048328715367900954771),(81,66498779238556251163148428),(82,126451823632439),(83,121508719665298),(86,117658348617751),(106,442401),(116,9150566931048664883227),(117,117570471193471488694116358),(118,14362820694),(128,86322065391674),(136,544759510679549846363074363538),(137,4685796232327512740683547532599351),(139,8043618172539877081231),(140,15503769769),(141,1117014218254172279),(143,8006603065755599036448),(146,126458200129735),(154,716158662482206859),(160,864778000343957537),(161,563013732679901276),(163,986406526094942232),(164,35737819144217),(166,563014831788744783),(169,481935193209561105),(171,213862125977699),(174,716158662683549838),(179,4612167953620597694493),(180,106663836270730),(181,1026919682631098536),(182,62569069307998211073687698),(183,15234908298),(185,14315123789751604543522),(186,106663970488458),(187,106664238923914),(188,106664775794826),(195,107214464712872),(200,14905428604010761609222),(202,132499137585207),(203,8855432564711244300430),(204,15436464295),(206,14563565622),(207,297137347494716231541116469282),(209,292766964819157017),(210,68916704736828746720600217),(211,74962256293718162583183475),(215,136905573990569),(216,15637545097),(222,102266259734699),(223,136353804042302),(224,1035924131965681803),(225,20771540470983943131799324541116284994),(226,66527835963447),(227,1121530462130905259),(231,66498004466297406351425684),(232,6457076563563996700704),(234,4612167939325604323375),(235,481928594797748238),(237,4058495388490882342926),(247,1026919682832212107),(260,1117025211222253623),(264,562982392705753130),(266,64878367334462),(268,99517816004722),(269,571996912696964135681015406706),(270,102266662445171),(271,116010557792371),(272,102266595065971),(276,20771621605574722358532351492748804162),(286,986375739837390954),(288,37783322480813119646203930),(289,1121528813870080169),(297,123617129618052973334986786),(301,932347937874485393),(303,136349642924089),(309,4612167953620597694495),(313,126451756548143),(315,37783212007540648862769202),(316,64878367170607),(317,32989308600346),(318,32438948806682),(324,292766415130460189),(330,8486470661086043594866),(340,105565801365660),(341,68727262109756),(343,1523775),(344,12885418039),(345,864786793886474287),(346,35738154696735),(347,113259362353233),(348,8043708243432174190624),(349,7121294485151041167390),(350,927820694249979936),(351,1080969474289352734),(352,8117553794013985955987),(354,35738289143864),(355,292768064666533920),(356,7919747131),(357,9187564043219132440631),(358,62871780211568413543907354),(368,571993285735001815661434486886),(369,14794739153262386675778),(372,995415378846400626),(374,72846193315466752160186507),(376,15369740506),(377,50582836731921),(380,134705007009907),(385,1040455773099507878),(386,126457663258823),(387,8486466158589753508040),(389,716158662482223246),(395,8412710712440176369806),(396,8412584596254762442899),(398,1080983221607956624),(400,120410953375858),(401,564567458592812495182448738452),(402,75264524642111064458494120),(406,517963990832963654),(411,63229301284926),(412,119860459298954),(413,571993890308614609263431770214),(418,113813212414094),(420,127008761045161),(423,66498631651092863611281552),(424,1121523865396904051),(425,14832845001),(426,132506722107533),(429,562999986502238225),(430,495439944778072134),(431,5313198283711717130254),(432,9187564043226314186920),(433,1116980128494051383),(446,508967238280798225),(452,132505044328590),(453,134702188085363),(456,783669770032766991),(457,9187564043225642999922),(458,131955422773392),(459,7969898747490334834833),(464,981904029939548275),(465,1531967),(467,118211795902578),(470,136905640812658),(472,118211661160562),(473,981902380739747955),(474,981902380739747986),(475,963886882650996851),(476,1103501769634365555),(477,981902380672106611),(478,616566985868173859837609050226),(482,66498004470788910746787873),(485,136355885293748),(491,309518258639083739698625249311),(492,531473140380483654),(493,531473140380483606),(494,8523368657784717983882),(495,531472590289027094),(496,120407060602934),(509,1080981568514555993),(510,134704470073458),(511,106115422945461),(513,1040449725315375251),(516,2434136767347830231678982132613144),(519,9187460451637516640371),(523,36225114144769767848094665902962204719),(526,936862535235526815),(527,113262583472192),(529,517964540790104138),(530,3651259630811455218102576257654844),(531,50583642390554),(532,409872651033993247),(533,75264192533101615365374007),(534,75264487744115471537471603),(536,125908511481958),(545,15052993575241854238749),(547,9150296665039216836638),(549,8080633257327412322444),(552,14832844956),(553,62128312811537),(554,50033684897821),(555,977342148209467424),(556,64878769987646),(557,562999986569347103),(558,68723839295517),(559,481935743771074586),(560,562999986703556637),(561,396364600662482975),(562,4058639521273291726862),(563,972895730300936330),(564,616566985868173862585851461747),(565,37783396389389903293841439),(566,132504103600144),(567,477899263172476097389095157793),(568,5906235424),(569,106664641618058),(572,8523422700980246069390),(573,222109000056931),(574,1884387),(575,1859699),(576,1099002567986659442),(577,465519862299957406928664150155),(578,13429734148749316948012),(579,66528373153880),(580,1024063),(583,16711983320),(588,37783027522077269000945690),(589,132498466873425),(598,544997684231733304),(599,9187564043226314367183),(601,4464503913093844484121),(602,873801143792525458),(604,132506654998729),(605,4612231018861204144216),(606,1121523315976626377),(608,69823436013043914066174088),(610,136905372663977),(611,72846193301955953345216706),(612,9187577545777181294761),(613,4058765635257266298927),(614,783718151765868558),(615,15436726383),(617,63229301055543),(622,486447588594638895),(623,1794162),(626,4353949547791886106646),(628,563000536124063789),(629,13282155690358707970088),(630,109962438238345),(631,16108069036),(632,9150422798818159280241),(645,535990485312413728),(646,134704402956403),(647,69823436044572960352682178),(648,62129789796432),(651,64878367195183),(653,68915893012521213693763723),(654,517963990765748250),(655,4353954082180255375410),(657,16443531378),(658,16443400306),(659,134705409843314),(660,15235440754),(661,6174736416),(664,13724918087124272185396),(665,2515308503280075497729613917339700),(666,136905641074802),(667,545000433077911608),(668,545000433883349080),(670,1049405241550372920),(671,68726725247036),(672,136355885252788),(680,15436791927),(683,117572463712091412198244406),(685,64876488146991),(686,37783396511001936975593504),(687,9187564043225576104141),(688,126458467901530),(689,36574175502943134731976736),(690,6174670880),(691,545000433883217976),(692,6174736464),(693,105563317084184),(694,1117019164310954048),(695,8523368657784785199298),(698,9187523502581048737944),(700,1753174),(701,62264992867892623007203359),(702,684627416970436625),(704,14631256179),(705,8043712772873949134986),(706,68727262249052),(707,4612231017211802509372),(708,68727262117948),(709,50582903848991),(710,60478978506807),(711,35738289111072),(712,8043712770123626700938),(713,4612203968122623287322),(715,1117024664487215270),(716,648580474654343200),(717,37783396492999086425473112),(718,11677851755),(719,1425471),(720,16107815023),(721,1116998270368292880),(722,563014832191496254),(723,1121528813870129326),(724,716158662213771370),(725,563016481593196635),(726,126456319827982),(727,66524816007200),(728,64878769848367),(729,508966136822898735),(730,83567246057496),(731,1121530463808970936),(732,1035945575932575886),(733,1044962120163614886),(734,8892357580805304238225),(735,15089887040847405711394),(736,851243555451494426),(737,2434136759790973803798492227059736),(738,1085494518957662415),(739,126457662595150),(740,127008761258150),(741,14315123812294747291714),(742,1294399),(744,86871217618974),(745,1044962121573064870),(746,14942313105852063088706),(747,126453636218982),(748,9187564043226314039467),(749,15052993573043837698114),(750,486447590205251631),(751,1121523315305160857),(753,16108011631),(754,131951194357872),(755,85771705991196),(756,914281307998478367),(757,15436013674),(759,12483543103),(761,136349240868984),(763,9799024746),(764,68915893003517312235683993),(765,1116998268691046464),(767,85772108693537),(768,5829819714365620576286),(769,62127709175822),(770,116009685147786),(773,7637816825065451446305),(776,477901681577526655508297228434),(779,4612203992862037598263),(782,7919747103),(785,1116979578671136801),(786,1085469776858456122),(787,1117012560395837527),(788,75264635151416730710327444),(789,14831779872),(791,564566854351322172346376364171),(793,35737886261279),(795,7121253954953015336984),(796,833213763510747167),(798,7932816110357723619352),(801,64878568546351),(805,414381198463688735),(806,15570853990),(810,48383813476369),(812,8117274542246364078220),(818,544757696220778661555605741707),(821,68725584363552),(822,13825335350),(829,4464404833902378016800),(835,1080947480969535511),(838,1121523315976560841),(840,481918149437308975),(841,64878770217019),(843,105562915291200),(844,517964540790104090),(845,113259496685646),(846,98967590600828),(847,119856566452314),(848,1121528813870399686),(850,12483674158),(851,1085492866602918063),(852,1121523865262686420),(854,64683361205121973517738054),(856,48383880593439),(858,639039),(859,75264635128894884081246356),(860,111611974123661),(861,6936818043812565958807),(862,120407194837142),(863,69823878766430177478303894),(864,74961444137018329305636886),(865,1121523313761656947),(866,981897978933854239),(867,136904768463029),(868,563016481593057340),(869,8043753311868605218931),(870,1085473623672815649),(871,86869405491230),(872,1425454),(878,563016481592983602),(885,9187564043225643262066),(892,1117010367815032890),(895,126456320417850),(898,1532018),(904,65894353240215193989414934),(907,125906967576609),(911,531483586009358398),(920,864790096045736000),(926,136904701403248),(927,981898531509198990),(932,68312241840519033654427750),(936,66528171900990),(939,7674777866107433869448),(942,136349911801884),(944,9187564043224099496110),(947,136347495817319),(948,35737819152409),(952,15436054647),(955,64878568497199),(963,9150395803062139527283),(970,716152614832693302),(972,8412526040113757479027),(974,74961739721824905826025586),(977,16643973235),(980,972895727683526770),(981,9187564043225643245683),(983,131956832059503),(984,1026942225639678146),(985,113813011112078),(986,131956831797359),(987,1117024659184681049),(988,932357836364963985),(989,1121515067424546930),(990,8412692696941886718105),(991,837765749099683982),(992,12886327342),(993,4243233072146943696958),(994,48383880863775),(995,1080990364070625361),(996,66526628208672),(997,8855378513267365576845),(998,8412692695292820635790),(999,8412670175645416308881),(1000,68916594069877852527411339),(1001,563016481592795165),(1002,8412584595705207955609),(1003,1080983767806247005),(1004,828755250437603476),(1005,136355885293683),(1006,126457662586942),(1007,66497856869814173953056908),(1008,121510464962674),(1009,117657945956491),(1010,1116998267818197024),(1011,16644751479),(1012,15436030071),(1013,16644882551),(1014,113808983597131),(1015,68725584298016),(1016,936862535705477259),(1017,8523377664984039940300),(1018,481935743771099215),(1019,105563720335393),(1020,113812742332555),(1021,74962256090988549654396966),(1022,968391028141899890),(1023,136354877784126),(1024,562985691509096479),(1025,1121523864993988761),(1026,8523382168583599734931),(1027,981890277789138976),(1028,118208171548814),(1029,118208171557017),(1030,136353335009399),(1031,113811198828698),(1032,14362271850),(1033,105563586494497),(1034,63229301080119),(1035,9187577558973267247304),(1036,4612230989720387510304),(1037,118210050777247),(1038,131955220725822),(1039,9799024764),(1040,102264380407866),(1041,837756952402681914),(1042,869296995013394588),(1043,1040449725382910154),(1044,127008761233582),(1045,113810125045905),(1046,118211795427475),(1047,136353267245134),(1048,117660630048832),(1049,9799024694),(1050,72541305124040277894774815),(1051,14362312823),(1052,136353803870262),(1053,1121530462063755417),(1054,113810125045899),(1055,136350046019614),(1056,66528238559257),(1057,96217939001483),(1058,119857371389982),(1059,87421510426771),(1060,102815008759955),(1061,1121523315976298665),(1062,1121528813870399654),(1063,102815008776282),(1064,1044962122311000235),(1065,126452159594558),(1066,14430003350),(1067,8043694749126906568850),(1068,5387070816855408631834),(1069,134698563764284),(1070,932341340804694166),(1071,102816082550923),(1072,136352327721024),(1073,120410952949907),(1075,981890282486972449),(1076,126451555614782),(1077,136349643120727),(1078,60480052248631),(1079,131951999442974),(1080,113260301770782),(1081,102265050898493),(1082,864793938631483456),(1083,927847088032440384),(1084,8486159875325674635319),(1085,846771848238809236),(1086,121510666264714),(1087,8043748777478558138458),(1088,136904835711087),(1089,87421711663243),(1090,65894058092325958830260255),(1091,8080597228530393317516),(1092,14026506272),(1093,68725584248858),(1094,16107036775),(1095,16711983288),(1096,8855414550312466382990),(1097,16107552879),(1098,87421711769654),(1099,131955691233424),(1100,113810125013137),(1101,562999987106209809),(1102,563012080190840864),(1103,106115355795602),(1104,113262180819002),(1105,6161743979463571816470),(1106,136347160264766),(1107,136354006221005),(1108,616566683046265496742223143065),(1109,68725382848541),(1110,1085427987497050167),(1111,873794544776364170),(1112,113812541137055),(1113,1116979576859156510),(1114,56628540203022),(1115,6789090952341408063631),(1116,968382784086392978),(1117,6789158507985220305040),(1118,1116998267818156087),(1119,9187347845151808798750),(1120,131956025974874),(1121,563016481593065532),(1122,563012083009683516),(1123,391858252256043039),(1124,118210050646163),(1125,837765749099577482),(1126,1116976274834137143),(1127,8338896709047733379187),(1128,131956831338558),(1129,927828394320977935),(1130,968361341193633816),(1131,8043645175991202480160),(1132,1040455773166624934),(1133,10201079841),(1134,8892357580805304344770),(1135,62128313196576),(1137,105563720646689),(1138,1116998271307816990),(1139,571997215260460432664879808651),(1140,4353949569234174959671),(1141,119861129699418),(1142,68916704763853643288092819),(1144,131953073242174),(1145,837768498281513023),(1146,120407194804371),(1147,282280555275775397087943393298),(1148,986394982230515867),(1149,136352327991353),(1150,14563377184),(1151,1040449725315760270),(1152,7084252354570109820987),(1153,6936818031167041331340),(1154,936862535503962271),(1155,6936818043812565958802),(1156,118211594494102),(1157,119855089573963),(1158,131954281717904),(1159,1103501219409182857),(1160,4612231018861204095058),(1161,1026942225639629000),(1162,9150449817663251611680),(1163,837768498281513018),(1164,117657945587801),(1165,136903694753961),(1166,126453501845520),(1167,810742502202261534),(1168,1116994969887686710),(1169,932356186829086879),(1170,1121528813870252205),(1172,7121222421509420777611),(1173,87421510361227),(1174,12953518253),(1175,1116978473857392668),(1176,98967590600810),(1177,927847086018904097),(1178,136354006147224),(1179,119310837670039),(1180,113810125013131),(1181,102265185550446),(1182,563014831990071358),(1183,4464404833902378024992),(1185,73752592532275843088703636),(1186,36574359866792833389576223),(1187,563012083009732682),(1188,65591900248760962237186188),(1189,8523382168583667310797),(1190,1035892792662409270),(1191,68727060914256),(1192,99516406693921),(1193,1040449725517127830),(1194,4353683833214512390166),(1195,96218677321870),(1196,114363102093451),(1197,120407194837134),(1198,7084337941660231131169),(1199,968376734893449369),(1200,98967590600758),(1201,544971292731105312),(1202,3948013091778883608607),(1203,96217939026059),(1204,1080983771161509969),(1205,79171951271969),(1206,878307491057909793),(1207,37887237383853617200278203406392328328),(1208,864793943463911457),(1209,64878568546366),(1210,102815008776246),(1211,932356186829086859),(1213,16107036726),(1214,968361341596344374),(1215,136354072559709),(1216,105563720712225),(1217,136347428249630),(1218,68916704736806203980669064),(1219,8412584594056007590027),(1220,837749804301729839),(1221,869298643206905910),(1222,657604719694585887),(1223,1121502422637977753),(1224,105563317993505),(1225,75264524642109967228846280),(1226,1121530463808970968),(1227,1080950779906867230),(1228,8855419053358713798687),(1229,4362559517),(1230,7121253956603625062430),(1231,127008760971335),(1232,616567892008640794358029500486),(1233,105563317682209),(1234,131955220938833),(1235,14631010397),(1236,73752592536779443454320793),(1237,869290945954381857),(1238,50033282474013),(1239,1040450275608510671),(1240,1121528814205984976),(1241,106115020071065),(1242,531473140380385302),(1243,50583440990240),(1244,5755794011002688102429),(1245,8855148782952561377310),(1246,109412682432649),(1247,50583642456090),(1248,8412584595705274998923),(1249,981899081869263046),(1250,132506722107596),(1251,16643973226),(1252,126455582638222),(1253,986375739837407374),(1254,517976083245948959),(1255,95665431339070),(1256,1044962122311327951),(1257,927847086824210465),(1258,990895282651758619),(1259,1121523314097250473),(1260,7932964730245274017856),(1261,68723839295520),(1262,125904283107361),(1263,9187564043226448634064),(1264,990895282651816076),(1265,1085473625149341750),(1266,932341339932188702),(1267,864793393639981086),(1268,6641602578040793202721),(1269,131955220422710),(1270,62128581705807),(1271,118208171581587),(1272,481935193277063238),(1273,517976083715776559),(1275,8117553800061904306330),(1277,7121271967152904314910),(1278,114904870944799),(1279,62128581632032),(1280,66498742345067553988214924),(1281,102262501130294),(1283,571997215002192502084613578894),(1284,972895731106177177),(1285,981886983817895994),(1287,8597155617034575487126),(1288,950307354829053983),(1290,118761684885575),(1295,833234654902837280),(1296,86871888756769),(1297,64877025058838),(1299,7600554004360494235662),(1300,68724845707293),(1301,517946946456313882),(1303,8412710713539151020189),(1304,563016481593212990),(1305,75264524628591471295561922),(1308,35738154917920),(1310,9187505488733838868674),(1311,119302380855327),(1312,7969822201690302128264),(1313,9187505488733100589209),(1314,563012083009781839),(1315,927828388281180175),(1316,131953878491194),(1317,1121523865061171353),(1318,391843957598208031),(1319,10671538203),(1323,563013731270271036),(1325,119311374590104),(1326,8412526041763293757582),(1328,66526359715872),(1329,35738289143840),(1330,86871888592929),(1332,1040455773166624942),(1333,1026926829993582734),(1334,1116991675178483832),(1335,896281202939060246),(1337,3984978655114472939567),(1338,4612203982418153283610),(1339,136902151151773),(1340,4612203982418153299997),(1341,563012083009576977),(1343,124806650757288),(1345,8117274542246028517515),(1347,7932816107058651807777),(1349,563012083009675324),(1350,563012081130143773),(1351,563012083009462301),(1352,85769491177500),(1355,810742502202212376),(1356,927840490828922958),(1357,15435948079),(1358,58827831894030),(1359,9187564043226314031272),(1360,517946396499173398),(1361,3948017612972643278879),(1362,896281202871910422),(1363,495428397758234638),(1367,702641815883431969),(1368,6641602578040793268257),(1369,58337017233056073467043871),(1376,1121523315305357481),(1377,9187311814154826997899),(1379,65894279435247594815783057),(1380,1080966725443477616),(1382,13825335343),(1383,13893132430),(1384,14942425704639981224002),(1385,58337570689430827004280978),(1386,15053106169082238533698),(1388,87421711753363),(1389,96217939001489),(1390,87421711687819),(1391,1040450275608486038),(1392,1085487920612253835),(1393,1116998273186873401),(1394,927844338112880718),(1395,562985691509096480),(1396,1085495067505451175),(1401,4612203964823819771933),(1403,4612203964823819755546),(1404,7932964730244871307328),(1405,1080949679992610849),(1406,1116998271308333089),(1407,1121524407836917814),(1409,12550332471),(1411,113259899117592),(1412,4243161012903638130719),(1413,896279553872953431),(1416,131955220668463),(1419,119856431865872),(1420,1121528813870317752),(1422,80273610612827),(1423,563016479982411808),(1424,50033685086240),(1425,981886976972283931),(1426,8117490716677812420753),(1427,39216688545572550453213186462703657100),(1428,8117526745474831425676),(1430,544998782938046486),(1431,4243142982560129671199),(1432,85771571175457),(1435,6973711525362110013470),(1436,1080977168656080974),(1437,1117005970171084857),(1438,9150395803062139101241),(1439,810742502202245148),(1440,1080962878159519856),(1441,136353267253359),(1442,716158662817759338),(1443,14630600797),(1444,13825441903),(1447,105563720744993),(1448,111608819572762),(1449,102815008776220),(1452,15436013683),(1454,869296444452053111),(1455,136354072551514),(1456,914281307998478365),(1457,8707854107422428897417),(1459,16644014199),(1460,136351925067834),(1461,1080969473886650401),(1462,9187505471138766872729),(1464,136355548946544),(1466,981883686357368922),(1467,86871888822305),(1469,65428526006352),(1470,810742502202146832),(1471,136349911810141),(1472,106114952863856),(1474,86871620321313),(1476,7121258450856128413729),(1477,927827295346475041),(1478,981868291314917409),(1479,1080949682677350433),(1481,56826155056903920744022156),(1482,136905372786883),(1483,68727060914193),(1484,563012081935835168),(1485,414381199000559647),(1486,562999986703786015),(1487,869289846375661716),(1488,481918149437284378),(1489,7084067673450014531610),(1491,69823878775441777262977166),(1492,8412584596254762442891),(1495,66499000698579723998519450),(1497,113810125070475),(1498,1966317),(1499,87421711728779),(1501,15436054639),(1502,117656066662489),(1503,79172421369937),(1504,126456320352314),(1505,126454307086364),(1506,126458467835994),(1507,981863891188031569),(1508,1117024663345430617),(1509,1117012562409136157),(1510,4243043903368260165654),(1511,14497112150),(1512,864793393237540897),(1513,96217938968721),(1516,932341340804628618),(1517,6789108968389319221384),(1518,927847086958428193),(1519,1035933478015516705),(1520,864777999672754209),(1521,864793943396802593),(1522,7674750842310646415500),(1523,1116995522596659320),(1524,126456723005504),(1525,126453636218991),(1526,563013729458290717),(1527,126454441304094),(1528,83572547919905),(1529,702641815480180769),(1530,105563586428961),(1531,788216806678601761),(1533,14497276099),(1535,4243016880121228550169),(1537,1121528813870399662),(1539,1080966725577695344),(1540,1035941726299480203),(1541,1080983771161788430),(1543,134702859001947),(1545,6862603176618752426010),(1548,16107036751),(1549,7600621570450270896160),(1552,113811198828691),(1553,711647914283884559),(1554,986390583647100986),(1555,594281647309348241084620341390),(1557,545000433883209784),(1558,614084151772451754113384202270),(1560,65891770394284454406512656),(1563,66498004475292510776819745),(1564,1117024661869035577),(1567,7932928700348475007112),(1570,119305400967200),(1571,64987511238522682488291475),(1573,8080606254972510920768),(1575,1080990367291924544),(1577,1080977173152145472),(1578,1080966170586767418),(1580,1103450635766685788),(1581,972877035583225992),(1583,136902151200949),(1585,58035302214913487538733112),(1587,1035941725494132895),(1588,7932964726946336424000),(1589,986393881175244833),(1590,7084265882966949969984),(1591,66526292607008),(1593,1859771),(1594,7711585785862536986769),(1595,105565801365684),(1597,14697816119),(1598,69823878766430176404488337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577883 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x872123c1ad14b9 0x13dc3814377845a 0x12c60a685f68833 0x163a26dc52f0acd) (w 0xf0c1d945e182c6 0xadc0fb87a68d67 0x1dae33587a6856f 0x1a5a432cbf30d2d)) (q (w 0x5a470c00d02c6 0x27c520812906a6 0x23be01081b7000a 0x2c644ca82370649) (w 0x24a11bc1f103d6 0xcac34d492789e6 0x40c427851d0bee 0x1f4460451d81c6))) (q (q (w 0x25e66108bd89283 0x217c28e49f590be 0x14764fa813b0af2 0x147423f81e10605) (w 0x1c8a28ec6d113ea 0x1e1242fc8731202 0x12243c7490183ea 0x27d614285868f1f)) (q (w 0x2cf24fcc78f0125 0x1852502c24f111e 0x5fc39881f70bc2 0x28143c78183030a) (w 0x60c0c2817f0e62 0x18562ce87808bc3 0x27e4502c54f0dc5 0x283638285e10c2a)))) (q (q (q (w 0x19743b7895b0e2d 0x1e1c3e982ab13b6 0x1a74398828b0f16 0xaae0c2818302fe) (w 0xaac447824f0589 0x1a74398828b0f1e 0xaae0c2818302fe 0xcac21389d50cb9)) (q (w 0xbc43c0843b08ba 0x1cc415584df0ede 0x6140c1817f0d3a 0xe3403a80710e9e) (w 0x12342458515040e 0x5fc50686fd054e 0x1c62f081850306 0x1e043c284f313f1))) (q (q (w 0x137c3b7407580e2 0x1c43c288c50876 0x5fc398869d0516 0x1e0437e8183030a) (w 0x1c12038c075140a 0x1c603a8071140a 0x10ec3c283f313d9 0x1dbc165848f0e9e)) (q (w 0x1e2c3be84310dfa 0x154c38284df0ebe 0x1b8c2a785550a92 0x6140c1817f0d3a) (w 0x60c479809300eb 0x1672103c17f030a 0x1e0410384f31202 0x7d4038420780e2))))) (q (q (q (q (w 0xa9c30a8092854f 0x5fc34e848900ea 0x19fa153c1850306 0x2774558874f04b6) (w 0x18ec33584590296 0x123c447826d07e6 0xa9c3c281430f0e 0x1dbc3c084890876)) (q (w 0x1d4103857f0e0a 0x60c0bf869d00e2 0x41c4954071830a 0x50e3fc859080eb) (w 0x29ba0bfcaa506e5 0x1f44263418387f2 0xdb20c2c07105da 0x1442103c0550f9e))) (q (q (w 0x9cc00d42a78956 0x8c016812884e7 0x81e03882068557 0x1eb2162c59d0bed) (w 0x21cc37842cb977a 0x23406042f190be 0x10c658b856486db 0x24a22ec98d0ba1)) (q (w 0x2d6446844898f6a 0xd6435a860511b2 0xe94263832108fe 0x1c41b682df07ce) (w 0x224c46780928917 0x1ad4263848b12ee 0xe941f382df06b2 0x1c41b6832108fe)))) (q (q (q (w 0x1ad45f580928917 0x23645ac808d06b2 0x122c19a8605091b 0xc861b6832108fe) (w 0x2fbc337886d0d01 0xf72245c3590d6a 0x2742247c2df07c6 0x1244170831f0a52)) (q (w 0x129a18fc2df074e 0x11c4f284cd054e 0x23744378685063e 0x2341ac86b5074e) (w 0xf9c1f1850f06ea 0x1c41b682df0916 0xdd44dd8682854f 0x11fc25084ab0b8a))) (q (q (w 0xb7c245850f054e 0xa9e1b683e707c6 0xc7e3bd84290e11 0x122e36f84290da5) (w 0x2722253c47f0b89 0x129c0cc80610e7e 0x10a446044cd88ce 0x162c2a78a0b0126)) (q (w 0x29a40cc448b8916 0x14561883a8333 0x30240c981e9034e 0x122a0c9c0710332) (w 0x2a0c0cc819317ee 0x1541b98329005a 0x270c1ba84cd112e 0xd6435a84670176)))))) (q (q (q (q (q (w 0x2341dc82a70736 0xf0c1e382ef08fe 0xdb41f183e70d96 0xaac5a741938642) (w 0x18439f81e48333 0xf9c1ac86b504e6 0x64c46c8b590642 0x23a21e1c47f06da)) (q (w 0x17dc2eb882108ee 0x2341cd83c31066 0xdb40c988d916b2 0x64c24643c388fe) (w 0x9ca1e3c36d08fe 0x2d641e183c71812 0x1ad423f819311b2 0x1c140c9c36d06b2))) (q (q (w 0x1bfc5cd85608787 0xf1c444850e878f 0x15ca1e3c2df0736 0x1c4c233c26d0a4a) (w 0x1dd45af877b113a 0xb7c1d381850df6 0x64c1e1808d0176 0xdb41f183e70642)) (q (w 0x1e6c12289648917 0x174c2558b7b0dd2 0x23fc02381d90312 0x1dc42ca83590d6a) (w 0xca44bb801b0876 0x7661ac86b50852 0x122c0ec843b0e11 0xb7c1d381850736)))) (q (q (q (w 0xa9c0c983c3078e 0xdb41f183e70642 0x158421d877083b3 0xf1c0ec83750ade) (w 0xc8415383c305be 0x7661b683e307ce 0xd6435a856f11a1 0x23042148a48878f)) (q (w 0x1ad44bb83290126 0xb7c0c2839b06b2 0xf0c0ec88f1074e 0xa9c19083590d6a) (w 0xf9c0c983a7030a 0x29aa0ecc2df06da 0x1844bb82ab013e 0x238c51088f100e2))) (q (q (w 0x6141ac86b50f9e 0xdb41f38193074e 0x76404680bb05be 0x2f9417a42a780e2) (w 0x15410383310046 0xf8c15383c680ab 0xf9c0c983a7030a 0xb3a103c2df06da)) (q (w 0x113a153c1270192 0x25dc47842ab8662 0xd6435a82070556 0x64c1d381850642) (w 0x61616f836d07ce 0x15603887cf00a9 0x188a103c0a50dfd 0x238c0c2854908ce))))) (q (q (q (q (w 0x2ec0ec80d500aa 0xf9c1f1808d05be 0x1561b68193074e 0x1ad44198beb10f1) (w 0x154247808d06b2 0xf9c3fc405586da 0xed41db84de830b 0x194c51487228327)) (q (w 0x2f604680bc83b3 0x191a155c84314d1 0xcbc1da43218ed2 0x2fac49e436d85de) (w 0x1ad41ee887f103e 0x15404682df06b2 0x10bc1f387f907c6 0x20ca1dac055017a))) (q (q (w 0x1c143fc83dd040e 0xf9c365808d05be 0xed4217805507c6 0xaac5ac42df817a) (w 0xaae1558054876b 0xed415589c904e5 0x11fc02f802d005e 0xb7c17783a70672)) (q (w 0x1541ac86b5085e 0xb441e40bd817a 0x2f405b836d0672 0x273a155c08d00aa) (w 0x2f6441985f70aaa 0x2dc2bc82ab066a 0x2341ac86b5017a 0x2a9441440bd80aa)))) (q (q (q (w 0x15e423f839b0152 0xaac031817e8557 0x1541cd80a90af2 0x29a20bfc4df017a) (w 0x5fc155c3e71246 0x137c23f80bd00aa 0x1ecc1f3812482ff 0x49602a806306e6)) (q (w 0xbdc1f383df0af1 0x9ca16fc39b0152 0xd6435a817f024a 0xaac2bc4125817a) (w 0x11fc092854d16b2 0x49605e805509be 0x10ec02f888906dd 0x23ac2aa86ef1066))) (q (q (w 0x2341f3857905be 0x49609280bd00aa 0x20a41b9805f02dd 0x2f40928923011a) (w 0x21b4419417f80aa 0x2340bf85d70a06 0x2f409289230036 0x5fe1ac86b500aa)) (q (w 0x2f4092805f06e5 0x24a05ec17f00aa 0x2f641ac86b5058a 0x9a092c08d00aa) (w 0x4942aa85530e92 0x1540468bd902de 0x1f8a092c0bd01aa 0x5fe02a8125030a))))))) (q (q (q (q (q (q (w 0x155409282df0ff1 0x1540bf80b70af2 0x19ca02ac0bd01aa 0x1f5430840bd888e) (w 0x23ba092c071053a 0x6dc4c381f303da 0x1544d789c90056 0x1f320bfc07100c2)) (q (w 0x61603883e5081a 0xbc3d9862f02fd 0x1840c289af1392 0xbe0388055000e) (w 0x1e4a0bfc05507d1 0x9ce34086e5139a 0x12ac1098a4b0ff5 0x280c0c78497049a))) (q (q (w 0x1bba0c7cb5904e6 0x19bc06a86df08b6 0x7ec012819684e7 0x72c0fc81270262) (w 0x1c416780c9130e 0xb1623e84808557 0xa740c7c89f031e 0x1ed407080a10a82)) (q (w 0x1448d82010356 0x26cc15582a5130e 0x6c054817f05ee 0x2ec1ac86b5005e) (w 0x1c40608055135e 0xbd41e78b2882ff 0xfa417b82fb031e 0x26bc1ac86b5024a)))) (q (q (q (w 0xb400380a900e2 0x6c54d80230662 0xd6435a80bb005e 0x30402a89af02fe) (w 0xa941008004805f 0xbd405081270546 0xcc4011802f05da 0x2ec003817f005a)) (q (w 0x1fc2017c0710182 0x1c401c800712de 0x4940128184824b 0x32c06880cf0f7a) (w 0x304003802f07ca 0x442017c0710176 0x1e41a681ff0a36 0x3fc012803903f2))) (q (q (w 0x13ba092c07101fa 0x4840888357054a 0x3f40928395059e 0x1ef401c802d01fe) (w 0x21a2016c071000e 0x17bc17481190f5e 0x1414e88870252 0xe409382a3054a)) (q (w 0xb403880070f7a 0x24dc06580d1019e 0xb601780bb0182 0x2ea2065c1ab01c1) (w 0x34616780cf80e2 0x46605d80cd0356 0x4640708929130d 0x466038802d0176))))) (q (q (q (q (w 0x6c23f88e70b59 0x8c153412180e2 0x48601c8120824b 0x4840bfc1bd0061) (w 0x28426f857f024a 0x27c00281ed0b3e 0x292c3d1412180e2 0xbfc3ff41258126)) (q (w 0xe41ca82f5064e 0x494174812d1496 0x1a458888d30242 0x6b40f6859f0036) (w 0x1c496800503fe 0x324016802f0182 0x464050809f018e 0x1ffa01cc0710176))) (q (q (w 0x2c4406781ad1006 0x48614e85ef0036 0x33c09082ff0981 0xccc0bf4121872a) (w 0x5fe0a9861e824b 0x15244e3882f16be 0x6c5888093107e 0x26941398ac10bde)) (q (w 0x63c1038092831f 0x48417a812504e6 0x6c0348b11134a 0x17bc06782a5000e) (w 0x3040f68071053a 0x31c064802d005e 0x48c06780bb0142 0x33c0ff81190072)))) (q (q (q (w 0x261c06540398072 0x1c415280cf023a 0xe407e893a80d3 0x6c4d98a6a8197) (w 0x17bc06580711622 0xbc01c802501fa 0x46c08840cb8176 0x3f407f80c904da)) (q (w 0xbc016803900d2 0x1a416780cb0176 0xb605d802d0072 0x80406881fb130d) (w 0xb603880bb005a 0xbd2017cbfb02ed 0x1c43de403980e2 0x32603888ec80d3))) (q (q (w 0x277a065c0710f99 0x1c400440d180e2 0x1603880048013 0x28f208cc0711465) (w 0x1c43d8411b80e2 0x48e0388a2e8243 0x692092c0711485 0x1c423c418f80e2)) (q (w 0x6b603888dc834b 0x5aa0dec0711225 0x1c43cc416b80e2 0xaae0388ba6854f) (w 0x2db216fc071098d 0x1c42de42ed80e2 0xc9e0388a5c85eb 0xc8a18bc071062d)))))) (q (q (q (q (q (w 0x1c43e7432380e2 0xdb603886a686b3 0x11a21cac071140d 0x1c42fc43b580e2) (w 0xc960388324876f 0x31f218cc0710631 0x1c41de43c380e2 0xf1e038862e877b)) (q (w 0x7ba1eec0710d7d 0x1c44c241ef80e2 0xf96038898687c7 0x91a1f3c0711381) (w 0x1c411b424780e2 0x8de0ca82c880e3 0x10be0f389b31339 0x1c1436781f5132d))) (q (q (w 0x2442223c6710b9a 0x1d14233c2d705b2 0xd82234c5490e0a 0x1d04100870508fe) (w 0x1674265436188d2 0x1bcc16c82d50d4a 0x11e6214872c88d3 0x19d423ec0b11445)) (q (w 0x26bc02a8ade8917 0xd840fa8468891b 0x13f445686f286c3 0x123c5818214891f) (w 0xac639283610562 0x1232159c2b30f81 0x125e2af848f8236 0x15242aa87410e52)))) (q (q (q (w 0x119c3a044c185a2 0x11f428e867488cf 0x1c1415884c107aa 0x12bc233447d83a6) (w 0x13043a2847d0e52 0xacc382847f0562 0xace15884c106c2 0x11a403180a90279)) (q (w 0x130451182b10566 0xac4260848b0562 0xe144a5847888cf 0xb5c16882d500d2) (w 0x52431842d1891a 0x1bcc233872905a2 0xd8438582b10566 0x2fc43b4863085a3))) (q (q (w 0x19d41ee81f7016e 0x11a4233872905a2 0xac41b0870b0566 0x48c07d812a8563) (w 0xac615887368567 0x12541ae849b09b1 0x13ec16c82d505a6 0x1cdc15887330aa6)) (q (w 0x13ec35a886c85a3 0xb4415887330e6e 0xb6416a89468563 0x1cdc3a282b10e76) (w 0xb4621d846a8563 0x209a158c2b10dad 0xe42169c48d0242 0x11c34d85d1115e))))) (q (q (q (q (w 0xfc417d829485ab 0xea404d42958762 0xb5e203852a8137 0x183216cc00b12d9) (w 0x2c8217dc70d02c6 0x10dc29943619072 0x190a1c8c2b10872 0x70a1d4c1d31126)) (q (w 0x19ac18683f50a62 0xc36158843b0aca 0x1244246840b05c1 0xabe1d182ae8873) (w 0x1f0a1d1c81b0da1 0xabc38f4467855e 0x11ae157809288d3 0x1ac223cc2af0b19))) (q (q (w 0xabc434447d87f2 0x92615782488917 0x23fa24ac3f30a79 0x544342449b8b06) (w 0x104c0d344af8e3a 0x7cc38e44c1891a 0x132e57987a6898f 0x3ec38186630d0a)) (q (w 0x4163748105021a 0x1a12266c50308d5 0x137a26cc663028a 0x31ec3744105820a) (w 0x47c3d487648a1f 0xf409345158aaa 0xcde15783368a37 0x35c00982b31069)))) (q (q (q (w 0x2c2398085041e 0x11aa292c6850006 0x14a628787551832 0x8340a485250c81) (w 0x8740be81810456 0x217434286e906ee 0x143c38e82790036 0xc005847309be)) (q (w 0x414294879b0e06 0xb3a239c2af0f4e 0x11cc1bb821d0456 0x9e43cd421d89be) (w 0xabc00d87030a1e 0x624252879286ef 0x9340d884750926 0xbdc1f980dd0a42))) (q (q (w 0xabc05888c707b6 0x21c1cd84df0a1e 0x217434283af0eca 0xf6a043c08d020a) (w 0x21a06ec76507f6 0xe6c28780dd0c72 0x41442e86850162 0x21e1d78765011a)) (q (w 0x21c02d83950bc5 0x232a043c00b0756 0x21c049408d9146 0x137c28787030426) (w 0x21e2bf82af0dd2 0xabc043850f11e1 0x18c054808c810f 0x414287800310ba)))))))) (q (q (q (q (q (q (q (w 0x137c381821306ee 0x4942b9408d855e 0x14b40918433065e 0x24c2f182770d1a) (w 0xa2c3cd824f1872 0xabc38187a70e3a 0x1c0c109847f1542 0x3745e6864081bb)) (q (w 0x137c287800b0152 0x1c0c08280870e3a 0x190412b8bfe81bb 0x1c7406e8095012e) (w 0x234342870309be 0x3760828087043a 0x2740f381ed1681 0x8740438105012a))) (q (q (w 0xc62043c37701ba 0xddc12782cf03da 0x21c0548aa101ba 0x11aa043c70309be) (w 0x132c38140dd8bc6 0x23434280870cc6 0x21e2bf86e909be 0x98c5a0408d8a52)) (q (w 0x16409b410584d2 0x153c20987a8843b 0x1f5a1bbc1331306 0xe5642380f1011a) (w 0x224c2aa82c90e05 0x56444c861a88e7 0x1ed43bb44938cc6 0xabc40480630036)))) (q (q (q (w 0x211c2018c070e06 0x6e374876506ee 0x15941ba8b611209 0x301c381877508e6) (w 0x6c3748663011a 0xe5405980f10926 0x16842c6401b908e 0xabc40e4395855e)) (q (w 0xe543b2837708e7 0x26d200dc01b0dd2 0x1d94343876507f6 0x16842c882f70602) (w 0x165400d808d0006 0x24c1cac8930bc6 0x1452249c2af07f7 0x27bc3b244a58a9e))) (q (q (w 0x124e37484930aaa 0x1ba45c784a508d5 0x6e1ca801b0926 0x6c3818b0307f5) (w 0x19ea00dc6e9055e 0xa2c0d14395855e 0x178c16443fb8e06 0x1c0c10982488927)) (q (w 0x10ec3d344a58a9e 0x5c418644cb8eea 0x13442f885f5090a 0x24c19f82290baa) (w 0xfdc1fa87a71116 0x1e0c265852b0b16 0x15643b285550eea 0x18a2049c2af0562))))) (q (q (q (q (w 0xc645a08219075a 0x198c0fc809703fe 0x51438e86410c36 0x24c0a8814b029e) (w 0x6c34286e9011a 0x5c60be8b808127 0xc3630d814f0ed5 0x2f6c06d88a7121d)) (q (w 0x8fc1fe8ac70112 0x5c418c8b410432 0x198c04b800b061a 0x1dd40498bc908aa) (w 0x86600d8685011a 0xa9445d808910f5 0x25c10c817b03f2 0x24c5e484550cc6))) (q (q (w 0x6c342808d0eea 0x19ac11183908113 0x293418485670a56 0x8662aa84630d62) (w 0x8640a781f90c35 0x1e0c044824f020a 0x1dd40498bc90f4a 0x1a143b286e9011a)) (q (w 0x54410c40898036 0x1ba43c1871d1872 0x97410c41058f4a 0x41404486410296) (w 0x1d9404987a51792 0x1a1404687750f06 0xe42044c6e90036 0x14ac3358223061e)))) (q (q (q (w 0x1ac412485670a6e 0x14ac04684ca8127 0x254c3dc84888447 0x2dc44f082e9037a) (w 0x186c01e808d1212 0x2d41f68069029e 0x1904044800b0762 0x1a140a286630296)) (q (w 0xc3615782230036 0x198c18681710631 0x53c0a2871d0c36 0x6c342822302a2) (w 0x88e05a83ec82e3 0xec40b883f30f6e 0xcfc21341718112 0x10ec4df858b11ee))) (q (q (w 0x1e9c0a58401080a 0xfcc1f680b50c82 0x1a143ba878300f6 0x2241d883d50036) (w 0x52c3b5430d811a 0x19042098222861f 0xec40b8830d061e 0x1a1404687750112)) (q (w 0xabc2c7401b8036 0x2361578a628113 0xb1a0b8c2af0495 0xabc2b14223855e) (w 0x936157824c8497 0x28c2163c2af127d 0xabc22c430d855e 0xb8e15882e2861f)))))) (q (q (q (q (q (w 0x1d4219fc2b10ba9 0xac41144391855e 0x615880008453 0x2b421fec2af0965) (w 0xac456a44018562 0x3ae15880ea880b 0x70a213c2b10885 0xabc10a41c38562)) (q (w 0x110e1578972842b 0x176a204c2b10811 0xabc2d244558562 0xf5e15783d688b3) (w 0x712242c2af0fb9 0xabc3f241c5855e 0x12ce1578c628913 0x156a265c2af0a2d))) (q (q (w 0xac42e544d1855e 0x143e15785b08563 0x245228ac2af1299 0xabc0df4517855e) (w 0x14961578852837f 0x249a294c2af13e5 0xabc40a4531855e 0xb5615782d48a67)) (q (w 0x1a12157c2af1149 0x2bec5b5815112be 0xea4368453d8e3a 0x254c1d885e500c2) (w 0x17921d4cb71034a 0x9d4076454180c2 0xb6001802c8ab7 0x2f8a1bec4f706f9)))) (q (q (q (w 0x151c615456392e2 0x160e2aa824c8adf 0x9e21a7c181069d 0xc24142798a9e) (w 0x12341d089528907 0x16362ce846a8743 0x3b22c7ca9b08d5 0xcd42dc459f866e)) (q (w 0x16b6449846a8b4b 0x7022d8cba30de1 0x706030833511fe 0x2f045f4899b1785) (w 0x16f446185248b7b 0xd4411f824f0a2e 0x10d409083cf07a2 0xf1c21982f10552))) (q (q (w 0x7d463583a502d6 0x2b840d681f10a26 0xc110836f0f66 0x27240db8c0909be) (w 0xcd447f80070382 0x137c5ac80dd00c2 0x706030833511fe 0x1a2c32488b317d9)) (q (w 0x21bc23542a98ce6 0xf3e05884e486a3 0xf462a68a4912f6 0x145e1f98c5b10d5) (w 0x118c056809918b5 0x5c0028517136a 0xaa41e88ae103d6 0xcd44bb82f70f66))))) (q (q (q (q (w 0x6244ab80030182 0x11ac015806103ca 0x7042bc854d05e2 0x43c07f810909be) (w 0xaa61e8886e815b 0x1c41f981250d59 0x16e44bb82f7015a 0x153423582a9070a)) (q (w 0xac0f28189000e 0x15e4087810909be 0xcd4030836f0382 0x2924272897a815b) (w 0x2c44bd42a988d6 0xaa423583d190de 0x2b40fa85790a9a 0x42426f81e50312))) (q (q (w 0x704030802b021e 0x65c0c98432815b 0xaa61b78003112e 0x2b40e0833500c2) (w 0x1a22272c1f503e6 0xb2c05882130dba 0xf641ef88390df2 0xf663d585790a9a)) (q (w 0xe6c02a83c110ba 0x144c4288045078e 0x11fc2bf897705ee 0x16e41b781ad09be) (w 0x2b457087b30382 0x7ac0038061066a 0x6dc0e58030808b 0xc44ab87ca836f)))) (q (q (q (w 0x27da018c061036e 0x2340ec43df8242 0x8d4093814105e2 0xf7c0e3857318b6) (w 0x1dc29d813b0182 0x12fc123820d06b2 0x840ee84a30b2e 0xdd400181b70062)) (q (w 0x7042bf85b906de 0x2b419a84df08fe 0x114272800700c2 0xc619b85788043) (w 0x137a022c3350551 0x20643cf40ad8916 0x1e84373871b0e02 0x2d6421c85788183))) (q (q (w 0x163a0a0c54d101a 0x50401086d111fe 0x137c19a87b306e6 0xf7c1ec41b7800e) (w 0x6dc02281930b4a 0xdbc2bf80030736 0x137c19a837305ee 0x2bcc3304045800e)) (q (w 0x1e8437387010d06 0x6de23581938b3a 0x15fc0108045078e 0xcd43d983730282) (w 0x11609d800709be 0xcd41b9814108d5 0x840228ae11126 0x14cc06a4045800e))))))) (q (q (q (q (q (q (w 0xcd43d980448283 0x163c368404589be 0x163a0e0c5510042 0x1b4423f8a69119e) (w 0x7040e3c4df0042 0x1a0c50883c68383 0xcdc2ce81930dce 0x70441482fd05ee)) (q (w 0x1c2bf84df08fe 0x15e4022805f0042 0x2d6426f4045838e 0x71e2ce82c88327) (w 0x43c07f8021036d 0x15e426f854d0212 0x9419a81c111fe 0x152c2354021808a))) (q (q (w 0x159c28c8248808b 0x2b3423541b784b2 0x76612780888383 0x153c11ac88d08d5) (w 0x95c05584a4848f 0x10a426b827c8493 0x91e123879284af 0x91c26085a10885)) (q (w 0x924320847f0a9e 0x1c0c1098a4d01da 0x9262be800c848f 0xaa66108bb317b1) (w 0x7d430d43358c1e 0x26442ff833509ee 0x131a19ac15f0186 0xcd40b084f703ee)))) (q (q (q (w 0x5540f98652878f 0x2ecc34b43d982c2 0xf640f9870f1842 0xcd60b08335078e) (w 0x30c19a89ab1301 0xf1e1028892866b 0x167406189a3066a 0xcd42ce8619066a)) (q (w 0x2b642fb433582be 0x16745d983350c7e 0x19021eccbb312f2 0x141427b86d103ea) (w 0x220c34d44a38c6a 0x5760ae86d10a0a 0x574252c1f50b41 0x13dc2f2415d8946))) (q (q (w 0x17456c84a38d36 0x80454c405d83ea 0x141458881fb1366 0x574583805d0da2) (w 0x11ba02ec33507b2 0x2e140fd89b30402 0x186c0a7868482bb 0x79c0f68b7c87b3)) (q (w 0x1b445c2814f1366 0x1740ae83d909f2 0xf6427c86d1085e 0x17602e8b8502ba) (w 0x80413181fb13d1 0x1fe20a7c05d0bfe 0x2dc55785790306 0x22ec33380a90166))))) (q (q (q (q (w 0x288432b865f0b6e 0x56430c41838bfe 0x27a411d82390306 0x16740fd85050a06) (w 0x53c0fa82cf0da2 0x53e02e85950402 0x53c30d84f30c31 0x10be54886628307)) (q (w 0x1740a7818302b2 0x259c56c800c80bb 0x182a0a7cbf511c6 0x238c5d9800d0166) (w 0x1b44282860f17ea 0x17419a856b029e 0x5663058696829f 0x238c43b896718d9))) (q (q (w 0x24e40ac418397ea 0x21da0acc8e30306 0x2cc34b8bb312ce 0x2fd40a7816302b2) (w 0xcd402e856b11c6 0x1bc40a88670829f 0x1a2c0a8872282b3 0x9bc09280e08307)) (q (w 0x11be26980d481c3 0x1a6a25fc0b10499 0x2c459644c789a2 0x135e164882089a7) (w 0x11aa272cc6f0e85 0xc4c0cf45178aa2 0x23404488df044a 0x1d2c27b8774833f)))) (q (q (q (w 0x1c3c59d80888627 0xb1e14582c68a33 0x149638980ef0de1 0x3522b3c8c315f9) (w 0xcd4235457d9456 0x52c06a89830b2f 0x207c21d869e8b4b 0x16e64f78b1715ba)) (q (w 0x2ecc4f7825b09ad 0x5c40c485d289af 0x2e140fc88be82e3 0x172e0f986d08b7b) (w 0x27ea2e6c0a508d5 0x2e145bb85bd03fe 0x174e2d2814b0b7b 0x7e453f8a690b99))) (q (q (w 0x102c15545cd83e6 0x17341d687bb058a 0x2e444f81ff0a66 0x9d402c889900aa) (w 0x27bc5d9800c80ab 0x208c32842ab8bfe 0x16402a813b16a6 0xcd406a85d30556)) (q (w 0x1562d2815502be 0x19440fc8c5f1561 0x3d456942ab83fe 0x27bc0fc816b122e) (w 0x7fc0aa82ab14ee 0x1b45c940f58b4a 0x2d0446285f680db 0x137c2dc846b032a)))))) (q (q (q (q (q (w 0x1b4142881f0a66 0x29dc0ff81f90276 0x2162036c9ef15ba 0xaae4f7869f0b72) (w 0x2a6403680e301ee 0x35453b81f915ba 0x7fc02a815f066a 0x75a205c5a501ea)) (q (w 0x19840f986d1009a 0x3d42058b8b0b2e 0x2a1a026c05502aa 0xc9207ac13d1106) (w 0xd7c30d81fb0402 0x137c30986190656 0x55653b854f123a 0x75e0fd820116f9))) (q (q (w 0x75c30d830f0c1d 0x3d4023815514ee 0x1342ff80550c1e 0x16f406a815f0b4a) (w 0x352026c14b0b4a 0x29dc5bb40558a52 0x7e40268b850c6e 0x13e40e2414b970a)) (q (w 0x7cc28786d082ab 0x19142a486cd0c82 0x1345c2814b01aa 0x15e02b85fe8297) (w 0x92415280250905 0x3d44f7891b152e 0x52c02b8a770c7a 0x2ecc12440f5809a)))) (q (q (q (w 0xfcc5c6856882bf 0x18d41bd814701ea 0x18f42fe89ef02be 0x3d6026814b00ae) (w 0x3d40a3c98308d5 0x4cc02b863d00ba 0x13606a804d0296 0x15e382854f0961)) (q (w 0x49a07ac1c501a9 0x52e151803307ce 0x26cc0fc81ff030d 0x61e016817482bf) (w 0x3545c0815514d9 0x5560f986d103f2 0x5540bc80fd0295 0x263c0fc81ff02be))) (q (q (w 0x85c1db414b809a 0x1340a580f90012 0xba20a5c1f903fe 0x23c11f87db062e) (w 0x104c15989e1024e 0x4c037807300ee 0x27c05a8c3f01b6 0x4844ac82e880df)) (q (w 0x8843ed823e80e7 0x4c420980ff00e6 0xb401980db024e 0x98c04f806f02f2) (w 0x35429484de80df 0x24c45ae84ca80e7 0x57c0a5806f059e 0x1b440fc81ff009a))))) (q (q (q (q (w 0x2e84498406f83e6 0x2e040398b7501de 0xa7415182bb122e 0x7e4368806f050a) (w 0x247a037c1ff03e6 0x7fc0fc8b3f028a 0x167430e407380de 0x4863ae846a80ef)) (q (w 0x81426c84f91076 0x98c0a281f30da2 0x52e037804d00e6 0x51426c84f90241) (w 0x48402a83ac8243 0x1b4410284d90296 0x156039806f03e6 0x48627c89830591))) (q (q (w 0x1124090885b1075 0x13413180d50526 0x154324867114ca 0x136403981f30da2) (w 0x98c1ff806f040a 0x2e2402ac04d00e6 0x614246406f809a 0x263433b4073834a)) (q (w 0x1172090c0070016 0x288402680b5005a 0x2acc15d414580aa 0x52e51082a504d2) (w 0x3220aac2690fb1 0x2401f83e3137a 0x51422e809102aa 0x1340958131003e)))) (q (q (q (w 0x7e03780551442 0x288400f81ab0631 0x53c23540c980aa 0x104c311854902bf) (w 0x11741f2818581b6 0xa940a280d50192 0x13402a8a21003e 0x3240a580d68193)) (q (w 0x154026801f028a 0x3fc07d845c803f 0x2e7c1f240c99442 0xc6c1f583af08ba) (w 0x514064832301b2 0x134091844d0822 0x7c02a81211442 0x104418d83ee8193))) (q (q (w 0x5c13481848297 0x15402680d50296 0x5745104017828a 0x12b43e385688297) (w 0x1d6a0aec43505a6 0x574174830d061e 0x15240a5805d07b2 0xfcc20881bd0c46)) (q (w 0x35c06c824f04da 0x13406a8145002e 0x32400f80550242 0x7e002845c802f) (w 0x283a064c2ff0071 0x104c525826d030e 0x5160d880de81b3 0x7c0a2802d005d))))))))) (q (q (q (q (q (q (q (q (w 0x104c1368a4b01b2 0x5c04b806f0242 0x5e02a8a21009a 0x5c06a81c50c45) (w 0x2200bc05500ba 0x452017c08302aa 0x15603580e30556 0x260c2eb8a9f1151)) (q (w 0x5bc0ba846b0aa6 0x202c0128133005e 0x202402c8acd10aa 0x7e405b8bd30da2) (w 0xb3c08e88ba80df 0x3645ae846a81b3 0xbc0ba805d13d2 0x1bc4058809004a))) (q (q (w 0x13400b80b710aa 0x79c033414581aa 0xf2c3ce82c50436 0x23c3d488250826) (w 0x5dc4648ad90762 0x9406a806f028a 0x21543fe880b1012 0x1be0268017016e)) (q (w 0x36c06b841109d9 0x2dc40482cf0472 0x134131817d002e 0x552037c06f011f) (w 0x9405b81750106 0x22a2041c80b1012 0x230c2eb8be7064a 0x213c368843f116a)))) (q (q (q (w 0x202c2f382ad1036 0x22da06bc81f050a 0x20c06b80d9023a 0x2024012804710aa) (w 0x2dc16781c9005e 0xd9c1ab402f9016 0x72c0f3806706d2 0xe422881f9039a)) (q (w 0x244416890907e2 0x944318ad90012 0xbc134880b1012 0x215406a806f011e) (w 0x20e0268017016e 0x22d434d83010bad 0x206c36888b900ae 0x309202bc69f022a))) (q (q (w 0x179c02b810b15ee 0x17202bc0e3016e 0xfcc186859b1702 0x10ec4df839b07da) (w 0x11c02b86bd0d3e 0x9b42f9881f01c6 0x354037808f005e 0x202c40480250106)) (q (w 0x5e0268017016e 0xbe39181630c41 0x1b42026c20708d5 0x3d457e40579196) (w 0x1be00b88e280bb 0x3fc3fb89f50259 0x20e4718b4f0066 0x23e1d780fb0865))))) (q (q (q (q (w 0x4b406bc09f18ed 0xcc07f810b9506 0x2d3c4c0808f17c2 0x1b4208ec01711c6) (w 0x516257812d83ee 0x238c23584f70a0a 0x2f84010801717ba 0x153c06a414b802e)) (q (w 0x2f8401087e10296 0xe5a0a5c11d002e 0x2d404b812300d2 0x11340a5800b02ab) (w 0x238c5a78981023a 0x5c0c1411d802e 0x42e019810a8297 0xdd417a894f095d))) (q (q (w 0x1fdc01c801300f2 0xcc01483330896 0x5c4718b4f1302 0x11340aa415d85ba) (w 0x4ac11681ce82ab 0x25c1d78c4702aa 0x2d3c4c0815d17c2 0x55616e801711c6)) (q (w 0x55407f80fb17c1 0x5c5a7811d0296 0x87426386d081ff 0x3446a854f17a6) (w 0x58c0b084df01aa 0x3fc43180170d2e 0x24cc2a784d0823b 0x2dc26f813501aa)))) (q (q (q (w 0x259c3688021002e 0x15ac19a85328297 0x4740a580d509be 0x219208ec0ff002e) (w 0x2fd405b813700a2 0x218c00b811d1026 0x3dc432411d81fe 0x3fc431811d0212)) (q (w 0xddc23540ff802e 0x274c28280d50213 0x2fd45e986d100b2 0x5c08a8813016e) (w 0x204c05b813d01fe 0x4244324115802e 0x87406a89d30a0a 0x2fd45e986d1022a))) (q (q (w 0x42600b8813016e 0x2fd408480510279 0x42600b8813016e 0x16d436882790ff9) (w 0x208c0b0895d0bee 0x4e44ec813d13de 0x45608480d5002e 0x5c05b88db15f1)) (q (w 0x52e46d89d8823b 0x42456e811d0229 0x55656e811c822b 0xb220aec4cd0da1) (w 0x81c41186d10a06 0x4dc1858bd90bae 0x16406a81350786 0x6ac00c405982aa)))))) (q (q (q (q (q (w 0x3cc332401980f2 0xd4c1a68018826f 0x1440198137089e 0x52a00cc0b7023a) (w 0x1962028c109002e 0xd8c235411d81e2 0x9ec0d985f6826f 0x5c34b881f0516)) (q (w 0xf408e8bd30da2 0xf408e8821026a 0x262208eca4f026a 0x47417489ef0a9e) (w 0x3540288bd30da2 0x45402c8019026a 0x132028c10901fe 0x21540c7803905fe))) (q (q (w 0x236c5e986d10a0a 0x5c4f786970d36 0x6409a805901aa 0x14408480ff022a) (w 0x5c4f788e08033 0x5c4c880b7176e 0x128a00cc1090032 0x14634d8505025a)) (q (w 0x1fda02cc4f10f59 0x13dc1c8410993e2 0x219c1ba8108822b 0x6400b8bdd01fe) (w 0x13dc257410985ee 0x104c0e28afc823b 0x35409ac0171302 0x238c17a811d0032)))) (q (q (q (w 0x2604206811d97ba 0xfa20a5c0170032 0x1fd43414155874e 0x3fc4338151108a) (w 0x52c1f4839b17ba 0x42400b801905b2 0x5f63f5846a8297 0x5c00c82d90239)) (q (w 0x5645ce8182823b 0x640a5867310ce 0xfa41cd80ff002e 0x16c2084c109023a) (w 0x14940888285002e 0x645a7867301fe 0x117c3fb411d802e 0x1494433811d086a))) (q (q (w 0x6400b867301fe 0x26040508bdd105a 0x47600c8017169e 0x4440c18c0f1351) (w 0x47417483a7105a 0x52c084840d0142 0x5c4c08b4f10ce 0x11aa084c01901fe)) (q (w 0x154c00e411d89ea 0x7408e84ae803b 0x5c4c0848d17be 0xe9c29a82c4803b) (w 0xe34034801c823b 0x260447182d9070e 0x760848019002e 0x512084c05b0da1))))) (q (q (q (q (w 0xfb20a2c4f50a06 0x514235414b8762 0x2f7c57e854500de 0x1b42037c0170032) (w 0x1e40f78047116a 0x516019809f018e 0x60c40b8c59095d 0x44009800503fa)) (q (w 0x2d3c4c087570fee 0x52a0c2c43511c6 0xdc0c28be1016a 0x5c4c0841305d2) (w 0x7f413380088297 0x104c05a809701b6 0x14ec133883a830f 0x2f840c280350232))) (q (q (w 0x103c2168203030e 0x104c16c88e3169e 0x6160a580171302 0x61e5ee85010281) (w 0x5c5ef814b030a 0x5c0c38bde8297 0xe40488b24830b 0x2d404b882d07da)) (q (w 0xee417b89a0830f 0x63e2a583ed07de 0x20ec088823b18ed 0x11dc0c780cd018e) (w 0x2f843ab87f709f6 0x2d3c0c2840f030e 0x104c5ef82d911c6 0x1bc00b814b1302)))) (q (q (q (w 0x31e07f8019003a 0x7340508b630071 0x42c002813110ae 0x1d5c008801318ee) (w 0x2d3c4c08be10066 0x61a066c2d911c6 0x4420c2c0b5052a 0x51406a418f98ee)) (q (w 0x1e408b810a8357 0x6ac1f783050636 0x2f840668033031e 0x52c0638037030a) (w 0xb644718b4f01fe 0x744c0841317be 0x1be03780170032 0x3542a784690fed))) (q (q (w 0x5c5ee80ff10ce 0x13dc09a40c78032 0x3340fb84ae819b 0x5c1698bdd01aa) (w 0xb4c06382e8819b 0x2c07f8039068e 0xe5a063c06f105a 0x13f407a410b8822)) (q (w 0xe4207acbdd0fee 0x3d457e41358a0a 0x61c09484130806 0x42c01c80c7007a) (w 0x2d40058019002e 0x238c04b806f105a 0x5c5a78019002e 0x15f40ac40c78032))))))) (q (q (q (q (q (q (w 0x1bc07f848d05d2 0x219c0778019002e 0x3fc0c181590516 0x35207ac0170032) (w 0x56407a88710c2e 0x3fc24682e90306 0x3d600b801900de 0xba407a841f08dd)) (q (w 0x123400b80ff02b2 0x2f7207ac01900de 0x1bc2468017061e 0x12bc06a854f0032) (w 0x1702085c019002e 0x52e094811101c6 0x52c04f82030009 0xcc0ac810b03fa))) (q (q (w 0x238c5a780c717c2 0x3fc07a80170032 0x250c0aa410b81aa 0x55626e812c8297) (w 0xe41ab84e1176a 0x8ec11980db0296 0x7243fb80050656 0x45c03c80110026)) (q (w 0x7409481990222 0x219c0ac83d5179e 0x1bc2468bdd01fe 0x2d3c0638be10066) (w 0x3d400b801911c6 0x6a406f410b8216 0x35c08540df8022 0x35e00c8017169e)))) (q (q (q (w 0x1401c81cd164d 0x45c03c80110026 0x27c05080d7186e 0x2f8401980f50216) (w 0xf545e78b4f11c6 0x7400c80ff002e 0x45c4a44013818e 0x238c5a78c370262)) (q (w 0x33409a86d081af 0x6f41698bdd11c6 0x104c57e82d90822 0x6f416982e9002e) (w 0x1044037801d01ae 0x2f8401982d901fe 0x4c4718b4f018e 0x60a06bc0170032))) (q (q (w 0x1fda07ac4351186 0x3d41ab84e114e6 0x238c5a7803302b2 0x1b4454e87f681eb) (w 0x2f840ac804700a6 0x5c00c88e3018e 0x13840aa84ee80a7 0x6643fb83570656)) (q (w 0x2d3c019886705d2 0x42e00b8bdd11c6 0xd5a088c4e10b55 0x238c5a780330332) (w 0x33407a86d0822f 0x42c0888117037a 0x2f7406981c90306 0xa1402982e100f2))))) (q (q (q (q (w 0xe457e803301ae 0x56443382d917c2 0x10442098b4f11c6 0x5c0638013081a) (w 0x124400e801901fe 0x5c00c898100de 0x49a00cc7050027 0x241a00ec09f053e)) (q (w 0x240c5f080fd0372 0x4c0c0803b0542 0x5c4718b4f1302 0x4c00e89068077) (w 0x1be2c387f680a7 0x104c57e82030a7a 0x260401d80050032 0x4c0c1828511c6))) (q (q (w 0x6bc57e4079802e 0x80c29e801900de 0x5c471803b000a 0x60c177850d0026) (w 0xf12037c0170032 0x260417c850d0142 0x10d42b3409f969e 0x4416c83c501c2)) (q (w 0x2f7a063c8e31302 0xc5417f80df028a 0x31c050803901aa 0xa1403c806f0306) (w 0xc01d800500a6 0x3f400e88e30032 0xb640098981169e 0x10ec43340cd802e)))) (q (q (q (w 0x14f400c80831186 0x1322041c013002e 0x540418afd04de 0x2840538039019a) (w 0x1e4037809f018e 0x238c02982850306 0x14001801905b2 0x26045a780fd003a)) (q (w 0x1601d8013002e 0x1fdc27f81410031 0x4c00281bb0da2 0x6a461f4005802e) (w 0x3e400e80090022 0x2604009800517c2 0xec00b88e3169e 0x2410b809a800b))) (q (q (w 0x25c1cb80110072 0x1a41f180f9016a 0x14019803d17c2 0x2d3c47182d90076) (w 0x1600980171302 0x204c05b85630271 0x460098005002e 0x15ac4c8816113b1)) (q (w 0x4c002801112be 0x2c0c2354005802e 0x232412d80511066 0x1b409b401195ba) (w 0x20cc0358adb078e 0x2b7405b89ef1042 0x27bc07b80548027 0x29426b401595ba)))))) (q (q (q (q (q (w 0x7cc00a869b14d2 0x27bc0b788211066 0x142009c01315ba 0x27bc00983c717b2) (w 0x15434d401395ba 0x4c09c889901ee 0x207a009c9ef15ba 0x2764410800513b6)) (q (w 0x444f78add0026 0x1bdc08f86da8023 0x4e405985a8802b 0x3cc07885f6802f) (w 0x56c3308017802e 0x1c6c3fb89a312d6 0x7cc10285ac8033 0x6400288110077))) (q (q (w 0xf6002881102be 0x14642480750bed 0x20444e3891b1151 0xfcc01d81d1032a) (w 0x14438086e7007a 0x5c330843d0a56 0x5e01e823d0ee6 0x2d1c47a80210bed)) (q (w 0x11c4295837b0ea6 0x5e00b8619007a 0xfe43cf826d1631 0x2b3454d848d0ec6) (w 0x8ec498403b87e6 0x14616785731236 0x9601280910bed 0x9b416781c900a1)))) (q (q (q (w 0x2824012880a80a7 0x1e7c1fc87631012 0x5e00b83f300a6 0x2b0401b892d1261) (w 0x20444e3841304da 0x96373854f0bd6 0x7d4368403788d6 0x15654d85e300a7)) (q (w 0x104c5258881091a 0x1e7a034c02508d6 0x154035c0690722 0x2b3402985a080ab) (w 0x1ac02a848d00db 0x29a4268875280ab 0x11fc01281f50da2 0x130446f875280d7))) (q (q (w 0x1ac23f803d0f36 0x57202ac05507e6 0x1543c8802503ea 0x1ac446839080d7) (w 0x1a43cf80550f22 0x14ac26f8b4680ab 0x14a034c055007a 0x94034846b0076)) (q (w 0x9411a87908077 0x2d40b7403b8076 0x1e845df87ee80d3 0x224c2d0807300b6) (w 0x1ae01d803d0f36 0xfcc30c889b0f41 0x5c341848d040a 0x14a01dc03b0ee6))))) (q (q (q (q (w 0x1dcc035803b159a 0xde02a803709be 0x1dcc01e866b0f41 0x116c28485848077) (w 0x1c1438040558592 0x1e6c3d0805500d7 0x15cc5a38b190a5a 0xfcc1fc879f04da)) (q (w 0x5c341803d0076 0x1dcc01b8763004a 0x162c22c81c280ab 0x1e7c13685730a5a) (w 0xfcc1fa83f907ee 0x1dfc01d87a1168e 0xdc3b18025007a 0x1543c880170d06))) (q (q (w 0x1e7c4c7866080ab 0x1f44df83f901ce 0x1a0c37380b1168e 0x1dcc02a839f002e) (w 0x2e6a037c0370ec6 0xe7c0378701168e 0xdc3b1877300aa 0xb8a02ac0170d06)) (q (w 0x170c2e7829109d2 0x89c2c4406f84c2 0xfd41fb806f044a 0x9343e4852b0336) (w 0x1dfc35182131542 0x1e8406182c3007a 0x1a0c37380b10e02 0x9401b8763002e)))) (q (q (q (w 0x1b9c597870080df 0xdc3b180170d06 0x26d4184847080eb 0x1e6222840508aa) (w 0xfe43cf81e700a1 0x6344da86d107e6 0x1d8c0588025001e 0x5c34186e7006e)) (q (w 0xa4414685be80a3 0x1e402880011456 0x1d4127824d0336 0x1c0410987a100de) (w 0x9401e877f0d46 0x1b9c01b87630162 0x1542bf80170d06 0x178a000c05509be))) (q (q (w 0x11ac252848d03ea 0x1b9c26f854f002f 0x961f980011232 0x11c41c181f30c31) (w 0x7d4012879b007a 0x246201bc03b004b 0x401b83f3002e 0xca44138752802f)) (q (w 0x116c325837506f2 0x7440ca86830f36 0x1c1438087a1168e 0x5c2a785eb1022) (w 0x1b9c01e80250ee6 0xdd44a58b46802f 0x123c1f9852b08e2 0x9601e8739091a)))))))) (q (q (q (q (q (q (w 0x1b4401285eb0b1d 0x20442354025802e 0x169c54d4025804a 0x5c36880251126) (w 0x5c36881c1004b 0x1aa01bc6e718f6 0xee373854f032a 0x1e6c1bc8b470ac9)) (q (w 0x943a9803d0076 0x3cc2414037806e 0xdc235403b819e 0x5c3688025159a) (w 0x17b4275846a804b 0xd041df81a1067e 0x14ac42085370622 0x101c12e80c514c2))) (q (q (w 0x5c368803d0efe 0x18fc012879f138e 0x4e201bc6e70002 0x1d8c34189ef168a) (w 0xdc05480af0156 0x431f86e70cc2 0x9416b879e806f 0x601e80010c7e)) (q (w 0xdc00084490f41 0x401e84888003 0x1c4c455877a806f 0x7ac36840518cb6) (w 0x1ae0da86d080ab 0x1b42037ca1f1631 0xa1c51c407593ae 0x20e243809280f3)))) (q (q (q (w 0x1d62048ca790c9d 0x24e3bc879f08ce 0x26e438830d0d15 0xf6a04fc66d08d5) (w 0x1f437d40a5836e 0x2ae335868a814f 0x292057c1f10da1 0x29436040b38162)) (q (w 0x13cc3cf40c38e22 0x26fa062cbc907f2 0xe7c07787890562 0x156c31383f907ee) (w 0x3141e88940818f 0x33e3b38796819b 0x1b7a069c4fb0dcd 0x1b7a06bc6e708ce))) (q (q (w 0x2400f40918122 0x37e5cb8606803f 0x862070ca4908d5 0x13cc3d040f184b2) (w 0x2a3437440f38f4e 0x3b207ac6db0c9e 0xfe423140f788f2 0x42e243878881ff)) (q (w 0x2c8a088c479004d 0x10ec60941178412 0x10ec2ae41278e12 0x21843768b670516) (w 0x11ac1048117024e 0x11aa02ec13300ba 0x1eb202ec05d16be 0x3bc39086ed0b26))))) (q (q (q (q (w 0x49e1788222822f 0x1fdc02e84fd0181 0x17602e84fd0266 0xdaa094c8190ef5) (w 0x11c419483751616 0x1462098c39f0852 0x1be4052405d80ba 0x171407680b10e0e)) (q (w 0x1742ca86f10da6 0x1ac2052c47f055e 0x95a09ac37507e6 0x3bc376879f0426) (w 0xfe40984137873e 0x29425380ed026e 0x19aa052c2af00ba 0x5a446c41318df2))) (q (q (w 0x1e7c07f86e6826f 0x4c6098870881ff 0x192a09ccc450e11 0xe6c4a980b5163a) (w 0x24d419883290852 0x27f424687f3104e 0x123409c848d07e6 0x3c437740b580ba)) (q (w 0x222c078c78d0596 0xdac194864b12fe 0x3c43d6413981de 0x25fc24c83d681e3) (w 0x20e4335414581de 0x3c414581451032 0x3fe09c82f701fe 0x3fc3918b1f0e41)))) (q (q (q (w 0x17405a813101da 0x116c078405d814a 0x3c423e872081e3 0x2d4076805d06ea) (w 0x1a44a9405d814a 0xca453484290736 0x1fcc4138065126a 0x196180848d0266)) (q (w 0x1a6246849513a1 0x1c4c3bc81290dbd 0x1da02ec05d0df6 0x238c3f3801903ee) (w 0x66099805d000a 0x1e8c37b830f0e05 0x1e9427b82c880bb 0x30e412340778f46))) (q (q (w 0x454052c0190dd2 0x1d6a03bc01900ee 0x3bc03b86db0b26 0x11aa02ec01900ba) (w 0x643d1805d0626 0xfcc24686f880bb 0xfcc229861e80ef 0x3c624680ec816b)) (q (w 0x22207fc3f307f2 0x1e8c164811595c6 0x14840ab80c68253 0x1e8c076839f1612) (w 0x452063c6ed0426 0x31bc0764117822e 0x168c0ce8383091a 0x36a098c08904b2)))))) (q (q (q (q (w 0x2a41ac864f0142 0xe7c03e82cd135a 0x67403980ed1072 0x3bc127825904be) (w 0x4c402d8089159e 0x13e43688115022e 0x17602e80a50252 0x1743bc85af0dbd)) (q (w 0x13cc38d405d82a2 0x1bc4050c2c900fb 0x6402e85fb0e3a 0x16845b8846a80bb) (w 0x67c28840a58032 0x25fc2c540db86f2 0x45e417811586f2 0xde408b85950495))) (q (q (w 0x640528473105e 0x126c00180ba814b 0x45e02d81a500e6 0x2dc405a85490b31) (w 0x4d403240b587e6 0x203409980b5022e 0x2da45af87e7091a 0x1152032c0a50032)) (q (w 0x6407040b58b7e 0x2a41d4412980ca 0x1e9424683f30106 0x2f2408240838dd2) (w 0x6461c808301da 0x17603280a500ba 0xb22041c6930f3d 0x20c044825912f6)))) (q (q (q (w 0x4a4032801900ba 0x174460844280bb 0x28202ec01900ca 0x174378871d10c2) (w 0x1960a8805d8032 0x1c742a385310e35 0x1401380650e42 0x36a00cc01900ba)) (q (w 0x13dc221405d89ee 0x17603c805c80cb 0xaba03cc2f10729 0x20045a440838b42) (w 0x2d0c450866d04b2 0x107c23540a1855e 0x28605085fb014b 0x12340ce825900d1))) (q (q (w 0x12ec38440db8a86 0xd0c27380b4820b 0x1eb205ac5650a7e 0x1c22094c70713b6) (w 0x165403b8ae309b6 0x4c609480a1055e 0x96409ac9db0ddd 0x1bba09cc1290262)) (q (w 0x4e41fc82c70166 0x4a409880db01da 0x284157859508fe 0x13cc04385e48167) (w 0x36e2798390810f 0x23ea059c1510165 0x84034880518d2 0x34c5fb0e42))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581162),(2,1761313),(4,98967590600851),(6,80274013634576),(8,118208171581585),(9,7932969248688442679441),(10,65591826610408950914990112),(11,12953444458),(12,9150625511933514039327),(13,1080944732324888602),(14,6899897521421925163148),(15,6641602578040927420449),(16,14698537099),(18,16711688298),(19,14362001441),(22,869281600038428811),(23,105562780958753),(24,14362239086),(26,936862535705043083),(27,2031722),(28,116561924391106),(29,58337312380964552228143243),(30,868385),(32,64878769872943),(33,66498447197157976588845200),(34,7718420583),(36,481917598876033041),(38,126456320344119),(40,981890282352754776),(41,16174817326),(42,16174653486),(43,837760799686606894),(44,1116994970223296625),(46,297139765346386990395373666336),(50,64878769987649),(52,41210753665565929974534038266412163136),(53,102815948431406),(54,13826007151),(55,616566985868119766604704079904),(56,1121528813870317743),(57,1040449725315358862),(58,1121523314097201198),(59,9150625505885796638778),(60,58035302232925687024902176),(62,105560700477504),(63,9150517408498885935224),(65,136355549659251),(67,8855423557507694321771),(68,4362534944),(69,118761685672083),(70,4362567712),(71,8117553798961654112403),(72,65892213116161468580413471),(73,9150566958536456036439),(76,14563532854),(77,927828392778031134),(79,13825392694),(80,9150512907648775381023),(81,66498779238556251163148428),(82,113262583529536),(83,65893319875755051472863254),(85,711618774809444382),(86,15436832878),(87,16174620718),(89,74961924076662453399199775),(90,170158963913381623215692434639514151174176),(94,9150449838553838125086),(96,1116998273187266592),(97,41210489964522357731604262963634429974),(98,9150666042125700505687),(99,337596333789352299861293688515151094308895),(100,8523364152535621886146),(101,977397681265098894),(102,614090803078469767427206799447),(103,136354877866095),(104,1121528813870358736),(105,7449927734),(106,442401),(107,981847946524483638),(108,477900471950672218183424983184),(109,66528171925611),(110,16108011638),(111,648587073402265654),(112,131953878548538),(116,9150566931048664883227),(117,14351832620417824284678),(118,14362820694),(120,1040450275071443030),(121,16107143279),(122,8855364982674119114784),(123,117660227321911),(127,1040445325859299417),(128,86322065391674),(130,56219515255634079263686714),(132,113809185431598),(133,136347361517656),(136,117655126597665),(137,4685796232327512740683547532599351),(138,74961444137017229189578783),(139,571994192540046989974786261137),(140,9187564032779678744770),(141,1121515618656944322),(142,9187514494833447551090),(143,8006603065755599036448),(144,107212988088353),(145,995415927595483293),(146,1121515617918664857),(147,7084387479601428234272),(150,16174424110),(154,35738087768096),(155,69823804979453883915059338),(160,7718420513),(161,981898531509231775),(163,136346824269854),(164,35737819144217),(166,563014831788744783),(167,9664585761),(169,481935193209561105),(175,9664643105),(179,4612167953620597694493),(180,106663836270730),(181,98967590625448),(182,62569069307998211073687698),(183,15234908298),(184,574474001627531454080950394902),(185,14315123789751604543522),(186,106663970488458),(187,106664238923914),(188,106664775794826),(190,16644882542),(191,74958714018891022446747679),(200,14905428604010761609222),(201,15436832887),(202,132499137585207),(203,8855432564711244300430),(206,14563565622),(209,292766964819157017),(211,74962256293718162583183475),(214,1085484072456282306),(222,121510599155912),(223,16644751470),(227,95665431339067),(232,6457076563563996700704),(234,4612167939325604323375),(236,12415672352),(237,4058495388490882342926),(259,126456320417847),(260,1117025211222253623),(264,562982392705753130),(266,7919722575),(269,571996912696964135681015406706),(271,116010557792371),(276,2535598340524258100406781188079688),(283,132498533605431),(288,37783322480813119646203930),(289,1121528813870080169),(294,531454995955236886),(297,123617129618052973334986786),(309,4612167953620597694495),(313,119857371283510),(315,37783212007540648862769202),(318,32438948806682),(324,292766415130460189),(339,810742502201942131),(340,113811198828701),(343,16643940462),(344,1747451637243011144),(345,66196068195332123476000915),(346,35738154696735),(347,927837738828169297),(348,8043708243432174190624),(350,927820694249979936),(351,1080969474289352734),(352,8117553794013985955987),(355,4612230989720387518496),(356,7919747131),(360,37783396384886303666470943),(362,7600932343567262760975),(367,8892285520462017511618),(374,1121498023584948377),(376,105565599793213),(377,50582836731921),(378,1085484072456175761),(381,107215269789729),(385,1040455773099507878),(387,8486466158589753508040),(398,1080983221607956624),(399,8043618153843279872031),(400,684615317443764256),(402,9187564043223227007144),(403,810744151738220686),(406,517963990832963654),(411,7718420567),(412,119860459298954),(413,571993890308614609263431770214),(415,1824012830304206920),(418,113813212414094),(420,127008761045161),(423,8117508746471296704656),(424,131951999500318),(426,132506722107533),(428,954878033860771985),(429,562999986502238225),(430,495439944778072134),(432,1117010361439404064),(438,132503232209071),(446,62129655373841),(452,132505044328590),(453,134702188085363),(456,8121114734),(457,9187564043225642999922),(458,544971293066715168),(464,69823509831548701609443443),(465,118210050646062),(470,136905640812658),(473,981902380739747955),(474,75264524642107217510154355),(477,981902380672106611),(478,75264524642104469267742834),(487,35667554821614120716255263),(488,1080950779437309975),(491,37782990556528776617132063),(493,531473140380483606),(494,8523364149784896331926),(495,66196695470210570413162650),(496,120407060602934),(509,594267438519785069531676008473),(510,544983387358937113),(512,1824026575273435208),(513,1040449725315375251),(516,297135835857889432578000748568),(523,36225114144769767848094665902962204719),(524,1080966172600033338),(526,936862535235526815),(527,113262583472192),(529,517964540790104138),(530,3651259630811455218102576257654844),(531,1837523629790265373),(532,409872651033993247),(533,75264192533101615365374007),(535,131951865225244),(536,981863888972939280),(540,75264155635160452699799694),(547,869290945953611806),(552,14832844956),(555,977342148209467424),(557,562999986569347103),(560,562999986703556637),(561,396364600662482975),(562,4058639521273291726862),(563,517972787127312463),(565,966766),(566,132504103600144),(568,5906235424),(569,16107815030),(573,222109000056931),(575,1859699),(576,1099002567986659442),(578,15436726390),(581,15435980910),(582,127008090284239),(583,9187518998432672481474),(585,131956831338555),(587,9187564043225576104130),(595,1085494518219399283),(599,1080969474289303585),(601,7084387477406431584312),(602,873801143792525458),(604,132506654998729),(606,1121523315976626377),(607,4353823444802960932895),(608,72544072590571531473723507),(610,136905372663977),(613,7919722543),(615,15436726383),(617,4464630029828477083679),(621,4612231018861204013112),(623,1794162),(626,1116999915810717728),(645,535990485312413728),(650,126451756916790),(651,15436791918),(653,7564011833272860573841),(654,8523359635189078581294),(655,4353954082180255375410),(657,16443531378),(659,134705409843314),(661,6174736416),(664,7919771755),(665,7718420535),(666,136905641074802),(668,545000433883349080),(672,8855369496720516964464),(680,15436791927),(683,117572463712091412198244406),(687,9187564043225576104141),(688,126458467901530),(690,6174670880),(693,105563317084184),(694,1117019164310954048),(695,66528238821432),(698,9187523502581048737944),(700,1753174),(701,62264992867892623007203359),(704,14631256179),(705,391843407506751510),(709,50582903848991),(710,11677909099),(711,15436005423),(712,8043712770123626700938),(718,11677851755),(719,117660227362926),(720,16107815023),(727,66524816007200),(729,508966136822898735),(730,83567246057496),(731,1121530463808970936),(733,1044962120163614886),(738,1085494518957662415),(739,126457662595150),(740,127008761258150),(741,12953198638),(744,86871217618974),(748,9187564043226314039467),(750,486447590205251631),(751,1121523315305160857),(753,16108011631),(756,914281307998478367),(757,15436013674),(763,9799024746),(765,1116998268691046464),(768,5829819714365620576286),(769,62127709175822),(786,1085469776858456122),(787,1117012560395837527),(789,14831779872),(793,35737886261279),(805,414381198463688735),(806,15570853990),(810,48383813476369),(821,68725584363552),(822,13825335350),(838,1121523315976560841),(840,481918149437308975),(843,105562915291200),(844,517964540790104090),(845,113259496685646),(846,98967590600828),(848,1121528813870399686),(852,1121523865262686420),(856,48383880593439),(857,995415378779332723),(859,75264635128894884081246356),(860,111611974123661),(861,6936818043812565958807),(865,1121523313761656947),(866,981897978933854239),(867,136904768463029),(868,563016481593057340),(871,86869405491230),(872,1425454),(885,9187564043225643262066),(895,126456320417850),(898,1532018),(920,864790096045736000),(926,136904701403248),(927,981898531509198990),(944,9187564043224099496110),(952,15436054647),(970,716152614832693302),(977,16643973235),(980,972895727683526770),(989,1121515067424546930),(991,837765749099683982),(994,48383880863775),(996,66526628208672),(1001,563016481592795165),(1007,66497856869814173953056908),(1009,117657945956491),(1011,16644751479),(1012,15436030071),(1013,16644882551),(1014,113808983597131),(1015,68725584298016),(1020,113812742332555),(1026,8523382168583599734931),(1027,981890277789138976),(1029,118208171557017),(1031,113811198828698),(1036,4612230989720387510304),(1039,9799024764),(1040,102264380407866),(1043,1040449725382910154),(1045,113810125045905),(1047,136353267245134),(1048,117660630048832),(1049,9799024694),(1051,14362312823),(1057,96217939001483),(1058,119857371389982),(1061,1121523315976298665),(1062,1121528813870399654),(1063,102815008776282),(1066,14430003350),(1070,932341340804694166),(1079,131951999442974),(1082,864793938631483456),(1086,121510666264714),(1090,65894058092325958830260255),(1092,14026506272),(1093,68725584248858),(1096,8855414550312466382990),(1097,16107552879),(1098,87421711769654),(1103,106115355795602),(1104,113262180819002),(1109,68725382848541),(1111,873794544776364170),(1112,113812541137055),(1113,1116979576859156510),(1118,1116998267818156087),(1120,131956025974874),(1123,391858252256043039),(1124,118210050646163),(1126,1116976274834137143),(1131,8043645175991202480160),(1132,1040455773166624934),(1135,62128313196576),(1137,105563720646689),(1138,1116998271307816990),(1141,119861129699418),(1147,282280555275775397087943393298),(1148,986394982230515867),(1149,136352327991353),(1150,14563377184),(1151,1040449725315760270),(1155,6936818043812565958802),(1157,119855089573963),(1158,131954281717904),(1163,837768498281513018),(1165,136903694753961),(1168,1116994969887686710),(1170,1121528813870252205),(1175,1116978473857392668),(1176,98967590600810),(1186,36574359866792833389576223),(1187,563012083009732682),(1192,99516406693921),(1193,1040449725517127830),(1194,4353683833214512390166),(1195,96218677321870),(1196,114363102093451),(1198,7084337941660231131169),(1200,98967590600758),(1201,544971292731105312),(1203,96217939026059),(1204,1080983771161509969),(1210,102815008776246),(1211,932356186829086859),(1212,113811198828682),(1213,16107036726),(1214,968361341596344374),(1216,105563720712225),(1217,136347428249630),(1221,869298643206905910),(1223,1121502422637977753),(1225,75264524642109967228846280),(1226,1121530463808970968),(1228,8855419053358713798687),(1231,127008760971335),(1234,131955220938833),(1235,14631010397),(1240,1121528814205984976),(1242,531473140380385302),(1243,50583440990240),(1244,5755794011002688102429),(1247,50583642456090),(1250,132506722107596),(1253,986375739837407374),(1256,1044962122311327951),(1257,927847086824210465),(1261,68723839295520),(1265,1085473625149341750),(1267,864793393639981086),(1269,131955220422710),(1271,118208171581587),(1279,62128581632032),(1280,66498742345067553988214924),(1284,972895731106177177),(1288,950307354829053983),(1290,118761684885575),(1299,7600554004360494235662),(1301,517946946456313882),(1311,119302380855327),(1314,563012083009781839),(1315,927828388281180175),(1316,131953878491194),(1318,391843957598208031),(1323,563013731270271036),(1325,119311374590104),(1332,1040455773166624942),(1338,4612203982418153283610),(1339,136902151151773),(1341,563012083009576977),(1349,563012083009675324),(1351,563012083009462301),(1356,927840490828922958),(1357,15435948079),(1361,3948017612972643278879),(1363,495428397758234638),(1376,1121523315305357481),(1379,65894279435247594815783057),(1380,1080966725443477616),(1382,13825335343),(1383,13893132430),(1388,87421711753363),(1393,1116998273186873401),(1394,927844338112880718),(1395,562985691509096480),(1396,1085495067505451175),(1405,1080949679992610849),(1407,1121524407836917814),(1420,1121528813870317752),(1425,981886976972283931),(1431,4243142982560129671199),(1432,85771571175457),(1435,6973711525362110013470),(1436,1080977168656080974),(1440,1080962878159519856),(1441,136353267253359),(1444,13825441903),(1447,105563720744993),(1448,111608819572762),(1452,15436013683),(1455,136354072551514),(1459,16644014199),(1460,136351925067834),(1464,136355548946544),(1466,981883686357368922),(1471,136349911810141),(1482,136905372786883),(1483,68727060914193),(1484,563012081935835168),(1495,66499000698579723998519450),(1497,113810125070475),(1501,15436054639),(1504,126456320352314),(1505,126454307086364),(1506,126458467835994),(1507,981863891188031569),(1509,1117012562409136157),(1511,14497112150),(1512,864793393237540897),(1516,932341340804628618),(1518,927847086958428193),(1520,864777999672754209),(1524,126456723005504),(1525,126453636218991),(1527,126454441304094),(1530,105563586428961),(1533,14497276099),(1537,1121528813870399662),(1540,1035941726299480203),(1541,1080983771161788430),(1549,7600621570450270896160),(1553,711647914283884559),(1555,594281647309348241084620341390),(1558,614084151772451754113384202270),(1560,65891770394284454406512656),(1564,1117024661869035577),(1570,119305400967200),(1573,8080606254972510920768),(1575,1080990367291924544),(1577,1080977173152145472),(1578,1080966170586767418),(1583,136902151200949),(1587,1035941725494132895),(1593,1859771),(1594,7711585785862536986769),(1595,105565801365684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577883 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f241478253084d 0x118c35883091456 0x3961fc80e5165e 0xa1429584350255) (w 0x194c04b80fb07f2 0x25e34a871501ca 0x396297821304ed 0xb7c21982f71421)) (q (w 0x3ee177832f089a 0x1b54390809711f5 0x3b439180e5149a 0x84c157869700d2) (w 0x284010847f0daa 0x1c6c39086f10032 0x7dc0e340698166 0x1bc4099806911c6))) (q (q (w 0x1a605985fb0e36 0x1c6c03480db0e39 0x6426f80b30e42 0x30e412c80588033) (w 0x1a628a86e680b3 0x5ca04bc0d30dc9 0x28607780eb0eda 0x11aa059c819012d)) (q (w 0x6b44ac40d3989e 0x39600c817c81b7 0x3ae07280191781 0x4a600c8bbb01c9) (w 0x39400c80b3019d 0x192a059c0eb0252 0x3ae21d845b0fda 0x15b43788be90591)))) (q (q (q (w 0x544059c0190166 0x4ae09688e28253 0x1c640728c4f0a06 0x4cc00c80b30252) (w 0x1d6c32a86208033 0x3964d389b68167 0x12ca094c4c50779 0x4c61d68571049e)) (q (w 0x4c463b8a0101c9 0x2714177835501a2 0x34609483f3096e 0x3961d682670ae1) (w 0x9bc2db85231325 0x34420980e5064a 0x12e409483f30166 0x2ce00c84b7124a))) (q (q (w 0x28fc00c81d91631 0x2ce2c080b306ea 0xeb4068c1d90ae1 0x12dc4928203064a) (w 0x4c605980190b02 0x4c417a853501a1 0x12dc5ca85810166 0xa9c23540b38032)) (q (w 0x4c6299819c81a3 0x1b4a09cc2b10a55 0x315437b41458a66 0x54647580648297) (w 0xde43d3824108d5 0x3bc120415581de 0x52c0aa846b0eb6 0xd720a5c9eb12d2))))) (q (q (q (q (w 0xfcc485831f142a 0x1920aac45b0d62 0x1d6c22d8155106e 0x5560a5845b0f4e) (w 0xa2c0d1850b0811 0x159422284410f8a 0x1564032877309c6 0x1bec3ba876d0032)) (q (w 0x1dd40a886df07aa 0x52c0aa874b0ef6 0x1bfc23540658166 0x52e2b0846a8167) (w 0x17ac2e3826b0ee1 0x1940a580b30592 0x67403786ee80cb 0x1be0a280190a66))) (q (q (w 0x21545fd84130175 0x1bc05641458016 0x174374406f80ca 0x156436d86d30d1e) (w 0x14cc00c849100de 0x192037c065015a 0x2dd2032c06f09be 0x1be301832b03ce)) (q (w 0x1bc0258c311845 0x5c09989a51332 0x29ec4cc401783e6 0x12e4d28431004a) (w 0x7e449884171681 0x1b440278c0b0096 0x2b040ca87bb002e 0x84414880a0802f)))) (q (q (q (w 0x62c605827d0d22 0x76c0b28245031a 0x12e0ca804f0366 0xadc238866b12d1) (w 0x12c368847111be 0x5c1f98195004a 0x14ac59c8228802f 0x116c21d837f0702)) (q (w 0x1d2c3a6875b0eaa 0x5e0ca8559002e 0x1eec56081f9122d 0x1bdc1798609188a) (w 0x12e38486fb0876 0x5e025801708d5 0x1524417811516e1 0x5e23580170412))) (q (q (w 0xdd44f583f30251 0x1b7c37782730cd6 0x10ec5b3404b8266 0x12c0008aa300df) (w 0x5c36986db0dbe 0x14cc00b86d30592 0x27ac1bd846c802f 0x7cc2bd404b8db6)) (q (w 0x1b440278a268143 0x1b7c36d804b0142 0xe940644017802e 0x5a027c3ed07de) (w 0x2484050c53309be 0x12ac5228afe8193 0x124437386a90dde 0x1b6c36c804f05de)))))) (q (q (q (q (q (w 0x456224858a809f 0xb040a5c34b025d 0xb44198081011e 0x193c1f0898b0246) (w 0x11fc37784bd022a 0x2b0402586d90266 0x67400b804f033a 0x137c2cf80a10192)) (q (w 0x5bc09b4017802e 0x12e5678438805b 0x13e136898b059d 0x14cc0ce848d0b3d) (w 0x1bc2954081802e 0xb24037c48d07e6 0x5c0df84df0dbe 0x137a047c6d30102))) (q (q (w 0xf5c37740a18102 0x28436f80ed0da6 0x155c1c081388193 0x157c16486e90d62) (w 0x137c24783f30dbe 0x156406483d5091a 0x1b6437086d3011e 0x23e04080170922)) (q (w 0x6fc235806f16bd 0x23a037c0170142 0x100423d408f81ee 0x1dd43bd8381128e) (w 0x1ec01640c98eda 0x1e343d3838111ee 0x32433584370852 0x209c1948029004a)))) (q (q (q (w 0x1244238852b06ea 0xfcc1ea80a10102 0xd142af833d091a 0x4cc0378145091e) (w 0xa600b808f0602 0xa437d866b0e11 0x284047848d07e6 0x7d42ce4017802e)) (q (w 0x5c373897b0053 0xd0419f819080df 0x14ac1ce8309001e 0xf6c08589b508e2) (w 0x3c0fa80c4801f 0x165400084ff0b3a 0x29341e7819b01da 0x2c400b85950922))) (q (q (w 0x1be037821301da 0x137a03dc189079d 0x7d4524406f80de 0x1bc00b87010b3a) (w 0x201442a802c80df 0x41438340818042 0x204054824d0426 0x23644e881890956)) (q (w 0x2641f9859508fe 0x137c00b806f091a 0x1bc036801680df 0xf3c0cd800e80df) (w 0x3e10980b112aa 0x1e92040c4190ded 0x31a047c77509a6 0x13e4007862707f2))))) (q (q (q (q (w 0x3b44bd808f09e6 0x16c18e400f8b2a 0x16e24688ff104e 0x1244007847f034d) (w 0x5c524806f002e 0x3cc062866a801f 0x5c03780ed1182 0x6e00d8540811f)) (q (w 0x45c07784f31122 0xc0444988c10002 0x5c099808f091a 0x5c524800f00de) (w 0x1be2ce8000801f 0x3e00b800f03ea 0x1b2047c3610dbd 0x92007c017001e))) (q (q (w 0x840078017010e 0x1b62c080170b42 0x21e23f81f51805 0x1b204ccb95092d) (w 0x5a036c00f010e 0x6c07540879126 0x2304077802509e6 0x21c0798a4909be)) (q (w 0x168400b806d001e 0x1674012401b802e 0x3c00d801703ea 0x5e0028110801f) (w 0x254400f401b81aa 0x7e0f681f303ce 0x6c012c59d0079 0x3c099801f001e)))) (q (q (q (w 0x6e2f1848a801f 0x1b600785e30159 0x19aa043c00f0925 0x9cc1c0837f0452) (w 0x4cc377843b09c6 0x1b7c37486e10002 0x1fa4372854b00da 0x178c026800f010e)) (q (w 0x1428b406d801e 0x1b600785e300da 0x13200fc133003d 0x1143724087801e) (w 0x7d40364045812e 0x21e2ce8086812f 0x167400780ad1645 0x12430340a1810e))) (q (q (w 0x2d441b740498da2 0x2a9c0238a47071a 0x64c36f86ef0092 0x6cc04380a108d6) (w 0x404b86d10b3a 0x11e036800f0266 0x3c0238bc10165 0x11e267804c801f)) (q (w 0x203c633802b12f1 0xfc405c802c8057 0x29a410d83c10ff2 0x19f2016c48d0602) (w 0x12341f9800f0156 0x12419d802c8093 0x123c24682ef09be 0x154c2aa854f01da))))))) (q (q (q (q (q (q (w 0x12600782071306 0x21ba036c97900dd 0x12423580010052 0x84036806f801e) (w 0x2222043c04908d6 0x2ecc4218959134e 0x11ac000806d0b3a 0x12603780870092)) (q (w 0x1be0ce854d01e1 0x1b4235819309be 0x124007866f0042 0x25e4dc864e810f) (w 0xb618081430059 0x2860e985cb01bd 0x2e5c30388951055 0x1bbc05086d1012e))) (q (q (w 0x19bc36986e90dce 0x20ca04bc6df001e 0x3114007866f0f52 0x47406d40a18dbe) (w 0xc02f889f0276 0x15443f586ef0142 0x3c337804500d2 0x1160248087012e)) (q (w 0x7d4037858d0001 0x1240438097008a 0x1f9c3b089e280bf 0x804373859d08d6) (w 0x1140fa805f005a 0x1243378087012e 0x1b1c167402d801e 0x12dc0fd832504ca)))) (q (q (q (w 0xb423940458402 0xa429940498a9e 0x51a024c0490002 0x1be2d0805f801e) (w 0x27fa043c04909bd 0x3c33c8685108a 0x202c05b80d8812f 0x7e430740a184da)) (q (w 0x1eec48d8a99172e 0x563aa875b002a 0x286209891b0141 0x32055cb970c11) (w 0x3601d881f14f6 0x2b0408f80ab0e11 0x4c53b8207001a 0x362aa80ed13de))) (q (q (w 0x1e9c3ba835b0c35 0x3b400980a1001a 0x269c4ff400d8aaa 0x1dd40b386628027) (w 0x3400987030f4e 0x1bc04b8473002a 0x4024802d010e 0x4014805e801b)) (q (w 0x4c02280468027 0x1b7a006c02d001a 0x1143d140139732 0xec0bb401596b2) (w 0x29dc4f78961009e 0x15343d180ed0d86 0x19bc07a846b16b2 0x1bbc016866d001e))))) (q (q (q (q (w 0x542354029801a 0xb4006866d0052 0x1bbc26f8012802b 0x27a014c6db0dd2) (w 0xaf201dc00d005a 0x11e007866f12fa 0x11c024c1670c9d 0x436d86d30fce)) (q (w 0x122023c6df0876 0x1142a882bd12fa 0x137c36f843b008e 0x5401486ef0076) (w 0x19bc36986db0002 0x36007802d001a 0x562aa811f179d 0x54003806d08d5))) (q (q (w 0x3400786770dea 0x1c9c10a80008053 0x19dc37a80150052 0x19a007c00f001a) (w 0x794368401583a6 0xb60dd86d08053 0x1b4201dc1e30da1 0x184368404583c2)) (q (w 0x12603186d0808f 0x1b42027c1df0da1 0x74c105405f83ba 0x18e0e9889280c3) (w 0x1b42033c9570da1 0x22bc368406d8b22 0x21e0e98a6880df 0x1b4204bc8b10da1)))) (q (q (q (w 0x1074368409f90ba 0x2ae0f486d08143 0x300a056c9770da1 0x212c36840b383a6) (w 0x31619386d0816f 0x1b42063cc4b0da1 0xdb436840c982da 0x36e1a486d081b3)) (q (w 0x1b42075c1d10da1 0x259c36840ed9812 0x1fe03f86d081df 0x1b42078c4b50da1) (w 0xf74368407180e2 0x3de08986d081eb 0x1b42082c5d90da1 0x2574368410b97b2))) (q (q (w 0x44e3df86d08223 0x1b4208ac4470da1 0x74c012411d8552 0x45e08b86d0804b) (w 0x1b4202dc05b0da1 0xac368401f803e 0x47e0f686d08057 0x57a013c005004d)) (q (w 0x3c01385550b96 0x48c01280168247 0x354006400f801e 0x160a006c00f0db2) (w 0x2394573400f8312 0x3410380d28247 0x2b64088806e81a7 0x5842da812d1662)))))) (q (q (q (q (q (w 0x964144866880df 0x4ce1f989b68223 0x1be037812d05f5 0x19ca09bc11d0ca5) (w 0x2b6440f40c7818e 0x3a434c413981de 0xe7c46340e98ef2 0x5162d986f68287)) (q (w 0x16e24782dd00b5 0x279a0a8c32d00a1 0x99c1924155801a 0x2e540928b190bbe) (w 0x1bc40408064824b 0x1f438e4081801a 0x29244ed80f280fb 0x55e006853300fa))) (q (q (w 0x13cc57d811d095d 0x56603e85a1007a 0x55e0ab8533001a 0x55c0adc06308d5) (w 0xdf430441578a9e 0x104c0a4862c82bb 0x343788081091a 0x1bfc2aa857916d2)) (q (w 0xd1402d408181c2 0x1bea02dc0490602 0x596545815f89be 0x594178801102b9) (w 0x204338805b0dee 0x1c24271800d02ae 0x15e45b487010e06 0x16e07086ff0aaa)))) (q (q (q (w 0x137c1f9866b0df5 0xbbc10d808682bb 0x5140b2c48f091a 0x1042aa86ff0af2) (w 0x138c38380810ce2 0x1bd40ab870912c6 0x1c0c00686f10e02 0x1554070404180b6)) (q (w 0x51a020c041004e 0x178c02dc00d0032 0x386209848c8103 0x201a00bc159002d) (w 0x31e39080c701fe 0x22207fc00d0032 0x644c180ff00b2 0x16a02cc081001a))) (q (q (w 0x56a02cc0590b42 0x20600680191306 0x564235405980b2 0x16400680191306) (w 0x20c423540598102 0xfcc46b4081800a 0x1c4a07fc48d09be 0x3fc62984df0fde)) (q (w 0x1c8c069846b1062 0x204006815700fa 0x37203ec00d00fa 0x3cc2354081840e) (w 0x34e020807d13b6 0x184a06ec3fb0c81 0xe0c5e388270bd2 0x45c1f9847106ea))))) (q (q (q (q (w 0x194180848d09be 0x20403e8157001a 0x3ac2aa85790b2a 0x55207fc04101a6) (w 0x3fc02080d301d6 0x19407080dc81ff 0x15e407f87a70d0a 0x34c2ca80eb0aaa)) (q (w 0x164020800d0102 0x18c026408180fa 0x52434540dd8102 0x1d1c07081650c8e) (w 0x38402e875a81c3 0x156402081570d5e 0x1f406e849100b2 0x34c2aa85790102))) (q (q (w 0x16603e804113b6 0x1643d381d50f35 0x106040807d0082 0x1554006815b002d) (w 0x27a00bc041004e 0xe2020c0490226 0x272c085405985fa 0x3d202ec0490042)) (q (w 0x2f2c074407d81ee 0x20608e805d0cce 0x345f489db1781 0x53a04fc04d1776) (w 0x134069c025025a 0x1bc2026c017013e 0x27e00b800d046e 0x1c206ec66b02bd)))) (q (q (q (w 0x11ac0ca870902ba 0x14cc00b805b009a 0x1be077806e81c3 0x3840968bf511c6) (w 0x38604f8017001a 0x6a42938a0904e1 0x57458c89950726 0x1c2404c80650ce2)) (q (w 0x11ac2aa81950af2 0x2cc23f809f001a 0x16c026801701c2 0x394312860880cb) (w 0x12dc0068bd102c6 0x384059847f013e 0x19402d804d002e 0xe3c092856a81d3))) (q (q (w 0x754017816103fa 0x3a42ee84e11362 0x2cc23a8065007a 0x13400b800d01c2) (w 0x4da017c09f00b6 0x1c8433984ff0fa6 0x1bc438d841f0e46 0x16e0068019005e)) (q (w 0x1c1c571807709b5 0x165402688a10e12 0x442032c00d005e 0x2d243d6868b023a) (w 0x96403e8b42813f 0xbc0268ae711ca 0x1f623f800d0032 0x96446680811685)))))))) (q (q (q (q (q (q (q (w 0x1f42bc8ae711ca 0x3400c802f013e 0xb1a03ec06500b6 0x13fc3d0879f117a) (w 0x3402d806500fa 0xbc00b80d3005e 0x134063841e80b7 0x1960068019005e)) (q (w 0x228403b80dd0e11 0x16e02d802f009a 0x1de02480730641 0x1e6006813900f1) (w 0x62402087e300ad 0x15e403c864707fa 0x1eb4345804900ee 0x64017804d1692))) (q (q (w 0x48a020c065001a 0x16c020800d0032 0x144c0b8401980ca 0x1cc05480a111f6) (w 0x165402480f50602 0x1de40c8b4280e7 0xa2c05a407380e6 0x1e243558b7f1156)) (q (w 0x94412a88bd125e 0x15e408e8ae704b2 0x19402d804100e6 0x3400b804d005e) (w 0x16c02080770032 0x30200cc02f00ca 0x34017801909fe 0x66017801701a6)))) (q (q (q (w 0x11fc109800f1099 0x2642bc86730162 0xdd422b8128801f 0x2642bc843b08b6) (w 0x10426f87128083 0x1bc43918673001e 0x5c00c802f001a 0xeac5d7400f809a)) (q (w 0x208407d8119138a 0x15e421080210202 0xed425b84a10132 0x6439e847f0d1a) (w 0x8602680170a0e 0xe7c21184d50855 0x29c37d83f30876 0x1c2433880b10042))) (q (q (w 0x2642bc802f0e02 0x5c0268019096e 0x11fc03d884c8043 0x16e25b8ae88083) (w 0x8402089db0d15 0x2642bc802f0b2a 0x5c0268019001e 0x34178808c8043)) (q (w 0x296a010c00f0042 0x2bc4e2832501ca 0x10625b89250252 0x31dc138817b0085) (w 0x93c093800d069e 0xf2420a83cd0b6e 0xe140d686eb0a6a 0x4b400780210082))))) (q (q (q (q (w 0x6439e800d0132 0x3e02680170a0e 0x2d2420f89db1141 0xbc006800f0043) (w 0x106c1b283de801f 0x17447c805b0aea 0x11fc2c0884d0942 0x264283873d001a)) (q (w 0xe2402680af096e 0x10e00b80190092 0x134036849f00ad 0x1f8c09e40578092) (w 0x9c4115848100ae 0x14d420a83c10b6e 0x137c02081ad0dd6 0x26402480af0086))) (q (q (w 0x5c283873d001a 0x8400cc04d0032 0x3e017800d001e 0x34096801911c5) (w 0x274a00cc00f002e 0x6420f8bdd00de 0x34007803d09fa 0x1e82007c02f002e)) (q (w 0x9438d870113b6 0xbc006800f09fe 0x123c175804a801f 0x3409a86d4802f) (w 0x3c06a800f0da6 0xdc401a8058801b 0xe42007c00706b2 0xaba00cc6ed0cda)))) (q (q (q (w 0x9d400640218a0a 0xd62bf800c805f 0x3201ec2170019 0xa7c00640418532) (w 0x126087800c8087 0x32025c10d0019 0x3f4006404d820e 0x166140800c80af)) (q (w 0x3202dc1030019 0x3e4006405d853a 0x1b6141800c80cb 0x32037c7050019) (w 0x1ac006407384fe 0xb6016800c80d7 0x3203bc29b0019 0xa8400640798372))) (q (q (w 0x1f6017810080f7 0x32040c84f0019 0x25d4006409f90ea 0x29e35d800c8143) (w 0x32054c9070019 0x16ec00640b59192 0x31e4c7800c8183 0x32069cc730019)) (q (w 0x2b9400640d5966e 0x386121800c81bb 0x32072cac90019 0x317c00640e981da) (w 0x1fe03f800c81d7 0x32076c0f10019 0x147400640ef8746 0xbe017811481e3)))))) (q (q (q (q (q (w 0x312006c01d0019 0x7c017401d80ce 0x1cc42d78960803f 0x238a033c0af00a6) (w 0x14bc03740c5803e 0x6e00d806e81eb 0x33c02985af17d1 0x1a43f5801b08d6)) (q (w 0x19403640698fd6 0x10c3ef8bea819f 0xd1c07180e71786 0xca419c86b91116) (w 0x2f140b5804f06de 0x2fac04580ce81ef 0x14c0448be88117 0x33e07480f68113))) (q (q (w 0x1b4097822f01b1 0x1ae44df834701c6 0x15e4183839f0672 0x15dc5e184c30116) (w 0x33c0468285052e 0x93c057856506ea 0x4b407483f30112 0x1540298be900de)) (q (w 0x19ac5e28bbb0876 0x122c5f78bc51776 0xd400d806900de 0x1a402988e280d3) (w 0x1ba00dc01b025a 0x6e00d84cf0916 0x1a602b806502f1 0x1a6a015c02b0035)))) (q (q (q (w 0x16c0268081029a 0x154401584848103 0x5aa00dc01b01de 0xae03580eb023e) (w 0x1c3c389814d0e45 0x53437740898e36 0x22e36f86e70db6 0x15e43d180cd08d5)) (q (w 0x6c01a847f034e 0x1bc041c08300de 0x23040a1897a811b 0x25ec1e88582819b) (w 0x14c04640cf88d6 0x236401d873e81d3 0x189c028403b8602 0x1f7c2bc89a70846))) (q (q (w 0xca419c834b068e 0x17c060851306de 0xd4039803b009e 0x2bc0b580e9005a) (w 0x23423f80ed00d6 0x2d0c235403b8036 0x35e06b86da8183 0x3de39186c90e25)) (q (w 0xb4436f40f9872a 0x3de07b80f90dde 0x3a401d85af0149 0x1e8c00c80c10f46) (w 0x5343bc40198076 0xee3d6879f0eb2 0x1c6c38984670e1d 0x3e6029812a814b))))) (q (q (q (q (w 0x6a00cc08d0032 0xa1407b40fb894e 0x1e8c07d80bd0182 0x1cc205ec053050a) (w 0x1ec06a8043056a 0x27c23040c1850a 0xd439186530e26 0x1bba06ac395013f)) (q (w 0x24601a80d50122 0x22cc324843f14ad 0x356339867d0d16 0x354048807f0125) (w 0x14c05e85790182 0x2bc0368035050a 0x6a048c019011a 0x221438d40af8b8a))) (q (q (w 0x1b7c0a98606817b 0x2f42d786e70db6 0x5fc3ac40bd825a 0x4b405e879f0ef2) (w 0x2f404d8688817b 0x11fc0748035015e 0x12fc047409b811a 0x36401e80c90312)) (q (w 0x2be2bc820f0f46 0x83c0578c2d0d15 0x251406b40af8af2 0x19f4459851e817b) (w 0x2bc04980a5017a 0x3a401a809b0af2 0x2343d18091041e 0x1bc04680f90032)))) (q (q (q (w 0x3cc53a88c08033 0x16400c408d88d6 0x30c34c86268123 0x1e8c4d3808f0162) (w 0x5dc033408f8af2 0x126025804902f2 0x23c45988e50add 0x19c2e280690af2)) (q (w 0x1fc024805300aa 0x244041801901c6 0xea00cc47f0036 0x1e8c04580890b5e) (w 0x20c00c803500a6 0x6407c80828033 0x14ec1d9401980de 0xee01e823f012a))) (q (q (w 0x1262a680cd08d5 0x12a417b854d06a2 0x153c36286ce8097 0xe428d890c80cf) (w 0x8fc05f853b018e 0xe604e803d0076 0xdbc359814b0671 0x243405f8c75012a)) (q (w 0x27401c826505da 0xe60398035007a 0xafa01dc0e70119 0x153401d402f805e) (w 0x2304217886f0077 0xb401a8039066e 0x1ac05b816b01da 0x15e423f805f0b92))))))) (q (q (q (q (q (q (w 0x6c0278019002e 0x1bbc60d86de802f 0xb6239854f0dd2 0xb201cc06708e5) (w 0x1ada00bc017006a 0x10c1598ac70a76 0x2d3c4c088e3013a 0xf400d80190d1a)) (q (w 0xb402f8302805b 0x3b400b80050056 0x6423f80b702d6 0x1602c806b0036) (w 0x5e1d084c10175 0x2dd2015c05d0181 0x2d04498869d084a 0x2a4142802b0392))) (q (q (w 0xd400280d301b6 0x6f4051404f8036 0x127405680cb0046 0xe2c11585710ae6) (w 0x1a3406d802b00da 0x8e023802901a6 0xe2c2b88c270ae5 0x10413285cb00da)) (q (w 0x4cc1e940418052 0xec21740598472 0xf4c1f9846b00a2 0x27c02c806d045e) (w 0x153422889a7005e 0x834007853b0af2 0x5e402380230082 0x5c1dd804f0302)))) (q (q (q (w 0x6c00c80d301b6 0x254a007c035000a 0x1ec03680a7043e 0x8e18080750012) (w 0x1a1434586010d05 0xee0c480ce805f 0x1ba437380df0ddd 0x12a417b80488083)) (q (w 0x4bc43e8197008a 0xac055802f0396 0x2142bc847f01b6 0x36c004802b00da) (w 0x6c00c802308fe 0x3c0018035000a 0x8e4d388fc8007 0xa2015c01b091a))) (q (q (w 0x12a014c54d0076 0x1b41078029008a 0x2401585790392 0x6c002847f01b6) (w 0xe00780350006 0x8cc11d80230ae5 0xc01e806d0086 0xd40028019001e)) (q (w 0x2a403d80d08007 0xfc315812e801f 0x641f6811b07e6 0x87c042803100f6) (w 0x2403d806d014e 0x11fc2d080db001e 0x2600180050036 0xe2007c06708d5))))) (q (q (q (q (w 0x2600180350012 0x8c411581310ae5 0x168400c804300da 0xe400180050012) (w 0x14c2001c0350006 0x39441985f70a9e 0x26001806500ae 0x10ba00bc403002d)) (q (w 0x1534235854d011a 0xd400480170af2 0xc071801b08fe 0xcac4cf84648013) (w 0x5a42e885f705aa 0x19402b807d01ba 0x11fc2d0800f0036 0xe00180350012))) (q (q (w 0x31405581090039 0x3e00f8b4e8013 0x9c2a6800908e5 0x32002c0050006) (w 0x2f844c088e30066 0x64075802d169e 0x14013854d08e6 0x3a004c47f0006)) (q (w 0xc002800900d2 0x154192400380de 0x16da002c01b01c2 0x15e2004c2310456) (w 0xae2006c09902a2 0x1b4034800d12a2 0x1c409683f30012 0xbdc00286c700a6)))) (q (q (q (w 0x11fc01a86a1020a 0x64001806f096e 0x3bc07840038036 0xe037801b0006) (w 0xa002cb590b1e 0x18ca004c54f02b6 0x11ac27f871b117a 0x11fc00480b30a9e)) (q (w 0x2004c003000a 0xc2a7800d8996 0x13fc29940098012 0x2600180090d06) (w 0x1bbc37480350025 0x2cc010400f8db6 0xc36d847f001e 0x1b9a007c009000a))) (q (q (w 0x12342bc854d0996 0x14004819d001e 0x940a040058006 0x1b9a002c0050006) (w 0x193c37786e9151e 0x44235854f0daa 0x2619b80050af2 0x4fc05c85331065)) (q (w 0x3e0028003002a 0x24235854f0081 0xa004c00300c6 0x11fc24580118166) (w 0xaba009c2af0012 0x4401b40158022 0x13fc004847f1536 0x182004c0030026)))))) (q (q (q (q (w 0x14cc3ca40118d86 0x1e400840138276 0x60403b80a88023 0xabc361801100c2) (w 0xc5668013001e 0x11fc00a8009000a 0x2b342458003159a 0xc400280b50006)) (q (w 0x2007c003159a 0x5dc2a7869d0102 0x24050817502f2 0x14007805b009a) (w 0x11fc043848a800b 0x24001800109fe 0x340014001800a 0x2400085790a9a))) (q (q (w 0xe172800180de 0x2002c2db0001 0x2c0004007800e 0x2e16e80008013) (w 0x1ba006c2e70001 0x152c037400f866e 0x4e2a6806e8023 0x9c5e78c450e8d)) (q (w 0x3c00080350e5e 0x1c9c39c84fd001f 0x4423540158002 0x1cac04387350a06) (w 0x5e0698001002a 0x11ac00084ff0e71 0x52009c0170026 0x5e0098001012e)))) (q (q (q (w 0x2c00283730029 0x54002836a8033 0x4c08440058016 0x12005c019002a) (w 0x3d429c401386ea 0xfcc25587430e8e 0x2fac24689d1172a 0x400a839908d6)) (q (w 0x2400380d3000a 0x56001800d0016 0x1cd425b87a300dd 0xe6400a80110c9a) (w 0x340058001000a 0x2e5427240118006 0x44395800f17d6 0x400983990242))) (q (w 0x5c0058009000e 0x2800d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h48 h67 h80 h88 h91 h95 h112 h117 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577883 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u88 Z1226 88),(R u48 Z2236 48),Z3897⟩,⟨(R u65 Z434 65),(R u125 Z1493 125),(R u34 (R u18 Z2551 18) 34),Z3975⟩,⟨Z654,Z1789,(R u63 Z2823 63),(R Z4060 u117 117)⟩,⟨(R u82 Z910 82),(R u48 Z2028 48),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1287 u91 91),Z2276,(R Z3917 u126 126)⟩,⟨Z498,Z1534,(R (R Z2641 u119 119) u123 123),Z4006⟩,⟨Z707,(R u98 Z1839 98),(R (R Z2938 u61 61) u185 185),Z4077⟩,⟨(R u18 Z986 18),Z2086,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨(R Z294 u66 66),Z1345,(R u48 Z2341 48),Z3936⟩,⟨(R (R Z564 u67 67) u91 91),(R u63 Z1573 63),Z2683,Z4024⟩,⟨Z778,(R u34 Z1916 34),(R Z3017 u126 126),Z4099⟩,⟨(R Z1074 u117 117),(R u98 Z2145 98),Z3488,(R Z1074 u117 117)⟩⟩,⟨⟨Z342,Z1420,(R u63 Z2398 63),(R Z3956 u117 117)⟩,⟨(R Z617 u80 80),(R u98 (R u65 Z1695 65) 98),Z2753,(R Z4042 u91 91)⟩,⟨(R u48 Z796 48),(R Z1983 u167 167),Z3087,Z4118⟩,⟨(R u88 Z1161 88),Z2198,Z3703,(R u88 Z1161 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 Z1230 88),Z2247,Z3902⟩,⟨(R u65 Z443 65),Z1503,(R u98 (R u82 Z2577 82) 98),Z3979⟩,⟨Z659,(R u34 Z1800 34),Z2862,(R Z4064 u126 126)⟩,⟨Z917,Z2043,(R (R Z3200 u61 61) u190 190),Z4149⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R (R Z2302 u61 61) u173 173),Z3922⟩,⟨Z512,(R Z1549 u126 126),(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨(R Z719 u80 80),Z1852,(R u125 Z2955 125),Z4081⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2094,(R u63 Z3268 63),Z4165⟩⟩,⟨⟨Z308,(R Z1364 u155 155),(R u48 Z2345 48),Z3940⟩,⟨Z594,(R (R Z1630 u24 24) u160 160),Z2693,(R Z4029 u117 117)⟩,⟨Z783,(R u98 Z1937 98),(R u63 Z3025 63),Z4103⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u98 Z2154 98),Z3505,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨(R Z351 u67 67),Z1437,(R u48 Z2448 48),(R Z3960 u126 126)⟩,⟨Z628,(R u98 Z1732 98),Z2773,(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,(R Z3096 u188 188),Z4122⟩,⟨(R u88 Z1211 88),(R (R Z2217 u111 111) u123 123),Z3773,(R u88 Z1211 88)⟩⟩⟩,⟨⟨⟨Z184,Z1236,Z2258,Z3907⟩,⟨(R u65 Z450 65),Z1509,Z2594,(R Z3984 u91 91)⟩,⟨Z667,(R u34 Z1812 34),(R (R Z2884 u24 24) u184 184),Z4068⟩,⟨Z940,Z2056,(R u63 Z3235 63),(R Z4153 u117 117)⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R u125 Z2322 125),Z3926⟩,⟨Z531,(R u63 Z1560 63),Z2670,(R Z4016 u126 126)⟩,⟨(R Z723 u80 80),Z1882,Z2989,Z4090⟩,⟨(R u82 Z1012 82),Z2106,(R u63 (R u48 Z3272 48) 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z328,Z1395,(R (R Z2378 u112 112) u126 126),Z3945⟩,⟨Z601,Z1659,Z2703,(R Z4033 u126 126)⟩,⟨(R u48 Z787 48),(R u98 Z1948 98),(R u63 Z3035 63),Z4108⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3613,(R u82 Z1120 82)⟩⟩,⟨⟨(R u88 Z389 88),(R Z1441 u91 91),(R (R u48 Z2460 48) u176 176),Z3965⟩,⟨Z645,(R u98 Z1740 98),(R (R Z2804 u117 117) u126 126),Z4050⟩,⟨(R u18 Z894 18),(R (R Z2009 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4127⟩,⟨(R u88 Z1215 88),(R (R Z2222 u111 111) u123 123),Z3816,(R u88 Z1215 88)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1271,(R Z2270 u112 112),(R Z3913 u117 117)⟩,⟨Z488,Z1527,(R Z2620 u179 179),Z3992⟩,⟨Z671,(R u98 Z1828 98),Z2922,Z4073⟩,⟨(R (R Z969 u67 67) u91 91),(R Z2063 u112 112),(R u63 Z3243 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z282,(R u82 Z1331 82),(R u48 Z2331 48),Z3930⟩,⟨Z551,(R u63 Z1568 63),Z2679,Z4020⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1903 u117 117),Z3001,(R Z4094 u117 117)⟩,⟨Z1057,Z2115,Z3318,Z1057⟩⟩,⟨⟨Z335,Z1401,(R u63 (R u48 Z2390 48) 63),Z3950⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u61 61) u181 181),(R Z4037 u91 91)⟩,⟨(R u48 Z792 48),Z1958,Z3071,Z4112⟩,⟨(R (R Z1154 u24 24) u151 151),(R Z2191 u171 171),Z3639,(R (R Z1154 u24 24) u151 151)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1470 u61 61) u157 157),Z2511,Z3969⟩,⟨Z650,Z1763,(R u63 Z2815 63),Z4054⟩,⟨(R u82 Z903 82),(R u48 Z2019 48),(R Z3123 u128 128),Z4131⟩,⟨(R u88 Z1222 88),(R u48 Z2229 48),Z3866,(R u88 Z1222 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u88 Z1227 88),(R u48 Z2240 48),Z3899⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3976 u117 117)⟩,⟨Z656,(R Z1794 u67 67),(R u63 Z2824 63),Z4061⟩,⟨(R u82 Z912 82),(R u48 Z2031 48),Z3194,Z4145⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R (R Z2297 u61 61) u173 173),Z3918⟩,⟨Z504,Z1538,(R (R Z2642 u119 119) u123 123),(R Z4007 u117 117)⟩,⟨Z714,(R u98 Z1840 98),(R u125 Z2943 125),(R Z4078 u126 126)⟩,⟨(R u88 (R u82 Z997 82) 88),Z2088,(R u63 Z3265 63),Z4162⟩⟩,⟨⟨(R Z296 u66 66),Z1350,(R u48 Z2342 48),Z3937⟩,⟨Z565,Z1606,Z2690,Z4026⟩,⟨Z780,(R u34 Z1917 34),(R u63 Z3019 63),Z4100⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3489,(R u18 Z1094 18)⟩⟩,⟨⟨Z346,Z1432,(R u63 Z2401 63),Z3957⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2755,(R Z4043 u91 91)⟩,⟨(R u48 Z797 48),(R Z1984 u167 167),Z3091,(R Z4119 u117 117)⟩,⟨Z1167,Z2200,Z3726,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u88 Z1231 88),Z2252,Z3903⟩,⟨(R u65 Z446 65),Z1504,(R u98 (R u82 Z2583 82) 98),(R Z3980 u126 126)⟩,⟨Z660,(R u34 Z1802 34),(R Z2880 u184 184),Z4065⟩,⟨Z922,Z2044,(R (R Z3201 u61 61) u190 190),Z4150⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u125 Z2308 125),(R Z3923 u91 91)⟩,⟨Z518,(R Z1550 u126 126),Z2647,Z4013⟩,⟨(R Z720 u80 80),Z1866,(R Z2962 u123 123),Z4082⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2097,(R u63 Z3269 63),(R Z4166 u126 126)⟩⟩,⟨⟨Z309,(R Z1366 u155 155),Z2362,Z3942⟩,⟨Z595,(R (R Z1631 u24 24) u160 160),Z2696,Z4030⟩,⟨(R u48 Z784 48),(R u98 Z1938 98),(R u63 Z3029 63),Z4104⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u98 Z2157 98),Z3559,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨Z353,Z1438,(R (R u48 Z2456 48) u176 176),Z3962⟩,⟨Z630,(R u98 Z1735 98),Z2776,(R Z4047 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),Z3113,(R Z4123 u126 126)⟩,⟨(R u88 Z1212 88),(R Z2218 u111 111),Z3794,(R u88 Z1212 88)⟩⟩⟩,⟨⟨⟨Z185,Z1248,Z2259,Z3908⟩,⟨(R u65 Z452 65),Z1510,Z2606,Z3986⟩,⟨Z668,(R u34 Z1813 34),(R u88 Z2904 88),Z4069⟩,⟨Z950,(R Z2059 u112 112),(R u63 Z3236 63),Z4154⟩⟩,⟨⟨Z275,(R u82 Z1325 82),(R Z2324 u111 111),Z3927⟩,⟨Z539,(R u63 Z1562 63),Z2671,(R Z4017 u91 91)⟩,⟨Z724,Z1887,Z2990,Z4091⟩,⟨Z1038,Z2111,(R u63 Z3273 63),Z1038⟩⟩,⟨⟨Z329,Z1398,(R (R Z2379 u112 112) u126 126),Z3946⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),Z2704,(R Z4034 u91 91)⟩,⟨Z789,(R u98 Z1949 98),(R u63 Z3036 63),(R Z4109 u117 117)⟩,⟨Z1129,Z2166,Z3632,Z1129⟩⟩,⟨⟨(R u88 Z391 88),(R Z1442 u91 91),(R (R u48 Z2461 48) u176 176),Z3966⟩,⟨Z646,(R u98 Z1742 98),(R u63 Z2808 63),Z4051⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2010 u111 111) u119 119),(R (R Z3120 u123 123) u128 128),(R Z4128 u117 117)⟩,⟨(R u88 Z1216 88),Z2223,Z3823,(R u88 Z1216 88)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1282 u91 91),(R Z2271 u112 112),Z3914⟩,⟨Z489,Z1528,Z2623,Z3994⟩,⟨Z702,(R u98 Z1829 98),(R (R Z2933 u61 61) u185 185),(R Z4074 u117 117)⟩,⟨(R u18 Z972 18),Z2064,(R u63 Z3244 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R u48 Z2332 48),Z3933⟩,⟨(R (R Z559 u67 67) u91 91),(R u63 Z1569 63),Z2680,Z4021⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1904 u117 117),Z3007,Z4095⟩,⟨Z1063,Z2116,Z3324,Z1063⟩⟩,⟨⟨Z336,Z1403,(R u63 (R u48 Z2392 48) 63),Z3951⟩,⟨(R Z614 u80 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u61 61) u181 181),(R Z4038 u91 91)⟩,⟨(R u48 Z793 48),Z1959,Z3074,(R Z4113 u126 126)⟩,⟨(R Z1155 u151 151),(R Z2193 u171 171),Z3641,(R Z1155 u151 151)⟩⟩,⟨⟨Z406,(R (R Z1471 u61 61) u157 157),Z2512,Z3970⟩,⟨Z651,Z1777,(R u63 Z2817 63),Z4055⟩,⟨(R u82 Z906 82),(R u48 Z2020 48),(R u127 (R u125 Z3162 125) 127),(R Z4132 u126 126)⟩,⟨(R u88 Z1223 88),(R u48 Z2230 48),Z3868,(R u88 Z1223 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u88 Z1228 88),(R u48 Z2241 48),Z3900⟩,⟨(R u65 Z440 65),Z1500,(R u34 (R u18 Z2560 18) 34),Z3977⟩,⟨Z657,(R Z1795 u67 67),(R u63 Z2826 63),Z4062⟩,⟨(R u82 Z914 82),Z2040,(R (R Z3198 u61 61) u190 190),Z4146⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R (R Z2299 u61 61) u173 173),Z3919⟩,⟨(R Z509 u66 66),Z1540,(R Z2643 u119 119),(R Z4008 u117 117)⟩,⟨Z716,(R u98 Z1841 98),(R u125 Z2944 125),Z4079⟩,⟨(R u82 Z998 82),Z2091,(R u63 Z3266 63),Z4163⟩⟩,⟨⟨(R Z299 u66 66),Z1356,(R u48 Z2343 48),Z3938⟩,⟨(R Z590 u140 140),(R (R Z1628 u24 24) u160 160),Z2691,Z4027⟩,⟨(R u48 Z781 48),(R u98 Z1932 98),(R u63 Z3023 63),(R Z4101 u126 126)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 Z2151 98),Z3493,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R Z347 u67 67),Z1433,(R u63 Z2402 63),Z3958⟩,⟨Z621,(R u98 Z1730 98),Z2761,(R Z4044 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,(R Z3092 u188 188),Z4120⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3756,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u88 Z1234 88),Z2253,Z3905⟩,⟨(R u65 Z447 65),Z1507,(R u98 (R u82 Z2586 82) 98),Z3982⟩,⟨Z663,(R u34 Z1810 34),(R (R Z2881 u24 24) u184 184),Z4066⟩,⟨Z934,Z2047,(R u63 Z3233 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R u125 Z2312 125),Z3924⟩,⟨Z519,(R Z1551 u126 126),Z2652,Z4014⟩,⟨(R Z721 u80 80),Z1874,Z2965,Z4083⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2102,(R u63 (R u48 Z3270 48) 63),(R Z4167 u126 126)⟩⟩,⟨⟨Z310,(R Z1367 u155 155),Z2364,Z3943⟩,⟨Z599,(R u88 Z1643 88),Z2697,Z4031⟩,⟨Z785,(R u98 Z1942 98),(R u63 Z3030 63),Z4106⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 Z2158 98),Z3582,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R u88 Z382 88),Z1439,(R (R u48 Z2458 48) u176 176),Z3963⟩,⟨Z632,(R u98 Z1736 98),Z2795,(R Z4048 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z3117,Z4125⟩,⟨(R u88 Z1213 88),(R (R Z2219 u111 111) u123 123),Z3799,(R u88 Z1213 88)⟩⟩⟩,⟨⟨⟨Z186,Z1260,Z2265,Z3911⟩,⟨Z455,Z1514,(R Z2615 u179 179),Z3987⟩,⟨Z669,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4071⟩,⟨(R (R Z964 u67 67) u91 91),(R Z2061 u112 112),(R u63 Z3241 63),Z4155⟩⟩,⟨⟨Z277,(R u82 Z1328 82),Z2329,Z3928⟩,⟨Z542,(R u63 Z1563 63),Z2673,Z4018⟩,⟨(R (R Z771 u80 80) u95 95),Z1893,Z2994,Z4092⟩,⟨Z1051,Z2112,(R u63 (R u48 Z3274 48) 63),Z1051⟩⟩,⟨⟨Z330,Z1399,(R u63 (R u48 Z2385 48) 63),Z3948⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),Z2712,(R Z4035 u91 91)⟩,⟨(R u48 Z790 48),(R u98 Z1950 98),(R u63 Z3037 63),Z4110⟩,⟨(R (R Z1151 u24 24) u151 151),Z2170,Z3633,(R (R Z1151 u24 24) u151 151)⟩⟩,⟨⟨(R u88 Z395 88),Z1447,Z2488,Z3967⟩,⟨Z647,(R u98 (R Z1745 u66 66) 98),(R u63 Z2811 63),Z4052⟩,⟨(R u82 Z901 82),Z2011,(R Z3121 u123 123),Z4129⟩,⟨(R u88 Z1217 88),(R u48 Z2224 48),Z3848,(R u88 Z1217 88)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z1283 u91 91),(R Z2274 u112 112),Z3915⟩,⟨Z491,Z1529,Z2630,Z3996⟩,⟨Z703,(R u98 Z1836 98),(R (R Z2934 u61 61) u185 185),Z4075⟩,⟨(R u18 Z974 18),Z2067,(R u63 Z3245 63),(R Z4159 u117 117)⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R u48 Z2333 48),Z3934⟩,⟨(R (R Z562 u67 67) u91 91),(R u63 Z1571 63),Z2681,Z4022⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1905,(R Z3012 u126 126),Z4096⟩,⟨(R Z1071 u117 117),(R u34 Z2131 34),Z3327,(R Z1071 u117 117)⟩⟩,⟨⟨Z340,Z1404,(R u63 Z2394 63),Z3954⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u61 61) u181 181),(R Z4039 u91 91)⟩,⟨Z794,(R Z1979 u167 167),Z3075,Z4114⟩,⟨(R u88 Z1156 88),(R Z2195 u171 171),Z3661,(R u88 Z1156 88)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1473 u61 61) u157 157),(R Z2537 u117 117),Z3971⟩,⟨Z652,Z1778,(R u63 Z2820 63),Z4058⟩,⟨(R u82 Z907 82),Z2021,(R u127 (R u125 Z3163 125) 127),Z4142⟩,⟨(R u88 Z1224 88),Z2233,Z3895,(R u88 Z1224 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u88 Z1229 88),(R u48 Z2242 48),(R Z3901 u91 91)⟩,⟨(R u65 Z441 65),Z1502,(R u34 (R u18 Z2561 18) 34),Z3978⟩,⟨Z658,(R Z1796 u67 67),Z2859,Z4063⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,(R (R Z3199 u61 61) u190 190),Z4148⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R (R Z2300 u61 61) u173 173),Z3921⟩,⟨(R Z510 u66 66),(R Z1548 u126 126),(R (R Z2645 u119 119) u123 123),Z4010⟩,⟨(R Z718 u80 80),Z1850,Z2946,Z4080⟩,⟨(R u82 Z1000 82),Z2093,(R u63 (R u48 Z3267 48) 63),(R Z4164 u126 126)⟩⟩,⟨⟨Z300,(R Z1363 u155 155),(R u48 Z2344 48),(R Z3939 u126 126)⟩,⟨Z593,(R Z1629 u160 160),Z2692,Z4028⟩,⟨Z782,(R u98 Z1936 98),(R u63 Z3024 63),(R Z4102 u126 126)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3496,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z349 u67 67),Z1436,(R u48 Z2440 48),Z3959⟩,⟨Z622,(R u98 Z1731 98),Z2762,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1991,(R Z3094 u188 188),Z4121⟩,⟨(R u88 Z1210 88),Z2211,Z3765,(R u88 Z1210 88)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,Z2257,Z3906⟩,⟨(R u65 Z449 65),Z1508,(R u98 (R u82 Z2587 82) 98),(R Z3983 u91 91)⟩,⟨Z664,(R u34 Z1811 34),(R (R Z2883 u24 24) u184 184),Z4067⟩,⟨Z935,Z2053,(R u63 Z3234 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R u125 Z2319 125),Z3925⟩,⟨Z522,(R u63 Z1557 63),Z2653,(R Z4015 u126 126)⟩,⟨Z722,Z1880,Z2966,Z4084⟩,⟨(R u82 Z1011 82),Z2103,(R u63 Z3271 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z320,Z1394,(R (R Z2376 u112 112) u126 126),(R Z3944 u91 91)⟩,⟨Z600,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2699,Z4032⟩,⟨(R u48 Z786 48),(R u98 Z1944 98),(R u63 Z3031 63),Z4107⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3585,(R u82 Z1119 82)⟩⟩,⟨⟨(R u88 Z385 88),Z1440,(R (R u48 Z2459 48) u176 176),(R Z3964 u91 91)⟩,⟨Z634,(R u98 Z1739 98),(R (R Z2801 u117 117) u126 126),(R (R Z4049 u91 91) u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4126⟩,⟨(R u88 Z1214 88),(R (R Z2221 u111 111) u123 123),Z3800,(R u88 Z1214 88)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1267,Z2269,Z3912⟩,⟨Z486,Z1516,(R Z2619 u179 179),Z3988⟩,⟨Z670,(R u98 Z1827 98),Z2912,Z4072⟩,⟨(R (R Z967 u67 67) u91 91),(R Z2062 u112 112),(R u63 Z3242 63),Z4156⟩⟩,⟨⟨Z281,(R u82 Z1329 82),(R u48 Z2330 48),Z3929⟩,⟨Z545,(R u63 Z1566 63),Z2678,Z4019⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1901 u117 117),Z2995,(R Z4093 u117 117)⟩,⟨Z1052,Z2114,Z3317,Z1052⟩⟩,⟨⟨Z334,Z1400,(R u63 (R u48 Z2388 48) 63),Z3949⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1668 1) 34),Z2716,(R Z4036 u91 91)⟩,⟨Z791,Z1955,Z3042,Z4111⟩,⟨(R (R Z1153 u24 24) u151 151),Z2173,Z3637,(R (R Z1153 u24 24) u151 151)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z1469 u61 61) u157 157),Z2499,Z3968⟩,⟨Z648,Z1746,(R u63 Z2814 63),Z4053⟩,⟨(R u82 Z902 82),(R u48 Z2016 48),(R (R Z3122 u123 123) u128 128),Z4130⟩,⟨(R u88 Z1218 88),(R u48 Z2228 48),Z3850,(R u88 Z1218 88)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z1285 u91 91),(R Z2275 u112 112),Z3916⟩,⟨Z497,Z1532,Z2636,Z3998⟩,⟨Z705,(R u98 Z1837 98),(R (R Z2935 u61 61) u185 185),Z4076⟩,⟨(R u18 Z985 18),Z2076,(R u63 Z3246 63),(R Z4160 u117 117)⟩⟩,⟨⟨Z293,Z1337,Z2339,(R Z3935 u117 117)⟩,⟨(R (R Z563 u67 67) u91 91),(R u63 Z1572 63),Z2682,Z4023⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1906 34),(R Z3016 u126 126),Z4098⟩,⟨(R Z1072 u117 117),(R u34 Z2134 34),Z3328,(R Z1072 u117 117)⟩⟩,⟨⟨Z341,Z1413,(R u63 Z2396 63),Z3955⟩,⟨(R Z616 u80 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u61 61) u181 181),(R Z4040 u91 91)⟩,⟨(R u48 Z795 48),(R Z1982 u167 167),Z3085,Z4117⟩,⟨(R u88 Z1158 88),(R Z2196 u171 171),Z3697,(R u88 Z1158 88)⟩⟩,⟨⟨(R u1 Z426 1),(R u125 Z1482 125),(R Z2539 u117 117),Z3974⟩,⟨Z653,Z1780,(R u63 Z2821 63),Z4059⟩,⟨(R u82 Z909 82),(R u48 Z2025 48),(R u127 (R u125 Z3166 125) 127),(R Z4143 u117 117)⟩,⟨(R u88 Z1225 88),(R u48 Z2235 48),Z3896,(R u88 Z1225 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
