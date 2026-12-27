import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12215238710) (lf 155659) (lf 155659)) (lf 11879702699) (lf 8265082710607389065360) (lf 1941693)) (node (node (lf 7600842271574581174410) (lf 126458467762266) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 101717107957911) (lf 123709622509781) (lf 3506491)) (node (lf 32437673615371) (lf 1441184869865881632) (lf 133056343859362) (lf 3539307)) (node (lf 368681) (lf 129207314768011) (lf 16175177933) (lf 827416))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 132503030849709) (lf 133604958691475) (lf 3326211)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 8120639529) (lf 12765570287405265141786) (lf 3342663)) (node (lf 8043618172539944263818) (lf 56630687948871) (lf 127558852821190) (lf 3228021)) (node (lf 6715398561535624495238) (lf 1941709) (lf 132506789224625) (lf 123155772080156))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 1777877) (lf 3391773)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 1843405) (lf 3539287)) (node (lf 1318945) (lf 1035941177416278150) (lf 136904835915977) (lf 3441023)) (node (lf 12416524425) (lf 114363102445710) (lf 134156727894194) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 7852236853) (lf 118761685926038) (lf 3309863)) (node (lf 963870386419851410) (lf 12685107381) (lf 1843297) (lf 3342691)) (node (lf 6509830173) (lf 15638012041) (lf 129758144512202) (lf 126453501706256)) (node (lf 8633913990596238000266) (lf 132505178595533) (lf 2039929) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 14362722390) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 63227757764691) (lf 8658034801)) (node (node (lf 97317584773263) (lf 136354072559706) (lf 97317584773263) (lf 97317584773263)) (lf 12282388631) (lf 136903762043081) (lf 3375425)) (node (lf 50031738707979) (lf 581699) (lf 893029) (lf 3342701)) (node (lf 1482921) (lf 1679437) (lf 1974385) (lf 16241279000))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 133605361344659) (lf 3514795)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 136901614297257) (lf 120410617757850) (lf 3408207)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 127008761233574) (lf 3252619)) (node (lf 3288670247) (lf 44535523139599) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 13825065027) (lf 13624254603) (lf 13624254603)) (lf 133602810945683) (lf 48934106587207) (lf 3440927)) (node (lf 30238650327059) (lf 12550824107) (lf 1679517) (lf 3440987)) (node (lf 53328528793629) (lf 7047028807) (lf 132506789159081) (lf 9663873040)) (node (lf 1400875) (lf 62127843434573) (lf 66528306159701) (lf 131951999451166))) (node (node (node (lf 87420906365067) (lf 131955220676686) (lf 87420906365067) (lf 87420906365067)) (lf 12685090997) (lf 1777753) (lf 3309867)) (node (lf 48932092846101) (lf 12684992669) (lf 106390194929471083827036192) (lf 3457383)) (node (lf 123705863954577) (lf 58829979623499) (lf 129207784521898) (lf 10469212184)) (node (lf 7315234859) (lf 114912858284177) (lf 13872528070710125199416) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 15436464230) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 63227757748243) (lf 1056881)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825655849) (lf 1008925627905638600) (lf 3522881)) (node (lf 120407060603019) (lf 598083) (lf 57731273252903) (lf 3457393)) (node (lf 56628540153895) (lf 7315529805) (lf 62129454063665) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 5973385299) (lf 3244303)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 15101288605) (lf 3244369)) (node (lf 10551960966121102950414) (lf 113812943986823) (lf 66527500755017) (lf 3506553)) (node (lf 3288670217) (lf 12322848423588720623630) (lf 64329148424243) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 827459) (lf 11476885643) (lf 11476885643)) (lf 6863008549520194945170) (lf 12617996333166656897046) (lf 3178789)) (node (lf 47832447049751) (lf 1548349) (lf 6510338127) (lf 3318163)) (node (lf 2214846481) (lf 99135754527527676485877768) (lf 1117024664621220008) (lf 10939924496)) (node (lf 10994736873683535806474) (lf 53331750412305) (lf 16712114419) (lf 1425571))) (node (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 31339772796951) (lf 53332287348761) (lf 3359031)) (node (lf 32437673631771) (lf 1532063) (lf 15101206689) (lf 3228009)) (node (lf 319523) (lf 58829979607051) (lf 62129722466349) (lf 1425432)) (node (lf 7315365933) (lf 132506252353741) (lf 136905641238713) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 16644423800) (lf 1543626759) (lf 1543626759)) (lf 3288670225) (lf 102158438020455122562727954) (lf 3195139)) (node (node (lf 5570207763) (lf 15704342629) (lf 5570207763) (lf 5570207763)) (lf 66524279136281) (lf 50033349713947) (lf 3227973)) (node (lf 120409073868939) (lf 1745101) (lf 1612345298024710182) (lf 3391859)) (node (lf 127005338443943) (lf 15906480331) (lf 13577380161131920359472) (lf 10469531676))) (node (node (node (lf 109960827576454) (lf 119859250413626) (lf 109960827576454) (lf 109960827576454)) (lf 32439284424723) (lf 7852433429) (lf 3490073)) (node (lf 1237015) (lf 11584825526706189451290) (lf 14698520733) (lf 3408215)) (node (lf 10805829783) (lf 118211393151111) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 12416524455) (lf 113813078204559) (lf 1666395090623021106) (lf 10603749406))) (node (node (node (lf 918828892453707914) (lf 16241279043) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 119311441649815) (lf 3309861)) (node (lf 118208171532423) (lf 33539064504349) (lf 6376087583) (lf 3514795)) (node (lf 2214830105) (lf 13490512009) (lf 1630362445917274154) (lf 9664225296)) (node (lf 129205167022219) (lf 62128917192777) (lf 16443662517) (lf 12483584058))) (node (node (node (lf 113810124955783) (lf 133055269191766) (lf 113810124955783) (lf 113810124955783)) (lf 1396146674501828630) (lf 66526963769417) (lf 3506487)) (node (lf 32437539397643) (lf 102266796621982) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 1368227) (lf 129207314784459) (lf 132507057873101) (lf 13825064984)) (node (lf 12685025453) (lf 123709085524113) (lf 136904768684216) (lf 16241279011))))) (node (node (node (node (node (lf 548875) (lf 12483674170) (lf 548875) (lf 548875)) (lf 97318524510351) (lf 8855446076609772716176) (lf 16376496316)) (node (node (lf 7600842271574581174406) (lf 128657491050586) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12416639143) (lf 136903762043093) (lf 3522875)) (node (lf 50029859659787) (lf 1441222253529727008) (lf 133056612294818) (lf 3178861)) (node (lf 10773348927599370633250) (lf 1053962173398221003) (lf 16175177901) (lf 15435874328))) (node (node (node (lf 9597689991) (lf 119858981978166) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 133605361377491) (lf 3350935)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 8120639513) (lf 14698569931) (lf 3375433)) (node (lf 1286173) (lf 47834057990151) (lf 127558852821158) (lf 3277173)) (node (lf 8486322021408760414342) (lf 1679501) (lf 132506990739664) (lf 10469810204))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3522845)) (node (lf 47830836387863) (lf 12685107379) (lf 15101173917) (lf 3211609)) (node (lf 18144022470681) (lf 1035945575462789254) (lf 136904835915945) (lf 3473791)) (node (lf 15637881001) (lf 113813011087502) (lf 134156727763122) (lf 10604027934))) (node (node (node (lf 43432789794827) (lf 13825253454) (lf 43432789794827) (lf 43432789794827)) (lf 12416622771) (lf 972895731106496662) (lf 3326247)) (node (lf 963870386419851398) (lf 12685107373) (lf 12987084341976450662480) (lf 3359079)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 129758144512170) (lf 128652524994576)) (node (lf 1417261) (lf 114912858316945) (lf 66528306077785) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 14631157850) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 63228026200147) (lf 8658034785)) (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282290327) (lf 136904298930389) (lf 3408193)) (node (lf 85231410240267290920763402) (lf 614467) (lf 958565) (lf 3285391)) (node (lf 1482925) (lf 5436448843) (lf 62129722695761) (lf 16643981336))) (node (node (node (lf 10134610055) (lf 128655075131446) (lf 10134610055) (lf 10134610055)) (lf 797232803100295312) (lf 981902380739747986) (lf 3547567)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 101717040857256) (lf 15101288661) (lf 3440975)) (node (lf 17044242358287) (lf 98531217821732469624815622) (lf 1908841) (lf 3375481)) (node (lf 3825541159) (lf 44535523106831) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 48934106587159) (lf 3473695)) (node (lf 47830836371475) (lf 12550758555) (lf 1008926177527169180) (lf 3473755)) (node (lf 18144022437905) (lf 5973352521) (lf 136904835670185) (lf 85771570872336)) (node (lf 58827831877675) (lf 53331750412361) (lf 66528306159669) (lf 133051511095326))) (node (node (node (lf 113809185431691) (lf 133054732320846) (lf 113809185431691) (lf 113809185431691)) (lf 16443187381) (lf 53332287348821) (lf 3211569)) (node (lf 84628054252200188107210772) (lf 851282596235411612) (lf 12987084341976047943712) (lf 3506535)) (node (lf 123705863938193) (lf 58829979639883) (lf 1941613) (lf 10603446296)) (node (lf 4094042157) (lf 132506252353743) (lf 13872528070710125068344) (lf 15033720928)))) (node (node (node (node (lf 89070240874630) (lf 15704899690) (lf 89070240874630) (lf 89070240874630)) (lf 1450033) (lf 63228026183699) (lf 1056865)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 3825655833) (lf 1117012018962530504) (lf 3547567)) (node (lf 120407194820755) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3482023)) (node (lf 56628540137479) (lf 5436448781) (lf 13577380161132188991568) (lf 11678220316))) (node (node (node (lf 13355901063) (lf 12482797626) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 7852433491) (lf 3178773)) (node (lf 46731190542357) (lf 33539064487979) (lf 1794261) (lf 3162451)) (node (lf 10551960965571011592206) (lf 127008023060679) (lf 66527500754985) (lf 3539321)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 11678236702))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 12617996333166656798742) (lf 3195173)) (node (lf 84023517546404981246148614) (lf 4094124085) (lf 6510338079) (lf 3375457)) (node (lf 53328528793617) (lf 14027399367) (lf 1925227) (lf 11678122000)) (node (lf 129204361732267) (lf 62127843434513) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 96217938911371) (lf 14362124374) (lf 96217938911371) (lf 96217938911371)) (lf 30239992635415) (lf 66526426882073) (lf 3408183)) (node (lf 50029859676187) (lf 1499311) (lf 123709555343520) (lf 3260777)) (node (lf 352291) (lf 99740291179273090748661770) (lf 13429720636300764741676) (lf 12214255640)) (node (lf 11879686315) (lf 123709085556881) (lf 136905574121688) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 7583703081) (lf 120410953392339) (lf 3227907)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 3825639449) (lf 1558297154224275530) (lf 3293509)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 128108608643271) (lf 3424627)) (node (lf 127005875314855) (lf 13758980237) (lf 132507057856721) (lf 113260167282716))) (node (node (node (lf 109962438189190) (lf 123157785346106) (lf 109962438189190) (lf 109962438189190)) (lf 63225878470707) (lf 14564368595) (lf 3522841)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 1794205) (lf 3424599)) (node (lf 10805829775) (lf 127007486173319) (lf 136905372803303) (lf 3359103)) (node (lf 15637749927) (lf 114363102478534) (lf 134706483716307) (lf 113260301500446))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 3825639445) (lf 118211661586583) (lf 3326245)) (node (lf 118209782210711) (lf 4094074909) (lf 6376054863) (lf 3539297)) (node (lf 53328528777241) (lf 14564335817) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 6862972516324592599178) (lf 62128917192721) (lf 16712114389) (lf 548899))) (node (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 1396146674501730326) (lf 53332287234073) (lf 3522871)) (node (lf 50031738724379) (lf 4094107697) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 1400995) (lf 129207314800843) (lf 132507057873069) (lf 14362001432)) (node (lf 15906250925) (lf 132505178546321) (lf 1121530463204868280) (lf 16241680498))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1425475) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879702695) (lf 1728595) (lf 1056863)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 12416639127) (lf 123709622509769) (lf 3277117)) (node (lf 50031738740763) (lf 1441222253529661472) (lf 827491) (lf 3244397)) (node (lf 1417379) (lf 981897982156300426) (lf 132507057627309) (lf 15704342552))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 120410953375891) (lf 3449251)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 66524279021593) (lf 14698504347) (lf 3195211)) (node (lf 10478020867438799962132) (lf 56630151012359) (lf 1044962122311188646) (lf 3309941)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 132506990739632) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 2007253) (lf 3359007)) (node (lf 47830433718279) (lf 12685107371) (lf 1843357) (lf 3359067)) (node (lf 18144022470673) (lf 1646665) (lf 136905372803273) (lf 3506559)) (node (lf 15637749897) (lf 1712209) (lf 133605831098546) (lf 126454441230366))) (node (node (node (lf 43432789794823) (lf 126457662455886) (lf 43432789794823) (lf 43432789794823)) (lf 12685058227) (lf 118761685827734) (lf 3162411)) (node (lf 31337759301653) (lf 12685107357) (lf 12987084341976450662432) (lf 3408231)) (node (lf 6509830169) (lf 1663051) (lf 129758144315562) (lf 133050571571216)) (node (lf 3288703019) (lf 123709085573321) (lf 66527500640313) (lf 14630469667)))) (node (node (node (node (lf 1204363) (lf 15033811040) (lf 1204363) (lf 1204363)) (lf 11745452175) (lf 63228026216531) (lf 1056889)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515577) (lf 136904298930377) (lf 3440961)) (node (lf 120407194837147) (lf 680003) (lf 1892455) (lf 3375473)) (node (lf 98967590600866) (lf 7315497035) (lf 62129722695729) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 1080961229026328720) (lf 1089990970819895442) (lf 3383707)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 136351858475188) (lf 15101288653) (lf 3457359)) (node (lf 10551960966121102983190) (lf 118211393167559) (lf 66528037642343) (lf 3424633)) (node (lf 7046766631) (lf 43435743043599) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 14630469699) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 47834326425623) (lf 3490079)) (node (lf 30238650327047) (lf 102816351084699) (lf 6510338139) (lf 3490139)) (node (lf 2214846489) (lf 7047094345) (lf 1080992019110232232) (lf 86871082516496)) (node (lf 58827831861259) (lf 62127843434569) (lf 13724904574675183108148) (lf 136350046027806))) (node (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 53332287348809) (lf 3162419)) (node (lf 84628054252200188107210760) (lf 1532087) (lf 15101272273) (lf 3539303)) (node (lf 88521290514576) (lf 50033081278475) (lf 62129722712141) (lf 286744)) (node (lf 3288702989) (lf 123709085573265) (lf 13872528070709319761976) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 16107552880) (lf 1006706695) (lf 1006706695)) (lf 3288702993) (lf 102157552558725185994768402) (lf 3162371)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 8120639543) (lf 1117015867454554312) (lf 3178821)) (node (lf 120407194820747) (lf 1679561) (lf 1612345848116297766) (lf 3506545)) (node (lf 10846928731713944436742) (lf 14027432139) (lf 13577380161132188991536) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 113262180548666) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 7852466261) (lf 3277077)) (node (lf 10182981059645284720658) (lf 33539064487963) (lf 14698586269) (lf 3342675)) (node (lf 10805829787) (lf 127007083520135) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 15704342595) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 12617996332616565440534) (lf 3227941)) (node (lf 118208171532435) (lf 4094124077) (lf 6376087639) (lf 3440993)) (node (lf 6509830175) (lf 14564270279) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 129204227498123) (lf 62128917192781) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 113810124955787) (lf 128657222615126) (lf 113810124955787) (lf 113810124955787)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3424567)) (node (lf 32437539397651) (lf 1499295) (lf 1859683) (lf 3309929)) (node (lf 417827) (lf 120410416455883) (lf 13429734148748914294828) (lf 12482723864)) (node (lf 12684992683) (lf 132505178579089) (lf 136905574121656) (lf 16107044899)))) (node (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (lf 7583703057) (lf 133605092925651) (lf 3285391)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 8120639541) (lf 1558297154224275482) (lf 3342661)) (node (lf 8043492070650799079562) (lf 1630279) (lf 128108608643239) (lf 3473779)) (node (lf 127005875364007) (lf 1712333) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 63225610002451) (lf 1745107) (lf 3293467)) (node (lf 30238247673875) (lf 1414163272303001626) (lf 1843413) (lf 3473751)) (node (lf 10671546511) (lf 127008023044231) (lf 132506789404873) (lf 3383707)) (node (lf 12416589993) (lf 936862535504150670) (lf 134706483716275) (lf 117658348077086))) (node (node (node (lf 17043571204107) (lf 117661569302606) (lf 17043571204107) (lf 17043571204107)) (lf 7852204085) (lf 118761685926086) (lf 3162407)) (node (lf 118209782145159) (lf 4094009373) (lf 6376054815) (lf 3162467)) (node (lf 2214830097) (lf 15638077641) (lf 130307900334283) (lf 123154966773776)) (node (lf 8633913991695816810658) (lf 101553901350691461164236816) (lf 16712114357) (lf 1335363))) (node (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 1396146124410372118) (lf 66526963769369) (lf 3359035)) (node (lf 32437673615379) (lf 4094107681) (lf 133606435250403) (lf 3457387)) (node (lf 1466531) (lf 120410416439435) (lf 15906726093) (lf 14630469656)) (node (lf 15906349229) (lf 132506252353681) (lf 2007277) (lf 16643981347))))) (node (node (node (node (node (lf 1138823) (lf 13825851470) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 50033618231379) (lf 25636634718)) (node (node (lf 88520417992841) (lf 133055537627226) (lf 88520417992841) (lf 88520417992841)) (lf 12282388647) (lf 136904298930391) (lf 3350935)) (node (lf 50031738707987) (lf 1441222253261226016) (lf 860261) (lf 3309933)) (node (lf 1417385) (lf 1053962173263995018) (lf 1080994218401956012) (lf 16107044888))) (node (node (node (lf 11208302727) (lf 12214640694) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 133605092909203) (lf 3482023)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 136901614297269) (lf 120410684874907) (lf 3359055)) (node (lf 10478020867438799962124) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3342709)) (node (lf 1384489) (lf 1695823) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 1761367) (lf 3408159)) (node (lf 47832447000599) (lf 103916399648939) (lf 1745053) (lf 3391835)) (node (lf 2214846493) (lf 5973286983) (lf 136905372803241) (lf 3539327)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 2007157) (lf 128653464518686))) (node (node (node (lf 9961593089371192508422) (lf 128656685744206) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16443154611) (lf 118211594469526) (lf 3244331)) (node (lf 31337759285257) (lf 12685058205) (lf 12987084341976450596896) (lf 3424615)) (node (lf 6509830161) (lf 50033081294923) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 4094009387) (lf 132505178595529) (lf 13872528070710125199448) (lf 14631067738)))) (node (node (node (node (lf 1335435) (lf 1425509) (lf 1335435) (lf 1335435)) (lf 11745419407) (lf 50033618214931) (lf 8657969249)) (node (node (lf 7674638256168252850316) (lf 128657893703776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825655861) (lf 9150593986187843240136) (lf 3506497)) (node (lf 120407060603027) (lf 811075) (lf 57731273482311) (lf 3441009)) (node (lf 1368103) (lf 5167996941) (lf 62129722499121) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 1080961229026295952) (lf 1744981) (lf 3211535)) (node (node (lf 15944596496403) (lf 136355548954736) (lf 15944596496403) (lf 15944596496403)) (lf 136351858475176) (lf 1843419) (lf 3490127)) (node (lf 10551960966121102983182) (lf 127007486189767) (lf 62129454243913) (lf 3449251)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 64329148555315) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 12617996333166656897094) (lf 3522847)) (node (lf 47830836371463) (lf 846779546229620890) (lf 6510338135) (lf 3539291)) (node (lf 53328528793625) (lf 7047159881) (lf 1117020816129196200) (lf 9663963152)) (node (lf 10994520700901422022666) (lf 62128917192783) (lf 13724918087123332661300) (lf 1425443))) (node (node (node (lf 113810124972175) (lf 119861129461846) (lf 113810124972175) (lf 113810124972175)) (lf 31339772796967) (lf 66526963769431) (lf 3277107)) (node (lf 1269787) (lf 1532079) (lf 15101272225) (lf 3211625)) (node (lf 123156108132508) (lf 58829174300683) (lf 62129722712109) (lf 1335320)) (node (lf 7315267629) (lf 132505178595473) (lf 136905641238745) (lf 15436374118)))) (node (node (node (node (lf 2617319431) (lf 16241770610) (lf 2617319431) (lf 2617319431)) (lf 7583703085) (lf 102158438002440724053245970) (lf 3187075)) (node (node (lf 3422724115) (lf 15435874405) (lf 3422724115) (lf 3422724115)) (lf 66524279136297) (lf 1794139) (lf 3195205)) (node (lf 120409073901723) (lf 1745097) (lf 1612345848116068390) (lf 3359091)) (node (lf 10847144904496058220550) (lf 1679563) (lf 13577380161132188794928) (lf 102265050841116))) (node (node (node (lf 92368641532038) (lf 117660227125306) (lf 92368641532038) (lf 92368641532038)) (lf 63225878454323) (lf 5973385237) (lf 3211543)) (node (lf 10182981059645553156114) (lf 32439015923739) (lf 1794253) (lf 3359063)) (node (lf 88521357582479) (lf 127008023109831) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 11879653543) (lf 114912858300615) (lf 1666395641519685682) (lf 102265185058846))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074931) (lf 119311441748119) (lf 3260709)) (node (lf 118209782145171) (lf 4094124061) (lf 6376087631) (lf 3490145)) (node (lf 18143888220177) (lf 15638012103) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 129204361715851) (lf 53331750395921) (lf 16443662549) (lf 12482723875))) (node (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 1396146674501828646) (lf 53332287332377) (lf 3473719)) (node (lf 50029725442067) (lf 1433759) (lf 63229100089443) (lf 3342697)) (node (lf 811043) (lf 129206509478091) (lf 16175177963) (lf 548888)) (node (lf 15906218155) (lf 132506252353737) (lf 136905573990584) (lf 16107462768)))) (node (node (node (node (lf 2617434119) (lf 113261912113206) (lf 2617434119) (lf 2617434119)) (lf 11216124826914660876304) (lf 133605361361107) (lf 3293443)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 3825541145) (lf 1558297154224209946) (lf 3162439)) (node (lf 8043618172539944263826) (lf 56630151028807) (lf 128108608413863) (lf 3506547)) (node (lf 127005338427527) (lf 15906513101) (lf 132507057660081) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 16443416787) (lf 3375389)) (node (lf 17044108140551) (lf 1414163272302936090) (lf 15101239453) (lf 3490135)) (node (lf 720663361889681550) (lf 963883583378350214) (lf 132506789404841) (lf 3408255)) (node (lf 15637815465) (lf 114363102478478) (lf 134156727894226) (lf 119857371365406))) (node (node (node (lf 17043571204103) (lf 119860592590926) (lf 17043571204103) (lf 17043571204103)) (lf 4094074901) (lf 972895731106496662) (lf 3211559)) (node (lf 819742003734659206) (lf 11658617006051033448476) (lf 6375989279) (lf 3309923)) (node (lf 53328528777233) (lf 15638143177) (lf 130307900137643) (lf 9664503824)) (node (lf 8633859947400709554314) (lf 123709085573325) (lf 1117027414004367540) (lf 13825064995))) (node (node (node (lf 6420178585566483398790) (lf 14630559834) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12416639155) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 50029859659795) (lf 4094042145) (lf 128658297348258) (lf 3506539)) (node (lf 1859747) (lf 129206509461643) (lf 15906726061) (lf 15033171992)) (node (lf 15906218125) (lf 8855446076609906966728) (lf 2007229) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca459c42308b9 0x8743a948b58a12 0xf3c26883ae916f 0xc2418785129173) (w 0x5c40bb85149177 0x22fe1ad831a917b 0x23061e18353077d 0x1b8a461c8b70b31)) (q (w 0x1cf432248c58e7a 0x4b4463c6890c8b 0x223429688949193 0x233639e86889197) (w 0x22bc448847d0f0d 0x2346082812c919f 0x1f3442384cd02aa 0xf8c1df48d39112))) (q (q (w 0x18ac34848d580e2 0x1a3a46bc3070d23 0x236632683070c52 0x1a3446dc72f0e59) (w 0x1cb4397870e91bb 0x237e082883a8e1f 0x1b52470c4fd0a41 0x13a4396c72d0e5e)) (q (w 0x239629685e691c7 0x239e4408105107d 0x4c4474c6450da5 0x18b439d860691d7) (w 0x23b639e872a8c5b 0x1b4c477c73d0e75 0x23ce27488f18c0e 0x144c47ac8c50e55)))) (q (q (q (w 0x19f247bc52d11ca 0xf6c3a6467d8e7a 0x189c37448f98f92 0x1caa47ec51911f7) (w 0x23fe30388ef91de 0x1dea476c8ed0ce1 0x6ec2a8490188fa 0x241601583c09207)) (q (w 0xf04483c395117d 0x242e39e870c9213 0x24361f183e90635 0x1c12487c62b0c9d) (w 0x60c2b986550e52 0x2446239877e8ae7 0x1d1a489c7450c0d 0x193e32786070c56))) (q (q (w 0x1e7a48ac2d70f51 0x4ba48bc30305ae 0x246e0aa8919820a 0x230a484c9090785) (w 0x134c3df48c38a5a 0x13643e0491d899a 0x1d7248ec91d10fa 0x166248fc15502a2)) (q (w 0x1c3418384e90bca 0x4a2f2c6890da6 0xf02490c17d049e 0x1cd4336492387da) (w 0x60c12086510cdb 0x249614a82768483 0x249e1a9835b08c9 0x1b8e2c9890b0dc5))))) (q (q (q (q (w 0x242e0a780c10261 0x180a494c26304a1 0x1a22495c1f503ee 0x15dc2d1492d8cfa) (w 0x24c621d8906925f 0x1582499c5d10b85 0x231c09849358aee 0xfac2794937860a)) (q (w 0x24ee2a285f29273 0x1a3c49ec6d90dad 0x1ab638986ac927f 0x1f024a0c3f709e5) (w 0x184c3bf49438c26 0x1abe36c86ae928b 0x19d24a3c6130f41 0x23a427346258c4a))) (q (q (w 0x252626a87be8ceb 0x1b4c362c73d0d89 0x253631486809297 0x191c33fc7390cfd) (w 0x25364a686cc929f 0x21f24a8c6131075 0x1f9c00949538c26 0x25563f580128fcf)) (q (w 0x195a3ecc7d90025 0x2d40c186350e16 0xc4c311869c816b 0xf9418d46358cb6) (w 0x256626084bd12af 0xcdc1dd495b89e6 0x257e3a0860692bb 0x13044b0c4bd0635)))) (q (q (q (w 0x259649f830492c7 0x259e26884db10e1 0x25a6430807d1019 0x133c42e807d1011) (w 0x3408f496992d2 0xf7c18d411f8242 0x1eec26e885c8243 0x137c26d87bc92d7)) (q (w 0x1cf4338496b92d6 0x19e24b6c6890ce3 0x193413d896f8c52 0x25ce39786ba92e3) (w 0x25de22989758c92 0x1cac4bcc73d0d6d 0x25f6312864892f7 0xc6a3eac7d50025))) (q (q (w 0x11bc418497f896e 0x1b4a4c0c8251042 0x18a4326498392f2 0x209414a88948c9b) (w 0x18a436b84e6930b 0x90c30e866e8c53 0x1a54189461d8cae 0x60c311865a8cdf)) (q (w 0x196e2e885f68c47 0x261e26e84cf0f81 0x1ce03a8073100d 0x17024c4c5810b45) (w 0x13f42b1498b8ba2 0x263e39e86a6931b 0xfdc4b149918da6 0x265639c86c69327)))))) (q (q (q (q (q (w 0x264c3e449978d72 0x266e30687cc9333 0x17e44cec54512c5 0x2686306887a933f) (w 0x192a4d1c5d10be5 0x183c44a49a58d5a 0x16042d349a78c12 0x184c30688949353)) (q (w 0xeec027807e9357 0xe5c18d49ad8782 0x4c24d8c3bb135f 0xf7c4d8497792ee) (w 0x201c26f87b287bf 0x25264a487bc9363 0x252426e84d910dd 0x26ce0ce85269293))) (q (q (w 0x181c18288cd0e75 0x20fc16b87a4919b 0x1eac16b8844936b 0x26e62968516936f) (w 0x4a46cc8d90261 0x1f8400949bb8fa2 0x21c426987bc8fc3 0x134c3e24987930e)) (q (w 0x13dc3e349bd911a 0x223a4e0c7cb137f 0x134c44989c389ee 0x134c3d849c59382) (w 0x3cc43e47eb8fd6 0x6ec2d449c78f42 0xd742a749c9836e 0x1d124e5c5a70b4a)))) (q (q (q (w 0x193c09847458db2 0x224430588ae939b 0xd7c2d449a7934e 0xe5420149cf86b6) (w 0x27461e083c306b6 0x20624e9c6270e21 0x15924eac80908de 0x17b24ebc1f503fa)) (q (w 0xf02387c5930e1e 0x62415649d98676 0x1cbc38d42ad855e 0x1c6e1ca8386855f) (w 0x1c5a4edc3c10786 0x6f411547178e7a 0x277e20d831a93bb 0x278638c87390ce5))) (q (q (w 0xf024f1c72b0bd9 0x1a2418149e5878a 0xc0c49682bc93cf 0x27ae39a861493d3) (w 0x27b60c180050ca2 0x1c624f7c47d0bd5 0x84c2d347198e72 0x27ce151877e93e3)) (q (w 0x124fac2951155 0xd0a30ac6170c2a 0x185e1e183bf06a6 0x27de14982950f15) (w 0x117a4fcc2951001 0xa643b549fb863a 0x27fe1f3831a93fb 0x27ba315c62b0d05))))) (q (q (q (q (w 0x5fc28046838532 0x189e31386768a03 0x10024f7c37b0785 0x28062d285a706ba) (w 0x280e026804f0ad1 0x17b2502c295060d 0x278a275c4eb0e5a 0x14b42f649e38a5a)) (q (w 0x28262bb8562940f 0x282e26884d30f75 0x282c43084df0f81 0x283648e837b1417) (w 0x27a630282d713d1 0x134c3bf4a0f8476 0x134c3da4a118ed6 0x8ec2dc4a13904a))) (q (q (w 0x285e149877e942b 0x4a50cc4b312fd 0x134c3d947eb8fd6 0x134c3e34a1b901a) (w 0x1c4c37e4a1d911e 0x189e31386e8943f 0x1be2510c23b0579 0x14f42d146f98e72)) (q (w 0x28962b585a29447 0x1aca513c2130b51 0x13aa359c6950e6a 0x26ea275c3db0a5a) (w 0x12a203cc07900fa 0x22dc40a4a2986f6 0x28b63028a069457 0xc6a517c32f0781)))) (q (q (q (w 0x119c230832d0902 0x121419684649463 0x28d621184a89467 0xf0a51bc72f0dcd) (w 0x12c1df4a39866e 0x28f6196831a9477 0x119a51fc4ad0635 0xc6a520c031006a)) (q (w 0x249c2308a438882 0x1f41df4a45873a 0x292619683ba948f 0x1192525c35508c1) (w 0x6fc2a749319262 0xc6a0dfc5a30b4e 0x119a2a7c481090a 0x123418d4a4d8672))) (q (q (w 0x29461aa831a949f 0x28fa529c43d0635 0x11cc2f54a558956 0x8bc0c3822c94af) (w 0xe745298a44845b 0x6f4155422f865a 0xa3429585f8948b 0x296e13182aa94b3)) (q (w 0x17cc2fb81c30a99 0x297e09e83c094bb 0xf0a530c3e50241 0xfac1dd4a6380fa) (w 0x1dbe3b7801294cb 0xc4c00289eb0d29 0x8cc11c89ec8d2b 0x299e1fb831a93d7))))))) (q (q (q (q (q (q (w 0x202231ac6350305 0x202a534c80709b6 0x2032535c80909aa 0x1392536c80709a2) (w 0xf6c274496592ca 0x1c5636c871494df 0x16fa538c42308c1 0x29d620f8a73888a)) (q (w 0x17ca53bc37b0775 0x17da53cc54b0912 0x119a53dc5f30386 0x18740c14a4b9496) (w 0xb1616286028c3b 0x4b253ec3970951 0x191a53fc4dd0186 0x121c4574a818e72))) (q (q (w 0x2a0e309860d1122 0x23be30388ef0bd5 0x1cfa542c8f109c9 0x181c24d8a87932a) (w 0xd9c1b686949513 0xd741a985269517 0x2a3e27e85be951b 0x4c2548c48708c1)) (q (w 0x16e2549c27912fa 0xea54ac55b056e 0x704014c02906b2 0x2a6629d85a8952f) (w 0x260e229898309d1 0x2344363ca810d8d 0x1a52540c105093e 0x181a54dc40f080e)))) (q (q (q (w 0x2a7638987438e86 0x14ac2d446e98dd2 0xc1c2f68213153f 0x122c5274aa18546) (w 0x299e1f88a66949f 0x2a8e1b580f3093d 0x2a9636686d91225 0x126c37e87130d95)) (q (w 0x1c4e1b586fd8ab6 0x4b2474c8e909d1 0x238c2f64aa781e2 0x1da2471c52d08fa) (w 0xea554c749028a 0xee048808f0046 0x26b2047c33708cd 0x28ea4d6c3c1005a))) (q (q (w 0x252c2724a3b80a6 0x1b6438f494b893a 0xc1a555c6cd0b66 0x15f42b04aad916e) (w 0x1b5a558c377155f 0x29bc46187158e2a 0x2ace3a983db02ce 0x1dc255ac4231015)) (q (w 0x26441d74ab7829e 0x25bc35f499189d2 0x25f413c496f84f2 0x2aee2bd818c9573) (w 0x17dc53d8a5d04c6 0x2afe0638770957b 0x2b0630485771029 0x164a474c8e90259))))) (q (q (q (q (w 0x14fc2914ac3879e 0xf2c2744ac58336 0x13a41e78814958f 0x1cec39e86d30aee) (w 0x13ec2894ac98c0e 0x1d1435f4acb8dbe 0x23423a2c4530c0e 0x1cfc3034acd8c9e)) (q (w 0x1ecc56688028e7f 0x2b461728792959f 0x1dc2569c0c30ee1 0x1a741894ad588fa) (w 0x2afe55f84528d3b 0x1dc256bc1650ee1 0x13f45394ad988e6 0x170c144846095b7))) (q (q (w 0x2b3a56ec5d30906 0x2b3e3d984d9029e 0x252a327c64f0259 0x188434386b5082e) (w 0x53c05f80bb000a 0x1f3c4028771159e 0x4142668447085e 0x1dc256fc8030f66)) (q (w 0xbd456f4ae1959e 0x1ba42894adf807a 0x28c2374c8150a5a 0x2b5456f4ae38512) (w 0x92c0098ae3101a 0x20642eb85c3049a 0xc642d687d115ba 0x29ec55d8a5c95bb)))) (q (q (q (w 0x2b7e49485f69577 0x29456f82471575 0x174c24185c308c2 0x144c47a85ec9577) (w 0x23d640888150a5a 0xa64233831d0aee 0x37c03a83c295c7 0x2b8c05284590026)) (q (w 0x20043e884690ee2 0x175c2df84f50b86 0x15dc4fc88f488b3 0x139a47ac45d063a) (w 0x2b5447a4ae3878a 0x175c2df84f508b2 0x2b743e88abb1032 0x1b8c28944599016))) (q (q (w 0xfac40a852d0dc7 0x37c03a83bf078a 0x1174052831d0026 0x1164406854f1462) (w 0x175c2df85c309ea 0x1f4456e8abb1032 0x202c40883190ad6 0x1ecc0a78a8488b3)) (q (w 0x1bc2bb840291eb 0xc64234877111ea 0x166c2f948f589c2 0x174c47a8a5d1463) (w 0x122c5328a5c91eb 0x2aec47a880c9577 0xd0c1dd83c30ba6 0x3444908ae091eb)))))) (q (q (q (q (q (w 0x54c4794abb8f66 0x1ecc55d806b0ea6 0xab40e34abb878a 0x166c2cf818d0072) (w 0x4c20182490af6 0x69455d807500de 0x138440487d11002 0x54c542403993aa)) (q (w 0x1cc03587b30ea6 0x170c01c824d0026 0x175c1d383190fa2 0xd0c1dd83c313aa) (w 0x2a74388403991ea 0x299440a852d0b26 0x23d440c8039101a 0x29ac1a183bb078a))) (q (q (w 0x202c408856b08b2 0x14b41e7870e8073 0x135c0b28ac880e7 0x11a42a7880d0ee2) (w 0x260a0d2c31908ba 0x71e3b880c702ca 0x14ac2f98469157d 0x1cbc35d86e70a26)) (q (w 0x135c40086070e82 0xab62e988110642 0x135c3d98ab71591 0x11c43b8445985ea) (w 0xab615684590d77 0xab4406848b1579 0x174c2df85c309ea 0xf3c37142ad8fa2)))) (q (q (q (w 0x1b6435f44598a5a 0x1b8e06887448d7f 0x15dc374c6e91021 0x135c2eb85bf09ea) (w 0x202415688190642 0xe44038341034a 0x1d1a01cc8111016 0x181c16081a58c56)) (q (w 0xe62598038855b 0xd04052837f0025 0x1eca387c45d08c2 0x1574539471185e2) (w 0x19ea01cc0390e8b 0x9e43a3867b8d26 0xcc23048f58c0e 0x594542498388ba))) (q (q (w 0xefc01783ba953b 0x2aee47884e2956f 0xf0a55ec6bb1011 0x293419c8abf8056) (w 0x200406e84669593 0x1cc22c8299063a 0x201c40687711032 0x2b24234854f0906)) (q (w 0x71a039c3191306 0x100c03683c3063a 0x15dc18c8ab7078a 0xf3c0e34403901a) (w 0x200420188070642 0x20342bb88151022 0x1ecc0618ace838f 0x71c12582f50ee2))))) (q (q (q (q (w 0x1cc40485c3101a 0x20542eb85bf09ea 0x15ac40880390aee 0x11a452e89d4838f) (w 0x1cc4b1880d038e 0x20542eb85bf09ea 0x20442b580390aee 0x16fc27a807314d6)) (q (w 0x15ac2bb85d7102a 0x1d1440580391022 0x203201ccadb0966 0x205452e860f149e) (w 0x174c2df84fd0aee 0xc6401c8ac11032 0x260c1a0845c8073 0xeec55b834280e7))) (q (q (w 0x100e15485f8838f 0xc6a22cc48714b9 0xe601c87458afa 0xc6a560c0d10259) (w 0xa8c3b84ac98742 0xe42be8a52959f 0x2b6e29685128073 0x150c29181b90bf1)) (q (w 0x2b8613f85c095bb 0x2b962a1819b0a45 0xc4a573c27f0555 0xf3c55d46998d32) (w 0x148c01a833e9577 0xcec2944ae98a42 0x1484481852895d7 0x2bb64b1880c9207)))) (q (q (q (w 0xefa577c53b0be5 0xddc2b2804d073a 0xb1449581da95e3 0x15943e88af10ba2) (w 0x2a12162c03906ee 0x1dc4264879302b6 0x1334162807308d2 0x286440542c58636)) (q (w 0x13644e642c5858a 0x12b40a087b31016 0xefc279805b0276 0x1cc05c8a6106ee) (w 0xb14406848708c2 0x183c57642c58636 0x2bb61bb81c6895b 0x200a578c31b14c2))) (q (q (w 0x1b445654af385e2 0x1454d861f0a5e 0x114c1b6840f0032 0x1adc45c83b3089e) (w 0x1b6439e86eb0d4e 0x133c27186d70da6 0x203440383cf0642 0x130423481c71016)) (q (w 0x29741cb839d1432 0x203c3e788050ba2 0xe2440885530b5a 0x12b416288090636) (w 0x13d428942c5902a 0x1a9e082849e895b 0x144c18e849508b9 0x181c3a0872f0dce)))))))) (q (q (q (q (q (q (q (w 0x1a6e34d83128d6f 0x144c2e384f50b7d 0x1cbc39586e711ca 0x182439d87410e7a) (w 0x1b5e30486070a5a 0x23fc2f646e79032 0x158427a86b68e5f 0x133418d803906ee)) (q (w 0x1b5c40846b7901a 0x1ca36bc815099a 0x14b430486b7092a 0x204440a82c51032) (w 0xf8c55946b792c6 0x20443048377038e 0x201c19086d68e77 0x205440889d50e76))) (q (q (w 0x29ac404880b1032 0x2b6437346d79432 0x201c19088091032 0x29ac36b880d15e2) (w 0x286440586b71012 0x2054162831b1022 0x1ade54e8770858b 0x144c28c81ad0a71)) (q (w 0x168c2a3818c8daf 0xe5c1ce826513ae 0x1b9e2e885c30c06 0x1f44373839d037d) (w 0xb16162831b0072 0x4140798ad11005 0x1ace35983128dcf 0x15940ec828915bd)))) (q (q (q (w 0x260c052870f0026 0x7663e8848308c2 0x127a366c6d90d99 0x3ec1b282bd129a) (w 0x1e4c0c6880313ae 0xb4413282c314f6 0x1f443018441098e 0x29ac01c82310ba6)) (q (w 0x170c01c81d9092e 0x12a20ecc2c50ba6 0x1c44401470f8232 0x6960d286068e23) (w 0x3bc16682ad1005 0x8c42b284a90392 0x764259880a859b 0x34413c41d9858a))) (q (q (w 0x1cf62eb82c48e77 0x1c423a0c4410589 0xaf2388c0f301f6 0x200c38881a5834a) (w 0x131c16882c30f26 0x8c416280390c06 0x2642161c73d0b86 0x1ba40df83c515ae)) (q (w 0x206419082cd06ca 0x20344ea88091022 0x62c12842cd8956 0x2a408d81db05ea) (w 0x159425482c900a2 0xb3247fc37b096a 0x202c47f880700e6 0xe43e887410586))))) (q (q (q (q (w 0x13d42e181d9058a 0x1ca161c73d0b7e 0xb365368a690902 0x1e4c388815913d1) (w 0x200c4fc84bf0ee2 0x20343d982f105ea 0x23fc40584cd09b2 0x170c11882c3059a)) (q (w 0xb1401c87d10e7a 0xe12161c1d91032 0xb362b1856100aa 0xb0c30584bd1019) (w 0x76616281d91032 0xb0e3038a870939 0x1692162c44109e5 0xc841d7473d8a56))) (q (q (w 0x158453989ae8e83 0x76601c81d909fa 0x168a3e8c33708b9 0x1844e648ff8a76) (w 0x2756030812e9323 0x27a624e87110f25 0x68227fc17f09fd 0x5fc28141a182f2)) (q (w 0x76e0bd81da8a07 0x7820eec17b03b9 0x5ec0ef41e182f6 0x68e0bc81a283bf) (w 0x24a2128c17d04a1 0x1d403c492982fa 0x1e63088a8280eb 0x23920e8c17303a1)))) (q (q (q (w 0x141c29a48e58c12 0x173628585cc8a6b 0xdca195c3090655 0x141c29b43738616) (w 0x14e628385388a6f 0x90a2e7c50b0b9d 0x5c40ca424382ea 0x15d62848574832b)) (q (w 0x105220cc30d0831 0xc3420b4415861a 0x73e0b981ce882f 0xca20cbc171032d) (w 0xc2419343298612 0x13e60bb84f8864f 0x242a27dc17709f5 0x25a44c3490b89a6))) (q (q (w 0x1a0e305868292d3 0x23da468c4d911a1 0x183c53748f78c12 0x246e269891a93f3) (w 0x2a2a120c1750481 0x184c4b24a698616 0x29b61868a9a92cb 0x252a474c4d311d1)) (q (w 0xc541ef494b899a 0x238e30588e287bf 0x13aa2f2c60d0bc9 0x187c00244eb8c1e) (w 0x188631080048c3f 0x1230cc6190009 0x19440c140058c36 0x194632981828c37)))))) (q (q (q (q (q (w 0x60a329c6550305 0x19640c146558cae 0xc4e34b83128307 0x181a1a8c6a306a1) (w 0x1ce432046078e8e 0x18e636c86388c83 0x190a31dc6930c75 0x1cd436e46438d26)) (q (w 0x196639a869e8caf 0x199232ec7350cb9 0x1cdc35246658e6a 0x186639b86188d27) (w 0xc4a328c7370ca1 0x1ca437843138e6e 0x1a7e39487208d2f 0x194a002c7290009))) (q (q (w 0x1ca434c46538e52 0x1a8e38586f28d33 0x18f232ac70b0ca9 0x1b4430f463d8da2) (w 0x1a6e368869a8c3f 0x1882331c6870cc5 0x5e400946218d0e 0x5fe0bf801282f3)) (q (w 0x4a0bdc17b0025 0x614009417d82fa 0x1a1e3ee8012830b 0x4a352c7b10025) (w 0x1fec00946d18fde 0x1b763fb80128db3 0x4a378c7910025 0x1fcc00946f38ffe)))) (q (q (q (w 0x4e3a880128e17 0x632005c00b0319 0x440c6400f801e 0x63618784f88023) (w 0x63227cc30f09f5 0x141427c418d8a0a 0x13ee4b3896889f3 0x2a02390c4dd1581)) (q (w 0x1824461472989b2 0x1b8e26e86e28e6b 0x26ea39bc7110585 0xeea39cc3bf009a) (w 0x183440c4747863a 0x1e461cb8a528ea3 0x1aa23a0c36b0e81 0x19fc15e46a9932a))) (q (q (w 0x1f7614089288f63 0x1fbe007800b02f9 0xa8c3f9c2d70605 0x10ac05685c08fef) (w 0x1ffe2c081be8ff7 0x230e29885330c69 0x20024b3c62d0d11 0x25a606387b305ea)) (q (w 0x244c35f84510186 0x2a06363812e94df 0x25ee2f5897b08a1 0x29ca3d8c7b10c8d) (w 0x10fc2e24a73887a 0x1c4424f443f8b82 0x2a0e1b589130d9a 0xe1a543c12f0f65))))) (q (q (q (q (w 0xf041dd8a8b809e 0x2ace2e98aee9537 0xc1a560c405011d 0x29c2154acb92ce) (w 0x2b6602681de95a3 0xd941b5895d100d 0xc1c46e85ec95bf 0x169c2d182130a56)) (q (w 0x2bd631086b495e3 0x3c008800b1375 0x8c420285c295ef 0x906150824095f3) (w 0x2aca57dc0f314fd 0x14ec4c44afd8916 0x2c06206873695ff 0xeba581c41314d1))) (q (q (w 0x1a441814b05863a 0x12744cb8450960f 0x2c2620684730186 0x1baa4bdc0c712f5) (w 0xc84289849b0d9a 0x259c1814b0b86d6 0x1c1a183c092cf 0x71c1c38b0d809e)) (q (w 0x2c464638302961f 0x1ecc3b880f31611 0x2b3c1834b0982d2 0x2c4e05c8464959f) (w 0x25ea4b7c23b12dd 0x171c2d9497b8532 0x2c5e34d86f4962b 0x16ca58cc6210ded)))) (q (q (q (w 0x15dc1664b1b8e32 0x19443778534963b 0x155450f86bc8a6b 0xdac19084f7089e) (w 0x13c4dd46ef881a 0x2c8616b8966963f 0xca2591c26915ed 0x1182194c6210d42)) (q (w 0xc842894b25880a 0x22de45b8ace964f 0x1b22567c0f30585 0x2aac24d4b29855e) (w 0x2cae01784669557 0x1172596c52b0b45 0x126c18e8b2f880a 0x7a42ba4b319172))) (q (q (w 0x5844b24b338aaa 0x169c3c98213166b 0x180c1ce84c905a2 0x1acc20b4b378b02) (w 0x1ace1b58a88882f 0xec445c801d0655 0x8ec400432b879e 0x1a82544c2f51006)) (q (w 0x104c01f801d0c42 0x127c45c83b10656 0xc6a195c3cf0936 0x1e4c350c4c70992) (w 0x5942724b3981e6 0x2cf61138af69677 0x10b259fc1650605 0x2d06232845d014e))))))) (q (q (q (q (q (q (w 0xccc5a1c53d0a41 0x2d1e56a8818968b 0x16d2512c52b1449 0xccc5a04b4989ea) (w 0xccc2904b4b862e 0x2d3e27e8b44969b 0x2d461ab83530b45 0x2d4e2d3835d0b49)) (q (w 0x1ada5aac213060d 0x13f42b04b47968e 0x17b412e85cc96af 0x175c20e85be96b3) (w 0x179e5ac85e696b7 0x17025acc3330a4d 0x2d7e1228b5d8bb2 0x107e18d841f03b1))) (q (q (w 0x15825b0c4050b7d 0x22a5b1c57906f2 0xd5424a408b8736 0x2d9621289ba8737) (w 0x117234bc6970e09 0x24fc2724b678666 0xa2c2934b698606 0x2dae199853d1496)) (q (w 0x1ada088c1111469 0xd5c2914b6d95aa 0x2cb42894b6f8a52 0x2cd616b8b34965b) (w 0xb325b8c5fd0b7d 0x13f45ab8b73872e 0x2dde19e846496eb 0x4b25bccb5108b9)))) (q (q (q (w 0xd7c4974b7b8cea 0x15dc5bc8b7d86b6 0x2dfe2fe85a296f3 0xc1a2ddc5bb0c05) (w 0x16ec1664b818d12 0x204419086e88b77 0xe14006842a8dd3 0x2e160678a689707)) (q (w 0x2d025c3c321089d 0x2c925c4c31706a6 0x10142db4b8b8172 0x2e3e5c484f2971b) (w 0x2e3a5c8cb7d1281 0x202c5808809090a 0x258c26284af0f26 0x2e3e40b8b47101a))) (q (q (w 0x24bc166853d0a01 0x2a0c3c94b938aee 0x2034257880b098a 0x2c2445b4b95968e) (w 0x1a440a08b47101a 0x29a245bc8190c0e 0x4b42058413017e 0x1dc4079849d093e)) (q (w 0x1f3c40781690f66 0x8742cc4a698282 0x14b4534875307a6 0x22dc4048b4b1022) (w 0x1d0c32686cd13a6 0x204c5c988151226 0xd143c9880b172a 0x131425784f109de))))) (q (q (q (q (w 0xe9c5c789630982 0x206440b8b47101a 0x11a45698450916f 0x2c26541881295a7) (w 0x202c26287931722 0x2d1c4068963095e 0x238439a8810971f 0xfe41a98a831026)) (q (w 0x206427983c506ba 0x12bc40584c50f26 0x2d1c40688b712c6 0x2e3c40a874313a6) (w 0x31433181948e6b 0x114c37082a50532 0xc8427c85ed0a2e 0x238440886e90a5a))) (q (q (w 0x22dc2d688190aa6 0x257c46d8a3712e6 0x20243b88b09102a 0x11a4242835506be) (w 0x202c26287930e6a 0x2d1c4068963095e 0x101c2e640c5971e 0x195440987230d66)) (q (w 0x28ac10a8261125e 0xc1c181852b0366 0x11cc15188ef0bda 0x203c0b487710ea6) (w 0x236c0a085ad0f9e 0x2064303869112be 0x12bc40588b709e2 0xa965a3880d018a)))) (q (q (q (w 0x103c3278b85093d 0x1ecc56780f3080e 0x203c39f8995054a 0x1e4c0a083450f9e) (w 0x314257880b098a 0xa965a3880d12c6 0xa8c18182d715e5 0x1e4c0a088190ee2)) (q (w 0x3143038691098a 0x1272331cb47101a 0x1ecc079864f1716 0x50439f89950cc6) (w 0x202c262879309de 0x2d1c40680c5095e 0x2a12062c2a51012 0x12d418d42a58d76))) (q (q (w 0x2b5c15244b98972 0x194c33381d0854b 0x198e06c8b768ca7 0xf3c370c8f109cd) (w 0x14de58b85368dd3 0x2a2239ac0350341 0x1cd429048b785e2 0xd3c31a47358a46)) (q (w 0xccc24484649457 0xa345aa85aa9507 0x15142f985f90bfa 0xf141e78469102a) (w 0x24f406284e7150a 0x58430386911226 0x203450c84bb0f26 0xa0c39a4a899016)))))) (q (q (q (q (q (w 0xa0e2918add0bf2 0x168c0de8b3d0801 0x15e42b04acf8b4a 0x2c262a2831a95e7) (w 0x2c5e24484830635 0x2d3259ec5410a41 0x3745bb4b4d8a82 0x14841aa8ae8970b)) (q (w 0x11041ce88be971f 0x2e560de8af6917f 0x2e5e1468b5516a5 0x14da5b2cb6508b9) (w 0x14ec14145378366 0x177415385f49733 0x2abe1bc8aae9737 0x186c332c665039d))) (q (q (w 0x257c15785b2973b 0x202c2578a88973f 0x2e8656e8af69513 0x59c273893f172d) (w 0xe7456783fb0ea6 0x168c2fc85dd078a 0xe9c2bb853b15de 0x139a567c0c5101a)) (q (w 0x18b43698b9795ae 0x2e9640a83cf1747 0x17e2567c80d159e 0x15dc2a385a5037a) (w 0x15dc5b98560974f 0x125c2808ba516e7 0x20345678a89074e 0x2e960f9822a959f)))) (q (q (q (w 0x258618b831912c1 0x1b3420684c513d1 0x2b3c40b8a891226 0x2ea61ab896293d3) (w 0x258454484971682 0x2eae4f48809159e 0x2ab25d6ca67125d 0x13140a0879314d2)) (q (w 0x258c1a28b8909e6 0x244c344864d0d9a 0x205c54484970c5a 0x27a440485f9051a) (w 0x2eac5d68815018a 0x18a24f4cacf12c2 0xba457b4629878a 0xd1c1954a6985ce))) (q (q (w 0x22e43598abb081a 0x2014286853b102a 0x20341b580c50f9e 0x204c48986cd0d5e) (w 0xcae40b8a8913d2 0xc844048b2f0d65 0x204427b8513063a 0x205c4af8a370656)) (q (w 0x14ac54489e91026 0x2ab62c18ba08657 0x165c2c983490a6d 0x2ab440a83cf1172) (w 0x1784402880f0ad6 0xf1458245378a1a 0x2cc440a85a30a42 0x2d2c18d83890a6e))))) (q (q (q (q (w 0x1b34206840b1012 0x244c359870d0d5e 0x140c40b84970c5a 0x2a244f4881306d6) (w 0x17cc2ee85db101a 0x42a29bc0c50656 0xb3c31e86e70e22 0xadc40181cf0cd2)) (q (w 0x17cc2e385b50462 0x3bc0e481e9008a 0x104c24f85550ab6 0x1acc36682af0df2) (w 0x13dc489895f0e7e 0x31419585371022 0x27a4409836b102e 0x2d04404410b9512))) (q (q (w 0x42a195c31d0642 0xa0c062854112c6 0xa0e06289e90a06 0x7a436b86970ae9) (w 0x156c1a683910b16 0x1be41d785130aaa 0x257c39f86af146e 0x204427b832b1226)) (q (w 0xdac08589610506 0x178440789e91026 0x205c5448497018a 0xa0e2058b028217) (w 0x1dc2195c7190e7d 0x1b4c40684691676 0x162e08585378c5a 0x203231ec40d170d)))) (q (q (q (w 0x1dc431686d31676 0x1dc42348a6e8d2f 0x162c2438809081a 0x2a2440b810b018a) (w 0x162e1e285a68217 0x1b9e0ec835708b9 0xf442d382270ea5 0x10a42e24803878a)) (q (w 0x29be11385aa93d3 0x1e4a544c56b0c05 0x4b2534ca6902c2 0xe7418d4aad8182) (w 0x175412385c2959f 0x16fc20286b29607 0x12dc58b4b0589fe 0x2c165828812965f))) (q (q (w 0x2e52598c3c5172d 0x2e1e2d185a90af6 0x139c2c98a691511 0x18b4534c6d30e1a) (w 0x14ac53d880d079e 0x42c29b85d10be6 0x160c3014a89818a 0x205429d8b04972b)) (q (w 0x14dc2e885f31512 0x2c8a5d0c0c50216 0x200e2bb86031006 0x200c50c8ba11015) (w 0x151456b88f109ce 0x29ec4068a89102a 0x14dc2e885f70be6 0x16fa401c0c50216))))))))) (q (q (q (q (q (q (q (q (w 0x13f45a647fb8ff6 0x1b9c202873691e3 0x12bc40584c50f26 0x258c24685d10be6) (w 0x1b9e40180c50216 0x6a427c86570c35 0x145c28982dd05b6 0x1a2451b8303060e)) (q (w 0x2024190862d12be 0x16b43e7880f0dce 0x20442fb828d0a56 0x1e4c27981410a82) (w 0x17442f9835d098a 0x3140858963091a 0x37a28bc5531006 0x145c58246e7800e))) (q (q (w 0x17cc2a084af1016 0x200c4b1848d0ba2 0x1d1a062c0c50216 0xcdc290410b86ca) (w 0x126c1e2810a8a2f 0x1afc36684e3089e 0x201c31689130da6 0xc6a39bc40d018a)) (q (w 0x7dc0ed474786ee 0x204427b85129007 0xeec4ae8a89863a 0x1f44544845c960b) (w 0x6a431a4a89880a 0x87c328866a9647 0xce44828464843f 0x24162ed8a5c8cd7)))) (q (q (q (w 0x15f42bb8ba18636 0x257419685010ac2 0x131c18d4bab8776 0x1c4422e8793065a) (w 0xddc24d849f080a 0x126a5d5cbab06ca 0x2a2658283651512 0xc1c54281eb1455)) (q (w 0x200411a81550606 0x118445b82850f66 0x6b4202840b0712 0x14642d985b50636) (w 0x2d0427b831d065a 0x171c2ed828d1022 0x14ac2f985f90a2e 0x2eac40985031512))) (q (q (w 0x201c3e78805101e 0x18b43448497018a 0xabc51b89130d9a 0x24120d6c81712be) (w 0xf145d147cf862e 0x6b64068537035a 0x203e036806b1375 0x1aee40b86bb0e6d)) (q (w 0x202239bc4711675 0x6b640681ad0d76 0x1ecc0a988eb09cd 0x16c407813d0ea6) (w 0xdec1dd83c3078a 0x1aee05c80c5100e 0x5941ba8ae31609 0xc6c29586d3146e))))) (q (q (q (q (w 0x145c316895f0ee2 0x1aec4098503169a 0xcdc212841b08ca 0x201c40b88090fa2) (w 0x150450c46bb818a 0x203415286ba916f 0x1aee0d6880b0a6e 0x76c21282cb0951)) (q (w 0x19ac1df804d1376 0x17f41ae85f28597 0x15a40fb82cb1432 0x2d92165c37b0ac2) (w 0x2c14289837d063a 0x2862475c66b09ee 0x101422e8905865a 0x14ac2f985c70b66))) (q (q (w 0x205c40984f711d6 0x28dc1578b97078a 0xb2c316895f0da6 0x202c06288071012) (w 0x1aec4088501054a 0x6b629b880d035a 0x25743358b1f0781 0x4c43d942a5866e)) (q (w 0xa9405384648597 0xb2a152c7d1066e 0xb2e02d80b9027a 0x14de18b832d1681) (w 0x2bca026c04d077d 0x1cb427246bb86ee 0x6b45a3880c8e5b 0x23ae18b84ca835b)))) (q (q (q (w 0x28ae10b821b0c45 0x2a2629981910a29 0x4c2571c5b104f1 0xcb40ec4af381a2) (w 0x2c7e01681a0960b 0xe418d837716ad 0x2cee27e88f116b6 0x2b7c1658ac10935)) (q (w 0x1b1436d890f0782 0x2422560c3370da6 0x1f4404784830596 0x2ce43d94adf866e) (w 0xf0c1658075124e 0x2b0424d849d06ca 0x1b4c36286db121e 0x10142138ab5066e))) (q (q (w 0x2b5c36d890f15be 0xe5c52142cb901a 0x23841ae83ba956b 0xdec557841f065e) (w 0x2cc4152441f89fa 0x2b0602d83be854b 0x16fa56bc3570775 0x2c1422e4adf8ba6)) (q (w 0x2a3c21e87fa960b 0x174427e8b3b083e 0x248412682f8883f 0x203c036806f0b86) (w 0xf6c24d8753080a 0x18b44898a690d9a 0xdfc40580c5100e 0xeec1e0836506f6)))))) (q (q (q (q (q (w 0x107c52e835706ba 0x205440680c5100e 0x17442f9852b14f6 0x206434b8469035a) (w 0x201c16582a4883f 0x1a5c234880d018a 0x107c40981ad1032 0xa9634b880d157a)) (q (w 0xd94251849b1015 0xf6c3a9880f077a 0x18b44898a690d9a 0x174440a80c5100e) (w 0x16fc2e080ad080a 0x297427f835706ba 0x29ec295841f054a 0x203440c85d10be6))) (q (q (w 0x2b5434b8469035a 0x168a152c80d0d2e 0xf8429d895d0732 0xf841bb83ba8597) (w 0x1a5e1f089fe883f 0x15941f0866b0e71 0x109c20e80390636 0xf9c5244039960a)) (q (w 0x1d4e21384608e73 0x2e1a407c31515d9 0x204e2f985f90baa 0x26ec2a2837f0071) (w 0x2c14213866b1026 0xe6582841d0d2e 0x180c10982d112c9 0xf842c081650b4e)))) (q (q (q (w 0x204e2348b170ee2 0x1b6a4ffcb7d1485 0x59439b88d791ae 0x17d41098771051a) (w 0x16a239bc545139e 0x2cdc5214a69837a 0x202439b85d108d2 0x31440385d11026)) (q (w 0x76621e81d88e6f 0xc6c0ec84ff14e5 0x17cc2a28aef07c2 0x7e430141d98ba2) (w 0x160457b88138b4e 0x2d6c2e0831b04c6 0x29ec2fb803909fe 0x17442f9854515de))) (q (q (w 0x1cdc35b8abd03b2 0xa940d6880d1032 0xf0201cc0c5100e 0x6b619b895d1516) (w 0x76618a8319091d 0x2a6a152c0d111a1 0x2db4406448f865a 0x15042f940398072)) (q (w 0x1cde34d87248d6f 0xf0a545c34d0a25 0x7342ad4abd8676 0x119405387d095ab) (w 0xd7c4814aed866e 0x1afc38f4b058a42 0x2cde1978b3c9663 0xc1a0dbc1b70341))))) (q (q (q (q (w 0x1a2427485ed0b22 0x257c316893d11b6 0x1c542cc4b399226 0x2cf61ed89f91677) (w 0x1142198c3310781 0x10342274b47881a 0x2db61be89ba96cb 0x2e1e196842708b9)) (q (w 0x11524f1c62d13c5 0xafa5cbc49b132e 0xcb422e494d929a 0x2b4c4b44ba38846) (w 0x126c364897308a2 0x1dc41dd840d06ca 0x258c24283551012 0x314403896114c2))) (q (q (w 0x202c40b84690072 0x2b4e246896292d3 0xc541aa8b7d1535 0x14dc58088089757) (w 0x1e4c40b89631016 0x3144038969098a 0x17f42f949698072 0x15145d7c5a31603)) (q (w 0x20625d9c9631763 0x258c3b8848d0546 0x2384408852d0e5e 0x201c4b08a611536) (w 0x11a440a8315018a 0x123440c835506be 0x204601c896912c6 0xefc02d813b150d)))) (q (q (q (w 0x504388849f06ca 0x2984262879309e6 0xe4062880712c2 0x181c489890f0d9a) (w 0x1eca408c8111016 0x1c4409d849f1502 0xf041b2805b0282 0x202c5d6835714ca)) (q (w 0x2eac262879309e6 0x258453089631022 0x1c4601c80c5100e 0x2d4427f85fd0ff5) (w 0x1c4454d832d065e 0x25a44b183151022 0x314403896114c2 0xe601c84af0072))) (q (q (w 0x1ca2062c5dd0bed 0x184c40647118182 0x204645f85f28f27 0x2a4a4b0cad309e5) (w 0x184440a49698182 0x13bc5d948158072 0x1d443c984ef92c2 0x20544c988150072)) (q (w 0xafa01cc0390f26 0x262418d47938c56 0x189e3138512902b 0x17a24c4c0fb0939) (w 0x29c0bc4a81930a 0x75c2b24a878062 0x96c04c80b49527 0x6bc0f680e9086e))))))) (q (q (q (q (q (q (w 0xc140938125093a 0x1a4432186c50606 0x26616b86db0da6 0x109423383b90951) (w 0x3a61518830816b 0x15a20f6c15b0ee5 0xf8c1c343b989fa 0x129c1e144378786)) (q (w 0x2422253ca4d0672 0xce45d9c4650876 0xa8c5b44bb5949a 0x4043104b6988fa) (w 0x40c30f4bb781fa 0x12fc18d4bb981fe 0xa6c1814bbb8986 0xfd44d44bbd85a6))) (q (q (w 0x23561bb88d4977f 0xa454b81c50bf1 0x4400787d48053 0x2f061028526952f) (w 0xb60168207036d 0x16fa0dbc00b152d 0x1ed2103c4430876 0x30c3b9444385ee)) (q (w 0x2f0e27e8206952f 0x10aa5e2c0770785 0xe7c2b24bc78876 0x28fe2208a3e9793) (w 0x148a4bbc0c312ed 0x15ac2c54bcb8332 0x2f3603e83c08b17 0x113a568c43b15a1)))) (q (q (q (w 0x179a4cbc4a1132e 0x184c48945e78e6e 0x7141b0803a8e6f 0x6ec0d1403b8122) (w 0x68e1af831a8123 0x7163ea892113d1 0x248612385d50b81 0x1f524f4c1f90b4d)) (q (w 0x4ba5e7c0a31476 0xc6a5e8c0f309b2 0x2ada5e9c4b7065e 0x261c19c8465117e) (w 0x286448e4bd59416 0x2f6645f845c97af 0x2f5e50583e917ad 0xf02596c8fb1659))) (q (q (w 0x286a5edc33900da 0x282c5eb83c100e2 0x35c06e87ea97af 0xcb45eb4bdd930e) (w 0x247450c89871416 0x2f7e45f83ba97af 0xac5ea4be186fa 0x2f665ec8a7697ab)) (q (w 0x2f543f580771435 0x109450587eb8786 0x9ea5eac987123a 0x171c14685b313c2) (w 0x2f524f0c5f30bf2 0x24744c38a0b120a 0x1f225eac91d0946 0x27dc10484eb139e))))) (q (q (q (q (w 0x11a424489090f9a 0x2864259832d08ba 0x286c1798a1302ce 0x2474505898717aa) (w 0x13ae5eb874d0f82 0x2424293820f1359 0x286425988bf06be 0x26b619b8bd70fa2)) (q (w 0x261c50584eb0f8a 0x2d145824bd5923a 0xdd42818b170636 0x13ac3e28337141a) (w 0x261c20d84231416 0x22fc4ae4bd7923a 0x282c4c38bd717c7 0x2f5e5ea84eb0f8a))) (q (q (w 0x13ac3e283370fd5 0x261c5ea84251416 0x2a1c5b74be5923a 0xdd41be85030636) (w 0x2f5c2328be5141a 0x24745ea84230836 0x282c27587c5066e 0x2a1c23244eb930e)) (q (w 0x26b44c34a0d88ba 0x11724d6c91d1416 0x2f56505898717be 0x8ec50d82ef1075) (w 0x1ccc33d8a1b84f2 0x11a4302852b0bda 0x181627584d3112a 0x1cce4c3844108b9)))) (q (q (q (w 0x28b42b585a31121 0x19c450f872b0aaa 0x1ccc4838a1b0cee 0x26f444989c50c0a) (w 0x11a45ec8a1d135a 0x225414c83650172 0x2f845ee8a13162e 0x2f541ba8a1108ce)) (q (w 0x261c22e891d1416 0x5f2275c4eb09a6 0x171448480a50056 0x13fc5f084eb040e) (w 0x261c5ec845d08ce 0x24144d6891d1416 0x13ae48e89871416 0x18160c382211395))) (q (q (w 0x286233bc0c10efd 0x13ac2518a0b1492 0x1faa399c987123a 0x1ccc1ce831b065a) (w 0x13ac212841b0946 0x106e4c38a0b123a 0x13ae254843d159d 0x17142df826704a1)) (q (w 0x1c6e38d83c08e67 0x17123f5c9310781 0x99c2e249058846 0x1712133c4230b7e) (w 0x241e211826704a2 0x106a48eca7d1485 0x6ec0d0493185ee 0x202a4c3c5210a52)))))) (q (q (q (q (q (w 0x2ecc23349ad9262 0x2716149877c937b 0xc12505c1650ef9 0x2092508c2d702ba) (w 0x5643bf4a13942e 0x293421d8464942f 0x13344064a1b8672 0x1e824d6c931135a)) (q (w 0x24c44064a1d8976 0x1184525891c945b 0x292e19989869493 0x200e2b488030ac1) (w 0x1e6a526c35f0a4d 0x24c44034bb38976 0x14a25eaca2d09a2 0x1d420d4bd7866e))) (q (q (w 0x4f609e841a80eb 0x26b408980b509f5 0x1d409e841b17aa 0xa4c3b7407597aa) (w 0x2d40b08a0e816b 0x1bc40bf89070db2 0x201a05ac7d50fb2 0x134449880b5094e)) (q (w 0x3bc17882f5145a 0x26b409f8115021a 0x24c4404841b00ea 0x202205aca2d099e) (w 0x4f651684cf1262 0xf0c1df835309d5 0x26ec1be8115094f 0x134440340d981b2)))) (q (q (q (w 0x26b4516807501b2 0x2d420d813d1262 0x366199831a816b 0x44c09f80d51011) (w 0x24c420d8075016a 0x1d651684cf135a 0x132a05ac337130d 0x106a267c6030742)) (q (w 0x106a09ac075026a 0xf0a275c0750272 0x16da117c3bf045e 0x8ec13b44fb8e32) (w 0x8bc2128b6c8b6f 0x13345da880b1492 0x4d449884eb101a 0x28e43f5808e826b))) (q (q (w 0x14144f6422f866e 0xd5c23244cd861e 0x4d45ea44eb86be 0x1fae13482aa826b) (w 0x2472406c5f714f6 0x247623384610666 0x123a498c33308c9 0x4d2247c315124e)) (q (w 0x4f403a841b0276 0x4d629d852280eb 0x1df209ec3c5153d 0x175c2e1441b88e6) (w 0x26ee4b18074935b 0x258a507c54112c5 0x13f45394a2d865e 0x13dc4414a9f8636))))) (q (q (q (q (w 0x2f561ab834296db 0x29aa5ecc5db0bed 0x492535c94905ee 0x16d2057c0f7015e) (w 0x15142d140f789ee 0x158c2bf87ee97bb 0x29ec49482630592 0x2c5c3fd4bdf8bee)) (q (w 0x170416485690946 0x17d25f0c5d10b7e 0x2f7c5f089290346 0x17442e085bf015a) (w 0x159c16382508347 0x15f4301839704ca 0x15fc1718602858f 0x29ec49482630fde))) (q (q (w 0x81c0d145678bee 0x16fc05682c70ace 0x15a20d1c5d10b82 0xe2163c5630732) (w 0x34422845679362 0x1eec078879a9363 0x3c43d44bdf906a 0x158a5f0c8430f92)) (q (w 0x183c5614be58af6 0x73c30f86689587 0x3c00586d897cf 0x3c00587d897d3) (w 0x3c3524beb8022 0x177a5f6c0110016 0x2fbe30185df888a 0xcfa5f8c72d0bd5)))) (q (q (q (w 0x13f42944bf396de 0x2fde27e852297eb 0x158a302c5830c09 0x1df25fcc1d30afe) (w 0x16a25fdc88908fa 0x15dc2d24bfd94ce 0x30061b583ae97ff 0x180a601ca7b0555)) (q (w 0x13dc4144c058ba2 0xdb41b38a6c980f 0x180c1d0858686db 0x11844c180de8b0f) (w 0xfcc1fc831a94db 0x2b3e2228ace87e7 0x2f92604c57b0ac9 0x11f43b54be583a6))) (q (q (w 0x30360de85a49817 0x1652607c3cf09cd 0x16f42804c118a5a 0x304e32c861a8b7b) (w 0x1692567cacf0c05 0x160c4f44c158a76 0x2d4c11087b293d3 0xe742004c178b06)) (q (w 0x306660b8963182e 0x1a5a60dc2930ed5 0x2645424c1d8966 0x1efc04cc0fb09ce) (w 0x1d43e08613183a 0x1d340ae8c1907d6 0x1e341e287c30f5e 0x2b3c17187b705d2)))))))) (q (q (q (q (q (q (q (w 0x26260cc583182e 0x184c0b087c30f5e 0x26425987be8133 0xfd403a87c10636) (w 0x1edc3c68c1907fa 0x305c56782e305d2 0x180a04cc583078a 0x2c8a170c5dd05c2)) (q (w 0x14542aa81eb0716 0x287c183830309ce 0x11ec34886d311f6 0x2a14303862d0e86) (w 0xa343b581610c26 0x1ebc49085f71382 0x1d412987c30f72 0x16e2490c7c709c2))) (q (q (w 0x14ac4904c17855e 0x2bbc3e284ff0be6 0x125c265842f0882 0x1f02490c12309c2) (w 0x1efc3c6892112c6 0x16a42a28a190d42 0x15dc2b583a10bba 0x166c408492185c2)) (q (w 0x2a763098a9c9833 0x139260ec4e100ea 0x1dac309816511ae 0x17cc2fa8469051a) (w 0x235e2ee84e100ea 0x1f044b1848d0be5 0x2484109859d11ae 0x24862ee82e11832)))) (q (q (q (w 0x16a42fe81bd0bf5 0x123460cc5470b46 0x26662c489631332 0x29ec2fc85fd1819) (w 0x151c5344c1f8a8e 0x17d2611c8bf1843 0x307c45f8c2316fe 0x5943b54c1f8a8e)) (q (w 0xcae19585b49847 0x248460fcc1f17d9 0x8ec4e0832a9243 0xaa429187b50f8a) (w 0x2e9c2fc85030372 0x17443e585c70a8e 0x1d430989210f6e 0x29ea195ca7b09c2))) (q (q (w 0x26643e049c18bb6 0x17742f9432b8656 0xd2c23884169333 0x139411d83930166) (w 0x2bc093812509ce 0x190449e82bd1312 0x1a2c347867d0d8a 0xb5c07d83030d12)) (q (w 0x286435087bf0f1a 0x1d43e0861302ca 0xa9c3b587b512c6 0x15143e187b9051a) (w 0x1a2e2bb86028727 0x17744cc83930bed 0x24843db832b17da 0x16044f88b348657))))) (q (q (q (q (w 0x22fc220878d0636 0x258c03a87c10d42 0x11a449087b70a8a 0x84c46b43938656) (w 0x160452787c10b52 0x307c45f85a3117e 0x127a195c3930656 0xfec18d439386d6)) (q (w 0x2d04004834091af 0x2b840d14341885a 0x56c3b5442d89fa 0xd5447049218f1a) (w 0x15f45ab499986be 0x150c29149f186ee 0xcbc4f88a9e95c3 0x1cac4fe85e893e3))) (q (q (w 0x27c43dd84d70c5a 0x182427e85bf0b8e 0x24743df4a9f8f9a 0x14fc19f87c9153e) (w 0x6642918b6f0a56 0x27c427e8bed03b6 0x24745ba4a9f80aa 0x74c39a8357067e)) (q (w 0x2943da8a9f030e 0x2b4124824d0152 0x157c4f884fd0012 0x27c42af8b74923b) (w 0x307e53a831a953f 0x1a9419a8a9f06f2 0xb2402a84fd123a 0xcfc004842a8593)))) (q (q (q (w 0xcf421386a4923b 0xc6c1bc891c867b 0xb3421486a4923b 0xcf448e8315066a) (w 0x15416485c5087e 0xb264f884fd0abe 0xcf621483810d49 0xccc19a8b711706)) (q (w 0xb1c2b189f1062e 0x307c48ec4fd0592 0x2a7e27e82c9058e 0xe140038b5b067d) (w 0xb1c48e831b153e 0xb264f884fd0592 0x2d5c3a284fd16b5 0xf242f3433f8592))) (q (q (w 0x274c3958593079a 0x11cc22786bd12f2 0x16fc30484050ed6 0x10bc2bb85d70f92) (w 0x1ef4574852b0e8a 0x1ee43df84d7067e 0xc7427e85ad0f86 0x15ac3e689f10f76)) (q (w 0x1d1219fc2c916ae 0x13f41648b5714ea 0x75c3d9433f867e 0x113e27e82c90ad2) (w 0x25ea2f3c42916e1 0x1714202876b08e6 0x6643da8803049e 0x1f245f686090336)))))) (q (q (q (q (q (w 0x2d5c0fb85770bb2 0x1fec2e384fd0ad2 0x25ac22786a50bce 0xccc19a8b6f0f7a) (w 0xb245ab833f062e 0x66e4f884fd0f9a 0xb262e082450345 0x2fb42bf892b1319)) (q (w 0x68c2e0824515ca 0x66c122c4fd0ba2 0x261c5af8bec8337 0x6ec00381d703aa) (w 0x66c47084fd0a52 0x1a940cf81da83ab 0x16fc2e080ad048e 0x13f4294818b0bb2))) (q (q (w 0x169a0eac1d50336 0x74c3d943358132 0x14a40dd81d517da 0x7560cd88e109fa) (w 0x84c1e9808d0e99 0x18b438685950b26 0x1243df87bb09ae 0x1a9419e8a0306fe)) (q (w 0x17642df87b3033e 0x2fb4304835d06c2 0x15fc3e687c90aa2 0x6ec29582450aee) (w 0x15a40cd88e10a52 0x13f40ea85630ad6 0xcf62bf8bec848b 0x238429481bb0492)))) (q (q (q (w 0x13f40ea85630336 0x176419e4245848a 0x7542b182450b82 0x66c47085290376) (w 0xa2c232419b89fa 0x9161bd83be83ab 0xa2e1f68071077d 0x59430982931595)) (q (w 0x13dc47e8742867b 0x113e2068b96867f 0x24422ecc35d0aa1 0x11c444a45e788de) (w 0x21c22f3c5e70f16 0x179e2f3887b1202 0x1d163bc847110b9 0x1ece22e835700e5))) (q (q (w 0x21ee20286cd1311 0x1daa0cdc19b0f95 0xe1c46048fd818e 0x50c5564901862a) (w 0x1d340b387c09223 0xf3c40f491d923e 0x153c279491f905a 0x25e654b882092d7)) (q (w 0x29aa4bdc485147d 0x115c56849d3888e 0x1a9e26c86a693e3 0x2f723f7c0110fdd) (w 0x13744d84a3f87ce 0x29ae26a8b469363 0x2a8a54bc1d31811 0x135c3a04a9f89ae))))) (q (q (q (q (w 0x275626f89d48e83 0x2462551c35b1711 0x135c31e491989b2 0x2ab60a18afa8c7b) (w 0x2bca568c35b1755 0x134c39b4ae589ba 0x13360bb84cc8e6f 0x2cfa579c60f181d)) (q (w 0xc641ef4afb8c26 0x105e186841687bf 0x1c4a59fc17317cd 0x183c55d471389ae) (w 0x2d1e3058b689577 0x2e5a4cbc4d5132d 0x141c4614b6989aa 0x137626e89769187))) (q (q (w 0x2bc24bbc4db1615 0x18345504af18c1a 0x20400380829543 0x38400480e28103) (w 0x38626a8b648107 0x2bca071c4890a6d 0x134455d4af389a2 0x1ace26b86b29577)) (q (w 0x2d1a585c3151725 0x13542274b4782ca 0x1bbe26d86ee889f 0x19a5b2c2d71199) (w 0xe1a002c0050c62 0x2caa029c053094a 0x2408d46318056 0x3043ba411b800e)))) (q (q (q (w 0x2ff2595c2f31036 0x13dc28a4b71844a 0x2e261bd84a69707 0xd601a851f0121) (w 0x185a28fc3950709 0xd944cb461780aa 0x15424cbc3bf063a 0x76a5c9c52316de)) (q (w 0x2e5e2b1856100aa 0x1a925d5c65f0329 0x14a25f3c07b00ee 0x29ac438452997e6) (w 0x156a5f9c89310fa 0x1cb42f64c0986d6 0xcd62c183348e5b 0x162607c0a30239))) (q (q (w 0x10342d94059874a 0x307e239876a874b 0x5fa612c5df1729 0x309e005800f0022) (w 0x1a12614c01102f1 0xd7456b46858caa 0x14b42f44ad78a9a 0x2af603d8abc9857)) (q (w 0x260a616c4230b7d 0xe043874c2f8846 0x30c6515869c8e1f 0x118423383551485) (w 0x30d62398a6a9867 0x30de2ed84410bed 0x30e61ae835b0bf1 0x25da61dc7190b69))))))) (q (q (q (q (q (q (w 0x8ec13c4977881a 0x1dc617b8770987b 0x119261fc4af00e9 0x12144ad83c1026e) (w 0x2c3854137865a 0x5ea620c011001e 0x1f82621c0110016 0x1f86008800f0016)) (q (w 0x2464622c0f10f3d 0x13dc4bb4c47825e 0x1cd629d873492ef 0x21f2624c5d10be9) (w 0x3112625c86106d6 0xdac3944c45820a 0x344060877a989b 0x314630586e0989f))) (q (q (w 0x1dd4305847d1509 0x2552629c0751076 0x315600780110016 0x2c378815f0025) (w 0x1e320afc00f0022 0x1eea378c0fb020a 0x1e5a62bc4d709b2 0x313c4bc4c5981e6)) (q (w 0x316e060878292f3 0x3c008800b0da1 0x2fa60088be898bb 0x292262fc3ef0b51) (w 0xd7c4594c618846 0xd6c4594c6386ae 0xdf43d94c6586a6 0x170c28d80a502fa)))) (q (q (q (w 0x11145398c2f1166 0x28d4631831b156a 0x5f62118a7d18c2 0x2442631c0d104f5) (w 0x5343bf4c6781e2 0xa4c0a6830298d3 0xaf402281d098d7 0x9740c14c6d8576)) (q (w 0x37a637c50b0356 0x31c60068007054e 0x2282639c5dd1355 0xecc1d8832106d6) (w 0x184430688ae98eb 0x2b2e14a8aca98ef 0xeca125c24b0b85 0x253424f4c798642))) (q (q (w 0x31f63488afa98f7 0x2b1a63fca2b0e4d 0x67c5754ac788f2 0x320600f819695d7) (w 0x1dea641c9790f79 0x1c41224c85829a 0x322602d83c0990f 0x65a036c06d13b1)) (q (w 0x2a1a4ecc61b0cba 0x40430a4a8786fa 0x323629d85f49917 0x181a570c19915c1) (w 0x5544b347938f26 0xddc2b24c8f89a6 0x1592649c5791923 0xefa1bcc57906f2))))) (q (q (q (q (w 0x10fc2154c958412 0x33430a4c978b8a 0x326e0e482109933 0x1a8264ec53f17fd) (w 0x30c264fc58316a6 0x2d4c50c4c3187aa 0x328e15a88f49943 0x21c463388c715f5)) (q (w 0x329616b829300ea 0x179a653c05b1935 0x127427284051266 0x191c32289950da6) (w 0x21c408288d10c26 0x12ec262886f1292 0x179e3de883712f2 0x26241c780b3082d))) (q (q (w 0x26540938125015e 0x234439486470c82 0x12bc1a2886f1292 0x1dec4bc8ca512c6) (w 0x179c3ce82d701e2 0x208441b88730b5a 0x10cc2e740af8f7a 0xe3e32e861a824f)) (q (w 0x8c411d80af10f1 0x319a057c821106e 0x2e322f3c0f10f62 0xe2c34a47b18b8e) (w 0x12bc4a44b8d8862 0x15145fe4c6780ea 0x3340208b8c994b 0x127427284e70192)))) (q (q (q (w 0x4b409782c10d4e 0x191433e86c5127a 0x2e3608286890d1e 0x139416a84311645) (w 0xc1c1c5849d04ea 0x18943698c6b177a 0x19145c68b7b132a 0x1ca430986470c92)) (q (w 0xd14438810511a2 0x12ec35084c510de 0xa4c3f188731096 0x1e7416b85e684eb) (w 0x319c3bd897904ea 0x1ef44108837015e 0x2be17b87bd190a 0x9d6344867d1441))) (q (q (w 0x15144e78b0116a5 0x14641a485388bcf 0x15042fc43498a2a 0x169c4e78ac88a73) (w 0x1e7616284f30ef7 0x186c3f1c0fd1915 0x2b260648c989043 0x2c8e27984c3149d)) (q (w 0xc6a5c6c5771941 0x49c2dc4c8b8b02 0x1c9c0c681278b6a 0x63630d86230cae) (w 0x202232bc4fd0345 0x2a3451140af815e 0x32660568250951b 0x1dea650c5770b4d)))))) (q (q (q (q (q (w 0xfac2d4477b8882 0x14a627e85289953 0x15a45018051094d 0x11fa501c37b1006) (w 0x159223fc3130d86 0x2c22361c1f303f6 0x16162d385a90b0a 0x16141fac3f511ad)) (q (w 0x2bc17988088b0b 0x2c2610988cc91af 0x32ae13582690c05 0x1a82656c4f70b71) (w 0x32be32d8c4906be 0x288a658c4fd16bd 0x10d42e64cb387f6 0x15d22e6c5e90bda))) (q (q (w 0xfec2d4438d871a 0x17742c34cb58a7a 0x32e665986a0996f 0x2c8a65dc2f51291) (w 0x2c8a65ec3ed02d6 0x1e5265fc4bf14ce 0x1845724cc1852a 0x6dc2a3882c9987)) (q (w 0xc241868454836f 0x331e10c8306998b 0x2ae43904cc98522 0x1a1416f4ab981a2) (w 0x186a342c25705bf 0x152c2fc4ccb851e 0x7f40fc8c148a97 0x20a429d882c83fb)))) (q (q (q (w 0x333e2a18526999b 0x17d4220835f0921 0x8a42d444918bee 0x1dca668c3ef0a8e) (w 0x23f2074c9f701d2 0x310a47ec44712f2 0x17443fd4c43801e 0x32462be8c9099a7)) (q (w 0x112e366844b0939 0x335611382290fdd 0x193a66bc31d01c1 0x112e54289130896) (w 0x33663b382950ea9 0x1c5657987151585 0x2cee1e78b3b15e5 0x336e3d480f31109))) (q (q (w 0x188a66ec6150e05 0xc0c34e8cdf85b6 0x338e309887099c3 0x692225c1050895) (w 0x3ec3cd4ce58462 0x14ec2fc4ce790be 0x21bc068882299d3 0x2f463268bd099d7)) (q (w 0x1b844ca838b093d 0x2408e4ced8e7e 0xb44584411d800e 0x33be082881a9613) (w 0x34a678c53f0b51 0xba460240d38c6e 0x1a245aa46378afe 0xf7635883dc96ab))))) (q (q (q (q (w 0x20b2358c23b0349 0x59c3a54cf395e6 0xa0c24e4cf582c2 0x11bc2f64283893e) (w 0x146267bc613052a 0x33043d64cf98642 0x207c14a886c9983 0xba41738bea99f7)) (q (w 0x2c00886dc99fb 0x5843cd4cff801e 0x8ec20685b89a03 0x184c0b08b649a07) (w 0x1704056892896cb 0x42430f4d058b7e 0x102434a4d07820e 0x40c1b884a08813))) (q (q (w 0x342e0f98c429a13 0x34364208a9f0f2d 0x20fc4218c2b108d 0x343e3f78c969857) (w 0x1e1a688c149154d 0x5546114d1382ca 0x446138d0e9847 0x3c00587e69a1f)) (q (w 0x5243b44d158022 0x21b2490c921029e 0x211a68bc77908fa 0xa9c0624d1988fa) (w 0x346668c87749a37 0x139c68b83cf119d 0x262a68ec4e109ca 0x15dc5cb4d1f8fde)))) (q (q (q (w 0x29ac4ba88d09a43 0x34961e788f29a47 0x349e19b8b0508c9 0x1f445a58a8712b9) (w 0x145c58289030bb2 0x1192481cb93066e 0x2c6144a87866e 0xe6c2334b93801e)) (q (w 0xcdc484439b88c2 0x169c1cc8a9a9853 0x20e2694c33712ba 0x1e7a695c79701e6) (w 0x21da696caa711a2 0x1ea2697c78708e2 0x20da698c74b07b6 0x14a699c77508e2))) (q (q (w 0x7fc02c4053872e 0x7fe03e8be680b3 0x23f25f3c17118dd 0xb9467e48fd84da) (w 0x136e26d8c7885cb 0x3442600c4d71801 0x13646844c6f89a6 0x13462688ac698f3)) (q (w 0x3092563c6091821 0x5cc5ce4c118316 0x309618b8ca4973b 0x2cf2269c4d316f5) (w 0x135463a4b3d8c1e 0x2dee3098c8e89ab 0x13424f5c17513d5 0x135c1c944d18c16)))))))))) (q (q (q (q (q (w 0x2cee3078b3a8727 0x1612565c60d1595 0x135c1414585844e 0x31d61e884da8507) (w 0x136a647c1f71885 0xb1424944db8d5a 0x52c3a542c589e6 0x2aa6554876a8927)) (q (w 0x32963e481430f51 0x50e55481430925 0x2202249ccc51095 0x20ea67ec7a501f6) (w 0x20ea41bc83708de 0x1e1a396c8470e5a 0xc745894ca5994a 0x342610183be9627))) (q (q (w 0x2be44c44d118aca 0x34d633e86c5057a 0x240a69bc41d00e5 0x145c5eb8d270376) (w 0x349e07882bc9207 0x2c925b3cb670635 0x55c3a64d3988d2 0x50e0a18aa90f1a)) (q (w 0x22bc43b846f1121 0x20de41b884682af 0x2aa63788c450f7d 0x1e1a69dc15313f1) (w 0x5943ba4d3d8186 0x25fe196897e9a7f 0x11a4237846111ad 0x34644688bfa9a83)))) (q (q (q (w 0x17326a1c0b90ed6 0x193c3b54c7f98fe 0x10742e14d458172 0x352617980389a8f) (w 0x1da26a5c1550f75 0x1a926a6c16102ca 0x12ec3d64d4f82aa 0x2a1469c849c9aa3)) (q (w 0x193c05c89130d9a 0x5d40bb85b89a73 0x13602a804c82eb 0x350a656c40d1959) (w 0xa846634d4381b6 0x354e3ff831a998f 0x348450481f51821 0x5fc0bd8a089a43))) (q (q (w 0xc541cc81be9aab 0x354a1ccca9b0776 0x295a6abc31907c2 0x2fec5424a578546) (w 0x356e34b83ba9ab3 0x11f46a08d4311ad 0xbdc01c4d4188de 0x2a405585c49a87)) (q (w 0x59c0b287488157 0x354c275892e9abb 0x102620884089abf 0x217a6b0c2f518cd) (w 0x137e62b87bf09be 0x5343bc4c5785ea 0x28cc1ef831a9ac7 0x137c19c8a1b00ea))))) (q (q (q (w 0xbd46b080dd187e 0x286e18a896287bf 0x136635284d90fcd 0x351a6b0ca610775) (w 0x13c1e04d478bae 0x258c19683bb1acb 0x1d41448d4714c2 0xf7c06b84d909be)) (q (w 0xa2661f8cbb01b6 0x1d420e845b1ac1 0x1074530845b1aca 0x174c22c43df80ea) (w 0x1d451989ba9ac3 0x315c61f8cbb0512 0x121429b4289987e 0x137c65dc96318af))) (w 0x1d41448c67187e 0xf7c26c428985ea 0x3df88ba 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,193138594659002634868287946758),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(20,136903694803081),(22,100067437764751),(26,128106460790951),(28,1425502),(29,8597119583838905966732),(38,114363102224523),(41,15705137307),(44,130302598029450),(54,1040445877024596103),(57,8486475169637500305608),(58,1835103),(60,131955959718017),(64,927837191354318991),(65,117659959279767),(69,62871706699349633019265160),(71,1040449725517127830),(72,1049465169229701254),(76,1085482420772519966),(85,133605830647955),(87,117660227911766),(90,69823804979453883109982342),(98,136903694680245),(105,118477903405421912725274630),(108,1040449725651321031),(112,12618090910408166268998),(113,9187568539678377894089),(116,16644489273),(123,13651113095330943262770),(133,114363101438023),(136,8966104026352293486731),(141,837756402579759239),(142,981871590655615111),(143,981886983952629915),(144,1013426478418354376),(147,112443752355270242096021554),(154,1121528813870399654),(155,8302003221452285354143),(158,132502963167313),(161,86871888756769),(171,9150666047630171045977),(175,54408008319310177917214753),(186,203417369329699),(188,91819019944070),(189,94018043199622),(190,1094502817254269082),(191,124804368777350),(193,14905419600110310195234),(194,95117554827398),(198,503637843795665278203456558679590902759458),(202,1324087979945549830),(203,1324114368224616454),(205,1058472916629209118),(208,819750800968704134),(209,1121529913650462902),(210,4722789854223926706202),(214,70730683825120790760251596),(219,75264229273503114548084790),(223,9150670557827942711496),(226,601707171482019217629267410998),(227,8486466158589753508040),(231,1342104577746755594),(232,1342130966025822218),(234,972895730301067431),(236,1117015867454570701),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(246,819708462119526429),(254,1121528813870096557),(255,932341339932188702),(259,133605831155925),(271,277328793864097631546246447120),(278,131953275027600),(279,1040449725315334286),(288,2454453842596057850413397265711122),(289,11289920815357093109778),(290,1058466322915647630),(293,1099011913835569335),(296,837769598330101906),(307,1094498968963571893),(314,11843327642267988451354),(321,7017998479299016757760075512365062),(324,1499231),(325,1013423729169260689),(338,86441553801713007995387935),(342,4722789853673566847002),(343,3449203),(353,576512435457507354),(354,9150598488137800417440),(355,129207784546474),(356,9187577560622870315189),(357,9187564043225576104141),(358,8707921672962785788108),(367,247606446115881701997610811420),(368,136905036882101),(370,103915124400186),(393,14499591248083033849922),(403,12027664488512367419398),(404,2068998919981883390543564107759622),(405,1121528809910419486),(408,936862535436583047),(410,1085464278830661662),(414,436900844592824345),(415,38689869460746878073749542),(416,4908912642396202648349303235002568),(420,891425031574052344718489354278),(424,124523196739434889154707464),(438,2028466291749516073564784185065478),(441,12175328513094859710474),(444,1085496717511073962),(454,1639371844329496620),(455,10884029392041627942946),(457,1558304301049831450),(460,614091105900292572028834799814),(461,9150593985088197378198),(466,13651113095330339184727),(476,1094503917571096746),(494,119687788644910898784829456),(495,330790686491570176618807059618897067032671),(505,123709286916241),(506,132505379938449),(513,1121523865061089449),(516,19109680895795185690677187267669344262),(522,12470404365078758055954),(523,282280555275775397087943393298),(524,12470512453668838203410),(525,981851245260775511),(527,1085496716705767622),(534,9187577560622870356153),(539,579421832554398342737652990090),(543,133605831123122),(545,100067302621214),(549,316941969976580766387864338463),(551,4243161012353010024470),(556,75264635363109005894017224),(575,2434136767347830231678982132613144),(583,8634058129426230091926),(584,1121530462667980984),(585,1540348726613663766),(595,986402131404865678),(598,1612413468148555846),(604,14698479773),(614,29922832695026112912244742),(615,9003020034147788226716),(616,12987052816778052313120),(617,38689205256323997699883030),(618,827014676888993628745944915982),(621,15680196381248863199246),(622,26599578080260235488075790),(623,119860593147999),(629,128107534688406),(631,136905372737744),(636,194621209395299),(637,1878064824006098994),(639,15705358563),(640,16242229475),(641,16242262243),(651,1044962122311327951),(655,981899631557959818),(660,73450914551752541345202310),(666,2271889873848535090615370251567138),(667,8929206035155875651785),(668,1121523315305423032),(677,1121515067961442473),(679,123709622509772),(691,13825851550),(697,269902968788123804504984715298),(698,1639371844329504812),(706,1121528812594897041),(707,1099010266178748588),(709,132502963200081),(731,11437499272096421175334),(733,601710194387003692096840892604),(734,134705611301043),(742,931043344366741608341088698420),(743,1675405039931916340),(748,1117024664621293736),(751,136355885498548),(754,1020099166546597750554042433568),(755,136905372541104),(770,1117025214175502509),(771,28992077918),(778,14351864145614343323654),(779,69521130766643865874161798),(780,14499438098204019736582),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,1400676665629884486),(788,15828247737940170227744),(789,3547451),(790,27717009502),(792,118211594018951),(794,2028448957264014187371642338213922),(795,1121529913650028701),(796,3514649),(797,3547417),(798,103367400792108542938767439),(800,3416349),(801,3547421),(802,3383583),(806,3514655),(807,4722789838828884672534),(808,14499591230488700059682),(809,262473513392650549699564290058),(810,14794739135668052885538),(811,1121529913650503862),(812,3187015),(813,136905506881720),(814,3186983),(817,1040450275608092807),(818,1751932143837470730),(821,972895730972352647),(822,3186995),(823,14315123807345938333762),(824,3383607),(826,10589007612394208886816),(827,1008859096780365847),(829,3547447),(830,3383611),(831,3416379),(833,13872496542762679066649),(834,247606446115877198397983440924),(835,80273610948675),(837,134156593750204),(840,3547457),(841,3219787),(842,2028448957264014187361744988487686),(843,132505379938511),(844,14647165200672710262850),(845,14942313105852063088706),(846,15052993570294320398402),(847,3252597),(848,1638557),(849,3285353),(850,711649014735487006),(851,1558295503815794719),(852,2842959),(854,3481935),(855,3514703),(856,38689869402176441069002778),(857,576519582283087951),(859,1121530463137759433),(861,1085496717980852429),(863,3514711),(865,129206173704365),(866,3383643),(867,2842911),(870,3514715),(872,1035908187906162790),(875,7302553858654636807934968194465862),(876,1089951383434608754),(878,1080944184179867760),(880,576514084926259232),(881,4722762847470307696671),(883,819742003734659211),(884,4722875442960160907296),(887,284758853980834210783664201807),(888,711654509138894875),(889,1116972981198831736),(892,3416427),(894,32342381659918175750930474),(901,1053922586415644778),(903,1058466323049701515),(904,27505792780098339470565401),(905,3948044634570608992298),(906,4169450606599229530144),(907,3383667),(908,3416435),(909,70730204160228680669446282),(912,10551929453568162258970),(916,3357640720225304567830),(918,41210611589635994111928267528007516192),(919,4722911475605470642232),(921,8966135548799832473746),(922,75264524642109965081100456),(923,28723388447),(924,1085485721589465289),(925,11437373169657520209951),(926,132506990280809),(927,27918336094),(928,100949254004974105169363023),(929,28455207006),(930,963883576465236046),(931,1058462474557808840),(936,16644423809),(937,1094493471136465043),(951,80273610948632),(952,1302552),(957,132505715474608),(968,14161633480),(969,4722789854223926640666),(974,1085491219214500000),(984,1666466566462398514),(985,8597218685024632193230),(999,1121528264047395029),(1000,1040450275608510671),(1002,819735405792378934),(1004,837749804301860922),(1006,837771247530205330),(1008,927840490828922958),(1009,117570471193471488694116358),(1011,981864992377716826),(1013,103916265455784),(1015,98968060395688),(1017,11806492700365767835677),(1019,96718788480621196274278425),(1021,9003105606939157643476),(1023,9150670554527931408584),(1025,8670987639222433071242),(1030,1121530462130905270),(1031,8671005660219488985293),(1032,136905574121681),(1033,1099010816068944045),(1034,1085495067773894856),(1040,16616688732437931716369072554770653190),(1051,9150593984536695742522),(1085,15828256726447324356637),(1113,1094495120471548102),(1114,1639370194860736556),(1115,136904835915995),(1116,12322934001327489499206),(1117,196819561537603),(1118,196819561537571),(1119,1777873),(1120,113813011112078),(1121,2454431560583041301546289728946210),(1122,3383655),(1123,2629919),(1124,11843233051280771596310),(1125,9150621011627119288416),(1126,576512433376854048),(1127,1117024664016519257),(1128,10551947470165694996502),(1129,708176663915671796788658708502),(1130,1058459725644292241),(1131,14362820694),(1132,316941061880069820791631560718),(1133,3449209),(1134,3088705),(1135,8264979067335235330075),(1136,1094503917638443206),(1137,2454451367624149564049094705676313),(1138,13872496542763753201752),(1139,8486484160886587252763),(1140,316941969755170267668999782422),(1141,1008926176990273692),(1142,3088695),(1143,4722911482202540408888),(1144,9187573052624927908041),(1145,4722803383716452892704),(1146,4722789852024635015190),(1147,36574286196931022469922886),(1148,8855148803293056737310),(1149,3481959),(1150,86867257516055),(1151,1121528814205984976),(1152,8634058125027780444298),(1153,74962330121229603585056975),(1154,1094498968963571890),(1155,73450582456316567458594962),(1156,977397681265098894),(1157,10551974489564368805902),(1158,116562259992721),(1159,3547423),(1160,86441664338046867269173273),(1161,28723642462),(1162,1080949679992578107),(1163,792347517355773034457127649312),(1164,10551947470165694996494),(1165,10551974509357457203214),(1166,123155906691105),(1167,8855364996965891448886),(1168,86871888371745),(1169,1013423728900579470),(1170,1396182408629731366),(1171,118211527385238),(1172,837771247731761298),(1173,16375980203),(1174,2629947),(1175,132506923630800),(1176,1040450275608436886),(1177,136905506832562),(1178,132506923581642),(1179,316941062027643773381307973646),(1180,1085491219751624864),(1181,1121530463808848073),(1182,3514721),(1183,2892097),(1184,1085491219751575712),(1185,123155906568222),(1186,15033442328),(1187,123155772350492),(1188,119861130018911),(1189,38689205305894383349137434),(1190,1562782060006162458),(1191,2580767),(1192,123157785616442),(1193,123159933100122),(1194,1008886590141939808),(1195,1013426478418354380),(1196,15101206735),(1197,123709555335328),(1198,1040449725382910154),(1199,28186771550),(1200,136904298856608),(1201,1843400),(1202,3579091737047164387360),(1203,576512433376919584),(1204,232749654376493142173167067150),(1205,1013428127618662560),(1206,2629943),(1207,12654984380961251581974),(1208,1292563883072208918),(1209,3449175),(1210,2810143),(1211,34760565385583354819829839),(1212,117659958239255),(1213,123709756743895),(1214,2547999),(1215,986406530122899655),(1216,9150593984536427307062),(1217,118761685926023),(1218,1117015865104793657),(1219,8523413684433464967302),(1220,12765570287405265018909),(1221,136905506963634),(1222,1094504467595583658),(1223,3383631),(1224,38689094571355955815170065),(1225,16175079633),(1226,3416411),(1227,4219253764885110406635521900691482),(1228,1094503917571219657),(1229,136350046101534),(1230,136905372803297),(1231,1121528813467664568),(1232,136353804197974),(1233,136905507012824),(1234,2744607),(1235,136355549806721),(1236,132505111470256),(1237,16644833409),(1238,133604958683314),(1239,14228742344),(1240,12617969311018801094687),(1241,1044962120432017583),(1242,1035930179346415677),(1243,1089973374874959933),(1244,13208413754460270542886),(1245,1638495),(1246,968387732626915470),(1247,8633787858466026315806),(1248,136903694917801),(1249,8634085096041432768608),(1250,119852807692343),(1251,8265123215508995563547),(1252,132505111175335),(1253,9150670557827942449320),(1254,4722789838828884639758),(1255,132505715417264),(1256,72543814295617704243101838),(1257,14630510679),(1258,10551893412126692425745),(1259,129206173802669),(1260,252569993078367505851036745734),(1261,8634058125027579117706),(1262,833263249520951440),(1263,986406530055766216),(1264,5050894460773731803735194545209366),(1265,38690090848697360352739384),(1266,113812742193233),(1267,1855553419247812640),(1268,132505111339181),(1269,2028404386284037923462673126735878),(1270,2028404384168011861222355525255174),(1271,1058466322848465038),(1272,119861331779735),(1273,123153423269945),(1274,1117021357562339383),(1275,16643465271),(1276,106389641527148872540094481),(1277,972895731106103367),(1278,711635265403674654),(1279,132506923507916),(1280,72846488503903778604712080),(1281,8670987648569691291822),(1282,11806492734450561318944),(1283,113643749955255696299327544),(1284,132506923581610),(1285,119853277724705),(1286,972895730300936330),(1287,136904835916001),(1288,11806492700365230940177),(1289,123157516910649),(1290,13651108582383788974135),(1291,123151745032221),(1292,1794248),(1293,1843405),(1294,123159999938588),(1295,3481963),(1296,11585073225236054728730),(1297,1085497268072218825),(1298,132505110683753),(1299,132506722107441),(1300,1058466323049865370),(1301,15089945614031377539106),(1302,127008694198471),(1303,1040445877025054862),(1304,9187577559523492823249),(1305,1013428127551529110),(1306,1094495120404332698),(1307,3449191),(1308,1040449725315760270),(1309,114363102093451),(1310,968390482010407111),(1311,1121528814205788361),(1312,118211594215559),(1313,14564294856),(1314,101717040857265),(1315,936862535503962271),(1316,986406529988247702),(1317,69823804979450584575099014),(1318,1040450824424702118),(1319,136904298930380),(1320,119311240364231),(1321,14161641672),(1322,15101288648),(1323,13872528070710125060121),(1324,136903694032953),(1325,101717040849064),(1326,9187577558973267247304),(1327,936862535235395735),(1328,123709286916303),(1329,932356186829086879),(1330,1085491219147604166),(1331,132506252378321),(1332,1085495067505270953),(1333,12618090910408166268950),(1334,7969961829223346978962),(1335,8892393620597372199057),(1336,1094495120471548054),(1337,16309305557),(1338,133605831172309),(1339,1058466322915647686),(1340,1121530462063894697),(1341,136905573990569),(1342,120410617782426),(1343,10551929440923711389721),(1344,7626800096939074717809861051875424),(1345,1121523315238314134),(1346,576514084926324768),(1347,1040450275608486038),(1348,13208413748962376736809),(1349,13208332681419164295238),(1350,1085497268072161446),(1351,1099011915513651410),(1352,1121520016703504534),(1353,1062978718233125003),(1354,7505387856700126030729720984199195),(1355,1085496716369977517),(1356,1121528813870252208),(1357,8634058125577939419334),(1358,53332622901273),(1359,12765628834200219279389),(1360,931027632500442595834974175257),(1361,1089990971021205705),(1362,23287824478),(1363,86441664356061815668711446),(1364,981871590654828571),(1365,35063091961365645899743306),(1366,10551947485558790660121),(1367,129207784661197),(1368,129207784562893),(1369,9187573055923462799573),(1370,14564286664),(1371,114363102478471),(1372,26296202859679909463449626),(1373,62128917250127),(1374,1040445326933483655),(1375,932356186828890247),(1376,114363102478351),(1377,13577312604388730871887),(1378,1085494518957400233),(1379,13577348635934797389872),(1380,117570471175457090184601610),(1381,544987235649716256),(1382,38689094625413994817773590),(1383,129756399468732),(1384,1085487371528036553),(1385,16711950553),(1386,13355924648406880313355),(1387,8855486620551492485288),(1388,1053937981860438159),(1389,13208413754460270772294),(1390,1121523315976634537),(1391,1121529913046376658),(1392,1121523315976298665),(1393,93696068076206599713513494),(1394,10551929453568162258958),(1395,101716906631336),(1396,8560329705974331457736),(1397,1040455772629491847),(1398,1040450275608486035),(1399,1121530463808970968),(1400,72846488431799447536992288),(1401,1585329197751590944),(1402,12507189738243388162054),(1403,98967724851368),(1404,134156726722611),(1405,1441205211099496473),(1406,9187573055923462873301),(1407,1121528813870252237),(1408,136905104359640),(1409,1121529911972421813),(1410,9150666051479267909830),(1411,1950129011422593056),(1412,851277644942786592),(1413,73148904475794366233428169),(1414,69521130771167260804972683),(1415,579425459663930110651060027592),(1416,1292603465826500640),(1417,118761684787223),(1418,1666466560019808338),(1419,136903762043084),(1420,13318846477486608433158),(1421,1878064824006230098),(1422,8892389113699881304268),(1423,819750800968704143),(1424,4722789853673969418269),(1425,1121520016233332893),(1426,118761685434451),(1427,13208337187768711700559),(1428,3039579),(1429,837765741850910743),(1430,128457260727661745998151750),(1431,136903896277207),(1432,3039575),(1433,901329760518984575619112189995),(1434,3579091737047097278493),(1435,1121523315976560841),(1436,316949224232501754411876810784),(1437,4169432588351221137440),(1438,279805884528897659532103385105),(1439,19949416044135956002979846),(1440,8929206035155875692742),(1441,1085494518957547718),(1442,1085494518957662409),(1443,544988887534501913),(1444,1666456664482406450),(1445,8929264583050610270409),(1446,1121523315976626377),(1447,8966203116541158547657),(1448,132506990485703),(1449,132506990485680),(1450,1855580361846095904),(1451,1094504467595583690),(1452,1044962121573015718),(1453,133605831139541),(1454,133605830860978),(1455,133605830877365),(1456,134156727894099),(1457,1085496717980950733),(1458,436900844861259805),(1459,8523368657785053659340),(1460,3357699279667662995478),(1461,8892371093253520957623),(1462,8634058074443668545626),(1463,127008761258150),(1464,8892375602350840471697),(1465,1085496717980942542),(1466,8966180598543021719758),(1467,1040450275608019079),(1468,1085496717242679497),(1469,53330340937759),(1470,132506923507913),(1471,134706349539536),(1472,1855553418979311648),(1473,13208386729564038815782),(1474,1040450275608289415),(1475,8966090515553747280019),(1476,1058466322848104590),(1477,118761684885527),(1478,132506923524272),(1479,8560329705974532849870),(1480,1085496717913694368),(1481,98967590600871),(1482,134156593365165),(1483,8707921672960638042284),(1484,9187564043226314375342),(1485,136904768413877),(1486,30225285546889652440727562),(1487,4722888963654916227154),(1488,9187559539076260004040),(1489,8966104026902922125513),(1490,797232803033186448),(1491,1121528814138753193),(1492,15638208711),(1493,1765440743427858438),(1494,1085496718383653076),(1495,1121528813937426640),(1496,1121528812863619273),(1497,120410348306460),(1498,968387729405624455),(1499,123615100291544634567647238),(1500,122407096840658888262115334),(1501,15101132957),(1502,11806492700365566509081),(1503,132504909906065),(1504,1044962120431968431),(1505,1094503917571219669),(1506,932356186829086859),(1507,981904030141407378),(1508,1058460825156141226),(1509,1044962122311000233),(1510,936862535235526815),(1511,62871780391747587306209334),(1512,15827716260403152658446),(1513,1040451924674601159),(1514,1049465171377447046),(1515,1040455773166624934),(1516,136903694917816),(1517,968388282986668167),(1518,1121528814205796553),(1519,7600896314770914394139),(1520,8855274911783164182555),(1521,1040450825364299978),(1522,1085496717980590253),(1523,1819518574713471015),(1524,1089970077414260850),(1525,837768498281513018),(1526,810742502202261534),(1527,1117025764334076084),(1528,316949224343182218854134120480),(1529,846824135148410040490903928854),(1530,1094503917571063974),(1531,1094503917638443174),(1532,129207784300717),(1533,1117012560865607769),(1534,1085495068646342832),(1535,132506923630768),(1536,12322906976431257542726),(1537,9187577545776107536564),(1538,136905507045564),(1539,8486321992267675230262),(1540,13355924648408021327914),(1541,711635268088307742),(1542,1085497268139139241),(1543,8043492070650799120522),(1544,1117025764669620397),(1545,12064621012759039246370),(1546,1121528814205984944),(1547,1896078671618916402),(1548,1121528812863619241),(1549,86865244250142),(1550,6510280729),(1551,711635267551420446),(1552,1121528812326559913),(1553,10603995169),(1554,1121528813467541680),(1555,124806650757288),(1556,8523373161384681005198),(1557,7626800101776549144912080545464376),(1558,1099011914909573335),(1559,1094495120471548039),(1560,18777373921608059924081185396179214370),(1561,118211594518678),(1562,103367622207080622914215958),(1563,16711852216),(1564,136903225057464),(1565,1878064824006230066),(1566,11437499272096421175318),(1567,1794143),(1568,1053941280395296874),(1569,98967590625448),(1570,981870484633411611),(1571,708167594684214036332414230542),(1572,136905507012792),(1573,8265123242997524987979),(1574,32342123337929553864810518),(1575,117651435413527),(1576,544988887534665760),(1577,1008908579233021984),(1578,1008905284121591904),(1579,8929237561452778873033),(1580,6862891406993494630427),(1581,1035883993079472151),(1582,1035926881885814886),(1583,1085495067438088337),(1584,1094495120403939478),(1585,11437373169657520111647),(1586,1094495120404390089),(1588,123151745032223),(1589,11806492700915456532505),(1590,94911671576630870917136428),(1591,10551974491763392094230),(1592,9187311814154826997899),(1593,134705208270977),(1594,100949106403997718168084494),(1595,16644964481),(1596,12765628834200420605963),(1597,28413114401664562478006298),(1598,1950111968992362521),(1599,511805949951477854229682835761996606349346),(1600,1324114368224616471),(1601,963870386419318807),(1602,117653515804703),(1603,8670956117324985655441),(1604,114363102445583),(1605,132507057684680),(1606,1121530463808970936),(1607,130304208887976),(1608,129206509478058),(1609,1085496716705767594),(1610,936862535503978671),(1611,8966135553199758000274),(1612,950361788171845811),(1613,792729752825872427),(1614,1085496718316142761),(1615,132502963724445),(1616,132506923434160),(1617,316941062064586814320378339350),(1618,1080950782457413665),(1619,792729752825061391),(1620,1085495068646301872),(1621,15839207605),(1622,111829881547431942942285874),(1623,136905506619549),(1624,1094503917570941109),(1625,1085497268072161425),(1626,1085494517279621265),(1627,9187559541273404022956),(1628,1085497268071800977),(1629,1089994819513278671),(1630,1121520016166199441),(1631,1121528813467205789),(1632,1116992773615460380),(1633,86441406191729420733243409),(1634,1540282755446235158),(1635,11806492734449621663761),(1636,11806492698165737947153),(1637,117269494108169190139822114),(1638,9187527987483609186358),(1639,1121523314097201318),(1640,1121528812259319953),(1641,9187573047676253159636),(1642,1085466478256726161),(1643,12618469225971206258775),(1644,1116992772810154000),(1645,8855419025868774957083),(1646,13466420430076284846086),(1647,123616354679154344234074141),(1648,29231460130437669527927295134836746972684804685853),(1649,123159664664662),(1650,6604510890821396422682),(1651,8043708243427744768027),(1652,1121528813870317752),(1653,8043744286519219970071),(1654,38689205319406831163146266),(1655,6863008500583537827867),(1656,1085494517749383337),(1657,106394327382951211756339232),(1658,85771571437601),(1659,13872496536165609562167),(1660,13208332681419566997542),(1661,1117005969499996217),(1662,8486484144393913065499),(1663,1080962878159519856),(1664,927827291655487521),(1665,111829881506892948957519927),(1666,9003105606937009922230),(1667,122407096840672632358789126),(1668,7674777890848593273003),(1669,98967926169768),(1670,856725236208822013031818412063),(1671,8966099522201434030248),(1672,71335294263840300300902575),(1673,131948912320545),(1674,981883686357368922),(1675,1117005963795832910),(1676,1116994968679555130),(1677,136903694672053),(1678,871584749913088787816892842016),(1679,9187573047673702678696),(1680,74962330125735402235445422),(1681,284753715345052498618726211606),(1682,38689795628729638756933664),(1683,11584825526706189361181),(1684,596757829619378413292138127536),(1685,8043618171433854951451),(1686,708167594684214036332414230550),(1687,1080981565830078553),(1688,8855139796093801996316),(1689,963872581348958266),(1690,8377239354493023089999500712058906),(1691,73450730016758360065032392),(1692,532352906098032925034766655514),(1693,106389641527148872540086289),(1694,1080925489058799639),(1695,102261091418145),(1696,47524931426697780667544829889757257760),(1697,1302622),(1698,47758141368000544183107608),(1699,133605092925618),(1700,1499230),(1701,927828391167115297),(1702,10469777441),(1703,5829828728713110102049),(1704,136354139668508),(1705,9150670554528199868616),(1706,1085496712611577990),(1707,9150670554527864299720),(1708,74961444173037231122628640),(1709,1085484072322023622),(1710,9664471073),(1711,614091105937186058527254904982),(1712,616567590663134072626495529160),(1713,113254932422687),(1714,936862535571259531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5a26cc37f1aa9 0xcdc5768a0d02fe 0x201c26b880a95db 0x202e20e87d089af) (w 0x320a633c3750a9d 0x9c0d04c8391fa 0x149c1b189c9040a 0x6b2013c53d0b52)) (q (w 0x1d26b3c95d072e 0x30fc26f89491976 0x35ae19689629ad3 0x2e1c519866b07bd) (w 0x1d44dd8485065a 0x30fc26f89491ad2 0x30fc26f807512b2 0x1d2c0b1876887bf))) (q (q (w 0x5640b1874a89bf 0x1d4e06a87528e97 0x135a4a4c2f1015d 0x4dc26bc3df05ee) (w 0x25244dd807507be 0x30fc4e983df0512 0xa2606c88b2826f 0x17dc53d8a5b0b81)) (q (w 0x1d425784d687bf 0x252629d8b8e89af 0x1d609b895900e9 0x10f422287d108b1) (w 0xd4c22e4137890e 0x1d603a84d69377 0xe4a1c1c3970705 0xac23244d7954a)))) (q (q (q (w 0x34536402f805e 0x1eec35987c693a7 0x41424e4a6d8f7e 0x23443638c3f80ea) (w 0x35b605c84051ad3 0x1dfc62587110f81 0x2182388c825111e 0x5544474d4b9a96)) (q (w 0x35c60aa87be9adf 0x1e1a6b7cd6f0f8d 0x51c3cf4d73829e 0x5343b44d758f7e) (w 0x35e60b287849aef 0x26226bdc0751509 0xa8c3bc4d7d954a 0x246436386a69aff))) (q (q (w 0x31ac06088c89b03 0x35e444748c980ea 0x360e2ea8aee9af3 0x35743bf81630eb9) (w 0x361636383929abb 0x21f22b3c2250acd 0x5546344d879ae2 0xf4433a89d49b13)) (q (w 0xe744d4467580ea 0x4144a68c3e9353 0x218426b888e9b17 0x41403a8d3889af) (w 0x135e03a84d69a73 0x26a23ffc39d0ffd 0x100a6c6c3970d86 0x5343a444038a8e))))) (q (q (q (q (w 0x364668988909b1f 0x13ca536cc3f14d9 0x2943ee4d9387f2 0x15e04080569b2b) (w 0xee1ce83a30075 0x11742f9851b0b7d 0x35de0a38d768103 0x2a125b0cb610d65)) (q (w 0xf3c4424d979846 0x26243d34d9990be 0x1cfc4ca80750d66 0x1d46a14d9b80ea) (w 0x2324179881e9b3b 0x1de43dd82d70072 0x339e03a8ce70f36 0xccc29381d5004d))) (q (q (w 0xa8c5904d9f8a7a 0x1d4436879b0ef2 0x118405c8d2c9643 0x366c1c984050f8e) (w 0x193439f89950de2 0x1e7a6cdc0751226 0x366c444877d0fee 0x2c8403a86070d22)) (q (w 0x5046c981428fef 0x13144b18d9d0fee 0x364e306886c8fef 0x1d426d0c60d1111) (w 0x35b43d94da385ee 0x2dc40b64d6d89d6 0x5044cd8d6d0ea2 0x299c4a08da31b3e)))) (q (q (q (w 0x258c3fb8da118ee 0x18b23a8c4bd098a 0x356443e47f780ea 0x2a743bc4da380ea) (w 0xb5c5a3877c953b 0x21f45058da2968f 0x368e03a8d1c9417 0x339e4d58d4b19cd)) (q (w 0x223c3d08a9f0f81 0x366c39f8921132a 0x339e67389ab00ea 0x2efc2658ce51a8d) (w 0x311433a875b0ace 0x21f43df816105ae 0x26ac673885f0f3e 0x159e6ce875100ea))) (q (q (w 0x24843d081470f81 0x21f437488848ceb 0x159c33a8ce710be 0x1d46ce87511356) (w 0x312c35387c08acf 0x367c35046e9911e 0x1ccc05285c49243 0x35044694bbf88c2)) (q (w 0x10142308bbf0172 0xf1449084ff14da 0x193437486e1150a 0xac439f8913132a) (w 0x159c6ce87511356 0x308c374456780ea 0x159c5528d9d0ea2 0x159e03a87511356)))))) (q (q (q (q (q (w 0x21f46b880751ab1 0x36743a889ab0ace 0x24f468e86e88acf 0x1d439f8913132a) (w 0x29b663487c09243 0x26ac4908c4b9846 0x24862b38d9d0ea2 0x22146b883cf18a1)) (q (w 0x248442f888910fa 0x1d43a88d9d0ace 0x1d44b8812c8acf 0x1d455286e88ea3) (w 0x24861128cb48dd3 0x292a4b8cb470f3d 0x2d6c17b831b05ea 0x2dd427e86630742))) (q (q (w 0x90614a82408cc7 0xb5c18182a31a89 0x2e4566878d0f9a 0x1a4424e840508c2) (w 0x1bc439f8607132a 0x35b2525cd9d00ea 0x12f45d689630a7a 0x292c4d58c771336)) (q (w 0x2d4a525c5671b3a 0x1c9c2e64aa58aee 0x22444658c7e968f 0xc1c1698213154a) (w 0x22543f4888b0606 0x18b4348872b13e6 0x159c2d686630c0e 0x131c18d88951356)))) (q (q (q (w 0x18b603a84c9098a 0x265405c8b25187d 0x1f04082873f0c9e 0x292c26289ab0c5a) (w 0x2d6c265462d80ea 0x27ce5ba84fd0742 0x494181825b0481 0x1904348809b03ca)) (q (w 0x193c0d28793119a 0x1d416b873f0c0e 0x1e7c6ce87bf188a 0x222443e8da1098a) (w 0x9062d6862d10fe 0x26245798d530f51 0x244c4ca893d1642 0x10f4265839d0e7e))) (q (q (w 0x13844d58073080a 0xc54475425b80ea 0x96c4b888888c5b 0x13842b389f30c5a) (w 0x16ea12dc0750482 0x15dc5bc8aa51612 0x24f468e864180ea 0x132427089ab1226)) (q (w 0x9042b386a100ea 0xf3c3e4424184b6 0x190469c825b8f76 0x186a320c0750dc2) (w 0x10f426548eb853a 0x25c64b180730ffe 0x2dd44b88b910c59 0xd4c47049718aee))))) (q (q (q (q (w 0x27cc279896306ba 0x1d46be87a09497 0x2c26039840512c6 0x244c366898909bd) (w 0x1174202831707e6 0x1d40a084f306a6 0x159c5258b090c5a 0x29b226fc2410282)) (q (w 0x90426f84c51b3a 0x31dc262897089bf 0x5743ad49719356 0x1314279879f07e6) (w 0x25c426f887d097a 0x137e2b382410282 0x308a2b3c6631845 0x90612084df1b3a))) (q (q (w 0x13fc2e0828107bd 0x196c4b1854109d6 0x133a140c5d10be6 0xbd44948d470fd6) (w 0x1d4c2e88a7b0cb6 0xec02b818489bf 0x5bc1558b8505e6 0xbac0fc892b0746)) (q (w 0x10f426584cf04d2 0xe0c53d8081084e 0x47c2e885f30cb6 0xac4120828109be) (w 0x109c6a489288077 0xec27f80730b82 0xa0431685d10cb6 0xee03a82b10482)))) (q (q (q (w 0x1ecc2e084270fb9 0x1a842a084eb09fe 0x17cc32d82b10076 0x10b201dc2410ba2) (w 0x184458340578ba2 0x1e343e486cf05ae 0x1d43788d69093a 0x18445888aa68103)) (q (w 0x1e7c44287bf05ae 0x2e40a081390102 0x15141ae84eb12c2 0xa342e885f312c6) (w 0xbaa040c0750cb6 0x133c3c8826913ae 0x174415880810c5a 0x20621e84050cb6))) (q (q (w 0x47e43e8d690f81 0x208a0b7c6130c81 0x1a4417983031946 0x2bcc01c84d30db6) (w 0x217c44287bf079e 0xa3408f861302de 0x367462580750172 0x1324350854509d6)) (q (w 0x1ecc2028081098a 0x17cc32d803b00ae 0x13fa01dc2410ba2 0xc6a02bcbbf16ce) (w 0x2062bb85bb16f2 0x258a08fc6f10579 0x18b424a416f890a 0x61601d816f0882))))))) (q (q (q (q (q (q (w 0x90631689f30ffd 0x26ac03a8d430dd1 0x365a1c1c185098a 0x13144d584691b3a) (w 0x61401d838300ea 0x13244d589ff1416 0xe0e01d8185098a 0x36c11888f51049)) (q (w 0x171c61985c30172 0x1ba435988ef080a 0xa8c03a888f10c2 0x223206dc8950efe) (w 0xa8c06d899913c6 0x225444886a10efe 0xe0c63b803b08d2 0x1d40c284c9098a))) (q (q (w 0x344c55d8a9c81b7 0xec03a8469150a 0x282c06d838318ee 0xe0c63b8185098a) (w 0x616074830681b7 0xbcc17b86750e21 0xe0e03a84870072 0x99417581f90ef5)) (q (w 0xac447f84ff1316 0xe841ce85d1099e 0x36c24384410996 0xf3c68943a38076) (w 0x184c27284e31a02 0x2be424e442d80ea 0x1b6c31586f1023e 0xbdc03a86d30d8a)))) (q (q (q (w 0xe8c242c42d0072 0x133c168838308d2 0x36c24385d10882 0x34d21c1c0750076) (w 0xe743bd43a381f6 0x56c4b282130996 0xb4443e84690f3e 0x121c2e88441099e)) (q (w 0x1d401d80db0efa 0xa4c6a48822892b 0x137e36d869115f6 0xb44234895309ca) (w 0x56c2e88441099e 0xe0c43e877d0f3e 0x1d401d80db090e 0xec06d84890d42))) (q (q (w 0x170c43d868082b7 0x31540e48265057e 0x24bc2a3856513ae 0x1d407d82d10ba2) (w 0xc7c29783508707 0x28ac073869d079a 0x224403c83050606 0x49405880b30706)) (q (w 0x56469a86890c7e 0x1dfc3d0888d01f6 0x222c42787e910c2 0xb442e8848708d2) (w 0x5044b2407980ea 0x76c0348051027e 0x362c19582010456 0x9942e1840513e2))))) (q (q (q (q (w 0x275c1098c270392 0x32842a385610aca 0x174423482b1125e 0xe8a028c07505a2) (w 0x144242406980ea 0xb442e8846900f2 0x137c216405180ea 0x1df41688469092a)) (q (w 0xe841cb805110fa 0x133c2658389073a 0x56c4f985d10882 0x1d401d80db090e) (w 0xec06d84890d42 0x1e603a88cc8077 0x1e32058c07512cd 0x2ce6bb876b02b2))) (q (q (w 0x4ba06dc43d1359 0x27ea073c0751b0a 0x34fc41d413f880a 0x6660cc8cce82b7) (w 0x20ec4238d3f18a5 0xe0e060878686a3 0xe8e21e844100e5 0xa04423860d0d65)) (q (w 0x15c20288411072 0x15e0b784c1097a 0x11940c780b90ea1 0xa0627e833316de) (w 0x2e449b80610ead 0x357c1688213044a 0x20d45338081154a 0xbdc3db88470c1a)))) (q (q (q (w 0x188c5a3442d80ea 0xb7416d88db0322 0x30446486490ea2 0x51c14a860d1222) (w 0x210c296877500ea 0x51c140883f085a 0x16b417b87b701e6 0xa5441e88390fae)) (q (w 0x1e5c40d8039108e 0x19145aa428180ea 0x3cc4888059011a 0x1edc6028c71005e) (w 0x203415580df02da 0x18440a087750272 0x1ecc4218961084e 0x1514275836106ba))) (q (q (w 0x196c53c85f3051a 0x20e414085d111e2 0x258c25e84c11036 0x15c262879702de) (w 0x15e03a803b106a 0x2bcc2348aef1085 0x2a7c36286d309ca 0xa0603a82f70f6e)) (q (w 0xb7642084ff16c1 0x1b6c168829318f9 0x110427284cf0eea 0x20ec3cb816108d2) (w 0xa0401c435d80ea 0x20ec41c879702c2 0xa0603a85d112a2 0x13243508b170d6d)))))) (q (q (q (q (q (w 0xd442e882dd0502 0x15c41a883912a2 0x3382140c03b1082 0x86c23a84790d22) (w 0x2cec39686db042e 0x904421852d15e6 0x20f441a87d70712 0x584423860b1066)) (q (w 0x27cc41f883b0f2e 0x132a120c0750076 0x18b44f982410746 0x206c14a828100ae) (w 0x1c52120c03b108e 0x159c47088430a56 0x26641998b4f0ad6 0xec350883516ea))) (q (q (w 0xbe411182e485bb 0xb7a040c081154a 0x236c1818c2b04c2 0x1b5410b821b0d22) (w 0x14b45798b3b0db6 0x1edc0aa80811086 0x182c41e88350fae 0x48c423881b052a)) (q (w 0x1a842638d9d107e 0xa0412082dd0992 0x20601d80571076 0x7e434786291941) (w 0x32ac16882eb0606 0x29741468577180a 0x1e5c1ae81610cb6 0x25442e8883b0c5a)))) (q (q (q (w 0x1c54421416180ea 0x14ac2a2856b1a7e 0x309c32d85f31956 0x1a8431b8b1714f2) (w 0x20ec40d81610992 0x20432b81a30ba2 0xec41a80570502 0x1d4177803880af)) (q (w 0x13ca02bc0570103 0x2b2a0b0c3f902d2 0xbbc403416980ea 0xa0617788008483) (w 0x1e8216ecd0110c1 0x1f32172cd4d142e 0xb0a1a8c89502aa 0x2b3c0df42c380ea))) (q (q (w 0x309c68f435d8aee 0x10b603a8d4886c3 0xff40a1405780ae 0xd020a1c14109e6) (w 0xd0602b80730746 0x16c242c18f0421 0xc1c098827b0426 0x1d4348890f0cf6)) (q (w 0x137e03a8bf0892b 0x4c2096c0750259 0x1d4274413180ea 0x139603a84e489d3) (w 0x4ca097c075025d 0x1d424f413380ea 0x127603a849c893f 0x139a24dc0750935))))) (q (q (q (q (w 0x1d427144e780ea 0x114e03a845289c7 0x114222ac07508a9 0x1d4250445180ea) (w 0x14be03a85e48943 0xeca1d8c0750761 0x1d41d743b380ea 0xed603a83b4875f)) (q (w 0x23622b3c0751399 0x1d44fc45bb80ea 0x18a603a8aa68bcb 0x23d231bc07511c5) (w 0x1d4477463f80ea 0x181e03a86068c83 0x1cfa331c07512bd 0x1d4489468180ea))) (q (q (w 0x1ade03a87428d67 0xab2374c0751555 0x1d432742ad80ea 0xe603a80388c9f) (w 0x23ca37ec0750df9 0x1d44c4471180ea 0xcfe03a833e8e2b 0xcf2396c075173d)) (q (w 0x1d459a433d80ea 0x1b8603a86e08e7f 0x311a3a1c0751221 0x1d459e475380ea) (w 0x69603a81a48fbb 0x31423f5c07518f5 0x1d422547ff80ea 0x203603a8cec8897)))) (q (q (q (w 0x33123c9c0750f25 0x1d44c8487b80ea 0x236603a8b64919b 0x1ac2471c07512d1) (w 0x1d44f146b180ea 0x23c603a8d2c91df 0x124a397c0750e5d 0x1d4692449380ea)) (q (w 0x23d603a8b3891e7 0x34ea488c0751599 0x2f44359407580ea 0x13be4c984ee9227) (w 0x1ed249bc6bf08a5 0x5b24afc9791906 0x9fc494496585e2 0x17540de8d0e9253))) (q (q (w 0x15140fd85f30bf2 0x169a4b3cc2517ba 0x16aa2bdc57b0d86 0x3ec3f54969948a) (w 0x29cc51b84ac8fd7 0x12b61b283af0d56 0x259a355c97508a9 0x12bc5338963149e)) (q (w 0x17ca4b3c4bd0982 0x17444b38487133a 0xfc42cd82cc92cf 0xdac26a887487e3) (w 0xd0c4e9838689ab 0x31624b8c3c1077e 0x4c24bac12d11a2 0x2c6c323498980c2)))))))) (q (q (q (q (q (q (q (w 0x140c5068bd69323 0xcdc1ba837b162e 0x2c4c1d9499d86fa 0x27365c584a0935b) (w 0x11de23b847b0d39 0x4ba23dc26b0555 0x274e0788a11118e 0x139a36cc37d0db1)) (q (w 0x1e221eac3d50da6 0x139a4f1c8b108fa 0x14ac3ee49f1878e 0x26964d283b28fbb) (w 0x4ba2a6c4eb0a99 0x2ec31049f381e2 0x27ee0b2878893f3 0x282e32286d309d1))) (q (q (w 0x16a250bc425011d 0x176c5774a458a8a 0x23fc0fd8a989497 0x3ac04a812c83f7) (w 0x24f427140958176 0x138e305846f0d66 0x224a536c90f0c0d 0x5643d589fb098a)) (q (w 0x243c09849fb8f12 0xd6c1aa8a7694f3 0x128254eca43150b 0x126a553c5b91652) (w 0xb0a555c6b9132a 0x2a944b14abb881a 0x12b625685009597 0x2ae2566c3fb1431)))) (q (q (q (w 0x8ec55c4af981e2 0x2c1e20684a095f7 0x1152584ccab0bed 0xcac3e64b119662) (w 0x2c6e11180389627 0x1e1a590c6c70941 0xbdc0b64aad955a 0x2ca666e8574964b)) (q (w 0x2622598c3970709 0x1624d2c061134a 0x1661df808d0092 0x315259ac2f502d9) (w 0x88401c4b398c26 0x151c6398b391677 0x2cf64cf85f90bee 0x1ce419684d91535))) (q (q (w 0x13044b18c57170e 0x26ac1f5866b095e 0x12bc4b38cba89b3 0x17cc6398b38968f) (w 0x28fc2a28b4f8b06 0x16046558b3896ab 0x2d1c0de8b550636 0x17c440984d9167a)) (q (w 0x2d5418d85810b46 0x2cf434b8b47037a 0x1514645481389b2 0x1a5c40985a90b4e) (w 0x184436e481389b2 0x19ac1e083bb009e 0x2cf622e8465014e 0x2d8630986111121))))) (q (q (q (q (w 0x2cf65b08a611679 0x204e4098b611ad6 0xc5c63b813716c1 0x27a41db89d6826f) (w 0x10f43018b3908ba 0x29ec5a385771956 0x4dc26c85db0bee 0x118414282aa876f)) (q (w 0x29ec2fb8269087a 0x204c09b84d90bb6 0x13dc3138c3c96cb 0x22344478893104a) (w 0x1fc4b846278c26 0xbc450c8b3918e2 0x180c5ca82ef0b36 0x14ac53d862712a2))) (q (q (w 0x2e42fb828d0be6 0x11744c1831d050a 0x2d6c5b2843d08c2 0x292c2fb83b709fe) (w 0x4dc26c8b470bb6 0x4de40983170632 0x1d4a142cab51ab5 0x132450c83971582)) (q (w 0xc7428986ed121e 0x122444984f7050a 0x14ac58b82cb111a 0x120c5b086970b46) (w 0x27a43f74285890e 0xa1460285c116be 0x1a5c2d185470bde 0xa162438b610906)))) (q (q (q (w 0xa1417c83971929 0x1a5c16585a709fe 0x184c44787c1162e 0xac42438b610906) (w 0xa1609b8487123a 0xbdc11589e91729 0x168c14285ef0a8e 0x2c5c34b85810b4e)) (q (w 0x4dc2438b610906 0x180c1718b38850b 0x344411543b785c2 0x254414283771b1a) (w 0x168c2f78547076e 0x2c5c34b85810b4e 0x4dc243848316c2 0xa140b789aa850b))) (q (q (w 0x18344234137826e 0x16f41678d81050b 0x47450489e90c06 0x266c03f8ba50456) (w 0x16c027813b0412 0xf041cc854906ca 0x288c5a985a314ca 0xfac4b184c516a2)) (q (w 0x12bc6d089390282 0x22c203fc9ab18ee 0x3943c5411d8c1a 0x25cc180812508aa) (w 0x1b3c36486910c86 0x1eb416b80fb0e2a 0x24e40a084c50c1a 0x32a4109831d1b42)))))) (q (q (q (q (q (w 0x13042578a9b06ae 0x31dc4d583eb12c6 0x22c2072c2b111ae 0x394206860d0ff6) (w 0x368425e82b111ae 0x12bc54d832f09fe 0x26ac1f589630982 0x20414240e598ee)) (q (w 0x15dc2fe813701ca 0x77a03fcc7700fe 0x7cc02683871a12 0x49625e84c112ae) (w 0x168434b85db0be5 0x78417781de8603 0x8b20efc1f3009a 0x1fc0ef83010402))) (q (q (w 0x7ce4ac8b6083bf 0xb5c07d894d0e29 0x184c44987a1081a 0x7d41db8c0512a2) (w 0x176c0e481870b06 0x1c03b8616845b 0xeda0eec1dd03c2 0x28c4180c5a50a8e)) (q (w 0xf9c350822d03ba 0x176c4a9813719c6 0x77c1f586971496 0x22320eec07f03e6) (w 0xe1c0e341f38c26 0x16a402685810a8a 0x22b2116ca990b4e 0x17cc03f43b78c22)))) (q (q (q (w 0x21dc206888489b3 0x7c58c45498c22 0x1afc28c86d708aa 0x1c7438f837111f6) (w 0x228c27b85b30dfa 0x215c44d8885114e 0x152430888770fea 0x268c1db84d90b8e)) (q (w 0x2f540bd83450126 0xe1c18e8ab7038e 0x7242f0804d1536 0x7741168b610982) (w 0x136609b807f03be 0x14662fb82691885 0x13642cdca2d1535 0x7741168b610982))) (q (q (w 0x77603f813703be 0x77e1e0813b02d9 0x61c0b682f50555 0x8b44b281da845b) (w 0x17cc2fc85dd164a 0x1fc4b181df06ae 0x2d8426284f3009a 0x8b653d851883bf)) (q (w 0x77e5b0895903bd 0x24ac26cc22d0c05 0xc6c47f880e8a33 0x14622deca3f0d2e) (w 0x4dc03f85bd0bb6 0x7760ee81df0aee 0x223a0efc5a10be5 0x2bec41245198c26))))) (q (q (q (q (w 0x2c4a2dec6131126 0x247437885bd066a 0xa3401c82f705e6 0x17843508c3714e6) (w 0x13fc4a9813719c6 0x292c2ed830112a2 0xf8418d85db03be 0x28c41f5807f07ce)) (q (w 0xf9c1f0831b0bb6 0x9a457341df80fe 0x10f461b8ba70b86 0x28242bb8501159e) (w 0xc6c2ed8a4b03be 0x77403f83e707c2 0x16042a28b0e83bf 0x32842d38a990b52))) (q (q (w 0x27a41348b388603 0x16742f88602866b 0x2d3c2d146178602 0x308409b83350c2e) (w 0x2c0219ac07f03be 0x258c313ca3f0a8a 0x224a19ac07f066a 0x16742fc46438c26)) (q (w 0x28241cb83868d9f 0x23fc0e38501161a 0xcd432d86cf147e 0x1fc09b81df0602) (w 0x2ea454d41df83ba 0x2d84260807f0bf2 0x14e4280433583be 0xcd42bf856312c6)))) (q (q (q (w 0x196c0ef8b6103ba 0x184467f41dd80fe 0xcd42a58962866b 0x77c5b0807f03ba) (w 0xe20eec07f018a 0x5b42f98357179a 0xc6c279807f0bba 0x2d8426284bd0982)) (q (w 0x291c01c433583be 0xc741db844f06ca 0x5b41b189a3018e 0x7040e1882d0f0e) (w 0xc6c19a8cff0552 0x4dc3088877110a 0x130425e84f300fe 0x7740ef8b61098a))) (q (q (w 0x131459a84f28383 0x77415581df16c2 0x7060e081870316 0x2c1a0e1c23b1085) (w 0x41455c41dd86ca 0x25640e042a98476 0x28620e0c1df16c2 0x12bc5b041df8c4e)) (q (w 0x257c09842ab83be 0x70219ac91d1286 0x2d8203fc07f0556 0x22aa0e0cc77091a) (w 0x27742fa42ab8c1a 0x1f401c453985e6 0x1554380890f066a 0x190c59b81f309ee))))))) (q (q (q (q (q (q (w 0xd9402d856b0a06 0xc5c4848a770a32 0x17f429c813706aa 0x168c2c184af1356) (w 0xd7c0e089cf06b6 0x308452d407d80fe 0x14e403e8c490b86 0x160c4e784a30bfa)) (q (w 0x7041ad835f0b46 0x2b4403f84af1356 0xc5c1aa81c11ab6 0x18343c5407d80fe) (w 0x26ac03e8962866b 0x23fc2c08a4286b7 0x1fc03e835b038e 0xd6e03f88bf026e))) (q (q (w 0x1f22090c12116c1 0xc7402d84dd0276 0x1e1c0a083bb077e 0x4844b0861110ee) (w 0xd6c63b8b610916 0x1f403f8469026e 0x48403e8ab48243 0x18343d6407d80fe)) (q (w 0x486308884280ff 0x221209bc6110f51 0x18443e4413b8c22 0x1376308878686b7) (w 0x2d8229cc61110ed 0x152e03e83ef07da 0x158e5b081df1355 0x2ce4639859d0be5)))) (q (q (q (w 0x152c2b18301044e 0x26ac5b0807d19a2 0xe1c0ed8a088c4f 0x196c58683970a02) (w 0x28fc65582e1038e 0x2ce46398aef0c4e 0x158c1808227044a 0x1f45b08cd10a96)) (q (w 0x31cc58441c79356 0x152c2d382271672 0x26ac03e8b6119a2 0x303c16782f885c3) (w 0x1c4035806f15b2 0xa9c131805908c2 0x17dc014843d0b3a 0x2ce454d831b0be6))) (q (q (w 0x16042bb86010bfa 0x77c35082e10b06 0x33442a581c716aa 0xa64d5807d16c2) (w 0xa43bd82250071 0xa65b0807d0a96 0x169c5a880890781 0x17f4072828480b3)) (q (w 0x15dc2608a9b065a 0x258c568894100b2 0x152c01484af00fa 0x2682037c02909de) (w 0x17cc6d0811d089e 0xb3c176824712be 0xd94029800f00de 0x8a404483bf1202))))) (q (q (q (q (w 0xcb41ab8ca9024a 0x18042fe8a9b063a 0x58402c85830aee 0x1f44b18ad11282) (w 0x152c01484c1095e 0x2c0c1258c0280a7 0x15241db85d10cb6 0x191c4ca849d080a)) (q (w 0x4ec63b853914fe 0xcb459e405989ba 0x12f4260831b0382 0x2b5a037c0530052) (w 0x17444d18a7b0a82 0x1ca42a48365076e 0x16406181211ad2 0xd6c079806f0a72))) (q (q (w 0x25840b0814109ba 0xc6c09b813b0382 0x1304262805318ee 0x1f401484af097a) (w 0x184c43040298a96 0x2cb435e40538052 0xc84377863d0ad6 0xadc1c9405989ee)) (q (w 0x1a7c59c8253024e 0x15d401c87050442 0x1be438c8c090396 0x144c37586e50d9a) (w 0x2d842c489ab0bc2 0x1282037c4f700a6 0x1c1c30a8d070826 0x7340e585750e06)))) (q (q (q (w 0x1b3437c8c0902e6 0x1f61b586eb0dca 0x226209823f154d 0x3960e681cb1651) (w 0x302437f86cd0725 0x4861b5808901ca 0x394337840b0e25 0x48408481070c2a)) (q (w 0xc7c192807d117a 0x1624284806f0612 0x1be27b805316c2 0xe4a03ec6131115) (w 0x41c04441098212 0x1a74205849a8113 0xc7c08480890c42 0x22f428a85130042))) (q (q (w 0x1bfc51b86cd1176 0x151c03785550df6 0x16042d385a30a56 0x1646718b170712) (w 0x26ac5b0846909ee 0x166029836b00fa 0x1744103803b0ff5 0xa44a980590c86)) (q (w 0xd7c2fa403b9356 0x16fc50c80ad1252 0x251a02cc5d11316 0x24744a185bd01e2) (w 0x12ec01c822505ee 0x2ce458b8b9b19c6 0x160c2c0828d037a 0x1642d185a90bea)))))) (q (q (q (q (q (w 0x13fc0f985190076 0x17f44d58b610562 0xec50c835f17ba 0x2d844d5851909fe) (w 0x1445e3403b83e6 0x76c28085c3001a 0x15844a982650402 0x363430182eb0aca)) (q (w 0x17bc26483971432 0x15dc4978ca10712 0xac401d8b7d13fe 0xee5b089ab0052) (w 0xee01d808112a1 0x14629382050071 0x1604220831b06aa 0xec29d8a9911fe))) (q (q (w 0x1d7201dcb611356 0x22fc01d40598c26 0x1be277811c8077 0xec3068a4f1149) (w 0x226276803a80fb 0xc6c2a7835f171d 0x18f42068aaa815b 0x26842578da106d6)) (q (w 0xec234854f00fa 0x1f615580291b26 0x27fc03e85030159 0x1bc22080290982) (w 0x1be01d8a4f0076 0x1ba03ecc3b0d71 0x2292037c03b0982 0x1444e740ad8c1a)))) (q (q (q (w 0xec4b1835506be 0x13fc5bf87fa80a3 0x5bc5be835f00a2 0x11040378963095e) (w 0x20b2028c03b0112 0x130418d406f85e6 0x1440e08c770916 0x1844451403b8076)) (q (w 0xa4308886880a3 0x41e11d827c8113 0x10341d786a90935 0x30c4d241098642) (w 0x14427a86d6823b 0x174454785bf0dea 0xd9c1db869b0646 0x10142a4840706da))) (q (q (w 0x2a7c24e849f114e 0x191c3248995146e 0x36741ad8cdb155a 0x1fd463b85e10a72) (w 0x258c1a2889b10ae 0x4dc257813b0c22 0xeca090cb61098a 0xd9c032869907ba)) (q (w 0x2654356849f0506 0x5b4323864b010a 0x102c61980b9025a 0x215c3fa8613080a) (w 0x4ec1a284c11136 0x12f45a0831d076e 0x2a8c4b081410076 0x4844b1802900ae))))) (q (q (q (q (w 0x12bc1ad8cdb18ee 0x2165b084c50c22 0x16cc27b82cd114d 0x21424e86c9055e) (w 0x4ec260835b19b6 0x140402883b7098a 0x17cc2fe85c71696 0xa402b8b4106ae)) (q (w 0x2d844b184bd095e 0xec63b81210c22 0x17f44b440519b3a 0x4864a08962810b) (w 0x2bbc092c7b30be5 0x299c2f88084826f 0x176c2ee803b133e 0x4ee0068384810b))) (q (q (w 0xec6398cab0bf5 0x70601d85f282c3 0x2d4a0e3c5451431 0x2d4456742079676) (w 0x151452942478b46 0x2c72125c9ab00a2 0xade0148561072e 0x258a167ca670b45)) (q (w 0x13c458542e19446 0x15a175c4af12c6 0x2dc401c431f895e 0x15c0b68b4106ae) (w 0x12bc25e84c512c6 0x26ac0908d9d0052 0x1d9a0b6c03b00a2 0x30c19a43238c1a)))) (q (q (q (w 0x2b21adc1410262 0x2dd429584f5164e 0x15dc1758bad163a 0x28dc26084bd0052) (w 0x2684257835b0c92 0x1444d5812102da 0x2b66ce899b0076 0x2b41558a9f00fd)) (q (w 0x36841ad8647132a 0x36744cd84af098a 0xec02889ab0242 0xa1203fc16d1342) (w 0xaac6d08c4d05de 0xcd465084af0186 0xe419183fd044a 0x5b44d0807f00c2))) (q (q (w 0x26ac4cd81210282 0x1fe6ce80510076 0x2f72056c05109de 0x2a5c26c416d8b06) (w 0x12b2142c5770aca 0x2ffc1428b1d0a56 0x190a142ca4b0bb6 0x13fc1b585bf0212)) (q (w 0x7cc19082850a32 0xfd42ed8a4b087a 0xec01483c5073a 0x144112895300fe) (w 0x16fc4bb86428213 0x146427f831b087a 0x7cc29585450bfa 0x16a44d485a71942))))))))) (q (q (q (q (q (q (q (q (w 0x254c03f81091532 0xe402c8051044a 0x3674056894300c2 0x1ecc2c0824a815b) (w 0xa454c85a90b4e 0x42603f80510076 0xfec1fa8a4b0745 0xe402c82250212)) (q (w 0xa44a18ce300c2 0x1fc6ce80510076 0x17f416740ad815a 0x12f44b185450be6) (w 0x14401d80ad0213 0x176c51840ad80fe 0x28641fa8a448497 0xaae11284b3050b))) (q (q (w 0x250c030803900b2 0x367402880ad095e 0x2ec418d40ad80fe 0xec02884b70966) (w 0x58459c42cf80fe 0x1442cf82230442 0xc8408e416180fe 0x10144c88988823b)) (q (w 0x338c232845d0172 0x7cc27b8945023a 0x250c5528c150a32 0xd4c4d186431b3a) (w 0xfec02c85f30b8e 0x1fc0288545078a 0x58401c40598076 0xb3c2f985fd00b2)))) (q (q (q (w 0x12cc33a831b0a8a 0xec25784b70976 0x16603f8d9d00a2 0x4764a1814d1289) (w 0x268c56e8ba70a05 0x2a8c53441618a8e 0x151c4d183410bf2 0x2144a942cf82c2)) (q (w 0x192c35683b109aa 0x16ac4af83c50262 0x29ec2fc85fd037a 0x100c2a380ad174e) (w 0x5846ce81870656 0x14403f8059059e 0x472042c0290076 0x50409080851b3a))) (q (q (w 0x216028803b010a 0x14401d84c50285 0x4766ce811d1b3a 0x338a0a1c613138d) (w 0x1fa0dec40d1682 0x275c11641c18382 0x127c30183650aca 0x191c28c89950aee)) (q (w 0x1a840a1812f01ce 0x14401d81c10a8a 0x250c08e80ad00fe 0x70602c89531b3a) (w 0x50c6c680e70a31 0x2b402886a10636 0x254c6ce8943023a 0x177459c85db00b2))))) (q (q (q (q (w 0x50e042807f0382 0x13d41b281bd0dd1 0x2ffc15b8b510d86 0x171c02c89530076) (w 0x177459c85fd0bb6 0x7042e88643010a 0x14403f81430a8a 0x338c1238b40810b)) (q (w 0x7cc27b86e9081a 0x171c01d82ef1732 0x190c2ff85fd0bb6 0x140c02881430a8a) (w 0xdac03f81c10ba2 0x1464073810512a2 0x250c056811d010a 0x16602c89531b3a))) (q (q (w 0x2160828b211231 0x14403f84ef00b1 0x14c01d810880a3 0x14404480291b26) (w 0x305411088068053 0x17740b087e10b06 0x2cdc18d403b95de 0x7ec47f8c270b02)) (q (w 0x5842ee803b0d2e 0x2e0201dcaef1496 0x42c2aa40518fee 0x1a0451b86f90a26) (w 0x262c5f484f70cc6 0x309c3f78c4118ba 0xa42b585830aee 0x14e5d785470a56)))) (q (q (q (w 0xcaa02cc95b18a9 0xc741838bcd02a2 0x145428985b504de 0x198c3448a37055e) (w 0x171c17981b70fee 0x13dc29580290bee 0x2bdc3f7898b17d2 0x309c504800b0e16)) (q (w 0x151c00780111886 0x59c02c407f8b12 0x1fc14680510282 0x317457b82250026) (w 0xa4008800f0016 0x169c1098baf0a8e 0x2cec2d3400b80a6 0x159a005c0530016))) (q (q (w 0xcac059897100b6 0x30cc05c8d9d0052 0x77c350843d0602 0x17742fb82a70316) (w 0x15142c0831b0b3a 0x32ac5d7800b0aee 0x9a450c86170cd6 0x151400585dd0bee)) (q (w 0x103422a400b975e 0x2e01d800a801f 0x1a22008c7f70da5 0xa405840138fee) (w 0xfac168891d00a7 0x1a5a02cc00b07de 0x2c02c828d17b2 0x20ec3f987a080b3)))))) (q (q (q (q (q (w 0x92c34b407f8052 0x164044c3e7159e 0x25d441c40598016 0x39e13485f6815b) (w 0x17ea056c8f10159 0x1b82084c547181a 0xa462a86a102be 0xfbc1f583e701ce)) (q (w 0x18042ff8109078a 0x426358889281cf 0x196c146806913cd 0x57443e80fb0212) (w 0x20943d0883b1432 0x1b82084c0290eba 0xba4171810919ea 0xa416885ff01ce))) (q (q (w 0xfbc1f582f507ce 0x2b3a044c089078a 0x22402c40e78aee 0xe54166400b8016) (w 0x71c2f940898ac2 0x24f427287450682 0x258c43083030d1e 0x1e6c0ac8b9505a2)) (q (w 0x151414686a10ef2 0x346c3f085f30bee 0x1d2c3f941098806 0x8842c28c9f0f36) (w 0x42e3fb8689100e 0x176c08582ed1069 0x100c68d87e10212 0x218423b8c1c8217)))) (q (q (q (w 0xa7c311884912c6 0x78c431829b0fbe 0xe242018d1b0fc2 0x17e42a285db0636) (w 0xec084810b051a 0x2c3bc800b0052 0x1134231885c8213 0x144c31f831d0172)) (q (w 0x17cc2fb852b051a 0x171c2028663146e 0x219411d85b50b72 0x42440f8663055e) (w 0x42e014800b0076 0xa341e28a2700a1 0x218416e85fb0dc2 0xa450c84af0a8a))) (q (q (w 0x90441a411d8016 0x42e005886b0216 0x218416e83c50dc1 0x50e25784bb17ba) (w 0x42608485d107bd 0x42443584f70215 0x2c432855309fe 0x12ec08e41098076)) (q (w 0x15dc2b080551662 0x2c08488671412 0x2cc40a1831a8217 0x42c2ed8029072e) (w 0x15dc504856100aa 0x42e005810910ce 0x259c18186a105b9 0x3014146854505a2))))) (q (q (q (q (w 0x42c280865b1346 0x1a2408488670aee 0xa401d800b0fee 0xee0a688c88017) (w 0x42657483530a41 0x16e438f86cd187d 0x4760a68a7e8217 0x1a020a1c6bf08a9)) (q (w 0x5dc2ad415d89f6 0xeb422a415f82e6 0x1d0a0dbc4a10266 0xfbc2d341bd81e6) (w 0x321417887bc8383 0x11ec2fc41c791ae 0x287c35b41df8be6 0x8b61ed84e683e7))) (q (q (w 0x1872120c0f30c9d 0x9dc13d82570136 0x85c348867b0606 0x91e02886070436) (w 0x32da125c2570c39 0xbbc40442698316 0x14f45fe40af815e 0x14d214dc963097a)) (q (w 0x9bc1a4429f8366 0xb3635786b2856f 0xf02167c21302d1 0x22fc3bd402d805a) (w 0xbae1b584a085bb 0x208c40f882b081a 0xc8e09887b48603 0x1a5219ac029122d)))) (q (q (q (w 0x1a9c04e84310086 0x64366880d0e2a 0x193c359864d025e 0x1b846bd834b01e2) (w 0x640e589ec8683 0x193c09782bf0082 0x1a0433f86b30c9a 0x11ac236869c86a7)) (q (w 0x1824503882886b7 0x1cac55043679062 0xf2434e436d8d12 0xa403c43b1879a) (w 0x1aca1dbc2d70767 0x27b21e4c321126e 0x6c400a81eb04be 0x3b4183809501d6))) (q (q (w 0x86447540158262 0x2561828303042a 0xefc1e083551569 0x21c01180368363) (w 0xd8c29383c10372 0x150419784f30bf2 0x51c3f94023891a 0x5600a8302806f)) (q (w 0x21e06b80dd0db9 0x156a06ec0290d01 0x33ac3df41f383e6 0x211a070c0e108a6) (w 0xa40284219852a 0x1e7c353879684bf 0x35d419a43638f1a 0x3cc24f43359072))))))) (q (q (q (q (q (q (w 0x1a444ca833506c6 0x210a1b1c6070d02 0x272a1e6c885020a 0xab21eec1870b06) (w 0x25bc22943df8476 0x2a1f3c473018e 0x155442a440393fe 0x23d2203c30b061e)) (q (w 0x22c414a89fb13c6 0x113601482f3105e 0x1a441818bbb136d 0xfb41e0832d0c0e) (w 0xa4177807113f6 0x113e179882f052a 0x22c4227844d1125 0x265420284a0889b))) (q (q (w 0x41458b86470fa2 0xf0444383e311a2 0xcdc1b2899d0172 0x1c44fd8a39045e) (w 0xbdc3e582ef108a 0x243458b87ce889f 0x4144e643e387c6 0xdd45d0445591a2)) (q (w 0x16244fd8455110e 0xf0419683bf06ca 0x304488888688c7 0x118c58b878906ea) (w 0x1a043038995121e 0x113422783e3077e 0xa403889fb0b12 0xbbc42282f3105e)))) (q (q (q (w 0x7821f1c2f70f96 0x84402681f70abe 0x169c19b809103ef 0x2f6c1df83c10b52) (w 0xf8c45683ef044a 0x24603882f305de 0x3c444384bb0f55 0x20bc3e58721054a)) (q (w 0xf8e4fd82f305ee 0x21e2226c2930f11 0x1f2c4fd8d390896 0x12ec44988871b3a) (w 0xa442289b7098a 0x113e01489fb00f2 0x21e2231c44d060d 0x18fa048c09107c6))) (q (q (w 0xb4c15a861b1592 0x2164080844d0606 0x1f2c4fd87f9113a 0xa43fb86891b3a) (w 0x11ee169818287c7 0x18c4f5861f057a 0x193c09780c9019a 0xa4303862b121e)) (q (w 0x243c048886b07c6 0x1fe444e88590c0e 0xa46ce87cb13f6 0x205c3b282f3105e) (w 0x113c10d821d042e 0xd40fb4091908a 0x317c0e083bf0782 0xfbc179822500e2))))) (q (q (q (q (w 0x7065368918806b 0x24445680350071 0xb54410812e806b 0x243c066828f0522) (w 0x181c2b3805100f2 0x109436c41f78052 0x3bc5248bb5094e 0x24640978879110e)) (q (w 0x159c48780b901a2 0x36743e589fb0c0e 0xb4c30d43e38052 0x4ae0958ac9057a) (w 0x193c31f87e31995 0x181c31589eb0256 0xb5403c412b8052 0x1a24664812b042a))) (q (q (w 0x17402f80290fee 0x1fe444e885907c6 0x1e66ce87cb13f6 0x243c06687e3025d) (w 0xb4c30d86070ace 0x21641838303042a 0x36743e587f9113a 0x113401489fb1992)) (q (w 0x16c00982f3105e 0xe4179882f00f2 0xd43b28029108a 0xdfc0eb85688027) (w 0xc6c2598384806b 0x32842b28395009e 0x8241068577154a 0xa9422a887880f3)))) (q (q (q (w 0x110450c88870413 0x20bc6ce87cb13f6 0x15dc2b2836505e6 0x26bc34486c50c8a) (w 0x2f021f1c5770aca 0x15dc5a88aa50a7a 0x2ffc1098462889b 0x2812227c02913f6)) (q (w 0x14ec10888b10426 0x11341f1844f0a3a 0xa44fd8a090a02 0x222108c2f3105e) (w 0x15dc60a85011432 0x221a1f1cca1154a 0x19f415f81051432 0x22c414a83030d12))) (q (q (w 0x328407382d107c6 0x8440e48201154a 0xa46ce87cb13f6 0x22b403c82f3105e) (w 0x19409540798072 0x7dc16a829100c6 0x1fdc3448305060e 0x12d43d541f78052)) (q (w 0x84608280f1110e 0x1c8405c846110f1 0x243c21e8211025a 0x1f2c41780290c0e) (w 0x26a2108c9fb1b3a 0x36743e581f70426 0x216444e87f913f6 0x846220821087c7)))))) (q (q (q (q (q (w 0x1f2c4fd836b0411 0xacc18142099b3a 0xa40d481af04ee 0x1eac14a8036889b) (w 0x221c2f384bb1162 0x84418d89cf0412 0x20bc0fb821307c6 0x243c366881705e6)) (q (w 0x1fdc30386b30d12 0x4c43580791152 0x21640148091115a 0x1f2c4fd87f9113a) (w 0x4b2009c8451b3a 0x22a03cc90f0172 0x304488408b872a 0x82625f83fe8123))) (q (q (w 0x16ea108c37b1181 0x39a1f1c2930182 0x238a1ffcca1154a 0x17e2227c293029a) (w 0x11562fa85db14a2 0x2b92231c90d145d 0x2172245c0d10d56 0x21ac4338865195a)) (q (w 0x53c3c1448d90be 0x2232256c7c5111a 0xc8400744b59386 0x12fe1ca8bc8801f) (w 0x1e9a26ac0f71105 0xa435940f781ee 0x1376697889089b3 0x3232276c93709b1)))) (q (q (q (w 0x20c2153c2a70baa 0x31c22944ef85e6 0xf0c1ca83c089f7 0x12bc5688962872b) (w 0x1c41e0451992b6 0xce41ba83c28a3b 0xc5c50c437580f6 0x14e623784e48a6b)) (q (w 0x1e122a3c2250b51 0x12ec33a45498526 0x157e2e885be8a97 0x8b2011c3e50045) (w 0x183c1ea422d8c1e 0xf8e0a683e287ab 0x35822b1c60d198d 0x182c26f4575862e))) (q (q (w 0xe8e18b83a289bf 0x274a2c2c1730ca5 0x141c14f459d828e 0xf9e14c83e6853f) (w 0x382231c31708c5 0xc3420440e1888e 0x82618b82088813 0x3922cfc61311e9)) (q (w 0xa41b140e582e6 0x16ce014830486c7 0x23ca2ddc60911dd 0xfac1f845bd8c1e) (w 0x82618c820887e3 0x30121b1c12906c5 0x27f43da45bf8742 0x15c46086a08bb7))))) (q (q (q (q (w 0x17be4868bda8bcf 0x170a2f8c0fb0f41 0x1b1c09745fb9b2a 0x304411449d893a) (w 0xa8c42345ff8efa 0x41441a46018eea 0xbaa304c7bb10be 0x24441d42eb820a)) (q (w 0x1f0443e88250efe 0x1d4c695812e8c1b 0x54c1e886e08c1f 0x22544658a8082a7) (w 0x1f32308c9a71122 0x86440d46138bb6 0x20b414a88ae8433 0x187615186368c2f))) (q (q (w 0x1de2008c0111b45 0x217c40f88350122 0x8743a646278f76 0x282c09746378f92) (w 0x190e02d890a8c7b 0x194e2b08c8f0ad1 0x2052340c3eb0099 0x44234ac441117e)) (q (w 0x275c60241118702 0xf3c421469f8afe 0x1aae109873e8d53 0xb2632985d50591) (w 0x16122eac0d10c51 0xaf415d804503ca 0x1e3416b811e8d73 0x1a5c6b28738823f)))) (q (q (q (w 0xfe45dd46bd865a 0xff410443f99646 0x826261896b07e6 0x82426183ed12d5) (w 0x29846b2895c8413 0xfce19b87d1087a 0x130e4158a051155 0x1b1e19084f715b5)) (q (w 0x20e407986f10f2d 0x174453d46cf988a 0x1b6616b879a8daf 0x193440f89d50ea9) (w 0x1b9632786b301a2 0x208a1b6c47306d9 0x1b5c1b046eb99de 0x1bb61118c9c86c3))) (q (q (w 0x21bc4448a570ef9 0x1b1c44046ef8052 0x1b1e444888310de 0x2bb2378cc1f0f99) (w 0x19ac4ae83c1009e 0x1bee0ac878a8deb 0x155237ec2a30ed1 0x14521c5c38b0722)) (q (w 0x2a620dac1b50356 0x2aa1cfcc15073e 0x257402b46ff89fa 0x15a1cbc4b7072e) (w 0x2dac0d041ad835a 0x8140d684231482 0x14f44e785271392 0xe5c18d89ff0666)))))))) (q (q (q (q (q (q (q (w 0x34142fb41ad917e 0x210427b883e872f 0x1c06603882a8a7b 0x1f02382c46f0e21) (w 0x192a383c8251572 0x26241e8806109b6 0x181e014860689b7 0xe238ac6af0769)) (q (w 0x108c318471d80f6 0x4cc32684d88c63 0x196c52784908267 0xdfc5e244918ba2) (w 0x2f0c4cc831a8e53 0x39e073892e8e7f 0xc5c5c484b90235 0x1d1608284a08237))) (q (q (w 0x21ca028c21300a1 0x141443f889d074a 0x32b43e343a58a16 0xe623a5c7c50f7e) (w 0xdfc54943998d2e 0xdfc02685648ea7 0x29c0518a28809b 0x1596149876886ff)) (q (w 0x122e18e805b0915 0x14ec1cf8b171345 0x2e4c61381348ecb 0x2f5c2d0802c8ef7) (w 0x2ed2016c3370a2e 0x2f5c05a8b1f0062 0x2d61ca831a8063 0x1bd46b389991569)))) (q (q (q (w 0x168602b83370776 0x168434b88bf1015 0x17ec2fb45a180ae 0x174e20e85d308c2) (w 0x34440ed45fb8636 0xddc2bc857b0b4e 0x34da0edc3e11926 0x1ca18bc3170906)) (q (w 0x263c1d740739376 0xcdc05a457b8da6 0x1bd61e28a24816b 0x5cc0bb8c090fe1) (w 0x1edc0de87748f13 0xbdc3e641bd8f2e 0x17c3f147ab9032 0x82202fc131025a))) (q (q (w 0x2ef4410420982d6 0x4e17780128f97 0x1fda3f0c0291af5 0x27425047ef8052) (w 0x1acc36680ff0c9e 0xe461c885728943 0x9ea009c013102d 0x11cc27d45738532)) (q (w 0x103c06581b688e7 0x7ec29d8108836f 0x13ee4fc8476881f 0x18d23fcc34d053d) (w 0x7ac1a5847504c2 0x236c181872f0bd2 0xd2e3fb86890cc6 0xdec19c807b0785))))) (q (q (q (q (w 0x2c415a863e8c6b 0x1d22403c0290c9e 0x3a405848098412 0x2261f580888163) (w 0x1af65c386bd0edd 0x1af2166c2cd1801 0x12f427880570cd6 0x5bc0908963095e)) (q (w 0x1dac014824089e3 0x48405c81410272 0x12bc26287690efa 0x1724461413982de) (w 0x1e2c1c581e904b2 0x300428985550b72 0x23ec50f82af0be6 0x1b2c36485c70d5a))) (q (q (w 0x101424d86e90e26 0x13dc1b5813908c2 0xd5c3bc8b0b0f0a 0x1db45a08537063a) (w 0x299c3c180130eee 0x5bc257877d12c6 0x258a09cc4bd09e2 0x12bc09c816f1696)) (q (w 0x283c4d1413989e2 0x15c25582888483 0x13143b4435787e6 0x1dac01480370717) (w 0x3c43b443f38ee2 0xb5c1c5449b8412 0x12ae21680e88717 0x126c35843f387e6)))) (q (q (q (w 0x10b410e87730e92 0x4e43c3838b060a 0x1fdc34487710ed6 0x131405943058052) (w 0x4c3b883050937 0x54440443058eea 0x13c63b8876b0166 0x2ddc3be80b91221)) (q (w 0xa405846bd985e 0xd5c57680568163 0x13c435e84c1095e 0x1dc43b58775060a) (w 0x1dd21abc16f0052 0x37a1f9c68907e6 0x258c179854d170e 0x298433589a30dae))) (q (q (w 0x4e40b783f30aea 0xe41ab83050ee2 0xafe2c282be8273 0xc143f78139063d) (w 0x6436682828273 0x1de448986b30c9e 0x1e043b680130a6e 0xd140b7849b0052)) (q (w 0x12bc3be80f312c6 0x13143b487710ed6 0x37c0178330860b 0xf945c38a3305da) (w 0x258c257830500ae 0xbe09c877102de 0x4e603089ad1311 0x317a182c99501b9)))))) (q (q (q (q (q (w 0x2fd4009431f844a 0x1dfc3b88c22868b 0xfce2df801286af 0x1a82278cb170bf5) (w 0x68c009446388c6 0x15d648280128347 0x16fe3aa8061103d 0x166a2fdc60b09d1)) (q (w 0x31c5f9459b895e 0x5bc090460b8efe 0x1af6060802e8d67 0x2b3a2e2c5c50025) (w 0x169a364c5a716a6 0x8dc15e46cb94ce 0x2dd400942bd85b2 0x1ba606880ae85b3))) (q (q (w 0x313a389c9330025 0x2c5c06246bd8d7a 0x1dc635e8b128edf 0x1fde3d580f10f59) (w 0xc9434c8a8b0599 0x7cc0e78b3f0cce 0xa43318a3706d6 0xc9631b825e839f)) (q (w 0x1dea2cdc4c10b35 0xd5a31bc1fb1b06 0x363c3a64667818e 0x58c0a8876a8d33) (w 0x3fc0db41638d32 0x210c56d883e836f 0x8ec14786b88d33 0x263400946b9835e)))) (q (q (q (w 0x202e60587cc9013 0x4a211c4230025 0x170400942498492 0x170e2e180128b83) (w 0x140a27ec4fd0025 0xa418345038b5a 0x13a601484e8860f 0x4a272c02909c9)) (q (w 0x175c00945d18ba2 0x17ae01485ea8baf 0x17a22f6c0290bd9 0x107400945e98052) (w 0x10862108012883b 0x4a214c4290025 0xa42cb4427884e 0x164e01485928b2f))) (q (q (w 0x139a2cac0290b29 0x93c00944e78052 0x9361268012849f 0x1662181c0290605) (w 0xa42b345998052 0x204e51a80128acf 0x4a280c5ad0a01 0xa431f481594ea)) (q (w 0x205e01488e88c7f 0x1b8a410c0291295 0x16b45a046e38052 0x21165598012905f) (w 0x4a42ccafd0025 0x2384009485d96b6 0x1906014864090d7 0x1ada331c0290cc5))))) (q (q (q (q (w 0xa415646b78052 0x21be5398012855b 0x193a21fc43f0025 0x2d5c009464f8052) (w 0x21e62d68b4a90e7 0x4a443c8b30025 0x16b429b47fb8ff6 0x224e5c380128a6f)) (q (w 0x38a44ecba30025 0x241c00940e38b5a 0x99e13380129153 0x2842388c0290e21) (w 0x71400948ad8052 0x177e2d685de838b 0x1cb219fc029067d 0x262c009472d8052))) (q (q (w 0x22ce61780129163 0x1b8245dcc2d0025 0xa426946e18052 0x230e2d68c1089a7) (w 0x4a464cc050025 0x16b45f748e196ba 0x23a6624801291c7 0x692399c7330025)) (q (w 0xa463541a58052 0x5f60be801291d7 0x4a477cc650025 0x196c00948f198c2) (w 0x23ce65780128cb7 0x4a47accb10025 0x325c009490196be 0x195e32b8012920b)))) (q (q (q (w 0x4a2e6c0290b99 0xa422543b98772 0x2036014880c8897 0x33223c9c0290f25) (w 0xa446649078052 0x245e0148c2a919b 0x240a358c0290d61 0xa439749038b5a)) (q (w 0x24a66a380128e5f 0x2442495c5ad1a41 0x2ac00949118052 0xee014803a8157) (w 0x61202bc0570025 0x1a400941858052 0x1256014849480d3 0xb0a144c2890025))) (q (q (w 0xa44f842c38052 0x24de0148aba9267 0x4a49ccd0f0025 0x157c009494199a6) (w 0x250e4d180128abf 0xda4a2c9670025 0xa42ce40378052 0xf7e01483de8b3b)) (q (w 0x91a1a9c02906a5 0xa404842478052 0xf8e01483e28123 0x523f9c0290fe5) (w 0x2fdc00940158052 0x2560148094928f 0x244a1e4c0290791 0xa40f949138052))))))) (q (q (q (q (q (w 0xd06014834083e7 0x4a29cc0290a71 0x16b424642a7854e 0x576014815c891b) (w 0x4a2f3c5e70025 0xa431e494b95be 0x1b9601486e48c7b 0x4a008c0290021)) (q (w 0xd84009469f8d3e 0x70601481c086c3 0x189a36bc6d70025 0x44400946278052) (w 0x1836014860c8223 0x4a261c0290985 0x168400942c98592 0x6b60d680128b43))) (q (q (w 0x4a028c02900a1 0x1bfc00944918922 0x1cfe39f80128dff 0x54a26bc02909ad) (w 0x16b41d241538052 0x174e2e98012874b 0x1f2a4a6ca710025 0x1d9400947cb8052)) (q (w 0xe5e1cb80128ecb 0x4a18bc3170025 0xa425046318c62 0xd2e014834a8943) (w 0x4a382c0290e09 0x36c00945298a52 0xa601482cc81b7 0x4a120c2410025)))) (q (q (q (w 0x16b430542cd89e2 0x4e31b801289e3 0xb5415c81e50b65 0xa4414782710c36) (w 0x210a15cc62b0d22 0x13dc60445ad922a 0x18de14980528c17 0x30f248ac2930ee9)) (q (w 0x22224a8c6890ce2 0xbaa4a9c87d08de 0xcfc41f42eb880a 0x23e42cb49579082) (w 0x2e0a4acc7c90f82 0x16c4f2495d8a5a 0xf661ec8c3092cb 0x20d24b3c7e11075))) (q (q (w 0x25a6421883b0b7a 0x1f824b5c23b0c7d 0x13040ec496f83da 0x25c607d893683b3) (w 0x20944bbc4690fc1 0x5bc41281ed02de 0x16f441641ed8f2a 0x1e54234896e9307)) (q (w 0x25c4178881a92df 0x136435f8a6b12be 0x7b441180af08d2 0x25bc41284af0f2a) (w 0x25be4b9866283db 0x13140f6497194d6 0x26260218b0683db 0x209426281590f29))))) (w 0xb2c77302ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,193138594659002634868287946758),(5,136905372663886),(7,103367400792108542871592982),(8,1117024662808436768),(9,75264524642104469267742834),(10,29233222134314316329596796922178171858345584148490),(17,1121523315909451977),(19,72846304000435343800713398),(20,481935193277063238),(22,72846304045475188767637681),(23,15101255704),(24,69823804979453883109982376),(26,1058470171138973835),(27,1441184320109928477),(28,174),(29,270246216292581401),(38,1062978718636040331),(40,11878727712),(41,4026990624),(43,119861197521010),(44,9187564034978701623374),(47,7890565457472423925014783756255249),(52,124830593399778821875916829),(54,1040445877024596103),(55,131953140301878),(57,8486475169637500330190),(58,12987016787981636984849),(60,1950141653927059482),(62,1544798451580813362),(63,96722330548270654896406560),(64,187),(65,117659959279767),(66,27506087995559712257204238),(67,8855405529915917942896),(68,72846488553454371031695569),(69,7564079388915934544008),(71,1040449725517127830),(72,3357573164031870754841),(74,960738189015586722443776229393),(76,1085482420772519966),(85,124255217016946),(86,86446239720617418101612566),(87,14362787926),(88,136351656149024),(89,10604478497),(90,8523364152535823220878),(98,136903694680245),(105,118477903405421912725274630),(108,1040449725651321031),(109,14295646322),(110,416),(112,846816880043695580120248672326),(113,9187460451637516640371),(114,2271899778879121177442568313651206),(115,1085496718383448252),(116,16644489273),(123,916146356987535491015058538524),(131,11437499272096353927190),(132,8560329705974331482318),(133,34760233285631685872205855),(136,8670956121169920614514),(141,581898015011997952938223976583),(142,1288077324264357913),(143,94906506713487256041439262),(144,132506252411040),(146,75264635318065312367788238),(147,112443752355270242096021554),(149,1115127104275570395223909618900013957127421958),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,17044175241230),(154,1121528813870399654),(155,75264635367604908268863694),(156,6775032974612055878588697816588305),(157,981897982156300435),(158,132502963167313),(159,972895727079022663),(161,1932092074401251350),(169,53331615801361),(171,9150666047630171045977),(173,123157785034785),(174,63779392602162),(175,199018785882147),(176,1121528813870317737),(177,10604380193),(178,12214255649),(180,66524144861216),(182,1121528812326690989),(183,15101272279),(186,203417369329699),(188,91819019944070),(189,94018043199622),(190,1049459124130234482),(191,124804368777350),(193,14905419600110310195234),(194,1441288232414609440),(198,503637843795665278203456558679590902759458),(202,1324087979945549830),(203,1324114368224616454),(204,1121523314097250473),(205,1058472916629209118),(208,819750800968704134),(209,1121525514999611506),(210,32989308665882),(214,8892371094353368219762),(216,119310971953294),(218,1612345298024603689),(219,856757880895007686586643243027),(222,86445059002895915083579447),(223,9150670557827942711496),(224,409860003831472142),(225,8855274888140710928435),(226,559615093345517799776568885302),(227,14362001441),(231,9774940824157369249809953751065190916739494461450),(232,1342130966025822218),(234,972895730301067431),(236,136354006221005),(237,8892389103253648261258),(238,12766061192959392145434),(239,1121523865061081256),(240,1053944578930204810),(246,1013429225384730678),(249,58830449360938),(251,2028436574840827119644608366379039),(253,1121528813870252205),(254,1121528813870096557),(255,932341339932188702),(259,132506990485677),(260,123709487816849),(264,1058466322848489614),(268,1116994974383554617),(271,277328793864097631546246447120),(278,1585329197751205905),(279,1040449725315334286),(288,1121523315909525618),(289,11289920815357093109778),(290,1058466322915647630),(291,2312474499490454489182211777249312),(292,99517816004722),(293,2312442301262406305528384630046738),(294,100617327632498),(295,102816350888050),(296,837769598330101906),(301,8855364983771751915550),(303,3758489632),(307,1017933926738862194),(308,1121528264315601077),(314,11843327642267988451354),(320,12550848566),(321,7017998479299016757760075512365062),(322,9187564036628304756881),(324,69823546729544850863652978),(325,1013423729169260689),(333,132506655137968),(335,277330306866150144393750085666),(338,86441553801713007995387935),(339,9187564043223428407410),(340,284753715308032908034016804895),(341,1121528813064675473),(342,32438948806682),(343,3449203),(347,59822521210098784730594229708680224808),(348,71952335094390630085134960507564015639),(350,11585073224685896048666),(351,52174349017582079009859652012376014858),(353,6107578394),(354,9150598488137800417440),(355,129207784546474),(356,9187537018878160076914),(357,9187564043225576104141),(358,9187446934790850691186),(359,97314899681312),(364,8707921675711564857458),(366,16175014064),(367,247606446115881701997610811420),(368,1085497268072358096),(370,15033663521),(373,104579868404599722252656671),(384,7018293144695921571928420030791706),(385,175925887434784),(386,347),(387,175925618933792),(393,14499591248083033849922),(395,9187514494833447780466),(399,1085495067438080145),(401,86444911428887246354432014),(402,8855148803290304872478),(403,12027664488512367419398),(404,2068998919981883390543564107759622),(405,1121528809910419486),(408,936862535436583047),(410,96722109187342873920225336),(414,53330005327897),(415,517972787932479526),(416,2028481148238286038349670804348957),(418,1058472919313989746),(420,891425031574052344718489354278),(421,1349336658593059352075972732687357361057447968),(424,1117015863494377505),(425,1193225992035504769351963476334033625973735442),(427,15032655896),(429,123314123386405015691821122),(430,9150670557278186832060),(432,1121515066552057970),(433,8043618171434928898079),(435,931005871429744064899861381174),(438,124528251687765581783891993),(441,12175328513094859710474),(442,8080642292017880490119),(444,1085496717511073962),(447,1058466322848080019),(449,1080925486911315991),(453,123699152248856),(454,1639371844329496620),(455,10884029392041627942946),(456,269902968788146322503121567778),(457,1558304301049831450),(458,113813212414094),(459,75264635300050911911919730),(460,614091105900292572029103235270),(461,9150593985088197378198),(463,1121528813870227632),(465,126458267345102),(466,1666451723256750181),(471,1504246261309063238),(472,123314603015258981840576578),(473,4026925088),(474,1504245711217672206),(475,32438814507037),(476,1058472919582457970),(484,463919145969901590),(486,8855419042361449373723),(490,1855545175393804320),(492,2292159902540046377448017102250018),(494,1117025214175510701),(495,517946396431958042),(497,247724369865023502),(499,36574249186331140179812377),(504,72846451650959024357851345),(505,136902956515442),(506,132505379938449),(508,1121520013012082833),(511,132506923270320),(513,1121528814138654798),(515,199027308986435),(516,2332724718724998253256490438705158),(519,75264524642109967228846253),(522,12470404365078758055954),(523,282280555275775397087943393298),(524,12470512453668838203410),(525,981851245260775511),(526,118211795902578),(527,1085496716705767622),(528,117112149532786),(529,120410953375858),(531,118211661160562),(532,120410684416114),(534,183),(539,579421832554398342737652990090),(543,124259109585010),(545,100067302621214),(549,3579078225698459222047),(550,792375319070627035314632597536),(551,247725469376651278),(552,1540279456911474710),(553,1540279456911376406),(554,1121523864255914168),(556,75264635363109005894017224),(561,1040445323913339022),(569,12618117929805699014681),(571,123314123386405014953541657),(573,122105197404644304371384354),(575,2434136767347830231678982132613144),(578,792729753094307879),(581,60149335686491133622616095),(582,7505070978810781986970028349177906),(583,8634058129426230091926),(584,1121513968651141234),(585,188030850195478),(586,1072108970797892674968132771862),(589,15100788769),(590,3357676734178849406990),(591,190221619118106),(592,409868250168680467),(595,986402131404865678),(597,2031673),(598,1035951070201561121),(602,8634112177563386011744),(604,14698479773),(607,129206643695786),(609,96723216208173269390852128),(614,29922832695026112912244742),(615,9003020034147788226716),(616,12987052816778052313120),(617,3579028655864109285398),(618,916146359274931756155043266610),(619,8634085146068742004762),(620,428),(621,255044967754003262176997064721),(622,1080987070233444441),(623,4464634536726706454560),(625,66526963753040),(626,193520556769312),(627,193520556703776),(628,1585320401054597152),(629,128107534688406),(630,48384350666774),(631,136351186878518),(632,6937138747480824028780692069081143),(636,194621209395299),(637,136129065463146919049809389030130734678022),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(651,1044962122311327951),(652,132506252337312),(654,936862535235526801),(655,981899631557959818),(660,71032915262005098922950770),(663,124523824041332732282142752),(666,1794261),(667,8043753311868269699187),(668,1585333595798167584),(670,8634112156672665083962),(675,1085495067505189009),(676,128649974456375),(677,123160000446497),(678,8855486620552029077654),(679,123709622509772),(687,136904365981810),(689,1441218403963764753),(690,85765732622364),(691,17594266599438),(697,11437526291493953937430),(698,1017933926738837618),(701,1589814654229102662),(706,32040223802813787805122570),(707,1099010266178748588),(709,132502963200081),(713,1657386792527921232),(714,1657386792527921200),(715,1657386792527724592),(716,1657386792259289136),(717,1053969321498902735),(718,2176931990524217401358),(719,4464621025927824343072),(720,1085494518420791410),(726,1080966175620202557),(729,175925887369248),(731,11437499272096421175334),(733,544997684231733304),(734,508960090113040416),(735,7600878292668978028559),(736,134155586650226),(737,134154512908402),(738,124258908258418),(742,113652751966364216383176756),(743,1675405039931916340),(744,16712114290),(745,9187451444438664429682),(746,86441406101657428185833501),(747,16443416690),(748,1117024664621293736),(749,819742001720664094),(751,136355884990579),(754,12987016787981636993041),(755,8043748801118460821618),(756,1693419988130267192),(757,1693419988130136120),(758,1693419987324829752),(759,968390482009923719),(760,8264843959346414444571),(765,12987052816778656350240),(767,981884780364947479),(768,136351924568121),(770,1117025214175502509),(771,432),(772,8043708259925788049435),(773,109412029908202684592807978),(774,67707889516604968001077280),(775,86446239720617418101612558),(776,931005871798895180185370263648),(777,1116992773749678110),(778,14351864145614343323654),(779,1117024661197946937),(780,14499438098204019736582),(781,14315123789751604543522),(782,36574175471427284195606553),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,65894058065325255209631776),(788,10551803340134145040406),(789,3547451),(790,123159933690012),(792,986406525491798130),(794,8670956121173276352647),(795,32989040082969),(796,3514649),(797,3547417),(798,29319698112917294823981070),(799,30790016974870),(800,66528238829624),(801,10552181678238582693913),(802,3383583),(806,3514655),(807,17594266632214),(808,14499591230488700059682),(809,1058470170803470504),(810,14794739135668052885538),(811,1121525515335155826),(812,3187015),(813,136903694680178),(814,3186983),(817,420),(818,1751932143837470730),(819,1008854148978057239),(821,972895730972352647),(822,3186995),(823,14315123807345938333762),(824,3383607),(826,123155906789409),(827,1008859096780365847),(829,3547447),(830,3383611),(831,3416379),(832,1085491219147350155),(833,13872496542762679066649),(834,247606446115877198397983440924),(835,80273610948675),(837,134156593750204),(840,3547457),(841,3219787),(842,132506722181320),(843,132505379938511),(844,886437612163849164542370693178),(845,14942313105852063088706),(846,15052993570294320398402),(847,1121525513388925042),(848,1638557),(849,3285353),(850,711649014735487006),(851,1558295503815794719),(852,8855274878243026100282),(853,797190466264588317),(854,3481935),(855,3514703),(856,517946946456313882),(857,132506252402848),(859,424),(860,6368961373795883989433495803322417),(861,1085496717980852429),(862,123698749366295),(863,3514711),(865,129206173704365),(866,3383643),(867,59487983428382150590640564383324520527),(868,132506990379184),(869,1085497267669598384),(870,3514715),(871,8043618172539943247899),(872,1035908187906162790),(875,136903694557298),(876,927827290380279867),(878,1080944184179867760),(880,6510215200),(881,396364600662482975),(882,62266394973562410019053594),(883,819742003734659211),(884,963870379506655255),(885,8043618185727237677083),(886,1085496718316134569),(887,13873068555998300373082),(888,1116979574979878942),(889,1116972981198831736),(890,132498466873425),(892,3416427),(893,136347495178269),(894,85770027606044),(895,1058472916428152946),(896,8634112154473641828406),(898,544988887064903712),(899,4543710409148386094868209466605594),(901,1053922586415644778),(903,1058466323049701515),(904,53332220182560),(905,136903291977842),(906,1932087675817869326),(907,3383667),(908,3416435),(909,70730204160228680669446282),(910,13892706439),(912,10551929453568162258970),(916,1058459725174530187),(918,63779392733266),(919,66527433523256),(921,8338874179505261527154),(922,75264524642109965081100456),(923,28723388447),(924,1085485721589465289),(925,11437373169657520209951),(926,132506990280809),(927,1058472920589369458),(928,100949254004974105169363023),(929,10551785325185745502233),(930,12765556771658043711519),(931,1058462474557808840),(933,7505070978810781734718419558088734),(936,16926990787607296603275286),(937,1062978718568669323),(946,9187564043225575850098),(951,1121514518406955189),(952,72846082441320582454108183),(957,9187564043223227007144),(964,1630431714076123171),(968,14161633480),(969,32989308600346),(974,1085491219214500000),(981,16643981342),(984,1666466566462398514),(985,8597218685024632193230),(997,3568255355678995814374085643310471410817900550),(999,1121528264047395029),(1000,1040450275608510671),(1002,819735405792378934),(1004,837749804301860922),(1006,70424098393610353373347857),(1008,6510280736),(1009,117570471193471488694116358),(1011,981864992377716826),(1013,3357640720776872411165),(1015,413),(1017,1441184320109936669),(1019,1116978477548396571),(1020,277330306866190676790396420130),(1021,9003029041347177382002),(1023,66526963695648),(1025,8670987639222433071242),(1027,2176968032515577339926),(1028,1062978720179241074),(1029,1116979575516766238),(1030,436899196801646618),(1031,8671005660219488985293),(1032,136905574121681),(1033,986406529451376754),(1034,124259512524914),(1035,29319698112917294823981078),(1040,3579078226249758539802),(1047,8043753311868605218931),(1051,9150593984536695742522),(1058,9187564043225643262066),(1068,9187564043226247241842),(1070,124259244089458),(1077,1058473471284658290),(1079,15168348274),(1081,1062978720179503218),(1084,8523377665534265466995),(1085,188022327369750),(1091,986407080079966322),(1097,7969961827575354515570),(1102,8080646800015688802418),(1108,68312389450507019835555954),(1110,1441184319573041169),(1112,136904365719666),(1113,986407080079450226),(1114,1639370194860736556),(1115,136904835915995),(1116,12322934001327489499206),(1117,1099002568590942322),(1118,196819561537571),(1119,1777873),(1120,113813011112078),(1121,1117025211356913779),(1122,3383655),(1123,2629919),(1124,136905036890226),(1125,9150621011627119288416),(1126,355801964828868625),(1127,1117024664016519257),(1128,10551947470165694996502),(1129,708176663915671796788658708502),(1130,1058459725644292241),(1131,14362820694),(1132,53330273763357),(1133,3449209),(1134,3088705),(1135,8264979067335235330075),(1136,124256962101362),(1137,1117022462577901683),(1138,13872496542763753201752),(1139,8486484160886587252763),(1140,136904768422002),(1141,1441184869798633497),(1142,3088695),(1143,986406529921523826),(1144,986406526230118514),(1145,136901546975346),(1146,1058472918307479666),(1147,36574286196931022469922886),(1148,8855148803293056737310),(1149,3481959),(1150,86867257516055),(1151,1121528814205984976),(1152,124257096343666),(1153,74962256293718162583183475),(1154,8338910223695174844530),(1155,1441182120080048145),(1156,977397681265098894),(1157,10551974489564368805902),(1158,116562259992721),(1159,3547423),(1160,409860003831472150),(1161,409845160357371918),(1162,102258474164279),(1163,931005871798895159290219675704),(1164,10551947470165694996494),(1165,10551974509357457203214),(1166,123155906691105),(1167,8855364996965891448886),(1168,1085494517279613073),(1169,1013423728900579470),(1170,1396182408629731366),(1171,118211527385238),(1172,118211795632242),(1173,74962293205220706565341299),(1174,2629947),(1175,132506923630800),(1176,1040450275608436886),(1177,1585320400450592800),(1178,132506923581642),(1179,63228026216474),(1180,8043744285425212391538),(1181,1121530463808848073),(1182,3514721),(1183,2892097),(1184,9187496482084272898162),(1185,136904768684146),(1186,136905372737650),(1187,1058473471284396146),(1188,75264524642109967430238414),(1189,1121520566325100658),(1190,986407080079573106),(1191,2580767),(1192,11843327641718031310870),(1193,9150593986729276547159),(1194,1008886590141939808),(1195,70730646787462470421659686),(1196,911196412728069753011326812190),(1197,123709555335328),(1198,108203325485551235583762470),(1199,117659959279639),(1200,136904298856608),(1201,1843400),(1202,113812741693455),(1203,1008908577018429472),(1204,72543814246066556087255072),(1205,517946396499173398),(1206,2629943),(1207,343),(1208,517963990832963606),(1209,3449175),(1210,86445058993852977741291542),(1211,14563418144),(1212,117659958239255),(1213,123709756743895),(1214,2547999),(1215,986406530122899655),(1216,9150593984536427307062),(1217,72542264228618128427761696),(1218,1117015865104793657),(1219,8523413684433464967302),(1220,104576326557677773400432651),(1225,16175079633),(1226,3416411),(1227,4219253764885110406635521900691482),(1231,1121528813467664568),(1236,16174915760),(1240,12617969311018801094687),(1241,1044962120432017583),(1242,1035930179346415677),(1244,13208413754460270542886),(1246,968387732626915470),(1247,8633787858466026315806),(1248,136903694917801),(1250,119852807692343),(1252,132505111175335),(1256,72543814295617704243101838),(1258,10551893412126692425745),(1260,252569993078367505851036745734),(1261,8634058125027579117706),(1262,833263249520951440),(1263,986406530055766216),(1264,5050894460773731803735194545209366),(1268,132505111339181),(1271,1058466322848465038),(1273,10551803340134145040398),(1274,1117021357562339383),(1275,16643465271),(1279,132506923507916),(1280,72846488503903778604712080),(1281,8670987648569691291822),(1284,132506923581610),(1286,972895730300936330),(1287,136904835916001),(1289,123157516910649),(1290,13651108582383788974135),(1291,8523382168583599734931),(1292,1794248),(1293,1843405),(1294,123159999938588),(1295,3481963),(1296,11585073225236054728730),(1297,1085497268072218825),(1300,1058466323049865370),(1301,15089945614031377539106),(1302,127008694198471),(1307,3449191),(1308,1040449725315760270),(1309,114363102093451),(1310,968390482010407111),(1312,118211594215559),(1317,1121528813870317781),(1318,1040450824424702118),(1319,136904298930380),(1321,14161641672),(1322,15101288648),(1324,136903694032953),(1326,9187577558973267247304),(1327,936862535235395735),(1328,123709286916303),(1329,932356186829086879),(1330,1085491219147604166),(1331,132506252378321),(1333,12618090910408166268950),(1335,8892393620597372199057),(1339,1058466322915647686),(1340,1950076232918024206),(1341,136905573990569),(1342,120410617782426),(1343,10551929440923711389721),(1345,1121523315238314134),(1346,1058466323519627465),(1347,1040450275608486038),(1348,13208413748962376736809),(1350,1085497268072161446),(1352,1121520016703504534),(1354,7505387856700126030729720984199195),(1356,1121528813870252208),(1358,1058466323519627468),(1362,132506923376816),(1364,981871590654828571),(1367,129207784661197),(1368,129207784562893),(1372,26296202859679909463449626),(1374,1040445326933483655),(1375,932356186828890247),(1377,13577312604388730871887),(1378,1085494518957400233),(1379,13577348635934797389872),(1380,117570471175457090184601610),(1381,132506923573424),(1382,132505849700497),(1384,1085487371528036553),(1385,16711950553),(1386,13355924648406880313355),(1389,13208413754460270772294),(1392,1121523315976298665),(1393,93696068076206599713513494),(1394,10551929453568162258958),(1397,1040455772629491847),(1399,1121530463808970968),(1400,72846488431799447536992288),(1401,1585329197751590944),(1402,12507189738243388162054),(1404,215419400557778545337688121373),(1407,1121528813870252237),(1410,9150666051479267909830),(1416,1670883296013762582),(1417,1085462078800461854),(1418,1666466560019808338),(1419,136903762043084),(1421,16174686377),(1422,8892389113699881304268),(1424,1292583126337929242),(1429,837765741850910743),(1431,136903896277207),(1432,119860593516682),(1433,901329760518984575619112189995),(1435,1121523315976560841),(1437,16174686381),(1441,1085494518957547718),(1442,1085494518957662409),(1444,1666456664482406450),(1446,1121523315976626377),(1448,132506990485703),(1449,132506990485680),(1452,1044962121573015718),(1457,1085496717980950733),(1460,3357699279667662995478),(1462,8634058074443668545626),(1463,127008761258150),(1465,1085496717980942542),(1468,1085496717242679497),(1469,53330340937759),(1470,132506923507913),(1473,13208386729564038815782),(1476,1058466322848104590),(1478,132506923524272),(1481,98967590600871),(1482,134156593365165),(1483,8707921672960638042284),(1485,136904768413877),(1486,30225285546889652440727562),(1488,9187559539076260004040),(1493,1765440743427858438),(1497,120410348306460),(1498,968387729405624455),(1499,123615100291544634567647238),(1500,122407096840658888262115334),(1506,932356186829086859),(1509,1044962122311000233),(1511,62871780391747587306209334),(1513,1040451924674601159),(1514,1049465171377447046),(1515,1040455773166624934),(1519,7600896314770914394139),(1520,8855274911783164182555),(1521,1040450825364299978),(1522,1085496717980590253),(1523,1819518574713471015),(1525,837768498281513018),(1526,810742502202261534),(1532,129207784300717),(1533,1117012560865607769),(1535,132506923630768),(1540,13355924648408021327914),(1545,12064621012759039246370),(1546,1121528814205984944),(1547,1896078671618916402),(1548,1121528812863619241),(1549,86865244250142),(1554,1121528813467541680),(1555,124806650757288),(1556,8523373161384681005198),(1561,118211594518678),(1562,103367622207080622914215958),(1564,136903225057464),(1566,11437499272096421175318),(1567,1558295504352665631),(1573,15033679905),(1581,1035883993079472151),(1585,11437373169657520111647),(1587,8302021240799134081227),(1590,94911671576630870917136428),(1591,10551974491763392094230),(1592,9187311814154826997899),(1594,100949106403997718168084494),(1596,12765628834200420605963),(1600,1324114368224616471),(1603,8670956117324985655441),(1604,114363102445583),(1606,1121530463808970936),(1608,129206509478058),(1612,950361788171845811),(1613,792729752825872427),(1616,132506923434160),(1618,1080950782457413665),(1619,792729752825061391),(1622,111829881547431942942285874),(1625,1085497268072161425),(1626,1085494517279621265),(1628,1085497268071800977),(1630,1121520016166199441),(1631,1121528813467205789),(1632,1116992773615460380),(1633,86441406191729420733243409),(1638,9187527987483609186358),(1642,1085466478256726161),(1643,12618469225971206258775),(1644,1116992772810154000),(1645,8855419025868774957083),(1647,123616354679154344234074141),(1652,1121528813870317752),(1653,8043744286519219970071),(1656,1085494517749383337),(1657,106394327382951211756339232),(1659,13872496536165609562167),(1660,13208332681419566997542),(1661,1117005969499996217),(1662,8486484144393913065499),(1665,111829881506892948957519927),(1669,98967926169768),(1670,856725236208822013031818412063),(1672,71335294263840300300902575),(1674,981883686357368922),(1675,1117005963795832910),(1676,1116994968679555130),(1681,284753715345052498618726211606),(1683,11584825526706189361181),(1684,596757829619378413292138127536),(1688,8855139796093801996316),(1689,963872581348958266),(1694,1080925489058799639),(1703,5829828728713110102049),(1704,136354139668508),(1705,9150670554528199868616),(1706,1085496712611577990),(1707,9150670554527864299720),(1709,1085484072322023622),(1710,15033565217),(1713,113254932422687),(1719,1053965468711075873),(1721,1080925489729904671),(1724,128657893703713),(1727,113257818472505),(1731,1008926173902356513),(1732,15032655903),(1734,132506923409581),(1736,131956428636193),(1740,8855419053355559501905),(1742,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a4c5c2310b85 0x257c488436781d2 0x20024c6c1650f6a 0xc7441744438886) (w 0xa3412f498f815e 0x16cc4838cde9323 0x1ff43d6876706b6 0x1a24237885b113e)) (q (w 0x13846ae87ef0fc2 0x1d9e37088948b67 0x81a4ccc46f0fc1 0x1b22103ca190b06) (w 0xfec537499b9676 0x2676257883a87f7 0x18b24d0c5c70bd1 0x1eb24d1c8c305d2))) (q (q (w 0x1a8417246fb8df6 0x4844d181410242 0x230a090c141040e 0xc6c1af85ab03f2) (w 0x160c45f844103b2 0xb8c47141218242 0x160c36441d98316 0x19021afcd5d044e)) (q (w 0x1bec53384f308d2 0x171c2eb835f098a 0x4840a085830c06 0x160c25e86ca8243) (w 0x48417481f905ca 0x1acc17482e48243 0x504359435f8282 0x2d4452f44f38242)))) (q (q (q (w 0x6fc48e85a309d6 0x16842eb82270d2e 0x230c30186c900ae 0x4841af84f30b06) (w 0x2582090c9f7040e 0xfea0dfc1411326 0x35742c186a10a8a 0x4840df812105ca)) (q (w 0x305411087348243 0x5b435041bf830e 0xa43a0898e82db 0x1ab443e888f111a) (w 0x14045b986b70dc2 0x131c17485831192 0x147a014c00b074e 0x2a3436181a1000e))) (q (q (w 0x6fc35082210a06 0x5b41e28029182a 0x61c136800b074e 0x160c4648121040e) (w 0x13c2014c4c505d2 0x2bc33187e112e6 0x13240148469162e 0x160c13688c9098a)) (q (w 0xa61748121040e 0xe20b6cb511685 0x68601481878c0a 0x1a8451183c50ecd) (w 0x2d4a172c583098a 0x68417286a1059e 0xa62c180290242 0x1eda0d0c8fb0d6d))))) (q (q (q (q (w 0x14a167cc630b6e 0x1e6c41a82e585ae 0x1fcc16b827485d3 0x220c3d3884101f6) (w 0x1bdc15b812684eb 0xa4432a86230e46 0xb4436442b7851e 0x1f5c15b805100a6)) (q (w 0x160c0f18589107a 0x198c1578a370242 0xe9c201435f8102 0x266a1fdcd8d163a) (w 0xd7c29e82e30b06 0x81c28083fb0bc2 0x864168805286bf 0x13262c188c303b2))) (q (q (w 0xb8c2c180510d91 0x13ce149878289e3 0x13241af883f09e2 0x1ac21afc12104da) (w 0x132667e87a505ae 0x21fc5048b6d056d 0xa5407d81730392 0xb5c3f98a210576)) (q (w 0x140409081e30b12 0x181c31586910476 0x132433182af146e 0x3ee103802906be) (w 0x3da278c4f70f4d 0x180c46185c707f6 0x13c415b40f78b06 0x7d40298a09052a)))) (q (q (q (w 0x1e3c3d180f705a2 0x28dc15784c901f6 0x14041af823b0cc6 0xa409081e30b12) (w 0x2d240df40f7840e 0x160c30188c30b8e 0x7d64c2807e81f7 0x1fdc1afc29500a5)) (q (w 0x3ec16881fd1442 0xa4090826d0476 0xabc303862b01ee 0xfdc31640fb8cc6) (w 0x23fc0fe850301ce 0x6fe2c181bf0a76 0x24f414d84e71075 0x7f610c83030d1e))) (q (q (w 0xc0a1fdc5f110f9 0x7f2264c5e911ba 0x7e44f483c501f6 0x6fc46181d905a2) (w 0x81c2c1826d01ee 0x132207bc0290242 0xf1437040fb852a 0x7662c185a7037f)) (q (w 0x169c1e281210dc1 0x2252264c58303fb 0x169429584c901f6 0x2322264c1210b06) (w 0x942278c58313d2 0x13fc06d869f0276 0x2c1cb84cb074e 0x174427888bf073a)))))) (q (q (q (q (q (w 0x62c13684c9182a 0x3dc01482070b06 0x1cf206dcb3b0562 0x211c10c80fb00a2) (w 0x84c1d9405184da 0x180c22284cb1352 0x81c2c1805105c6 0x14606d80290242)) (q (w 0x168407dc5b3015d 0x7e40ec883a8277 0x144464818b85c6 0x3dc090858301b6) (w 0x2e540fc81fc80a3 0x36e02885c70b06 0x48406d835f1129 0x1fc146865a81b7))) (q (q (w 0x1a42788689117e 0xb8c0c5887d0f42 0x1b4c2734069972a 0x36c0ec806880ff) (w 0x1442e38b9503f2 0x3dc0148121040e 0x251414d83dc80a3 0xeca028c0f700a2)) (q (w 0x14602882130242 0x299c4b18a23030d 0xb444648603088a 0x1a607b858300a2) (w 0x78c6ab805701f5 0x9b44c282130712 0x132c1ce85a7044e 0x1a43168603088a)))) (q (q (q (w 0xb444648029040e 0x4ec07b858300a2 0xe240f1826d130a 0xe742d382270426) (w 0x1a430184450996 0xb444648029040e 0x97c07b858300a2 0x132c1ce85a70426)) (q (w 0xb44301844500d2 0x81c090802900a2 0x320413b40298b06 0x246c0ff405184f2) (w 0x16c3f389550fb2 0x208c0e087b480d3 0x11bc2dd40db9036 0x1c06c898681ef))) (q (q (w 0x3ee1aa8a4c81b3 0x22ea090cd9d1895 0x2b6c47284f50b8e 0x221c144831d1052) (w 0x4ec39f83668277 0x12dc2118b79105a 0x1b4c4628a190966 0x59427286d511b6)) (q (w 0x294478413b9062 0x2ae45485750156 0x20c441280e909bd 0x5942348b170a9e) (w 0x29f427f88bb0b8e 0x335404641878846 0xf3c1e8882d0eaa 0x2342bd84e6811b))))) (q (q (q (q (w 0x12bc412408d82ca 0x13c024808d0317 0x1f5418e8359103e 0x61c4598887113a) (w 0x29f418d836511de 0x99c21188151026 0x13fc0558575049e 0xa243ea870f0093)) (q (w 0x108c53e8b171166 0x13e0558575049e 0x12dc36d80791865 0x11a44bd882509ca) (w 0x45c0e287b51166 0x2ac21181650232 0x149409d804880f3 0x22cc520803308d2))) (q (q (w 0x12bc41288f102fa 0xce211886f009e 0xbbc38780d90091 0x108c53e80330faa) (w 0x21bc0558575049e 0xcc07780788067 0x1262e3898a8067 0x25ec41281650021)) (q (w 0xb72008ca190912 0x11a408687950d56 0x30ca027c97b104a 0x4b405c8079896e) (w 0x108c077804f0f6a 0x209427286db121e 0x206c234816512f6 0xb741098184809f)))) (q (q (q (w 0x108c0278a7d162e 0x209427286db0d22 0x44234816512f6 0x35419140118502) (w 0xdf4478817f0172 0x1b6c4878033094a 0x5944bd882509ca 0x18c402d801108d2)) (q (w 0x5fc08987b4809f 0x204c0778a3b025e 0x6c402d8631009e 0x1b6c48788bf0066) (w 0x5944bd882509ca 0x1ed2008c01108d2 0x2f3c08a83c509a6 0x28a41bf80ef0faa))) (q (q (w 0x1f4452a84ff104a 0xcc2118165113a 0x444a680b91166 0x24bc6798824809f) (w 0x18a432286d3095e 0x44440d87b50f2a 0x28c3ea870f022a 0x253405c88b302ca)) (q (w 0x13f403987b3103e 0x108c008804f0066 0x18c310847680e7 0xed427283c700ca) (w 0x191435686d3075e 0x12ec3ca408d8c96 0xbbc40d862901b3 0x1f4c413808d1002))))))) (q (q (q (q (q (q (w 0x2e418e8165103a 0xd940278887103e 0x3543da87730126 0x204c1c0803302fe) (w 0x44459894d00e6 0xccc50c404f8316 0x221c01984ff00e7 0xc6a008c04f0022)) (q (w 0x2d8c2bb84b302da 0x2df449d403389fa 0x25e2027ca190ba2 0x5943f0408d8022) (w 0x24e0f6882508d2 0x59440f89831049 0x436157866281ab 0x33a4577826b0ef5))) (q (q (w 0x77a088c2230442 0xa54181411382c2 0x45e49f8306822b 0x46614a846f0b3d) (w 0x165a09dc3d90dc1 0x25520b0c3db043a 0x1ae48e806b1a9e 0x2c820b6c8f90dc1)) (q (w 0x159a0bec8d1020a 0x50c26c41859912 0x61e1b2817c8287 0x37a041c42d0105) (w 0x107421680a70bde 0x6fc335418b8106 0x115c0c5891d0c1a 0x37c01c82ef0106)))) (q (q (q (w 0x20ba0c5c0a7085a 0x115c22d818b087a 0x1ca401c418b8106 0x5ec0bf85688363) (w 0x27bc1bd802b0362 0x20c22d80a70316 0x25546a7813082ff 0x2e402d802b0d4a)) (q (w 0x136432683c3014e 0xe20c5c08308b6 0x20c22d818b178a 0x6c617788328317) (w 0x276a0c5c4a30315 0x116c05386a50056 0x1b9c0bf80830316 0x1b9a0e2c0a7085a))) (q (q (w 0x305a0ecc42d014e 0x1f6427b86630476 0x37a0f6c70b0da2 0xc640538387157e) (w 0x62c22b845b105e 0x1b9c216817f0106 0x276a0fcc42d014e 0x2e448e856700b6)) (q (w 0x7140bf818b08b6 0x6120fec08303b2 0x24340e2845b0172 0x20c0fc841d03fa) (w 0x22c01280de830b 0x10b405383bd070e 0x5fc0ec818b08b6 0x7e420e81fd121a))))) (q (q (q (q (w 0x960c281410106 0x29c012802b00d5 0x10b406f4025830a 0x1e42015c0a70056) (w 0xac1e083c307ca 0x3674012808308b6 0xae0638572804b 0x10c40508af50831)) (q (w 0x19419083c90286 0x1ae2b3864f007e 0x18a2041c4b70921 0x51c0688037118e) (w 0x114420287128117 0x136431f86bf0462 0x26cc01c40a1818e 0x1dfc1aa80a1104a))) (q (q (w 0x2c5c22088710636 0x23a42f9828d08d2 0x29e46483a10ba2 0xe1c01c8a630f81) (w 0x18fc00684d701a2 0x8c413f882504a2 0x10f4146851b0e26 0x21c424883fb10de)) (q (w 0x9a416686a10636 0x21f4053853b0a82 0x29e46483a11076 0x144429585270f89) (w 0x11cc397818f063a 0x19ec3b582990056 0x1bc426c86bf0c0e 0x2a1a015c5e10f7a)))) (q (q (q (w 0x101a0bfc7d1004a 0x1abc37c83af0b16 0xc2c18484d901ba 0x18438a41858aa6) (w 0xc2417b87b909b2 0x61411287590616 0x62e17887b8830b 0x61642481850071)) (q (w 0xb2c0e2cb1702fd 0x7e6063877683b3 0x21ea0fec84b0926 0x16e438f86bf03f2) (w 0x7fe186830f0476 0x23ac08e82b50e75 0x243c33d87770526 0x34443d86c10d22))) (q (q (w 0x20cc6ce87b9040f 0x17b442d42218102 0x19243b2829f11b6 0x8cc11d8213042a) (w 0x113c1f1890b0eb2 0xc443ed805b00e2 0x11a401c850d0b12 0x212c3bb829302fe)) (q (w 0x61404088330442 0x88c22089088447 0x212c0bf8337109e 0x2992111c1850442) (w 0x5f4426822318ce 0xc2c3bb814d0182 0xcdc0408833061a 0x614110884b02fe)))))) (q (q (q (q (q (w 0x61617b87b882fb 0x1dda0bec03902fa 0x8943ce4221829e 0x21320b5c3fd02d6) (w 0xbbc41980850962 0x5ac3ac80610296 0x52e186830b0eee 0xb5c10a828f057d)) (q (w 0x1a244568907006e 0x27cc32386450cfe 0x514177883301e2 0xe001885100c2) (w 0x1d641fe82251941 0x21540a587990006 0xec3bb400382fa 0xbbc41980f105ae))) (q (q (w 0x3ec20041458f32 0x8041028111097e 0x15dc60a88ff044a 0x84c16883fe8297) (w 0x5ae14a8307022a 0x202210acaa50d41 0x1c5c10a8201142a 0x52c42d816b0d12)) (q (w 0xc3c17788330aee 0xe9c0be8855061a 0x28520a2c1450006 0x5120a5c30d061e) (w 0xe001884f0442 0x5160bf82071095 0x81e27e86bb0e7d 0xcdc1bd84411ab5)))) (q (q (q (w 0x7fc085884b109a 0xc3c0a282070476 0x21240be8855061a 0x1d12001c1b10006) (w 0x52a085c30d0616 0x107c4ff410d821a 0x20120a2c33702fe 0x52e0c580038006)) (q (w 0x52c27e8029172d 0x1ee40be885505ee 0x5f442a85770006 0xbc4419414b821a) (w 0xe00187b90296 0x52e1bd87390971 0x50a0bec5470eb1 0x7e4425830d0612))) (q (q (w 0xf140be418b9096 0x21241da83af00c2 0xdc42687990296 0x181c36686910216) (w 0xc2435b86ad09b2 0x20cc17b87b90616 0x186295818b05de 0xc2403081a10a25)) (q (w 0x1860018853061e 0x20ca0a5c10b0309 0x14ac4d0417d821a 0x18603088048317) (w 0x1840d8c2930eed 0xebc37a855480c3 0x28dc3568a1f0a26 0xc2c18486630d6e))))) (q (q (q (q (w 0x21540018853061e 0x59c18341ff80c2 0x84c30386910362 0x213c1f787590b4a) (w 0x144c29585a307d6 0x15ac1848663146e 0xc3c35b8a1f0aaa 0xc429806110aa)) (q (w 0xe0ff88490616 0x5543ac83f9109d 0x5043dc80b302a2 0x6c60fc814280c3) (w 0x7e650c8a851139 0x42a0ffc89d1431 0x8864268207860a 0x2014177883303fe))) (q (q (w 0x88e177880483ff 0x882085c6cd0215 0x13fc17788330156 0x2ed2110c80504da) (w 0x1b4c03a422780f6 0x1d6424387ef109e 0xc6c47b88d510b6 0x119c2e1832d0b8e)) (q (w 0xc3c18480a30152 0xc42b8853100a 0x109c0ff822108d2 0x213422084271452) (w 0x8841118833040e 0x18d4343407583fe 0x2a7403a83a10ea6 0x88c4198207109a)))) (q (q (q (w 0x61440281ff0442 0x6c44254075900a 0x1d6186830900ea 0x1d4051c22302f9) (w 0x7f4243894280eb 0x22e442d852b109e 0x28dc3568adb0a26 0xc2433186b712e6)) (q (w 0x1d4424830f0616 0xc42b8853021a 0x1d640282ef1066 0x2a637f84291451) (w 0x1ee401b84bb0f31 0x436402829505ee 0xecc427858f0dc1 0xbdc16884af00c2))) (q (q (w 0x15ac086885b1192 0x1adc3488a1f080e 0x201411188330c0e 0x1ee2001c00310ae) (w 0xbdc26c88330216 0x2ac0fe406185de 0x1b3435f814b109a 0xbbc41984fd09b2)) (q (w 0x9b440280750146 0xc030884c80eb 0xe40280a300ea 0x18627e82ef0155) (w 0xc40e82f31009 0x28246858ca08007 0x1d627e8ac511ea 0x5fa051c2d71a4d)))))))) (q (q (q (q (q (q (q (w 0x1204484410b97c6 0x21ba086c33702fe 0x67c01c414b89fa 0x43402b417d868a) (w 0x13f44c38345041e 0x10844a5418582fa 0xf0453083f10bb2 0x67e0dd8179070a)) (q (w 0x34399814b0855 0x83c1dc82c7033e 0x21ac1a282ef0416 0x6140be84fd130e) (w 0x13f414385c48297 0xa1c21f4185868a 0x6c60a5834509fa 0x6140d881d50855))) (q (q (w 0xd1427e82c70e7e 0x194a0c2c00d0296 0x13f40c280551202 0x52c1a2886b0376) (w 0x127446d86ee80ab 0x66c30786cf0c92 0x256c17a8141098a 0x67c2e2805b080a)) (q (w 0x200c2e3824d070a 0xc5417687fb02f2 0x13f45828551141a 0x6740be886b0376) (w 0x61602a83450296 0xb2414387910b89 0x6760dd84fd0a82 0x6740c283f100e9)))) (q (q (q (w 0x52c435834509fa 0x10fc126817880eb 0x5f40a5805500ea 0x1fea02ac4fd068a) (w 0x28b443785fd00ae 0x1d1a03ac05509fa 0x12f443982d9065e 0x77a02ac05500ea)) (q (w 0x40c09740758a82 0x304327414b80c6 0x97a0bcc77f0f82 0x16e20bec21d02a2) (w 0xa7a09fc513027e 0x6162f685eb0b96 0x30ca0cec85d0635 0x45c116419f93be))) (q (q (w 0xbfc09d411782ce 0x1b8c057413b8006 0x1fca0b3c31d066e 0x62c2e0415982b2) (w 0x2534557873e8317 0x1cfc49841b189fa 0xddc02b41bb8636 0x6ec0d8857d10e6)) (q (w 0x11820d8c4fd10ba 0x2e411741bb883a 0x3fc00e832883ab 0x193c0a1846d007e) (w 0xc20689710ace 0x5dc67c87ec83fb 0x11bc2fd41ff82e2 0x82e23884e8840f))))) (q (q (q (q (w 0x88613c897d0259 0x28e2111c4eb16b1 0xcdc58242338e36 0x9462d68052849f) (w 0x99e3e485ad0075 0x69213bc0d10c9d 0x210c327825104e2 0xeac388427f8b5a)) (q (w 0x64c30f428189da 0x34439d827d17ce 0x122c53b42878006 0x2f8413342899712) (w 0x1bc6ce84bb0f0e 0x1be01c82ef0072 0x1b82133c4f7114d 0xa04310835b078e))) (q (q (w 0x193c2b3810100ca 0x253c05142bf8006 0x25443f942c798de 0xb2e14981588593) (w 0x210c1e6823b0441 0x131466d864e85b3 0x32940378d9d0f92 0x1f2435e8d9d098a)) (q (w 0x34f43e442dd9b3a 0x1f2466d864f1b3a 0x36742628ca500de 0xb8c0b7887685c7) (w 0x336c161888482df 0x1bc6ce87c9098a 0x340438461080a 0xb7441682e310ee)))) (q (q (q (w 0x2ccc604408782de 0x934389416f86d6 0x24a41cd42dd884e 0x93421380d705ba) (w 0x1b4c27240d7810e 0x137408e824d8c8a 0x5543c380d710ee 0x21c4488d9d0f92)) (q (w 0x1b4c26e84e481af 0x21dc44887210c8a 0x21c4488d73023b 0x36743e480d7105a) (w 0x554126872085bb 0x93409642e3905a 0x21c4488383025b 0x35c4168d9d0f92))) (q (q (w 0x22446ce87c91ae6 0x93604388cf010e 0x11a423080a50e25 0x29612682dd084e) (w 0x1e1c0a780c10259 0x1f2406b882d014a 0x21e04388911b3a 0x1882052c0030c3d)) (q (w 0xc34d40d78006 0xb76001866e849b 0xc4a176c0030d39 0xc30a42ef8006) (w 0xbde001861885e3 0x2eda17fc0031771 0xc56443058006 0xc2e00187e28613)))))) (q (q (q (q (q (w 0xd4a072c00301c9 0xc095430d8006 0x5600180148257 0x11fa0fbc00303ed) (w 0xc1ad430f8006 0xc4e00183b08623 0x12191c0030681 0xc3e540058006)) (q (w 0x17e001805e8653 0x73a1a0c0030695 0xc27d41cf8006 0xe001806a868b) (w 0xe2006c00d01bd 0x109c36e806b80ee 0x1b7206fc22f011e 0x12431f407780ee))) (q (q (w 0xac446b40498c82 0xd2e09486ce8563 0x129a0a4c1490645 0x1e4a035c06b06fa) (w 0x230450c432381e2 0x12e1be806b0096 0xecc181821d19b1 0x1d52035c6070d22)) (q (w 0xd4e4168825045a 0x2b941e2864500fd 0x7ac14f407f8512 0x2dec12f83cb04c2) (w 0x55438286410e5e 0xa7e17882dc8513 0x76a0d0c1a11705 0x1361f08579009a)))) (q (q (q (w 0x76e14a8ae30bd5 0x2b52140c2810acd 0x2f43c3435986de 0x210c169861b05e2) (w 0x193a05ec7f51136 0xada138c1a504e2 0x13dc16a88fb055e 0xecc35b866304be)) (q (w 0x1fd444d88a702d2 0xa4c06082d886b7 0xd9e11788d686bf 0xb541b7c0410b09) (w 0x8ec0d283df0382 0x1e1a1bec28f0522 0x1134095435f86be 0x704344867b039a))) (q (q (w 0xd6c3f7860707be 0x229c3fa889b1146 0xe0649e84e486ff 0x3040a782790cf2) (w 0xe060a783808707 0x90c08185b11041 0x2dc319866d05e2 0x3ac00b80970872)) (q (w 0x5e12c814f01da 0x5c31d86db09c9 0x1cc433c868304f6 0x53c06083830702) (w 0x1b5c2a6401788fa 0xbc430d40979286 0x3ae1978026816f 0x13f4681840d1621))))) (q (q (q (q (w 0x5543db40ed89ea 0x90e6138652829f 0x8820e1c1c31059 0xa6614c82598182) (w 0x10400243838ef2 0x207c11d8382870b 0x8ec14c438390da 0x288449681148533)) (q (w 0xbb41b880d6870f 0x203424f80190826 0x3cc489864f0586 0x1de2079c4d90d9a) (w 0xe6e40f82ed8122 0x12176c2ed1069 0x8a467843a18086 0x4bc03282828453))) (q (q (w 0x34e17b80d28507 0xc243f0847505b9 0xebe26c864d0296 0x1b3432683cb0505) (w 0x6a410f428389b2 0x5a449282d305aa 0x120c2e943b1822a 0x9ac13185c2876b)) (q (w 0x53e0a7883a84d7 0x312c059820902c5 0x24341df43bd9b3a 0xf2e234817e878f) (w 0x51e3cb81470f6d 0xe21ecc21b0c35 0x16f43c343dd80e2 0x17e42348a130ef2)))) (q (q (q (w 0x10da1f1c28d077a 0x1e003806d0676 0x1b4c4888933075d 0x35c188406d8fde) (w 0xf9603283048677 0x4f6388813d0e5d 0x14ac2c885a9114d 0xfc61e282130bd2)) (q (w 0x16045a28a531865 0x2e428a86031142 0x140c492827b0b5e 0x198c51b86070cf6) (w 0x178c2e3846f10ea 0xd041eb821e84f7 0x4ec453827b0352 0x1b841f885e30b96))) (q (q (w 0x130c02982d103d6 0x9b444c87f108ea 0x17843f7872b0d12 0x6c00e833e84f7) (w 0x11402381f28683 0x2094403883a808b 0x22dc4a140478f82 0x6660cc803887af)) (q (w 0xfc63f280031101 0x521fdca6b1111 0x18ec00a4401807e 0x1b6c0808691121e) (w 0x2bc2105c20b102e 0x4140964407878a 0x25cc0ed8450825b 0x21f20edc8db0c4a))))))) (q (q (q (q (q (q (w 0x100220cc9710fc2 0x271431c864d0d12 0x13643f7864f0ace 0x10063f2887f1046) (w 0xf261e487e110c1 0xf2443282811119 0x29fc08180148793 0x1a44487863b0526)) (q (w 0x1b0440d87d7107a 0x40e0618a6b1a46 0x18e432686890029 0x88433c86710202) (w 0x20e4149823b187a 0x40c3f2887f1046 0xa4c05040158186 0x40e05286608187))) (q (q (w 0x103441c441d832e 0x237c43e441f8476 0x10a617d86b88843 0x8943a6442b987a) (w 0xf1412d83d11532 0x404099425b8f76 0x65c32f82f700c6 0x8ec61e827d052e)) (q (w 0xfea0cbc6070cf6 0x5aa0edc97303b6 0x348c0ed88890d1a 0x16da0edc2b101a2) (w 0xa5e29585ed11da 0x41a158c53b063d 0x330c3b0410781a2 0x16fc63a42f79052)))) (q (q (q (w 0x1d7c15f431f8eaa 0xbdc18f80d109b6 0x19343578a3703fe 0x1b9426c866301fa) (w 0x34421581f685ef 0x222c430883b104a 0x19ec06e867f0fd2 0x167c3e4431f8c0e)) (q (w 0x121fdc7cd0c26 0x344691422d845a 0x32c06780d68863 0x1f840fe880d0622) (w 0x254c22587cc886f 0x10e646b846f106e 0x70221ec28d02f9 0x206c37584371312))) (q (q (w 0x5d426c86cd104a 0x10de20680dd0e32 0x34439081fd0841 0x1c641d28175086e) (w 0x103426c80dd0c9a 0x260406a4437815e 0xc06390830081ab 0x209440d81490f29)) (q (w 0x34467588270fa6 0x10fe1a588d70c9e 0x1e7c44482950115 0x344046408b9046) (w 0xe3e1c78050811b 0x206c3ca81491045 0x127a0a4c8270fa6 0x5621d4c6e10752))))) (q (q (q (q (w 0x52441241598546 0x4bc1d481f48293 0x181c4ca864d0d22 0x4a433a80dd09b2) (w 0xb5c08a44458696 0x20e4444879f0d22 0x19d40a484450c0e 0x8aa0a4c42d0252)) (q (w 0x1a2c65c85df0312 0x6262bb88c307fe 0x159c23a8065053d 0x134410983af027a) (w 0x1f5c10c884704be 0x3fc3758933107a 0x52c49e8421020a 0xeba14fc4d90c9a))) (q (q (w 0x20f4423881b09a2 0xebe26c893d1266 0x24c41582eb08c1 0x19341d4812e85d7) (w 0x11a409c43ff89b2 0xebe1d7883a888b 0xffc3ae89210d41 0x524179829f13aa)) (q (w 0x37426c864d132a 0x1a8214fcd890072 0x33ac23484650666 0x84c403813d0172) (w 0x10b44118169052a 0x4a46c388891072 0x5260a4829f10fa 0xa6a14fc20911ad)))) (q (q (q (w 0xbcc40d81690426 0xa6e0a48039108e 0x13143ca80e9006d 0xe4179844f8d7a) (w 0x181c348829b1222 0x524094849b0292 0xa6e0a6877c8293 0x208c14a85ff100d)) (q (w 0x222414d803905e6 0x1dd20a4c1491072 0x6c446b4017802e 0x75214dc0b901a2) (w 0xfac17041d580b6 0x11461f5859a85c3 0x115e436816b103d 0x115c0a282e1086d))) (q (q (w 0x1a440a4850d0aee 0x4aa170c42d0c0e 0x33416a81a9039a 0xe1c0b483df0b6e) (w 0x207c67d89110382 0x20d4304886d10ce 0x19ec09488630fbe 0x10840bc44578c0e)) (q (w 0x24c69483c50e22 0x10dc0bf802d08d2 0x1144281850d0252 0x52421682e108ae) (w 0x5e61e588d6805b 0x75648881d50381 0xf144b98cd70775 0x21431e864906ca)))))) (q (q (q (q (q (w 0x21620681051232 0x6241028a8d0d41 0x1dd20c4c577042a 0xa543834015802a) (w 0xb864c0846f0476 0x11ea1ddc9970781 0x29404a856305aa 0x174348809585e2)) (q (w 0xfbc10387550db6 0x21402d83bb078a 0x209c3e980cb019e 0xb842188d23104a) (w 0x21620681050252 0x6b44938333004d 0x34426386a111ae 0x33ec17488070172))) (q (q (w 0x20d4016842d103e 0x2b4407540278292 0x33e26386a10d2e 0x24e46aa824911c1) (w 0x1bb45f2803515d6 0x10fa01ac5a109fa 0xd42d080cf0b36 0x9c216812905f2)) (q (w 0x33c21f4035805a 0x10b42d0803507d6 0x2442013c02d004e 0xdb43be402d81a2) (w 0x76c20d88d6806b 0x20e40a4885f028a 0x9c21688231112 0x11a40c7829681d7)))) (q (q (q (w 0x5160bf8bd70a2e 0x33dc103834d0309 0xa543f2887d12a6 0xfac01a41859112) (w 0x45418382d5030a 0x19c449e86890e56 0x51446b873b0cf2 0x162428680eb0a06)) (q (w 0x222414a814910be 0x20e421688230476 0x33c0454035804e 0x52442f85a111ae) (w 0xd4013842d1072 0x50428c8c4a804f 0x9c09481491ac6 0x21f45fd85bc804f))) (q (q (w 0x4ea01ac85f110a 0xebc029863f046a 0x20ec421847502d2 0x20d4423881b0432) (w 0x22e41e87d712d2 0x10410d83090c35 0x70448882d505a6 0x8ec0d282ad03ee)) (q (w 0x227c3fe8831115e 0x11e43f040cf820a 0xd7c416406d80da 0x1b820a4c02701d7) (w 0xe0c0a48185879e 0x9c216808b020a 0x18c10d812a835b 0xb5406681c102d2))))) (q (q (q (q (w 0x224411d83870442 0x26143f4888b112a 0x4140d68861104a 0xd421680270116) (w 0xa7c4ba4035804e 0x22e3ba86bd186a 0x5f432686bf0eae 0x206c10c884309b2)) (q (w 0x1a4422741ad908e 0x10b40d686071222 0x30f201ac027006a 0x10b441182950bfe) (w 0x20e444486070cf6 0xf6c2974035806a 0x5fc41b41ad843a 0x5fc46b41db88d2))) (q (q (w 0x1eb2110c46908de 0xa5e16b8249898a 0x20ea0a4c42d0291 0xa7e42382190b3e) (w 0x10dc0bf846903aa 0x10b401a83a70a1a 0x76c14f41d58292 0xa540bc859e85c3)) (q (w 0x221443e88230232 0xd401381d51112 0x3445b44179885a 0xd9418e88d7081a) (w 0x1c414583c1021a 0xe40be875707da 0x5e40a4881b0432 0x1e520eac035085a)))) (q (q (q (w 0x43446b82a5098a 0x1ac487805b05ae 0x235a035c6070382 0x16c08683bf03ba) (w 0x41426c81c10d9a 0x5240ea806b07da 0x1ae0bc842d006a 0x1df20a4c17d1109)) (q (w 0x248c46b831d07ce 0x5243ad8071021a 0x222441182950072 0x10b40bc806b1072) (w 0x24da01ac027006a 0x71c0a68775020a 0x5343be8035077a 0x43446b4035806a))) (q (q (w 0x704488805b01a2 0x10b4036882c80d7 0x1fd442188691122 0x9c45788851136) (w 0x244435e882c8293 0x210c4428149085a 0x95c09d4149804e 0x5a4029863f08ea)) (q (w 0x1f5c41e85bd075e 0x86441d881b108e 0xb5416983d882f3 0x2094029825f0612) (w 0x6143f4888b130a 0x5e40e0891100c6 0x120bcc149085a 0x105c366886718f2))))))))) (q (q (q (q (q (q (q (q (w 0x5f400c829b0192 0x704488880d09b2 0x11d441a87df10c6 0x33ec08c859f08f2) (w 0x18244368861103e 0x524216812902f2 0x36643704179806a 0x9c0bc887d03ab)) (q (w 0x144066810282f3 0x86c250824b0c7e 0x5a408a836b042e 0x211c40d82191082) (w 0x52c33d8691107a 0x1be43c48607121e 0x1af4415410381ba 0x40c08289110726))) (q (q (w 0xcd2081c4d90d9a 0x22244118295098a 0x10b430386910252 0x40c31341dd82f2) (w 0x5e402a842d03ba 0xd428681290292 0x526127817e8207 0x8ca0bcc2f31031)) (q (w 0x1c4003822f001a 0x361708842800f 0x1542168103004e 0x6c40ab41dd806a) (w 0x1ccc14d8025025a 0x9c0438891105a 0x13f402a842d0206 0x6c60ee8105006a)))) (q (q (q (w 0x10b4418829b1221 0x167a119c1dd006a 0x62a127c8251302 0x1924118894711b6) (w 0x1d441528ab9031e 0x41427e824f0536 0x8cc0a484ab11ae 0x15427e81dd0362)) (q (w 0x10b40818035004e 0x235c125873a8293 0x1c41b2810d0942 0x85c10d87570516) (w 0x14c0be80390cf6 0x210c170860702d2 0x1f5c423881b0432 0x40c01a8027107a))) (q (q (w 0x1ec06f418b885a 0x1c09689d10172 0x4a40bf833708d2 0xb8a06fc0391122) (w 0x224406f88d702ae 0x10b40818035004e 0x37e0c581050292 0x16c05c80d106cd)) (q (w 0x4b641881c11222 0xe4003817d0eb9 0xcdc23480e90b3e 0x2612003c12902fe) (w 0xb412740e98896 0x4b400388d701d2 0x524216810301be 0x1ec03b40078316))))) (q (q (q (q (w 0x43402d81c0805b 0xb5c065830c80ef 0x131441587951222 0xa7415088270fa6) (w 0x1e5203dc105052a 0x1ec03584c505ca 0x1c096807711ae 0x10b408181490316)) (q (w 0x1ae08c88d6800f 0x33ac3ad8071045d 0x201c0be80390172 0x22244428823052a) (w 0x40c21680071072 0x242944007804e 0x8c46318905031e 0x2614303863f0cf6))) (q (q (w 0x34401a805509fa 0x1c1de81c702ca 0x9e21084d68013 0x9c03bc1290935) (w 0x84c64d402782aa 0x10b4004802680f7 0x5343be800702aa 0x1546254009800e)) (q (w 0x9e00380350252 0x10140f984f50b89 0x1463c81cd06e2 0x318c00d84d90d9a) (w 0x18fc33d82310472 0x26146b781330c0e 0x53c6c384210fd2 0x3440a881550252)))) (q (q (q (w 0x1dc1de81c702ca 0x242168027074e 0x2862003c035000e 0x3362004c5771966) (w 0x97c67d898502a6 0x2804109842d004f 0xd600384b70aee 0x1560e880a50cd1)) (q (w 0x1c4448786af0889 0x1a065c60709b2 0x211a004c0350012 0x20d441d83cf0ffe) (w 0x37e00480359086 0x3a609484bb17c1 0x10a40c682d300a5 0x85c10d862b0e32))) (q (q (w 0x8ec0fb860701ba 0x227c3fe8831115e 0x3a414c87868207 0x154c0818007105a) (w 0x2421681850a1a 0x35fc2cf40e981be 0x3a443688691a2e 0x86c1c740e98012)) (q (w 0x7dc081c2d505a6 0x20944c2823b022a 0x181c344867b085a 0x222c44a88610fde) (w 0x37c07488910fd2 0x1a06fc50d0012 0x20dc38840338066 0xf3c01c82f300c2)))))) (q (q (q (q (q (w 0x1c41d80091086 0x11bc140406181be 0x18c032812a81d3 0x7dc2b382170436) (w 0x1ff441888af021b 0x235c04680e9113e 0x1c004842d0156 0x3a603080df09fa)) (q (w 0x10b4412829b0219 0x1fa444580091122 0x2606f806101d2 0x10b440f80ab00d5) (w 0x21b4430803310d2 0x1c06f84fd0012 0x16c202807e8013 0x43c10884a90067))) (q (q (w 0x34416387ad0972 0x2af4379810b11ae 0x20c444a823b0072 0x186025837b108e) (w 0x42c035c99911ad 0x2be450e407f86f6 0x261411d810b11ae 0x18403f883b104a)) (q (w 0x1c004837b085a 0x2bac054817a80c3 0x18427e83b91406 0x1c004837b0096) (w 0x18625780068013 0xb5c05840098012 0x201a03fc4c50f2a 0x65a054c0d1052a)))) (q (q (q (w 0x22058c0fd00ca 0x2ca06fc1291896 0x1c09480df0962 0x2d1441b40098012) (w 0x140c41d87e11432 0x26042ea87ac81bf 0x19340fa87e10a72 0x1fbc26c86890da6)) (q (w 0x2d1450c40e991ae 0x2428180df01d2 0x1e5206fc42d000e 0x5d43d6879b0162) (w 0x1014637864f0ace 0x1934232845d0172 0x1cc33182af09b2 0x1b4c0fa84e508d2))) (q (q (w 0xd43f780e90d12 0x1c286842d01be 0x4a42a580070976 0x8ec0514073800e) (w 0x2c642388310f5a 0x87a065c3d10195 0x142456140df8542 0x40c08a40e98a0e)) (q (w 0x2614068896a8207 0x2e450b86f28217 0x63c018827d15d6 0x12c28b8bd70a7e) (w 0x72c15d40319062 0xa4409582d5021f 0x2b9439d81010036 0xc446b81070e42))))) (q (q (q (q (w 0x8ec32686250c56 0x20c426c86630c0e 0x1ff442388ab085a 0x242818007113e) (w 0x7ac2e587f88063 0x5a408a86410e5e 0x76c40d82190e22 0x4b628687d71076)) (q (w 0x5fc04982950289 0x516281806b0267 0x235c0a2810b1049 0x1a44216812d0266) (w 0x140c2c480310c0e 0x2c2018c0730012 0x181c315810b8976 0x261411d873a825b))) (q (q (w 0x340968999104a 0x235c3318625085a 0x140c00380311206 0x4a462580730012) (w 0xc60788d50801b 0x3c416b8271006d 0x3544039c7ef0d12 0x211c0948351000e)) (q (w 0x2872099c42d1062 0x32d450c414581e2 0x5a406582130eae 0xa220a4c81b106a) (w 0x8640a488d7106e 0x4cc28687d7106a 0x5262c48007085a 0x1cc06084bb0ed1)))) (q (q (q (w 0x5360088295100e 0x1aa0aac0cd0261 0x4cc2168149029a 0x28720a4c007001a) (w 0x52441d882500e6 0xa7a0a4c42d000e 0x10b4421814d9a32 0x12ec13f41578292)) (q (w 0x23c423480ef0b3e 0xa5440380b9129a 0x2a406a417b8022 0x1c0ab817b11ae) (w 0x5242168133001a 0x29427a835881ab 0x1be416981830156 0x86c06680c911ae))) (q (q (w 0x2a406e8053042e 0x261444881f7021a 0x1fa44458861104a 0x52406a888f1076) (w 0x4cc0068009000e 0x12206acd89085a 0x11a414a808f0172 0x1260bf80110846)) (q (w 0x4cc003800d00d6 0x235a047c42d01aa 0x20ec41280490152 0x4cc21680d5011e) (w 0x1e6c48007001a 0x362b383e50c9d 0x3406680c901ad 0x1e03080068093))))))) (q (q (q (q (q (q (w 0xc32030c6bd0219 0x12047c2550136 0x20d204fc03f013e 0x21f2054c8391a1a) (w 0x10b440d40d589ae 0x207c37583fe8267 0x1b342168823104a 0xbcc495414989b2)) (q (w 0xb5c19141578a02 0x7944ea80de82f7 0x3c401b82bd02f6 0x1fbc344879511b2) (w 0x181c31584d90c9a 0x20c4413881f104a 0x4cc21684bb0fa6 0x9a01bc5890292))) (q (q (w 0x9b45c68213044a 0x14045b9892b006e 0x1e8c0364027800e 0x1cc36c81730f3e) (w 0x7d40588a2107be 0x1a24136834b0152 0x18ac26c86cd0fde 0x794342406d8c0e)) (q (w 0x4543058a890c7e 0x20fc29e83af02d2 0x20d442388410432 0x9b441c883d0fae) (w 0x198c51b87ef0d12 0x48c00380dd0df2 0x4141ff406d80da 0xec2054c4d90d9a)))) (q (q (q (w 0x1f9443f888902a6 0x18943f786890152 0x217a06fc23b0cc6 0x27541d8413388ae) (w 0x10843f4888b112a 0x1b411d813301be 0x19343f7868904da 0x1b6331862509b2)) (q (w 0xb6c0c189330499 0x172c12b85b481bf 0x11d406f814985be 0x13443f08a8903d6) (w 0x20fc29e8169022a 0x1f5c41a88471076 0x1fbc3698689107a 0x37e33182af146e))) (q (q (w 0x64c1ac80c9016d 0x201c16982d50322 0x330408a892509ee 0x1e943d3878f0f46) (w 0x1fbc344826d0162 0x181c31586630c4a 0x12ec3cd80730476 0x1be403680df00e6)) (q (w 0x1c01b802701ba 0xd2c24f40278b12 0x48c00b40379072 0x5ac34486c5006e) (w 0x20ec0ab881b0432 0xd9441c87d7108e 0x1c280893506f6 0xb5c3f54017804e))))) (q (q (q (q (w 0xdec29b86a0806f 0x140435d89ff126a 0x2c404288d68163 0x20c441180370f2a) (w 0xdec1b28a090392 0x2160ab8501126a 0x5ac44480370f59 0xd2c160867d0d12)) (q (w 0xdc1008214806f 0xdec00b80850476 0x282449a81c906ca 0x9c00385011256) (w 0x20f40798796802f 0xde41c883b0fae 0x11e401b81230291 0x84c0f5813d08ea))) (q (q (w 0x8640b48a89022a 0x1f5c41e842d1036 0x14f441f88411076 0x28dc42386070d22) (w 0x1c00b8663055e 0x21639c8a18806f 0x1b242b5855506ca 0x1f8410982d1106e)) (q (w 0x10b440d8169022a 0x37434886f9006e 0x20ec420853d0c0e 0x5c0138007108e) (w 0x155425080e4806f 0x24440e0801903e6 0xd3c223830e8163 0x10bc2898439068a)))) (q (q (q (w 0xf1434b831d0e22 0xd941b883bf0786 0x6451b86f90162 0x198c06e880d00b6) (w 0x4140e0891109ee 0x1ff444488a51156 0x16240038129113e 0x65432e82dc81bf)) (q (w 0xcfc28985630a62 0x1a5c18e875d085e 0xda41df83c307de 0x6451b86a706ca) (w 0x198c366869100b6 0x136430381c11222 0x223c4458895111a 0x1ffa072c4b510fa))) (q (q (w 0xd941df80f3878a 0x37440686f90162 0x20ac38080db00b6 0x37c21688230dd6) (w 0x1624003812901ca 0x2c601b8017004e 0xf7c02d8c9b0071 0x52608281c101cb)) (q (w 0x135427b85e3027d 0x11a413d81491102 0x249409e88d7031e 0xabc10980b901a2) (w 0x5a44038625146e 0x37c14a823b0cc6 0x2c400b8027000e 0x158c00240df806e)))))) (q (q (q (q (q (w 0x72c0e686890256 0xf7c3f783410192 0x225444681c11222 0x108444787e91116) (w 0x1c05880df10fa 0xdc00b8027074e 0x18ac0bc810a8163 0x10b441540df8c0e)) (q (w 0x117c2028a948217 0x2e421680930e02 0x25fc1e0805b0262 0x136432685350d2e) (w 0x34a098c663055e 0x3640518159047e 0x10b438081f3039a 0x4c4327812f0032))) (q (q (w 0x19343f78689088e 0x57c303862b09b2 0x4c629c88d681a7 0x42c3f786d301a6) (w 0xd94042813081a7 0x34e3f786d301a6 0x15542ac81cd0999 0x235c2b5808506ca)) (q (w 0x6a4364827b0192 0x1f84403873b003e 0x84c16882d305aa 0x5a408a8295124a) (w 0x189437c80d30476 0x1fbc33180dd0d12 0xdc05880df000e 0xe2042c027002e)))) (q (q (q (w 0x16dc0f08213090a 0x20944c2802902d2 0x514097805b085a 0x1364331864d0c4a) (w 0x2c402580df010a 0x5e0138017006e 0x245c23a85cb0275 0x86414f8169022a)) (q (w 0x1cac21680279036 0x20ec42187ef0d12 0x1c41e87d7108e 0x10b44184037802e) (w 0x2c6679881e810b 0x1b4c00b803905e6 0x33c43640d38fde 0x3a430d40cf9112))) (q (q (w 0x4a430483cd0616 0x4bc65383de81bf 0x5c400f81a901be 0x201c16982d5031e) (w 0xa5408a89250426 0x8ec01c80cf02d2 0x1a2400b80d304da 0x136432687ef0e1a)) (q (w 0x1612067c6630c4a 0x5a42e581e5089a 0xbcc412861107be 0x2254430814b0072) (w 0x33c43e84211116 0x1fbc3958689002e 0x198c31284d90c9a 0xb5402a40cf800e))))) (q (q (q (q (w 0xf7c35880c90082 0x70400c842d1062 0x1ff444488d3020a 0x34e26c864d0252) (w 0x136436680430d4d 0x18bc349837281bf 0x37c00280670942 0x244440681ad0032)) (q (w 0x208c375882d0382 0x186a06fc7ef0fa6 0x42e082830b10fe 0x6a408580e5025d) (w 0xb540c78171003e 0x2494109880705a6 0x8ec0b48295022a 0x1a24069842d01be))) (q (q (w 0x189426c864d0fde 0xdba069c3a70cc6 0xf7c2e582170436 0x10b4412861102d2) (w 0x222c44a88910382 0x33c069887d0842 0x5c00387ef0e56 0x4ba01bc0370aa6)) (q (w 0x186c184830b00c6 0x86c066805305a6 0x7dc0868429042e 0x21b401c82f31062) (w 0x22bc42387fd113e 0x181c31584d90c9a 0x7241ef84ee819f 0x280c1bd85690062)))) (q (q (q (w 0x154c2808847019e 0xf3c30e8774819f 0x33c421883f106a 0x34e0038017006e) (w 0x164c3ab83c5190d 0x45a06fc70d035a 0x1fbc06f40e5843a 0x280c1bd85610ad6)) (q (w 0x210c41f852d01a6 0x5c01b80cf0a02 0x40405e40d3800e 0xb54066819113aa) (w 0x45440385b70762 0x10b441686170386 0x21a43fa889b1146 0x136432687ef0d12))) (q (q (w 0x37e00386630c4a 0x86c06682d313b1 0x43408a8925042e 0x1fb4414823b02d2) (w 0x1fbc3448865112e 0x4ea08bc6630c4a 0x4542cf82d308ea 0x218c40f8cfb02d2)) (q (w 0x45c29688bd15e6 0x33c06f803905e6 0x1b4c3448017006e 0x34c3318a370fde) (w 0xbcc50140df800e 0x3bc5c4413d8a02 0x20a43b083df00e2 0x1c425d8d308293)))))))) (q (q (q (q (q (w 0x14b42c983c5048a 0x1bc0d6813d0292 0x15a42b581c902f6 0x37c501837b0ac2) (w 0x140406987ef0e1a 0x1c00b8037019e 0xbcc25d81f480e3 0x1fbc34480370072)) (q (w 0x1b4416403780e2 0x4cc5798037002e 0xdc3f786d3085a 0x211c013884280db) (w 0x1cac344883d0fae 0x241c09540278fde 0xf7c0e581cd000a 0x4140e080cd0192))) (q (q (w 0x222445588d31062 0x1a24094889f0ffa 0x1c626c864d0fde 0xf41b284a10009) (w 0x16c1d389db0786 0x2b6c1a0831d019f 0x1f4c411870101b6 0x28dc094882b1052)) (q (w 0x1c407581ad0cc6 0x1b41d3842d004e 0x5c00380370fde 0x4bc0e6800481a7) (w 0x32413d810b07be 0x167c1698171019a 0x249413c82170436 0x8ec0b48295022a)))) (q (q (q (w 0x1c407581ad01a6 0x1b41d3842d004e 0x136432687ef0d12 0x5c01b86630c4a) (w 0x26140be4027800e 0x35401c80cf05e6 0x7044ae831d0042 0x2254446889115b6)) (q (w 0x1084447883b0fd2 0x28dc01384b510fa 0x1c00b80370cc6 0x22bc579886c804f) (w 0x2f2036c7ef0da6 0x2a241ac80cd05aa 0x20b427b880700a6 0x21a445188a70c2e))) (q (q (w 0x37437c8663146e 0x2bcc40f4071800e 0x4fa067c7ef0da6 0x2e4234827b09ee) (w 0x9e4069c59f11ae 0x33c11d82950232 0x1b403881170a5a 0x28dc312842d006a)) (q (w 0x5c01b8663055e 0x304c1934035800e 0x11e4010821704c2 0x5a408a8119122e) (w 0xa7c34c895d1512 0x20fc29e881b0432 0x1f5c42388411086 0x1fbc3958689107a))))) (q (q (q (q (w 0x40a036c663146e 0x20a411d8169052a 0x1a2445188970fda 0x1c633186250fde) (w 0xc74079851d0071 0x6b43aa870115b6 0x198c51b80710fde 0x34c40340cf800e)) (q (w 0x33c11d82950232 0x4b4038806f0a5a 0xd41d3842d00da 0xdc33182af146e) (w 0xd60138007002e 0xe42cc807b0ab5 0x1c3443083ab075a 0x235a036c05b0fde))) (q (q (w 0xbcc4de88250e42 0x2e402d806d0072 0x193c097831d031e 0x51456d895d1196) (w 0x20ec44a888d1122 0x9c01a84b5111e 0x3743268a370df2 0x5c01b84d90cc6)) (q (w 0xc2c30d4017800e 0x7240bd8248804f 0x7ca01ac5011412 0x49c1598557071a) (w 0xb5431187090e4e 0xde33182af05a6 0xc3408284af1111 0x227c2da823f046e)))) (q (q (q (w 0x1b633182af0ffa 0x1ee0e581ef0aad 0x6cc067c1a90341 0x13dc029825f006e) (w 0x37437c84ab01a7 0x5c2c480351156 0x1c45287fd113e 0xa5c4234035908e)) (q (w 0xecc214808481ab 0x18ac423889f01aa 0x922042c5530c0e 0x1a2442380850fe6) (w 0x10c05240858fde 0x193c09781f30032 0x49c11f82b50566 0xb5431181830e4e))) (q (w 0xabc26c864d05a6 0xc444440438cc6 0x8fc2d8830d187e 0x9745158727024e) (w 0x6d402183b300da 0x136436687fd113e 0x13dc33182af146e 0xdb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312449737668424247267662166745110),(2,23575307942155871548686342),(3,136354945515551),(4,1117021915707818015),(5,136905372663886),(6,123615579906890551083130902),(7,103367400792108542871592982),(8,986406528108871734),(9,75264524642104469267742834),(10,4422025862301046253849943757553695),(11,9150593969138767757343),(17,1121523315909451977),(18,14161666199),(19,2028387053007461865898507810070534),(20,16174653495),(21,963857189796503582),(22,8855369496720516964464),(23,15101255704),(24,9150571414852989083675),(25,319901816802167747823279740456116011925535),(26,74962292984486045942022175),(27,492748808054210104164257477494990757494818),(28,174),(29,270246216292581401),(33,163354645944955315847611964280853858877471),(34,58830448975883),(35,554653359365788907763149307926),(36,1012658830597341971164761939978),(37,14698537099),(38,1085496716705767610),(39,1121528814138777714),(40,93702598165047054264844328),(41,4026990624),(42,32038157726939636452900870),(43,119861197521010),(44,9187564034978701623374),(47,963203790936997240536834424849),(48,4563821965496564683002251084824607),(52,47524444648866386333053929133809156230),(53,963872582959636512),(54,337597494957126319317931589731030470492191),(55,16107921520),(56,594280738806770214743078035488),(57,265742616732360733),(58,9187518998982025461928),(59,15099764767),(60,120410953367702),(61,13355924648405873598509),(62,1544798451580813362),(63,9150598470535613956128),(64,187),(65,1121516718101299314),(66,74962071799233831114792992),(67,1080944732324888602),(68,72846488553454371031695569),(69,3813816749364804379481033703256818181577375775),(70,8080493622094966546455),(71,1193225991038563485151610531389329626622017559),(72,3357573164031870754841),(73,119309226369078),(74,53171574250564517535711672885842100230),(75,75264487744112722690883698),(76,1085482420772519966),(79,23575935203518019092471814),(80,75259838525024071626186777),(81,1414162721943052317),(82,1823976541990764550),(83,5050899417071382699509460421722208),(84,3579078221300412710943),(85,8338914727845095194738),(86,86446239720617418101612566),(87,14362787926),(88,106394327491084333265371168),(89,10604478497),(90,8523364152535823220878),(91,247603725516224686323537100806),(94,39880612679050762345827399152898752518),(97,9186992007449227485209),(98,136903694680245),(101,7932536844291819167761),(103,4243233079294842773545),(105,492748808054210104164368166965532556541984),(107,1841990940500246534),(108,120408737497116),(110,416),(112,846816880043695580120248672326),(113,9187460451637516640371),(114,62128916987921),(115,1085496718383448252),(116,1657386792058101839),(117,594277112177160043023170797599),(118,4766938253766190357717882698653718),(123,4464621029226963460152),(125,127008157278374),(131,93695994163116321102151711),(132,8560329705974331482318),(133,4421711386238358975924283461820422),(134,2292159897098957734867316498489366),(135,11585037196439035723821),(136,9187564043225642967215),(137,9187564043776405733558),(138,1441218405239021600),(141,581898015011997952938223976583),(142,594278926598591848130034262042),(143,94906506713487256041439262),(144,1835041),(146,75264635318065312367788238),(147,112443752355270242096021554),(149,136122750940485778154724214206602305159174),(151,1288047087694594062),(152,12987471700474483974176),(154,1121528813870399654),(155,75264635367604908268863694),(156,6775032974612055878588697816588305),(157,279804675603032994063516573730),(159,61484056442545548688442607980019204146),(161,47834259308566),(163,837756402578964513),(165,10551947481160811274251),(166,614085966194455548264800796704),(167,1008908581716049953),(170,10551785325735635435527),(173,123157785034785),(174,63779392602162),(175,199018785882147),(176,1657386792527863825),(177,10604380193),(178,12214255649),(179,69823103931107737904537631),(180,66524144861216),(181,11807001703885046210592),(182,8855148803293056335902),(183,901329760518984575620118863948),(186,203417369329699),(189,32438411845661),(190,62126165319697),(191,127008090284239),(193,14905419600110310195234),(195,61356343022191452939870230),(196,74962293205223455478489203),(198,503637843795665278203456558679590902759458),(202,1324087979945549830),(204,136904701427881),(205,1058472916629209118),(206,1017931726977564786),(207,986406529585971350),(209,1121525514999611506),(210,32989308665882),(214,15200662114420499152913),(218,1612345298024603689),(219,856757880895007686586643243027),(221,972895731307430002),(222,86445059002895915083579447),(223,14026547232),(224,409860003831472142),(226,1121523315238363340),(227,14362001441),(231,1193230081073897613502191620003070664092303370),(234,8855419053355559501856),(236,1121528813870309583),(239,1121523865061081256),(240,1053944578930204810),(246,4746653355892999837050313785360439),(249,58830449360938),(251,247611886318976968973818789919),(252,1058466323385409650),(253,1121528813870252205),(254,19109721485375612037220243545558081558),(255,1612415116274950179),(259,12987052816778589241376),(260,123709487816849),(261,1115169304108169202558442007937498676564533270),(264,1058466322848489614),(271,277328793864097631546246447120),(272,8523328109439380889689),(273,1040449724912812182),(275,968387731083411591),(276,1085494517749325969),(278,58488323967005453975894397388004081670),(279,1040449725315334286),(288,1121523315909525618),(289,1058456975187476648),(290,1058466322915647630),(291,2312474499490454489182211777249312),(293,2312442301262406305528384630046738),(294,1824012830304206920),(296,8855274910680699306016),(300,16926990841650492131721241),(301,616563962631048896905657065502),(303,3758489632),(307,8855491060922825105507),(308,1121528264315601077),(309,115461137539186),(314,4746623645332425819207001845456928),(315,391843406298734618),(321,19109680920556404512522970366168260634),(322,9187564036628304756881),(323,421969577030705656456758333513648002187274),(325,1013423729169260689),(339,9187564043223428407410),(340,284753715308032908034016804895),(341,1121528813064675473),(342,32438948806682),(343,3449203),(344,9187564043225038971025),(347,4126125166018348756271647798104106132606124066),(348,71952335094390630085134960507564015639),(351,16617317556468447920791208574851399698),(353,6107578394),(354,9150598488137800417440),(356,34758794281953104350126102),(357,1441184320042803225),(358,9187446934790850691186),(359,767579045237236939775961128998),(364,39881261899389527615064919489227513878),(367,247606446115881701997610811420),(373,470989680098624262520963309167350720675871),(374,62266542308819273186017311),(375,1769969634775760968),(379,38219483505848382798536539732298694687),(383,14942272545964605792262),(384,470998320466051795553780915749505871372314),(385,175925887434784),(386,15089702383366206349318),(387,175925618933792),(388,14351814606019314769930),(389,14351832620417824284678),(390,145657469609199642671983077534381105168402),(392,15052993577442018517068),(393,15053052125886106181711),(395,9187514494833447780466),(399,37222562518924701667596430007632920607),(402,8855148803290304872478),(403,12027664488512367419398),(404,435578046205519662110949182453532078579718),(405,1121528809910419486),(408,936862535436583047),(410,96722109187342873920225336),(413,2028481147634597968354644743766022),(414,53330005327897),(415,517972787932479526),(416,517972787932028935),(420,891425031574052344718489354278),(421,981886983817388059),(424,1117015863494377505),(425,106394327572149129712156704),(427,15032655896),(428,13355924648407215857675),(429,4868357695575536308212293714706464),(430,9150670557278186832060),(432,1121515066552057970),(433,8043618171434928898079),(439,32040223802813787805122575),(442,8080642292017880490119),(444,1085496717511073962),(446,19109802622441665846501988808920391706),(447,21925134060230659347520825251581982248843505516550),(448,1932097572361723929),(450,23575640055607891937320966),(451,36574249064727902658232346),(453,123699152248856),(455,51509653890049997393332488773183012898),(456,269902968788146322503121567778),(457,1558304301049831450),(458,113813212414094),(459,75264635300050911911919730),(460,614091105900292572029103235270),(461,62266394734866683778039839),(463,1121528813870227632),(464,23576820647228609348624390),(465,126458267345102),(466,1666451723256750181),(468,104575662474886722212806671),(473,4026925088),(474,1121514519010951282),(475,32438814507037),(478,1761313),(483,954876934013198478),(484,569520125517628268653828104214),(486,8855419042361449373723),(490,1855545175393804320),(491,1121523315506872434),(494,13892722831),(495,517946396431958042),(497,5050914272654085565475512958525464),(504,4665493985154719288114523450630166),(505,136902956515442),(506,132505379938449),(508,1121520013012082833),(509,614090801750051959004069101598),(512,539796866574028533112661811222),(513,1121528814138654798),(515,72846488039968137544138784),(516,2332724718724998253256490438705158),(519,75264524642109967228846253),(522,12470404365078758055954),(524,67707889196797712646012950),(526,30829084315358019092299782),(527,65893319875754501448589363),(528,8265123232001669980187),(529,120410953375858),(531,118211661160562),(532,777461105199692869254003482673),(533,6369444173131509922946491580030998),(534,183),(536,284753715345052498620269723679),(539,304929226564942226107159912208006857883679),(542,101712409124881),(545,12214255646),(549,3579078225698459222047),(553,1540279456911376406),(554,1121523864255914168),(556,75264635363109005894017224),(561,1040445323913339022),(582,7505070978810781986970028349177906),(583,8634058129426230091926),(584,1121513968651141234),(586,1072108970797892674968132771862),(589,15100788769),(591,190221619118106),(592,409868250168680467),(595,986402131404865678),(598,1035951070201561121),(615,9003020034147788226716),(618,916146359274931756155043266610),(620,428),(625,66526963753040),(626,193520556769312),(628,1585320401054597152),(629,128107534688406),(633,126450682765367),(636,194621209395299),(639,15705358563),(640,15436898419),(641,15705333875),(666,1794261),(670,8634112156672665083962),(676,128649974456375),(687,136904365981810),(690,85765732622364),(691,17594266599438),(707,1099010266178748588),(713,1657386792527921232),(714,1657386792527921200),(716,1657386792259289136),(718,2176931990524217401358),(726,1080966175620202557),(731,11437499272096421175334),(733,544997684231733304),(734,508960090113040416),(742,113652751966364216383176756),(743,1675405039931916340),(744,16712114290),(749,819742001720664094),(754,12987016787981636993041),(755,8043748801118460821618),(767,981884780364947479),(768,136351924568121),(770,1117025214175502509),(771,432),(773,109412029908202684592807978),(774,67707889516604968001077280),(775,86446239720617418101612558),(777,1116992773749678110),(781,14315123789751604543522),(785,15089887040847405711394),(786,3449143),(789,3547451),(795,32989040082969),(798,29319698112917294823981070),(799,30790016974870),(801,10552181678238582693913),(806,3514655),(807,17594266632214),(808,14499591230488700059682),(810,14794739135668052885538),(811,1121525515335155826),(812,3187015),(813,136903694680178),(817,420),(818,1751932143837470730),(819,1008854148978057239),(824,3383607),(827,1008859096780365847),(829,3547447),(830,3383611),(831,3416379),(832,1085491219147350155),(837,134156593750204),(842,132506722181320),(843,132505379938511),(844,886437612163849164542370693178),(847,1121525513388925042),(849,3285353),(852,8855274878243026100282),(855,3514703),(856,517946946456313882),(862,123698749366295),(863,3514711),(867,59487983428382150590640564383324520527),(870,3514715),(875,136903694557298),(878,1080944184179867760),(880,6510215200),(881,396364600662482975),(884,963870379506655255),(885,8043618185727237677083),(886,1085496718316134569),(892,3416427),(894,85770027606044),(896,8634112154473641828406),(904,53332220182560),(908,3416435),(910,13892706439),(912,10551929453568162258970),(918,63779392733266),(919,66527433523256),(922,75264524642109965081100456),(923,28723388447),(925,11437373169657520209951),(929,10551785325185745502233),(933,7505070978810781734718419558088734),(946,9187564043225575850098),(951,1121514518406955189),(952,72846082441320582454108183),(957,9187564043223227007144),(964,1630431714076123171),(981,16643981342),(984,1666466566462398514),(985,8597218685024632193230),(999,1121528264047395029),(1002,819735405792378934),(1006,70424098393610353373347857),(1008,6510280736),(1011,981864992377716826),(1015,413),(1017,1441184320109936669),(1027,2176968032515577339926),(1029,1116979575516766238),(1031,8671005660219488985293),(1032,136905574121681),(1047,8043753311868605218931),(1051,9150593984536695742522),(1058,9187564043225643262066),(1068,9187564043226247241842),(1070,124259244089458),(1084,8523377665534265466995),(1091,986407080079966322),(1097,7969961827575354515570),(1102,8080646800015688802418),(1112,136904365719666),(1114,1639370194860736556),(1115,136904835915995),(1118,196819561537571),(1120,113813011112078),(1124,136905036890226),(1126,355801964828868625),(1128,10551947470165694996502),(1131,14362820694),(1139,8486484160886587252763),(1140,136904768422002),(1145,136901546975346),(1150,86867257516055),(1156,977397681265098894),(1159,3547423),(1160,409860003831472150),(1162,102258474164279),(1163,931005871798895159290219675704),(1164,10551947470165694996494),(1165,10551974509357457203214),(1167,8855364996965891448886),(1168,1085494517279613073),(1169,1013423728900579470),(1170,1396182408629731366),(1173,74962293205220706565341299),(1175,132506923630800),(1177,1585320400450592800),(1178,132506923581642),(1179,63228026216474),(1182,3514721),(1183,2892097),(1184,9187496482084272898162),(1185,136904768684146),(1186,136905372737650),(1188,75264524642109967430238414),(1195,70730646787462470421659686),(1196,911196412728069753011326812190),(1198,108203325485551235583762470),(1199,117659959279639),(1201,1843400),(1202,113812741693455),(1203,1008908577018429472),(1206,2629943),(1207,343),(1211,14563418144),(1215,986406530122899655),(1222,7896026205547395506230),(1224,12415533088),(1230,120409006276666),(1231,1121528813467664568),(1240,12617969311018801094687),(1242,1035930179346415677),(1244,13208413754460270542886),(1246,968387732626915470),(1247,8633787858466026315806),(1248,136903694917801),(1250,119852807692343),(1252,132505111175335),(1258,10551893412126692425745),(1262,833263249520951440),(1264,5050894460773731803735194545209366),(1271,1058466322848465038),(1273,10551803340134145040398),(1274,1117021357562339383),(1275,16643465271),(1279,132506923507916),(1280,72846488503903778604712080),(1284,132506923581610),(1287,136904835916001),(1289,123157516910649),(1292,1794248),(1293,1843405),(1294,123159999938588),(1296,11585073225236054728730),(1300,1058466323049865370),(1307,3449191),(1310,968390482010407111),(1317,1121528813870317781),(1319,136904298930380),(1324,136903694032953),(1326,9187577558973267247304),(1331,132506252378321),(1340,1950076232918024206),(1341,136905573990569),(1345,1121523315238314134),(1348,13208413748962376736809),(1352,1121520016703504534),(1356,1121528813870252208),(1358,1058466323519627468),(1362,132506923376816),(1364,981871590654828571),(1367,129207784661197),(1368,129207784562893),(1372,26296202859679909463449626),(1379,13577348635934797389872),(1381,132506923573424),(1382,132505849700497),(1385,16711950553),(1389,13208413754460270772294),(1392,1121523315976298665),(1394,10551929453568162258958),(1399,1121530463808970968),(1401,1585329197751590944),(1407,1121528813870252237),(1417,1085462078800461854),(1418,1666466560019808338),(1419,136903762043084),(1421,16174686377),(1429,837765741850910743),(1431,136903896277207),(1432,119860593516682),(1435,1121523315976560841),(1442,1085494518957662409),(1446,1121523315976626377),(1448,132506990485703),(1463,127008761258150),(1465,1085496717980942542),(1469,53330340937759),(1476,1058466322848104590),(1478,132506923524272),(1481,98967590600871),(1485,136904768413877),(1486,30225285546889652440727562),(1488,9187559539076260004040),(1493,1765440743427858438),(1497,120410348306460),(1498,968387729405624455),(1509,1044962122311000233),(1513,1040451924674601159),(1514,1049465171377447046),(1519,7600896314770914394139),(1525,837768498281513018),(1526,810742502202261534),(1532,129207784300717),(1533,1117012560865607769),(1535,132506923630768),(1548,1121528812863619241),(1549,86865244250142),(1554,1121528813467541680),(1555,124806650757288),(1556,8523373161384681005198),(1564,136903225057464),(1566,11437499272096421175318),(1573,15033679905),(1581,1035883993079472151),(1590,94911671576630870917136428),(1592,9187311814154826997899),(1596,12765628834200420605963),(1606,1121530463808970936),(1608,129206509478058),(1612,950361788171845811),(1616,132506923434160),(1622,111829881547431942942285874),(1630,1121520016166199441),(1631,1121528813467205789),(1638,9187527987483609186358),(1652,1121528813870317752),(1653,8043744286519219970071),(1669,98967926169768),(1672,71335294263840300300902575),(1674,981883686357368922),(1676,1116994968679555130),(1689,963872581348958266),(1705,9150670554528199868616),(1724,128657893703713),(1732,15032655903),(1736,131956428636193),(1740,8855419053355559501905),(1742,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c12f821b0085 0x21445584f700da 0x22944238035115e 0x5c003889f0ffa) (w 0x2d441e08b30806b 0xd7410184af07ee 0x1b60eb85771596 0x84c6508b8d0111)) (q (w 0x1b416885770766 0x14044958a09126a 0x4ba036c017000e 0x2ec19480a500ba) (w 0x186c10f805f017e 0x1af461e405f8306 0x2f7c34081e0810b 0x1d0c10f88cd092a))) (q (q (w 0xbcc40d8a890d7a 0x1624094879705b6 0x28dc26c864d0c0e 0x1dd43eb883d0cc6) (w 0x226300825f03d6 0x1af416f82570c7d 0x48c179881b1512 0x198c51b86050112)) (q (w 0x14f441f87d7107a 0xe4300825f03d6 0x35630080528113 0x1b400b80350112) (w 0xbcc3b94089800e 0x36e14a82a30072 0x1da402f8533019d 0x1e9c3d2878f0f46)))) (q (q (q (w 0x1fbc3448589098a 0x36c12f84d90c9a 0x5c16b82d305aa 0x224003806d006a) (w 0x28c11f830c80bf 0x1e143c0876d01e2 0xa74303862b0dfa 0x131402982a10546)) (q (w 0xd400b808900be 0x7c41c8405f80da 0xa8417d8ac70b32 0xe82036c52d053a) (w 0x2fc05d83630626 0x2b430787750b26 0x180c25784c50ad6 0x171c2e585c90c46))) (q (q (w 0x245c0be82170436 0x1c34168806d04be 0x136432687ef0e56 0x14b43eb883d002e) (w 0x20fc01a805f1086 0x652044c553000e 0x12bc32f88390116 0x86c2e587570ca2)) (q (w 0x97c48b817d042e 0x257434c80210c02 0x35404488410a7a 0x20f43eb883f1086) (w 0x1cac02f8035002e 0x136435f864d0fde 0x2260038663146e 0x1e043b6806d0f05))))) (q (q (q (q (w 0x1b62a982a30f0e 0x214262842d0f29 0x1b416b86630c4a 0x27ca036c7ef0e1a) (w 0x1364326817b06de 0x28e26286fc8117 0x1e1c3c082170116 0xecc15082a3053a)) (q (w 0xd42a9806d00a6 0x22400b800700be 0x28e16b80a280db 0x144c010c0211755) (w 0x86c4ae84f70ca2 0x1e9c3c787a30a5a 0x21426285ad136a 0xb5c3318a370c4a))) (q (q (w 0x28c12f82d505a6 0x19440108ada810b 0x1e0c27b895d00f6 0x1e143c387810eda) (w 0x45414e82a30542 0x1b404280530766 0x17c01a80170112 0x198c51b87ef0d12)) (q (w 0x5e00380dd0df2 0x69404d82370619 0x34643f040218c9e 0xd4262883a806b) (w 0x2fec3f040358696 0x1314210405f820a 0xd61a5803500be 0x1f8427f80ab106d)))) (q (q (q (w 0x1384216881b02d6 0x1fbc3448847002e 0x20d202fc99d000e 0x221c29a897f15e6) (w 0x13843f08469106e 0x1b4c02f8843133a 0x13fa02fc0170fde 0x4c400880ab02d6)) (q (w 0x1fbc3698689085a 0x2162578a1c80db 0x212044c0d1100d 0x3c400b800700da) (w 0x1b601a805f0062 0x2bcc234889d0f35 0x12ec50c87a90fc2 0x3c409887ef0da6))) (q (q (w 0x17c01887ef0da6 0x2140368017006a 0xc601a805f01e2 0xc43278b2b0071) (w 0x188c39385cc806b 0xe641968d5280bf 0x1b627f885d0d2e 0x18c10d82170255)) (q (w 0xc2415c409b83ee 0x193c303817d00ba 0x20c4048878a8147 0x24601a8889085a) (w 0x193c094805712bd 0xc6a055c017085a 0x13419689ff0376 0x252036c06d137a)))))) (q (q (q (q (q (w 0x1b44af405d80ba 0x2e4097805b0156 0x10b426c864f0c9a 0x1b600b80070252) (w 0x1204ac0310155 0x1b74064803d00ba 0x1fd444d882d010e 0x20a202ec019074e)) (q (w 0x2ac40ce40ab98b6 0x1740558adb09ea 0x26f45da831d065a 0x198c51b87ef0d12) (w 0x1364326812f00b6 0xe205dc64f0172 0x2e402e80bf844e 0xf463c87e680bb))) (q (q (w 0x1b7c31784f900ce 0x9341778405084e 0x11a423a847908c2 0x2ac56d85050fc2) (w 0x26f418d831d0712 0x1b341d38227091e 0x16c3318a3709b2 0x1fbc0d680b90032)) (q (w 0x13fc42e805d0072 0x24403680170176 0x1a243278095006a 0x1364326812f0fde) (w 0x1ac0188007085a 0x2ac327403d8122 0x1ae03f882480cf 0x9cc00280410559)))) (q (q (q (w 0x141403580c90146 0x26f418e89b915b6 0x6402d80b9074e 0x4bc02e852d117a) (w 0x1fbc34484d90c9a 0x19c3318a370c9e 0x10b4327803d12be 0x1c094806d012a)) (q (w 0x24401a8031002e 0x257c2118078806b 0x2e400b80350252 0x5e018842d0c9e) (w 0x5a018c27711ad 0x5e00b80771b12 0xa341688c3901cd 0x2ffc109825f0766))) (q (q (w 0x5c29d8035925e 0x2c5c525831a807b 0x1741ce8afe80bb 0x2772033c017169a) (w 0x252454c8ce90222 0x1ae29d8109081e 0x2a644e482050455 0x19c035406d83f6)) (q (w 0x19e00b803d0a06 0x1dec1128b9b0e69 0x14ec0fd8a990452 0x4242418a4a80ef) (w 0x1de29d807707ea 0x5c01e850300ce 0x1b407d8694807b 0x2044033c53b1286))))) (q (q (q (q (w 0x4a036c53b0ba2 0xf403640139832 0xa9c17c406d802e 0x2a6411482250ef6) (w 0x5c01e812903f6 0x1104422407980da 0xf4036807907ea 0x226c141403d802e)) (q (w 0x36641e688690fea 0x1b41e782ec80db 0x10b448f406d9b32 0x26a036c03d00da) (w 0x209408681c10032 0x21f4448842d00f3 0x20ec3f4888b10c2 0x1c32036c03d00da))) (q (q (w 0x1b8203fc0e90fde 0x1e443e406d80da 0x20ec3f4888b10c2 0xf421680eb00da) (w 0x1e6579884280db 0x20d2048c21b060d 0x112c46b40958d52 0x15c01840ab80ae)) (q (w 0x247c6cc8095020a 0xb4401d877e8063 0x195c2108825014e 0xc601886e08077) (w 0x24201dc42d0076 0x1940aa40918522 0xf4036803a80cb 0x1994381403b802e)))) (q (q (q (w 0x52c2aa816f03d2 0x19340f986f91266 0x13641b580dd0da6 0x20d429e88410fde) (w 0x6d401b8020807b 0x13dc51b86f901a6 0x1f7c433866301ba 0x5c2f0886510c6)) (q (w 0x15e42a282cc812b 0x10a053c5a70b52 0xfd405340bb89ee 0x33e2808b72814f) (w 0x1fbc36980791069 0xb5402080b680f3 0x28841ef80c905a6 0x21a43ef881f0122))) (q (q (w 0x41400c80a910c6 0x1fbc34489110382 0x75406786070c56 0x10b401d80cf00f2) (w 0x1d5c11280a68153 0x29e41a83170196 0x3440db833b0791 0x52c03280a711ae)) (q (w 0x193435f86cd1266 0x206c3f784d90da6 0x20f43eb8839106a 0x33e67583f0814f) (w 0x35602b88d70896 0x29c06a839b10bd 0x10b401d812905f2 0x2a401880a9002e))))))) (q (q (q (q (q (q (w 0xf441c4031885a 0xea404a403d8b12 0x136436681050382 0x1df204ac03d0b12) (w 0x105423480c90802 0x10144118447026e 0x235c2088286814f 0x171c21986b5014e)) (q (w 0x1ec26a85b90092 0x7dc11d84f706b2 0x21fc42f88231106 0xf404a88810fca) (w 0x1be433182af0c4a 0x26a01ec01701ba 0x288416a837f00fe 0x136436682eb0f12))) (q (q (w 0x2e408286070c56 0x1260e089110032 0x219c04880bb1441 0x218c43487df103e) (w 0xc0446b804910ca 0x1fbc34485e1020a 0x18ac26c86cd0c9a 0xf403c81d50c0e)) (q (w 0xec00b80dd0df2 0x114a01ec031085a 0x235c19080d10622 0x52c03280d700ae) (w 0x193435f84a11266 0x1fbc26c836b0da6 0x20fc41a881b1082 0x126055883d0fae)))) (q (q (q (w 0x217c02b80cf11ad 0xec018803d0092 0x4a4216860d085a 0xf65a68a188063) (w 0xd4281807700d5 0x2cbc00540498a76 0x1de59783d680d7 0x49203fc3a30509)) (q (w 0x25621185d1165e 0x26e29d80930225 0x2d14102839f00b9 0xbe401a8503026a) (w 0x12400b81290a76 0x2b346504035802e 0x17619e87748093 0x1d5c02e821300fd))) (q (q (w 0x17641a881b0196 0x1fe2bb8aaf1401 0x13dc069807b056d 0x84c03f8763014f) (w 0x1d843af874f03ee 0x14042c480cb0eaa 0x1ac33182af146e 0x17401c85e10556)) (q (w 0x18c499840880bb 0x2b94032846d0286 0x206c3f0832101a2 0x20f43eb883f106a) (w 0x136432687ef0da6 0x34c52c851280c7 0x24c41587010642 0x7fc2f08829104e))))) (q (q (q (q (w 0x49a035c663146e 0xa3c39382bf0a0a 0x1c8439d800d01fa 0x1364326823b01a2) (w 0x1ac33182af0c4a 0x7fc17b82250092 0x198c51b85890bc2 0x1264bb800a801b)) (q (w 0x18c024800d0071 0x37437c805d11ae 0x5c018842d006a 0x63c20289e0801b) (w 0x2a0c293845d0172 0x1e201ac5410666 0x1b4c0584049801a 0x101458a405d8fde))) (q (q (w 0x2bcc037406394ba 0xf8a035c7ef0da6 0x16dc28a82930a56 0x18940b881770fda) (w 0xd6a037c663146e 0x1cc5d94079814e 0x1cc0358bb280ff 0xc4006805d0092)) (q (w 0x10943ea4049885a 0x1f8423483d680bb 0x1ae00b80490062 0x4446b808d0005) (w 0x125c414881f0fa6 0x6ac0b8841c8007 0x2361fc87568023 0x30f407e801104f9)))) (q (q (q (w 0x259438840118476 0x24643ba40a78ace 0x235c117805b0bfe 0x2a605c80d10182) (w 0x2ae0bf84830169 0x13642b3864d0151 0x1b6c2ff8a788163 0x2d631e84e9020a)) (q (w 0x1cea05dc3cd0239 0x79c02a40cb851a 0xf7c06481730082 0xd0a00cc0190d62) (w 0x8444f7831b0236 0x15618e89bc8083 0xce5c480331451 0x20d202ac05512ad))) (q (q (w 0x25bc41f8839001e 0x35640585bc819f 0x35e3dd8af30f91 0x2aa06dc4d9127a) (w 0x26fc2da40df81c6 0x5fc52e87c50b8e 0x39e33182af01c6 0x3a64588c990abd)) (q (w 0x8ec61e80b9027d 0x28dc303867b137e 0xe2075c663055e 0x83401c40f383a6) (w 0x40e107803881f7 0xe2084c28b0071 0x125401c41119a22 0x45e57080388227)))))) (q (q (q (q (q (w 0xe208cc9210071 0x2f2c01c411b97f2 0x48e1ba8038823b 0xe2034c0690071) (w 0x96c01c412b8562 0x4c63768038825b 0x71a016c02d0071 0xac3e64039877a)) (q (w 0x202c2dd402b877a 0x1f1413686130f92 0x4ce00b87c10f9a 0x1fbc3448c4b02d5) (w 0x367400b87cd0266 0x85c169805e8267 0x5a4029872b0436 0x81a02fc2950fde))) (q (q (w 0x138a09ac46f080e 0x1cbc295892f078a 0x13143c6413788de 0x4f6309805305ae) (w 0x5c3db813304da 0x4ce6ce81330936 0x1eca00cc019025d 0x4fe2fc85f70f62)) (q (w 0xdec10880fb0ad1 0x2c5c3e7831b01c6 0x27a0a2c5011562 0x1c84572873b0326) (w 0x1edc41f884302fa 0x5c4303867b121e 0x52647e8c3c813f 0x181c33d82cf013e)))) (q (q (q (w 0x74116414b874e 0x20e407f840d0286 0x3bc01f805b1712 0x210c3908ae501a2) (w 0x1b4c3eb87b71076 0xe9c303890f0fde 0x58200ec26d015e 0x42c1e683110ae2)) (q (w 0x1421083a50832 0x5c400d8b89060a 0x3bc01f80fd00b6 0x1c8457280d1020e) (w 0x1613680af074e 0xf74287824501c1 0x13a44ac8595078a 0x1c241888127116a))) (q (q (w 0xb5432a86230e46 0x1f2421483d50766 0x1ebc3e187c10f8a 0xa3c00e823b000a) (w 0x514057814b0522 0x19fc2f0855304da 0x1c3436980dd0e32 0x181c33d890f0fde)) (q (w 0x7609984d90d7e 0x224c638871d00d1 0x23cc1b085e7012e 0x15fc2ae8b17059a) (w 0x174446483f3099e 0x284a034c3b503f2 0xa3432d846909ca 0x1b4c03482d100a6))))) (q (q (q (q (w 0x68c303890f0fde 0x210c04f824680d3 0x4ea04bc7d7107a 0x1f043e487e108d6) (w 0xb4c04487af0f86 0x25e029825f012e 0xc745c480a70841 0x34437180ef00b6)) (q (w 0x181c487872115ca 0xa4c32d84690ed6 0x1a40578097051a 0x4cc13683a7003a) (w 0x1edc024883a803b 0x224433b810c813f 0xc4024807f1116 0x1be099826d00de))) (q (q (w 0x1bc03fc0d70f81 0x7404f87ef0da6 0x35e024831e80df 0x9b403780af00fe) (w 0x743f786d30aa6 0x15e04a805680df 0x11c37083cf04a1 0x196c14684bb012e)) (q (w 0xc406883c908d2 0x36c3e0404784da 0x15c057804700ff 0x4cc136801d00de) (w 0x11e1ce880e803b 0x766ce8c4b0039 0x15e0718b171741 0x1be28585050b69)))) (q (q (q (w 0x11a414680a106ad 0x25601c894311d2 0x245404bcd9d0295 0x9b40998145015e) (w 0x10a41c583b28143 0x8ec03780970526 0x198c15786070c56 0x9b40a280af0142)) (q (w 0x25e00e81330aa6 0x30410484af0159 0x4e2050c7750eae 0x20d43db80a107a6) (w 0x17ca050c4871086 0x5742e3845909d6 0x30f405c8a91080a 0x28411d813f051a))) (q (q (w 0x243c00e84871b3a 0x136435786070cf6 0x25c0998663055e 0x34425780ce8143) (w 0x3066ce87b6815b 0x2bc04b801d015a 0x52204bc26d0142 0x9a056c6070cf6)) (q (w 0x41c390801b02e2 0xb543b5802795ca 0xa4c14784290766 0x18ac33d890f015a) (w 0xabc11d806f0c0e 0x367405682910cc6 0x9b405080af012e 0x367424d40978aa6)))))))) (q (q (q (q (q (q (q (w 0x25e00e80970143 0x2b6303890f0379 0xd94135869f0485 0x2aa4161849f080a) (w 0x1a243668335015a 0x131425787ef09b2 0x293c32d86d7051a 0x4cc04b8d9d1436)) (q (w 0x121c09f401d803a 0x186c1858018812f 0x201c0f582d3019a 0x181c4878b7b04be) (w 0x8ec33182af00de 0x1dd4149817c8033 0x1dd2056ccbd0eae 0x54404640cf8c6e))) (q (q (w 0x2360a087b7028e 0xce39080ef0065 0x74099804d0805 0x4442d3404d874e) (w 0x36e2bc83e106ee 0x1eda07ec29304b1 0x1a2a006c83b001a 0x2c6c68582d10bba)) (q (w 0x28640e48aa50576 0x1404303862b1412 0x134099800d0476 0x745b98c4b003a) (w 0x13c6ce8501009a 0xcaa006c133003a 0x13400680290062 0x36099801d1b3a)))) (q (q (q (w 0x13e181896d0e75 0x366ce8c4b0019 0x7428084af16e5 0x4cc4a2800d009a) (w 0xfea006c00d003a 0x763e687c108de 0x202c026c3fb0f81 0x34004826d0f82)) (q (w 0x4f43db40ff9b3a 0x34004826d0217 0xe3a07fc0ff1b3a 0xb5416981a902e2) (w 0x19ec029825f0b6e 0x198c157806f0c0e 0x312c07f41118476 0x3fe6ce80ff0936))) (q (q (w 0x2fb2099c93f0269 0xa4098818905ce 0x15dc099816a826b 0x88c1bc819e8267) (w 0x249415d818f0392 0x2e455486710cfa 0x1fcc16483870d12 0x2bc09a878d05ae)) (q (w 0x9b43e685db0266 0xe2099c7c10476 0x176c3e08133026e 0x31b2099c26d0f9a) (w 0x198433480510302 0x19f4492801f014a 0x1a2407c80f50ce2 0xb5c3f982c9070e))))) (q (q (q (q (w 0x14342a984c50f1a 0x7e11d87af0f9a 0x58c1fe81190589 0x4cc00f83bd0282) (w 0x9b43e685db0f6e 0x367407f800d0012 0x246ce819a803f 0xca004c01f001a)) (q (w 0x9b439b80d70c9a 0x22dc0ef401f8aa6 0x14600f80ae8067 0x9b4004800d007a) (w 0x35e08887b6814b 0x296006850d014a 0x240248ab10389 0xaa468a40f5801a))) (q (q (w 0x34cc00a40f997d6 0x2440c64015815e 0x1c64344887f0fca 0x19cc33882d5020a) (w 0x8ec61e804f1572 0xb6407c8253002a 0x9b407a80af01a2 0x45c2f0850d0aa6)) (q (w 0x35c08d800d0012 0x296006850d014a 0xf4057801f0ed5 0x7e1368009001a) (w 0xabc21b80051071 0x19341d3870d0cf6 0x1b43f786070cc6 0x34286826d0e6e)))) (q (q (q (w 0x90c2068186800b 0x5206bcbeb1a2a 0x31423489c50862 0x3d405780d101ae) (w 0x34004811704da 0x7c3b5828d0236 0x286200fc0a50526 0x340048b17006a)) (q (w 0x14201ac4f5096e 0x14600f803504da 0x1edc60d850d0221 0x1460068051014b) (w 0x1b4058805b01bd 0x1b6004800d04da 0x2c658b89c10635 0x193c34480910799))) (q (q (w 0x2bc06887ef000a 0x1b4129800584da 0xa3c08940c580a2 0x2bc0688607000a) (w 0x14403680f304da 0x561368014800b 0xb5416987190319 0x13c339887f0fca)) (q (w 0x5411d8c3d01da 0x3442f0850d0aa6 0x69c136806d015e 0x340048199063a) (w 0x38411d807c809f 0x17e42e38469002a 0xc74027828d0bea 0x1461385430332)))))) (q (q (q (q (q (w 0x3403680af018a 0x7c27a826d0012 0x1600680a500a2 0xcc0868a9d10c1) (w 0xf455780af01a2 0x34004826d022e 0x5644587e91076 0xcbc10881030a4d)) (q (w 0x4344308a190a82 0x5401a80af01a2 0x20ec1368009001a 0x22443e0888b0fd2) (w 0x3f43bf4015800a 0x5441d823b0842 0x2042002c0050f82 0x4c4497877b0bba))) (q (q (w 0x24002853b0052 0x6e422a4005801a 0x562a185230a42 0x7e58b88790161) (w 0x1cb2002cd9d0009 0x198c15785b5083e 0x1609080048067 0xd65c98b6f12c5)) (q (w 0xd42ee8a0f0be5 0x46c2608a4f002a 0xd65278074802b 0x258a01ec4af0009) (w 0xca01ac4c1006a 0x7c53d80af0b8e 0x1400a84f5149e 0x34004803d04da)))) (q (q (q (w 0x2400280350982 0x27a002c26d001a 0x1ac41d4015829e 0x3432b8008803f) (w 0x3aa002c00504da 0x1f2405784690a5a 0x1edc309801d009a 0x9b400b87cd0f8a)) (q (w 0x16442894009800a 0x1f843c68449076e 0x1f2451b84bb0dc2 0x198c15789bf0b72) (w 0x9458b845c801b 0x7605f83390246 0x2c5c2598a3d08b9 0x9418a8a18804b))) (q (q (w 0x101421281ec804b 0x2400e8025000a 0xa3c5ce40358096 0x15540e4856f0226) (w 0xfc253836503e6 0x2b94390805b01de 0x210c3db809101a2 0x1a2441e853d1082)) (q (w 0x1be4303890f0fde 0xd4057800501ba 0x1cec192403d84da 0x19ec1f48c39051a) (w 0x1c74198404f8c0e 0xf045ea845480a3 0x2b9439d805b051a 0x1f02036c26d015e))))) (q (q (q (q (w 0x14403687c5001a 0x12dc259831b009e 0x14303867b121e 0x9b401a80af0012) (w 0x212006c03d0476 0x5403f804900e6 0xe043ba400d801a 0x4ec12f401588d2)) (q (w 0x9bc11a840b00a6 0x171c19f85b50e5a 0x544178a5d063a 0x136402b80e30632) (w 0x20f43eb8663055e 0x14420853d107e 0x173a00ac8391086 0x10d41a082ff0e4a))) (q (q (w 0x2b9439082351362 0x2bc656840d0066 0x181c487826d002a 0x198c15784d90d7e) (w 0x14f441f87d70bc2 0x1edc41c80051082 0x5600680091076 0x64441810506f9)) (q (w 0xabc11d806f0fe2 0x4144e240338cc6 0x13dc021802100a6 0xabc11d806f0bc2) (w 0x1fbc34480910cc6 0x32406683848043 0x234448d83df0146 0x243c010888111ce)))) (q (q (q (w 0xabc11d806f0c0e 0x1a2404880330cc6 0xf7a01ac0050fde 0x5d40af87e50932) (w 0x244019803502e6 0x198c15787ef0d12 0xce00280dd0df2 0xf3406982fb0d61)) (q (w 0x1fd445188a706b6 0x8ec03780dd0df2 0xd60028663055e 0x1fa44468021111d) (w 0x1401a83a70066 0x25dc07340338bc2 0xcc3e0874b015e 0x8ec006800904da))) (q (q (w 0x1433182af002a 0x24018807e8013 0x2292004cc4b001a 0x13cc088400d80e2) (w 0x85c16980b6802b 0x14c0b88193013a 0x19ec2db8c3d04be 0xabc11d806f0c0e)) (q (w 0x1fbc34480910cc6 0x1fd403c88a28067 0x1bc06e86f9146e 0xd633182af0476) (w 0x152004cd9d0011 0x2bc05c827300b6 0x9b4390864f025e 0xf60028607121e))))))) (q (q (q (q (q (q (w 0x219a027c4af0011 0x228a02ac7c700c2 0x25c374405784ce 0x2194006828d021a) (w 0x15c27b81110f8a 0x8ec037826d02ee 0x1162030c663055e 0x32b42e380af01c6)) (q (w 0x2b41a5406d8b6a 0x9b400b806d007a 0x14f441f8663055e 0x20e442180051082) (w 0xf6004804f0182 0x73c022c0450725 0x16e42da84330826 0x198c15784d90d9a))) (q (q (w 0xdac2aa856d0ade 0x2e72038c0dd0df2 0x15bc0388235008a 0x20d4305836b0aaa) (w 0x1be426c86cd007a 0x14f441f883d01ba 0x24402788391082 0x143f786891086)) (q (w 0x1cc26287a6807b 0xf46ce80050f8e 0x131408f40458012 0xd2038c0170f7e) (w 0x1b43f287bf0042 0x11427b80710bc2 0x18ac1368d9d002a 0x1433182af0c0e)))) (q (q (q (w 0xf411d804f0012 0x11624381248043 0x1563f88055114d 0x1b613680170279) (w 0x1d2c06881ff0219 0x28dc13680af091a 0x198c157823b00de 0x1b42f08045006a)) (q (w 0x16e42da84050b8e 0x8ec037805500c2 0xf40108663055e 0x1560028009009e) (w 0x144fa84c504e9 0x1314146827480c3 0x1b60028487027e 0x2bc00780c70f09))) (q (q (w 0x2284441806100da 0x136435f826d10ce 0x1433182af0476 0xd1c1ac8326801f) (w 0x2b6c2dd80330326 0x1c8c093829512ba 0x28dc30d86550cb2 0x24403780dd0df2)) (q (w 0x13dc2dc87ef0d12 0xb4c11d8663055e 0x182c3ef406185aa 0x1eaa036c1730fca) (w 0x1c63f78689022a 0x111c65686c70919 0x34036807100c2 0x198c1578a3704da))))) (q (q (q (q (w 0x8ec00280dd0df2 0xd644e28032801b 0x114057848d195a 0x16e42da84050b8e) (w 0x198c157826d09ee 0x5411d80dd0df2 0xf4010800f001a 0x4a40028009009e)) (q (w 0x64c05e400d80aa 0x4544928359187a 0x15c03d8a89052a 0x229c1ad8869006a) (w 0x1fbc344800d1146 0x198c51b86070cf6 0x8ec00280dd0df2 0x22006c021007a))) (q (q (w 0x42004c00d0142 0x2b9439081010036 0x302006c10701a2 0x1dd2003c009000e) (w 0x1edc04f80ab0c86 0x20ec303890f0012 0x142818b4d1b3a 0x20e2007c0070012)) (q (w 0xe9c59b81fd1432 0x140c3db809f01a2 0x1f5c004850d000a 0x367413680af1076) (w 0x258a007c007001e 0x240028503169a 0x258a008c00f000e 0x2da00ac503166e)))) (q (q (q (w 0x97c11e8235042e 0x1943ba82930e76 0x1c8401f8015106a 0x19ec487800915ca) (w 0x24441e87d70c0e 0x143f786891086 0x44060826d015e 0x442003c007001e)) (q (w 0x1d22007c50d13ee 0x284c3c383dd0bca 0x2d340bf80ab08d2 0xa4c024877e8023) (w 0x1b4c13680110ed6 0x143408882930fde 0x1c00780050a06 0x343b5400f8012))) (q (q (w 0x9b40078011815e 0xa4c303867b121e 0x24003850d0222 0xbc008400f9b3a) (w 0x181c33d890f04da 0x1c088800f0526 0x1e6ce80090a1a 0x3674003849b1896)) (q (w 0x1edc0468016800f 0x53441d400982b6 0x3a41328268801f 0x1c002826d1162) (w 0x124406580ae8023 0x5613683f3038a 0x92c2ab80011739 0x542b581e304ae)))))) (q (q (q (q (q (w 0x33c16888c90b0e 0x210441e87d7003e 0x37437c86070cf6 0x17443f786890122) (w 0x3c00884ff09ea 0x1c13680051086 0x5c06040018182 0x2bc0618774801f)) (q (w 0x13fc1208469090e 0x1c136800f0022 0x712000c001000a 0x22007c337072a) (w 0x17a000c0011b3a 0x1f343d787c30a5a 0x400b8d9d0f8a 0x36743e44009800e))) (q (q (w 0x260048015802e 0x1f141a8861301ed 0x9b46ce80390f82 0x246c88009002e) (w 0x88406a87ba8013 0x5c3e0804d0f9a 0x546ce826d0012 0x561ee84628013)) (q (w 0x2a2004c1210011 0x22440380af00ee 0x13fc000800704da 0x181c48780050022) (w 0x6c14688f28037 0x159400d401f800e 0x1ac00f800100e6 0x24002801109fe)))) (q (q (q (w 0x1cc00f87a08037 0x7e00d80090002 0x218403b86e90219 0x1fa4445801f0076) (w 0x13fc000826d0036 0x2400380050022 0x1e34165876a8037 0x36743f78689002a)) (q (w 0x5409686e0802b 0x6c3e08d9d02da 0x4427f8d9d0002 0xb200ac009000a) (w 0x5fc61483cd010e 0x36743e483b500ee 0x1f24448806b0176 0x4427f80151b3a))) (q (q (w 0x260038009000a 0x2425d80730f51 0x546ce87c90002 0x4f2004cd9d1896) (w 0x9b400080171b3a 0x2b4c12040018012 0x14000801109fe 0x240508009000e)) (q (w 0x1f0440587e08003 0x1e0908d9d002e 0x9b400380170215 0x367401540079b3a) (w 0x29a003c007002e 0x11a4057816701a2 0x1ac1d3805903b2 0x1c000826d0f6e))))) (q (q (q (q (w 0x259a004cd9d1076 0x27c1d3805908d2 0x1242008c0070002 0x98c13283f30ede) (w 0x4200ac8b101d2 0x9b427f80151b3a 0x260048007000a 0x223a008cd9d0655)) (q (w 0x5c40c880d30032 0x181c33d85b70222 0x8ec03780dd0df2 0x152400cc663055e) (w 0x178400480291626 0x140008589000e 0x7e08782b68037 0x181c31584f70086))) (q (q (w 0xabc11d806f146e 0x62010c2910cc6 0x240148b1309e6 0x42c480070bc2) (w 0x1a8c1a4402b800a 0x8409381710e46 0xa4400d802b09ee 0x145898019051e)) (q (w 0x28dc2f080290b12 0x1c0008663055e 0x7a00cc0090476 0x181c31584f7006e) (w 0x1bc06e86f9146e 0xa4433182af0476 0x546ce80188037 0x1c002826d09fe)))) (q (q (q (w 0x16dc1468c8c8033 0x148c3bd818f0bba 0x14ec0148503022e 0x2bc1098764803f) (w 0xa34589808904be 0x14ec00f88e91b3a 0xa4002826d0032 0x24303867b0bc2)) (q (w 0x1a52004c0070002 0x1dec2ee8aef06aa 0x142818521023a 0x4003853b0052) (w 0x84c61289628033 0x4003800904be 0x36743b8401f922a 0x242f080010052))) (q (q (w 0x1c303867b187a 0x121c4cf4021803e 0xb5421583b28057 0x3401381710036) (w 0x19ec487810701a2 0x8ec03786070c56 0xa441478663055e 0x9b401580af0022)) (q (w 0x2400080290b12 0x178400f8021051a 0x1c0008945000e 0x360ad80098012) (w 0x3411d86670c7d 0x12b2008c0090072 0xaec6ce81730036 0x3411d801105fa))))))))) (q (q (q (q (q (q (w 0x42c486070c56 0x146bc80070bc2 0x3600480a10012 0x10ec13180831281) (w 0x157c45880e9072e 0x9b427f800d0ba2 0x241de8007000a 0x1a52006c019000b)) (q (w 0x293c04a4011862a 0x14ec00689430022 0x40038009000a 0x421687b48003) (w 0x3674003c017000b 0xf7429a83c68013 0x15842b581610eaa 0x2ba006c82d06f6))) (q (q (w 0x1bac4118145126e 0x1ed43f7870d001a 0x14040048001104a 0xd4a006cd9d085a) (w 0x174012401187ba 0x264200cc04b003a 0x2f5428984550b1a 0x6e3318a37063a)) (q (w 0xfa461c843d0ea9 0x155400d83c0803b 0x37437c88c106ca 0xc6c00e80510022) (w 0x20b43e78019096e 0x24f4380882b0126 0x34000882909b2 0x18c23040118012)))) (q (q (q (w 0x2e422580af01c6 0x206c00888231222 0xabc3808093104a 0x1ed400680090cc6) (w 0x362168d9d0002 0x11c020898d1045 0x5427f881b00d2 0x460048001001a)) (q (w 0x196c2348a9d0169 0x32441ed80e5051a 0x16c1ee80fb0eaa 0x3400a84ff0022) (w 0x2094416881b0012 0x367421680010f6a 0x460df8244801b 0x1d5410e859d01b1))) (q (q (w 0x20b4008805b07ba 0x2cdc50c4011904a 0x208a008c0110a06 0x1ed40bf8011086e) (w 0xe9c000881b0126 0x10b4006850d0012 0x2f4c48440119b3a 0x208a00cc3d70966)) (q (w 0x3c46b80190896 0x3e00088251036 0x196c47484690fb9 0x1d5410e80e5051a) (w 0x2094416800f07ba 0x4004800d0022 0x2621680010886 0x24006c42d02c9))))) (q (q (q (q (w 0x400640098002 0x86c12a808a801f 0xecc0d2805303ca 0x4607882d702f6) (w 0x20b4413881b0aa6 0x400484c50f2a 0x3421680010886 0x163428940198002)) (q (w 0x248c1b2831d0aaa 0x8743aa810907ba 0x3741db8a370df2 0x1e5441484f70cc6) (w 0x5400b401b898a 0x20b4415801b09fe 0x400480191036 0x3c21680010886))) (q (q (w 0x5c0118962801f 0x4004800f0f6a 0x100a004c42d1b3a 0x1ed400b83a701b6) (w 0x3e6ce80010012 0x2a00cc0170885 0x5c000800b8126 0x241d38017002a)) (q (w 0x4221800f09fe 0xe9c0058018801f 0x82a005c0010012 0xf14146877312be) (w 0x16403388e908d2 0x209c3e9881b074e 0x14342c48ccd0016 0x5c0ec88d70256)))) (q (q (q (w 0x3c00480010f6a 0x20941f58066802b 0x1ed400b812b002a 0x2c00780010012) (w 0x4006842d1b3a 0x1ed402488248013 0x2e21680090002 0x2094018806b0005)) (q (w 0x10b400480010f6a 0x23a005cd9d0016 0x193c0d280530436 0x4407882d7076e) (w 0x20b426287b50f2a 0x440d87d3104e 0x2e6ce842d0016 0x126c005400d9896))) (q (q (w 0x2c0b282f5001a 0x124001400b8002 0x42168031104a 0x275410f40038012) (w 0x243c0f281af04aa 0x5ec02983b3034a 0x1e5407882d70c0e 0x206c3e98827103e)) (q (w 0x2c2c480090002 0x142168003098a 0x4216809a8007 0x10b441240058016) (w 0xc004800100d6 0x1c00280028003 0x4c57f8a4e800b 0x1c005885914ce)))))) (q (w 0x60018001000a 0x2c195809903f5 0x600080070006 0x5040598cbf1895) (w 0x367400580070002 0x102 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h76 h95 h96 h97 h110 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4017 u23 23),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u95 Z1157 95),Z2059,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z350,Z4127,Z350,Z350⟩,Z1370,Z2250,Z3595⟩,⟨Z632,(R u32 (R Z1627 u31 31) 32),(R (R Z2538 u97 97) u114 114),Z3809⟩,⟨(R u18 Z890 18),Z1898,(R u126 Z2793 126),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1212,Z2100,Z3327⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1412 32),(R Z2302 u61 61),Z3651⟩,⟨Z668,Z1763,(R (R Z2641 u119 119) u123 123),Z3845⟩,⟨Z964,(R u110 (R u98 Z1948 98) 110),Z2904,Z3952⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,(R u110 (R u98 Z2154 98) 110),Z3452⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),(R u126 (R u110 Z2369 110) 126),Z3724⟩,⟨Z777,(R Z1795 u97 97),Z2681,Z3883⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨Z309,Z4105,Z309,Z309⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨(R Z561 u76 76),(R u126 Z1533 126),Z2435,Z3774⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨Z1074,Z2040,Z3071,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1163 95),Z2067,(R u63 Z3269 63)⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,(R u95 Z1379 95),Z2257,Z3614⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u82 Z907 82),Z1905,Z2859,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2109,Z3337⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z724,Z1769,(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R u18 Z971 18),Z1962,(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1271,Z2172,Z3463⟩,⟨Z524,(R u95 Z1484 95),(R u126 (R u110 Z2375 110) 126),Z3737⟩,⟨Z781,(R u34 Z1802 34),Z2692,(R Z3895 u76 76)⟩,⟨Z1023,Z2014,Z2968,Z3977⟩⟩,⟨⟨⟨Z328,Z4110,Z328,Z328⟩,(R u82 Z1325 82),Z2223,Z3524⟩,⟨Z581,(R u126 Z1546 126),Z2460,Z3789⟩,⟨Z812,Z1860,(R (R Z2752 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨(R u18 Z1083 18),Z2044,(R Z3093 u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1178 u119 119),Z2080,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,(R u32 Z1399 32),(R Z2271 u76 76),Z3619⟩,⟨Z653,(R u34 Z1714 34),Z2604,Z3829⟩,⟨Z926,(R u34 Z1917 34),Z2878,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u34 Z2119 34),Z3385⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,Z1447,(R u110 Z2359 110),Z3691⟩,⟨(R Z749 u31 31),Z1779,Z2655,Z3863⟩,⟨(R u18 Z982 18),(R Z1982 u55 55),Z2922,Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4087,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1282,(R Z2193 u59 59),Z3488⟩,⟨Z531,Z1500,(R u63 Z2390 63),Z3756⟩,⟨(R u32 Z785 32),Z1824,(R Z2699 u114 114),Z3899⟩,⟨(R Z1046 u23 23),Z2020,(R u126 Z2992 126),(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z336,Z4115,Z336,Z336⟩,Z1344,Z2230,Z3572⟩,⟨Z621,(R u127 (R u95 Z1595 95) 127),(R u110 Z2476 110),Z3795⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,Z2769,(R (R Z3922 u23 23) u76 76)⟩,⟨(R u18 Z1094 18),Z2051,Z3112,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4032 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1199 32),Z2089,Z3319⟩,⟨⟨(R u1 Z415 1),Z4143,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1404,Z2294,Z3635⟩,⟨Z664,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z950,(R u98 Z1937 98),(R Z2884 u55 55),Z3947⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4055,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1247,(R u34 Z2137 34),Z3437⟩,⟨Z512,(R Z1468 u31 31),(R u110 Z2364 110),Z3718⟩,⟨(R u95 Z756 95),Z1790,Z2673,Z3875⟩,⟨(R u82 Z998 82),Z1997,(R (R Z2938 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4097,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),Z2205,Z3495⟩,⟨Z556,Z1506,(R u63 Z2398 63),Z3763⟩,⟨(R u32 Z789 32),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨Z1069,Z2028,(R u126 Z2998 126),Z3986⟩⟩,⟨⟨⟨Z344,Z4121,Z344,Z344⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3578⟩,⟨Z626,(R (R u95 Z1600 95) u96 96),Z2511,Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),Z1886,Z2782,(R Z3928 u76 76)⟩,⟨(R u82 Z1113 82),Z2055,(R (R Z3122 u123 123) u128 128),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4018 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1158,Z2063,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z351,Z4128,Z351,Z351⟩,(R u95 Z1372 95),Z2252,Z3596⟩,⟨Z633,(R u32 (R Z1629 u31 31) 32),(R (R Z2539 u97 97) u114 114),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1899 u97 97),(R u126 Z2794 126),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,Z2102,Z3328⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1413 32),(R u110 Z2307 110),Z3652⟩,⟨Z671,Z1764,(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨Z967,(R u110 (R u98 Z1949 98) 110),(R (R Z2906 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1260,(R u98 Z2157 98),Z3458⟩,⟨Z519,(R u95 Z1474 95),(R u110 Z2370 110),Z3726⟩,⟨Z778,(R Z1796 u97 97),Z2682,Z3884⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z315,Z4106,Z315,Z315⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3506⟩,⟨(R Z563 u76 76),(R u126 Z1535 126),(R Z2456 u46 46),Z3784⟩,⟨(R u32 Z794 32),Z1850,(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨Z1076,Z2041,Z3085,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z1166 95),Z2070,(R u63 Z3270 63)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R u95 Z1384 95),Z2261,Z3615⟩,⟨Z639,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2871,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1229 u96 96),(R Z2112 u97 97),Z3339⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1441 u76 76) u96 96),(R u110 Z2356 110),Z3683⟩,⟨Z735,Z1770,Z2647,Z3858⟩,⟨(R u18 Z972 18),Z1965,(R Z2911 u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,Z2174,Z3464⟩,⟨Z525,(R u95 Z1487 95),(R u110 Z2377 110),Z3738⟩,⟨Z782,(R u34 Z1810 34),Z2693,Z3896⟩,⟨Z1032,Z2016,Z2969,Z3978⟩⟩,⟨⟨⟨Z330,Z4111,Z330,Z330⟩,(R u82 Z1329 82),Z2224,Z3546⟩,⟨Z588,(R Z1547 u96 96),(R Z2461 u46 46),Z3791⟩,⟨Z818,Z1866,Z2753,(R Z3919 u76 76)⟩,⟨(R u18 Z1087 18),Z2045,(R Z3094 u59 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4029 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1182,Z2083,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u32 Z1400 32),(R Z2273 u76 76),Z3620⟩,⟨Z657,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z937,(R u34 Z1918 34),(R Z2880 u55 55),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R u34 Z2125 34),Z3412⟩,⟨Z472,Z1452,(R u126 (R u110 Z2361 110) 126),Z3697⟩,⟨(R Z750 u31 31),Z1780,Z2656,Z3864⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,(R Z2195 u59 59),Z3489⟩,⟨Z536,(R u32 Z1501 32),(R u63 Z2392 63),Z3758⟩,⟨Z786,(R u98 Z1826 98),Z2700,(R Z3900 u23 23)⟩,⟨Z1053,Z2021,Z2994,Z3983⟩⟩,⟨⟨⟨Z340,Z4116,Z340,Z340⟩,Z1355,Z2233,Z3574⟩,⟨Z622,(R u127 (R u95 Z1597 95) 127),(R (R Z2486 u111 111) u128 128),Z3797⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,(R Z2778 u62 62),(R Z3923 u76 76)⟩,⟨(R u82 Z1103 82),Z2052,(R (R Z3118 u123 123) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1200 32),Z2091,Z3321⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1406 32),(R (R Z2297 u46 46) u61 61),Z3639⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2623,Z3837⟩,⟨Z952,(R u98 Z1938 98),Z2897,Z3949⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4056,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1248,(R u98 Z2145 98),Z3439⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),(R u126 (R u110 Z2365 110) 126),Z3719⟩,⟨(R u95 Z758 95),Z1791,Z2678,Z3880⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z2946,Z3969⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,(R u18 Z1302 18),Z2211,Z3496⟩,⟨Z557,(R u32 Z1512 32),(R u63 Z2399 63),Z3764⟩,⟨Z790,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1070,Z2031,(R u126 Z3003 126),Z3989⟩⟩,⟨⟨⟨Z345,Z4122,Z345,Z345⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3579⟩,⟨Z628,(R u32 Z1617 32),Z2513,Z3805⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2783,(R Z3929 u76 76)⟩,⟨(R u82 Z1115 82),Z2056,(R Z3123 u128 128),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4020 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u95 Z1160 95),Z2064,(R u63 Z3235 63)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,(R u95 Z1373 95),Z2254,Z3602⟩,⟨Z634,(R u32 (R Z1630 u31 31) 32),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),Z2795,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2103,Z3333⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1414,(R u110 Z2311 110),Z3663⟩,⟨(R Z694 u46 46),Z1765,(R Z2644 u123 123),Z3848⟩,⟨Z969,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,(R u110 (R u98 Z2160 98) 110),Z3460⟩,⟨Z521,(R u95 Z1475 95),(R u126 (R u110 Z2371 110) 126),Z3733⟩,⟨Z779,Z1799,Z2690,Z3885⟩,⟨(R u82 Z1012 82),Z2011,(R (R Z2964 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z318,Z4108,Z318,Z318⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z568,(R u126 Z1536 126),(R Z2458 u46 46),Z3786⟩,⟨(R u32 Z796 32),Z1852,(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u18 Z1077 18),Z2042,Z3091,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4025 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z1169 95),Z2076,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1394,Z2266,Z3616⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),Z2594,Z3826⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1911 34),Z2872,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1232 u96 96),(R Z2115 u97 97),Z3341⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1443 u76 76) u96 96),(R u110 Z2357 110),Z3684⟩,⟨(R Z747 u31 31),Z1777,Z2652,Z3860⟩,⟨(R u18 Z974 18),Z1971,Z2912,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,Z2185,Z3465⟩,⟨Z529,Z1490,(R u63 Z2385 63),Z3739⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),(R Z2696 u114 114),Z3897⟩,⟨Z1043,Z2017,(R Z2990 u62 62),Z3979⟩⟩,⟨⟨⟨Z333,Z4112,Z333,Z333⟩,Z1341,Z2228,Z3553⟩,⟨Z590,(R u127 (R u95 Z1592 95) 127),(R u110 Z2472 110),Z3792⟩,⟨(R (R Z824 u76 76) u96 96),Z1867,Z2756,(R Z3920 u76 76)⟩,⟨(R u18 Z1088 18),Z2046,(R Z3096 u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4030 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1196 32),Z2086,Z3317⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1401 32),(R Z2275 u76 76),Z3632⟩,⟨Z659,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R Z938 u23 23),(R u98 Z1932 98),(R Z2881 u55 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,(R u34 Z2131 34),Z3417⟩,⟨(R Z483 u2 2),Z1453,(R u110 Z2362 110),Z3706⟩,⟨(R u95 Z753 95),Z1782,Z2670,Z3866⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4093,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3491⟩,⟨Z551,(R u32 Z1502 32),(R u63 Z2394 63),Z3760⟩,⟨(R u32 Z787 32),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z1059,Z2025,Z2995,Z3984⟩⟩,⟨⟨⟨Z341,Z4119,Z341,Z341⟩,(R Z1362 u31 31),Z2235,Z3575⟩,⟨Z624,(R u127 (R u95 Z1598 95) 127),Z2488,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R Z2779 u62 62),(R Z3924 u76 76)⟩,⟨(R u82 Z1107 82),Z2053,(R (R Z3119 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4036,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1202 32),Z2093,Z3324⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1407 32),(R (R Z2299 u46 46) u61 61),Z3641⟩,⟨Z666,Z1746,Z2624,Z3839⟩,⟨Z961,(R u110 (R u98 Z1942 98) 110),Z2898,Z3950⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,Z1251,(R u110 (R u98 Z2148 98) 110),Z3447⟩,⟨Z515,(R (R Z1470 u31 31) u61 61),(R u126 (R u110 Z2367 110) 126),Z3721⟩,⟨(R u95 Z767 95),Z1792,Z2679,Z3881⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),Z2947,Z3970⟩⟩,⟨⟨⟨Z302,Z4103,Z302,Z302⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨Z558,(R u32 Z1514 32),(R u63 Z2401 63),Z3765⟩,⟨(R u32 Z791 32),(R u98 Z1837 98),Z2732,Z3909⟩,⟨Z1071,Z2037,(R u126 Z3004 126),Z3991⟩⟩,⟨⟨⟨Z346,Z4124,Z346,Z346⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3589⟩,⟨Z630,(R u32 Z1618 32),Z2525,Z3806⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R u126 Z2787 126),(R Z3930 u76 76)⟩,⟨(R u82 Z1120 82),Z2057,(R u126 (R u110 Z3220 110) 126),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4022 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z384,Z4130,Z384,Z384⟩,(R u95 Z1378 95),Z2255,Z3613⟩,⟨Z637,(R u32 (R Z1631 u31 31) 32),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R Z2802 u114 114),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2106,Z3335⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1424,Z2320,Z3680⟩,⟨(R Z695 u46 46),Z1768,(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨Z970,Z1958,(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,Z2170,Z3462⟩,⟨Z522,Z1478,(R u126 (R u110 Z2374 110) 126),Z3735⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),Z2691,Z3886⟩,⟨Z1021,Z2013,Z2965,Z3976⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4109,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z579,(R u126 Z1545 126),(R Z2459 u46 46),Z3787⟩,⟨(R u32 Z797 32),Z1854,(R Z2751 u125 125),Z3916⟩,⟨(R u18 Z1081 18),Z2043,(R Z3092 u59 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4026 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1172 95),Z2077,(R u63 Z3272 63)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R u32 Z1395 32),Z2270,Z3618⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),Z2597,Z3828⟩,⟨Z917,(R u34 Z1912 34),Z2875,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1233 u96 96),Z2117,Z3384⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R (R Z1445 u76 76) u96 96),(R u126 (R u110 Z2358 110) 126),Z3686⟩,⟨(R Z748 u31 31),Z1778,Z2653,Z3861⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),Z2921,Z3961⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,(R Z2191 u59 59),Z3467⟩,⟨Z530,(R Z1498 u125 125),(R u63 Z2388 63),Z3741⟩,⟨Z784,(R u34 Z1813 34),(R Z2697 u114 114),Z3898⟩,⟨(R Z1044 u23 23),Z2019,(R Z2991 u62 62),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z335,Z4114,Z335,Z335⟩,Z1343,Z2229,Z3559⟩,⟨Z618,(R u127 (R u95 Z1594 95) 127),(R u110 Z2474 110),Z3794⟩,⟨(R (R Z826 u76 76) u96 96),Z1868,Z2757,(R Z3921 u76 76)⟩,⟨(R u18 Z1089 18),Z2047,Z3111,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4031 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1197 32),Z2088,Z3318⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1403,Z2276,Z3633⟩,⟨Z660,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R Z940 u23 23),(R u110 (R u98 Z1936 98) 110),(R Z2883 u55 55),Z3945⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4054,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1242,(R u34 Z2132 34),Z3424⟩,⟨(R Z484 u2 2),Z1464,(R u126 (R u110 Z2363 110) 126),Z3716⟩,⟨Z755,Z1789,Z2671,Z3868⟩,⟨(R u82 Z997 82),Z1985,(R (R Z2935 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,(R u18 Z1293 18),Z2200,Z3493⟩,⟨Z554,(R u32 Z1503 32),(R u63 Z2396 63),Z3762⟩,⟨Z788,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z1065,Z2026,(R u126 Z2997 126),Z3985⟩⟩,⟨⟨⟨Z342,Z4120,Z342,Z342⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3577⟩,⟨Z625,(R u127 (R u95 Z1599 95) 127),Z2499,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R u126 Z2781 126),(R Z3926 u76 76)⟩,⟨(R u82 Z1109 82),Z2054,(R (R Z3120 u123 123) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u23 23),Z2096,Z3325⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1411 32),(R (R Z2300 u46 46) u61 61),Z3642⟩,⟨Z667,Z1752,Z2630,Z3840⟩,⟨Z962,(R u98 Z1943 98),Z2901,Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,(R u98 Z2151 98),Z3451⟩,⟨Z517,(R (R Z1471 u31 31) u61 61),(R u110 Z2368 110),Z3722⟩,⟨(R Z772 u111 111),(R Z1794 u97 97),Z2680,Z3882⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z305,Z4104,Z305,Z305⟩,(R u18 Z1305 18),(R Z2218 u111 111),Z3500⟩,⟨(R Z559 u76 76),(R Z1525 u62 62),(R u63 Z2402 63),Z3773⟩,⟨Z792,(R u98 Z1839 98),Z2736,Z3910⟩,⟨Z1072,Z2039,(R Z3015 u114 114),Z3993⟩⟩,⟨⟨⟨Z347,Z4125,Z347,Z347⟩,(R u95 Z1368 95),Z2247,Z3591⟩,⟨Z631,(R u32 Z1620 32),(R (R Z2537 u97 97) u114 114),Z3808⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,(R u126 Z2788 126),(R Z3931 u76 76)⟩,⟨(R u82 Z1121 82),Z2058,(R u126 (R u110 Z3222 110) 126),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
