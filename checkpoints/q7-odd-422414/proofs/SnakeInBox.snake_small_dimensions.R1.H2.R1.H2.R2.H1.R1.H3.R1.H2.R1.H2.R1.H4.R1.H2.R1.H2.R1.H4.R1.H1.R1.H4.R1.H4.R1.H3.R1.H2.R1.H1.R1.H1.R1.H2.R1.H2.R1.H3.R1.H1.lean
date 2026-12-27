import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 155659) (lf 103916399599773) (lf 4722911483303528562744) (lf 155659)) (node (lf 47832447000599) (lf 13893198023) (lf 128652524994576) (lf 47832447000599)) (node (lf 127004935774343) (lf 16711885013) (lf 127004935774343) (lf 127004935774343)) (node (lf 100617462112403) (lf 139104127639757) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 22541666230281) (lf 1630279) (lf 8255266875) (lf 22541666230281)) (node (lf 7895918115861830975622) (lf 16174948553) (lf 131951999451166) (lf 7895918115861830975622)) (node (lf 15637749897) (lf 6375989279) (lf 15637749897) (lf 15637749897)) (node (lf 16443220149) (lf 1080992568866095278) (lf 16443220149) (lf 16443220149))) (node (node (lf 43433863553039) (lf 14027399367) (lf 974943) (lf 43433863553039)) (node (lf 10671579283) (lf 5973385299) (lf 128655343566906) (lf 10671579283)) (node (lf 3288703019) (lf 15638257831) (lf 3288703019) (lf 3288703019)) (node (lf 31339772813337) (lf 133605898215603) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 1187857) (lf 13893197963) (lf 3350935) (lf 1187857)) (node (lf 1302673) (lf 118761685926038) (lf 138552827412566) (lf 1302673)) (node (lf 11879702695) (lf 1117024664621465800) (lf 11879702695) (lf 11879702695)) (node (lf 4501284810151336230954) (lf 1117027414004367540) (lf 4501284810151336230954) (lf 4501284810151336230954)))) (node (node (node (lf 1204363) (lf 1135011022027194524) (lf 136905641238713) (lf 1204363)) (node (lf 118208171548823) (lf 1712209) (lf 1245208) (lf 118208171548823)) (node (lf 819750800968704134) (lf 14564270233) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133603213631667) (lf 139104127393965) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 900812294652559497) (lf 12027736546106405347334) (lf 139104597409980) (lf 900812294652559497)) (node (lf 7896026205551422750854) (lf 63227757764691) (lf 1425454) (lf 7896026205551422750854)) (node (lf 58827831894059) (lf 133606435250403) (lf 58827831894059) (lf 58827831894059)) (node (lf 4353710855362368028694) (lf 576522881690370096) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 96216999387271) (lf 15638077641) (lf 8658067577) (lf 96216999387271)) (node (lf 12550627475) (lf 14564368533) (lf 1753174) (lf 12550627475)) (node (lf 15906218155) (lf 127008828350631) (lf 15906218155) (lf 15906218155)) (node (lf 66524279136281) (lf 1099011914909499570) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161191059) (lf 5436448843) (lf 3162439) (lf 14161191059)) (node (lf 160532187676712) (lf 1777753) (lf 138553901154406) (lf 160532187676712)) (node (lf 11745452175) (lf 59930565173323) (lf 11745452175) (lf 11745452175)) (node (lf 103916399648939) (lf 8121147495) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 10134610055) (lf 4228309039) (lf 136905573990584) (lf 10134610055)) (node (lf 100615985488019) (lf 14027448525) (lf 1277980) (lf 100615985488019)) (node (lf 1384489) (lf 14161633435) (lf 1384489) (lf 1384489)) (node (lf 1089971177462849682) (lf 1974479) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 11476885643) (lf 118210990497927) (lf 139104597409980) (lf 11476885643)) (node (lf 119309428007049) (lf 133605092925651) (lf 126456051843126) (lf 119309428007049)) (node (lf 96218878664843) (lf 1892455) (lf 96218878664843) (lf 96218878664843)) (node (lf 101717107859607) (lf 1990771) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113810124955787) (lf 8560262142083443769480) (lf 3326211) (lf 113810124955787)) (node (lf 1302559) (lf 4353854988144777674774) (lf 1982578) (lf 1302559)) (node (lf 15906349229) (lf 66528037642343) (lf 15906349229) (lf 15906349229)) (node (lf 136901614297257) (lf 139104933028083) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 12013756563) (lf 1695823) (lf 3318163) (lf 12013756563)) (node (lf 12081004712) (lf 14564384981) (lf 138554169589866) (lf 12081004712)) (node (lf 62125695688721) (lf 130307900137643) (lf 62125695688721) (lf 62125695688721)) (node (lf 846779546229620890) (lf 7986896983) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 13355901063) (lf 1679561) (lf 8389615723) (lf 13355901063)) (node (lf 118208171532423) (lf 16174948559) (lf 113260301500446) (lf 118208171532423)) (node (lf 12416589993) (lf 1654938) (lf 12416589993) (lf 12416589993)) (node (lf 16443154611) (lf 1925295) (lf 16443154611) (lf 16443154611))) (node (node (lf 1171471) (lf 127008023044231) (lf 1056831) (lf 1171471)) (node (lf 10537361555) (lf 14430134419) (lf 138550679928886) (lf 10537361555)) (node (lf 129205167055019) (lf 531481387455791142) (lf 129205167055019) (lf 129205167055019)) (node (lf 828762948696850582) (lf 4501537042520552914994) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 113811198828687) (lf 113813212455051) (lf 3326245) (lf 113811198828687)) (node (lf 87421510402190) (lf 119311441649815) (lf 138552290541646) (lf 87421510402190)) (node (lf 279249568330465294) (lf 136904835915945) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 1116994424628740248) (lf 139104664576181) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 954862087519273109) (lf 423381800648753166) (lf 86871082516496) (lf 954862087519273109)) (node (lf 10847144907794660253702) (lf 16711885015) (lf 138555109113976) (lf 10847144907794660253702)) (node (lf 1466419) (lf 1062978719843958954) (lf 1466419) (lf 1466419)) (node (lf 102816283967642) (lf 7986667575) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 141838208024582) (lf 139100906021037) (lf 4722911483303528431672) (lf 141838208024582)) (node (lf 47832447049751) (lf 13893197967) (lf 138548129792016) (lf 47832447049751)) (node (lf 100617059360903) (lf 14564368537) (lf 100617059360903) (lf 100617059360903)) (node (lf 133602945179827) (lf 139104127639725) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 40133852274697) (lf 47834058006599) (lf 4722929499901061333052) (lf 40133852274697)) (node (lf 7896026205551489900690) (lf 14027399313) (lf 133051511095326) (lf 7896026205551489900690)) (node (lf 8560118009301034123400) (lf 1777873) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1499191) (lf 576522881959002192) (lf 1499191) (lf 1499191))) (node (node (lf 43433863667727) (lf 14564270279) (lf 974911) (lf 43433863667727)) (node (lf 102815008776331) (lf 14564368595) (lf 131953878499386) (lf 102815008776331)) (node (lf 11879686315) (lf 128108608413863) (lf 11879686315) (lf 11879686315)) (node (lf 66524279136309) (lf 134156727894226) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 360314359609671688) (lf 15772246155) (lf 3178821) (lf 360314359609671688)) (node (lf 1286289) (lf 972895731106496662) (lf 128658296356966) (lf 1286289)) (node (lf 11879702671) (lf 1080992019110232232) (lf 11879702671) (lf 11879702671)) (node (lf 4501284810151336230938) (lf 1135041812513849524) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 9799024774) (lf 4228341815) (lf 136905641107641) (lf 9799024774)) (node (lf 100615582834823) (lf 62127843434569) (lf 117657945423896) (lf 100615582834823)) (node (lf 1035923583082487942) (lf 16711884953) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133602945163411) (lf 1080994218401956012) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 10403045515) (lf 12027736550504451858438) (lf 16980541628) (lf 10403045515)) (node (lf 12416393367) (lf 63227757748243) (lf 102266795671606) (lf 12416393367)) (node (lf 58827026554891) (lf 15705358563) (lf 58827026554891) (lf 58827026554891)) (node (lf 4353710854812276670486) (lf 16175177937) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 113809185431687) (lf 15638143177) (lf 8658067569) (lf 113809185431687)) (node (lf 12550627467) (lf 1761367) (lf 1884262) (lf 12550627467)) (node (lf 12685025453) (lf 15503777959) (lf 12685025453) (lf 12685025453)) (node (lf 101717107974297) (lf 133605831098546) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10403111059) (lf 14027432139) (lf 3342663) (lf 10403111059)) (node (lf 1417385) (lf 66526426882133) (lf 131957099724906) (lf 1417385)) (node (lf 11745419407) (lf 67627280850987) (lf 11745419407) (lf 11745419407)) (node (lf 103916399648923) (lf 8121147479) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 11208351879) (lf 4228309023) (lf 1121530463204868280) (lf 11208351879)) (node (lf 118208171532435) (lf 114912858316945) (lf 100066161770526) (lf 118208171532435)) (node (lf 11879653543) (lf 1720522) (lf 11879653543) (lf 11879653543)) (node (lf 1089973376486105234) (lf 1974447) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13624369291) (lf 127008023109831) (lf 1056891) (lf 13624369291)) (node (lf 1269787) (lf 16309199059) (lf 128655075131446) (lf 1269787)) (node (lf 102815948431499) (lf 65427989127207) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617327796375) (lf 67627683438643) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 96217938911367) (lf 1663051) (lf 3350935) (lf 96217938911367)) (node (lf 10671579287) (lf 4353854987594686316566) (lf 2031736) (lf 10671579287)) (node (lf 1433647) (lf 13282196222757367775272) (lf 1433647) (lf 1433647)) (node (lf 136901614297241) (lf 136905641320661) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 14161240211) (lf 423382350740144198) (lf 3178857) (lf 14161240211)) (node (lf 1368103) (lf 136903762043093) (lf 138554572243056) (lf 1368103)) (node (lf 97318524526737) (lf 15772442827) (lf 97318524526737) (lf 97318524526737)) (node (lf 103366643826858) (lf 7986896951) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13356032135) (lf 1745097) (lf 8389615675) (lf 13356032135)) (node (lf 118209782210711) (lf 14027448465) (lf 117658348077086) (lf 118209782210711)) (node (lf 15637815465) (lf 14094516378) (lf 15637815465) (lf 15637815465)) (node (lf 12685090997) (lf 1892559) (lf 12685090997) (lf 12685090997))) (node (node (lf 43431850270727) (lf 963883583378350214) (lf 1007735) (lf 43431850270727)) (node (lf 10537361547) (lf 133605092909203) (lf 1523770) (lf 10537361547)) (node (lf 129205167022219) (lf 15638257891) (lf 129205167022219) (lf 129205167022219)) (node (lf 101167352037526) (lf 4501537041969656250418) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7600842263877932630150) (lf 15772262603) (lf 3309863) (lf 7600842263877932630150)) (node (lf 10671595665) (lf 118211661586583) (lf 126458199326806) (lf 10671595665)) (node (lf 279249018239107086) (lf 136905372803273) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 1116994424628641944) (lf 139104933028053) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 1237015) (lf 114912858300615) (lf 102264245534736) (lf 1237015)) (node (lf 100617059377319) (lf 14564384921) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225878470707) (lf 1941613) (lf 63225878470707) (lf 63225878470707)) (node (lf 1548349) (lf 2039929) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 139100906021021) (lf 4722911483302723125304) (lf 1138823)) (node (lf 87421443301523) (lf 13893165199) (lf 86871619387416) (lf 87421443301523)) (node (lf 127005875364007) (lf 136903762026649) (lf 127005875364007) (lf 127005875364007)) (node (lf 133603213615283) (lf 139104396091597) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 110510650499207) (lf 56630687948871) (lf 139104664527037) (lf 110510650499207)) (node (lf 7896026202252887867526) (lf 8855378520966094717072) (lf 136350046027806) (lf 7896026202252887867526)) (node (lf 1400875) (lf 1769680) (lf 1400875) (lf 1400875)) (node (lf 4353710855362368127014) (lf 576522881959002160) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 113809185431691) (lf 15638012103) (lf 778303) (lf 113809185431691)) (node (lf 10671579275) (lf 16443416787) (lf 138550948364346) (lf 10671579275)) (node (lf 12684992683) (lf 15504007367) (lf 12684992683) (lf 12684992683)) (node (lf 31339772715033) (lf 134156727894194) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 14026940553) (lf 1053955576194228362) (lf 3293509) (lf 14026940553)) (node (lf 1253521) (lf 118761685827734) (lf 133056342933606) (lf 1253521)) (node (lf 96218744414351) (lf 1117020816129196200) (lf 96218744414351) (lf 96218744414351)) (node (lf 4501284810151336165402) (lf 1135043461982617780) (lf 4501284810151336165402) (lf 4501284810151336165402)))) (node (node (node (lf 1105927) (lf 4228341807) (lf 136905574121688) (lf 1105927)) (node (lf 118207768879239) (lf 62127843434513) (lf 128653061865496) (lf 118207768879239)) (node (lf 1035927981128999046) (lf 136903761928345) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133603213598867) (lf 1974507) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 11476787339) (lf 118211393167559) (lf 16980476092) (lf 11476787339)) (node (lf 14563877015) (lf 1522279351851835410) (lf 1490998) (lf 14563877015)) (node (lf 10994736881380184383498) (lf 16242229475) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101717107957927) (lf 16175145169) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 96217938927759) (lf 14564270217) (lf 8658034801) (lf 96217938927759)) (node (lf 6862900449933387776138) (lf 4353854988144777773126) (lf 1917034) (lf 6862900449933387776138)) (node (lf 15906250925) (lf 1044962122311188646) (lf 15906250925) (lf 15906250925)) (node (lf 136901614297269) (lf 2007157) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013723795) (lf 15906480331) (lf 3162443) (lf 12013723795)) (node (lf 1482921) (lf 66526426882121) (lf 133056611369066) (lf 1482921)) (node (lf 792729753094504590) (lf 549498535348355114) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103916399583387) (lf 8121147447) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13355835527) (lf 4228243487) (lf 136904768684216) (lf 13355835527)) (node (lf 118209782145171) (lf 14027448521) (lf 102265185058846) (lf 118209782145171)) (node (lf 12416524455) (lf 14094516378) (lf 12416524455) (lf 12416524455)) (node (lf 12416622771) (lf 1925351) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624500363) (lf 118211393151111) (lf 1056887) (lf 13624500363)) (node (lf 32437673631771) (lf 14295916691) (lf 133053121708086) (lf 32437673631771)) (node (lf 129205167038635) (lf 531481937547378758) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 4501537042520553046098) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 113810124955783) (lf 1486246156249423882) (lf 3227941) (lf 113810124955783)) (node (lf 10671579279) (lf 119311441748167) (lf 2064508) (lf 10671579279)) (node (lf 279249568330498086) (lf 136905372803303) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 136901614182553) (lf 136905641320629) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 14161436819) (lf 423382350740144142) (lf 3252619) (lf 14161436819)) (node (lf 30239724199943) (lf 119311441764505) (lf 136355683172466) (lf 30239724199943)) (node (lf 97318524493969) (lf 15772442795) (lf 97318524493969) (lf 97318524493969)) (node (lf 103366643826842) (lf 7986798679) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 7305658333200028598407) (lf 1745101) (lf 8255332459) (lf 7305658333200028598407)) (node (lf 118209782145159) (lf 16174948557) (lf 126454441230366) (lf 118209782145159)) (node (lf 12416524425) (lf 6376054863) (lf 12416524425) (lf 12416524425)) (node (lf 12416622741) (lf 1892527) (lf 12416622741) (lf 12416622741))) (node (node (lf 25840603766799) (lf 1035941177416278150) (lf 1007711) (lf 25840603766799)) (node (lf 12550643867) (lf 16309182611) (lf 113262180548666) (lf 12550643867)) (node (lf 1053937981860438154) (lf 128108608643271) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100617260679318) (lf 134706483716307) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7600842271574581174410) (lf 13758980235) (lf 3244331) (lf 7600842271574581174410)) (node (lf 1302685) (lf 118761685926086) (lf 133055269191766) (lf 1302685)) (node (lf 11879702699) (lf 136905372803241) (lf 11879702699) (lf 11879702699)) (node (lf 1116994424494424216) (lf 139104933028021) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 30238650343447) (lf 14027448523) (lf 1179664) (lf 30238650343447)) (node (lf 100616656707719) (lf 136903762043081) (lf 100616656707719) (lf 100616656707719)) (node (lf 11289920815357093109778) (lf 68727060930667) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 68723570860061) (lf 66527500640313) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1204359) (lf 851282596235411612) (lf 136905641238745) (lf 1204359)) (node (lf 87421443301511) (lf 936862535504150670) (lf 100065759117336) (lf 87421443301511)) (node (lf 127005875298439) (lf 16711885001) (lf 127005875298439) (lf 127005875298439)) (node (lf 102816619585683) (lf 139104396091565) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 92919001325703) (lf 47834057990151) (lf 16980541676) (lf 92919001325703)) (node (lf 7896026205551489900678) (lf 1728595) (lf 138549069316126) (lf 7896026205551489900678)) (node (lf 58827026571307) (lf 63229100089443) (lf 58827026571307) (lf 58827026571307)) (node (lf 4353710855362368126998) (lf 576522881958805552) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 87420906365063) (lf 14564335817) (lf 576527830432333886) (lf 87420906365063)) (node (lf 12550660251) (lf 16443449557) (lf 1687630) (lf 12550660251)) (node (lf 11611234445) (lf 15504007335) (lf 11611234445) (lf 11611234445)) (node (lf 66524279136297) (lf 134156727763122) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 7674638247921714299016) (lf 1679437) (lf 3342661) (lf 7674638247921714299016)) (node (lf 86871888822416) (lf 118211594469526) (lf 136354877866086) (lf 86871888822416)) (node (lf 11745452199) (lf 1925227) (lf 11745452199) (lf 11745452199)) (node (lf 4501275802401721630746) (lf 8121147507) (lf 4501275802401721630746) (lf 4501275802401721630746)))) (node (node (node (lf 10134560903) (lf 4228341791) (lf 136905574121656) (lf 10134560903)) (node (lf 118209782161559) (lf 62127843385361) (lf 138548666662936) (lf 118209782161559)) (node (lf 1035927981531652230) (lf 9150562459341049888920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 837769598330101906) (lf 1974503) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 13624270987) (lf 127008023060679) (lf 139104597409980) (lf 13624270987)) (node (lf 14564139161) (lf 14430150867) (lf 117659958689846) (lf 14564139161)) (node (lf 102816082665643) (lf 16242262243) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107957911) (lf 1085497268139327664) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 96217938911371) (lf 15638012041) (lf 3285391) (lf 96217938911371)) (node (lf 12684861595) (lf 4353854988144777773078) (lf 1966192) (lf 12684861595)) (node (lf 12684992653) (lf 1908841) (lf 12684992653) (lf 12684992653)) (node (lf 101717107875993) (lf 68727597867123) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 14161207443) (lf 15906513101) (lf 3162451) (lf 14161207443)) (node (lf 1482925) (lf 66526426882073) (lf 136355146301546) (lf 1482925)) (node (lf 1450033) (lf 15906726091) (lf 1450033) (lf 1450033)) (node (lf 102816351084699) (lf 7986896999) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11208417415) (lf 178126521466952) (lf 8389615731) (lf 11208417415)) (node (lf 100615985488007) (lf 114912858284177) (lf 1294366) (lf 100615985488007)) (node (lf 15637749927) (lf 1720474) (lf 15637749927) (lf 15637749927)) (node (lf 12685058227) (lf 1925327) (lf 12685058227) (lf 12685058227))) (node (node (lf 7453250302387237781643) (lf 127007486173319) (lf 1056863) (lf 7453250302387237781643)) (node (lf 10671595675) (lf 16309215443) (lf 136351656640566) (lf 10671595675)) (node (lf 102816082649227) (lf 531481937547149350) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 4501537042520553046066) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 113811198697607) (lf 13893214411) (lf 3260709) (lf 113811198697607)) (node (lf 10671546511) (lf 119311441748119) (lf 128656685744206) (lf 10671546511)) (node (lf 279249568330498062) (lf 136904835915977) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 833265998702641304) (lf 139104664576213) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 7748434236364146507923) (lf 423382350740111374) (lf 3187075) (lf 7748434236364146507923)) (node (lf 56628540203047) (lf 14564384969) (lf 138554706460786) (lf 56628540203047)) (node (lf 132503030800529) (lf 15772246187) (lf 132503030800529) (lf 132503030800529)) (node (lf 103366643761306) (lf 7986798647) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13745036271623) (lf 14228750536) (lf 8255332411) (lf 13745036271623)) (node (lf 6715326495144419672198) (lf 14027432081) (lf 128653464518686) (lf 6715326495144419672198)) (node (lf 15637881001) (lf 6376054815) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 1695919) (lf 16443187381) (lf 16443187381))) (node (node (lf 43432789811215) (lf 1035945575462789254) (lf 1007679) (lf 43432789811215)) (node (lf 102815008776339) (lf 1089988771796639890) (lf 126456320278586) (lf 102815008776339)) (node (lf 1053944578930204810) (lf 15638257863) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1515577) (lf 134706483585203) (lf 1515577) (lf 1515577))) (node (node (lf 7600842271574581174406) (lf 15772278987) (lf 3277107) (lf 7600842271574581174406)) (node (lf 1302681) (lf 972895731106496662) (lf 136353804124246) (lf 1302681)) (node (lf 97318524477583) (lf 136904835670185) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531963) (lf 136905641074869) (lf 1531963) (lf 1531963))) (node (node (lf 47830836387863) (lf 14027448519) (lf 113259361976336) (lf 47830836387863)) (node (lf 127005875314855) (lf 119311441666201) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816619602099) (lf 139104396091627) (lf 102816619602099) (lf 102816619602099)) (node (lf 139100906021045) (lf 4722911483303528562776) (lf 139100906021045) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a227dc2b705b9 0xcd227ec47d02e2 0x13f41d444ff87d2 0xce607b83388a03) (w 0xffa17fc2ff043d 0x6da281c35107d2 0x9640054505822a 0x9661168235043e)) (q (w 0xa4e1498297043d 0x12a214bc18903e5 0x84c24b4507841a 0x2341724509895a) (w 0xfa41f584da8a17 0x139c1fa84de8a1b 0xfe425b450d8a1a 0xfb4257450f87d6))) (q (q (w 0x12c2287c50f09be 0x139a288c3e907da 0x144628884b707ee 0x55a289c3510a01) (w 0x63400545158252 0x145e04d80d8831b 0xb9228cc19f07c9 0xcda28dc241048e)) (q (w 0x101228ec3e906a2 0x6540c7451f86a2 0x148e1e883c68a43 0x2e4292c0bb0015) (w 0x14a613084c68a4f 0xbfa295c2570631 0xe7c25442f585ea 0x87a296c4c705ff)))) (q (q (q (w 0x14c6263852f8522 0x14ce24b831f0991 0x30429ac0c50015 0x14e610784968a6f) (w 0x14ee26483f90959 0x117a29ec1d3036d 0x5f622b817d089e 0x1162227c463042d)) (q (w 0xc62229c0e908a6 0xf44208445784c2 0x117e06581f688b3 0x2a231c0c701b1) (w 0x13c06c405180a2 0x131a2a0c0c30a7f 0x844254405180a2 0x151602c80d88a87))) (q (q (w 0x151e26983e709a1 0x152625683ed09a5 0x13242a5c3f109a1 0x153e1e883c48a9b) (w 0xc922a8c44909a5 0xf6c1ad821f053a 0x10322a9c411082a 0x1134269455587a2)) (q (w 0x155e1308312889b 0x156624b82150951 0x5622adc2d10991 0xfbc26e455d842a) (w 0x61c0db455f87ea 0x158e1e784028ac3 0x7922b2c0810351 0x3b40ec45678252))))) (q (q (q (q (w 0xbbc20141d983b6 0x78e0bd81e283b7 0x15a61be83510745 0x87a2b5c2350039) (w 0x24c005456d855e 0x10dc2b4456f8132 0x15c60fe81e48ad3 0x15ce0ca819b03e9)) (q (w 0x11142bac12902b5 0x7e40a2813c8aef 0xf3c252457983ea 0x15f621e83b68af7) (w 0x2a2bdc57b094d 0x7922bfc0970122 0x6a22c0c445087a 0x31c18b45838392))) (q (q (w 0x161e035800a8b0b 0x5ec0d245898022 0x162e1bf8426834b 0xc6a2c6c17102ad) (w 0xae418d458f8a6e 0xb1c1f045918192 0x165607b81588b27 0x109a2cbc0c9062d)) (q (w 0xf822ccc42d0342 0x166e21684270342 0xafa1ddc2a70775 0x214005459d858a) (w 0x10f41da4085810e 0x168606381f88b3f 0x11b2237c47708dd 0xa64192446d88ee)))) (q (q (q (w 0x16960b783a68b47 0x147e22084370a3d 0x14d22d3c3cd0801 0x16a6189831900e6) (w 0xc742d5c397098d 0x16a429945ad8992 0x55609481548b5f 0x133c06384fd0976)) (q (w 0xe7c296829b01b2 0x15400b82870722 0x14cc07984450b5e 0x1334264831d098e) (w 0x6c2d445af8b5a 0x5522d7c5af0a66 0x724269415589fa 0x14b40aa84ce8b63))) (q (q (w 0x38425d8391073e 0x3cc22280d9018e 0x132418e84c70a66 0x55600b85ad099a) (w 0x16b61cf839b021d 0x14dc00580d90122 0x16bc130853302aa 0xa0c264831d098e)) (q (w 0x16bc264831d098e 0x674164807882ab 0xbc410f407980ee 0x67617382e1045a) (w 0x98412b800b0572 0x16be130800a8593 0xb260aa82c9012a 0xb842d9c2430479)))))) (q (q (q (q (q (w 0xae408285b585ce 0xbc070800b00b6 0x125c04d853701b2 0xb240aa84c70642) (w 0xbdc11682e48593 0xc9413d82e4845b 0x8b40ce821f0586 0x16de12b821e845b)) (q (w 0xb9417382c305ee 0xb2400b81550036 0x16ee18880d88b73 0x131a2dec321092e) (w 0x6c17385bd0b72 0x5541648013002e 0xa1c28d85308593 0xb0c00982c904e2))) (q (q (w 0x55400d82e505ce 0xa3428945b9802e 0x15dc266838d099e 0x11f426984bb0082) (w 0x36407082f9018e 0x16e42638321092e 0x40c17284cb0952 0x4c00b801b020e)) (q (w 0x144e0aa80f3086e 0xe9a2dcc2b70635 0x16a424b45bd86fa 0xb2428985bf8642) (w 0x1416282810a8b83 0x170e26382950a61 0xac14382d50649 0xabc00585c30632)))) (q (q (q (w 0xc4c2e2c4c70572 0x55416485130b82 0x144e0fe84908593 0x43a2e0c3510801) (w 0xb7411985c7873e 0xb2413885c305e2 0x6c16f45c982aa 0x170c17885c9002e)) (q (w 0xb9a2e4c27102aa 0x163c2e5c0170036 0xb242e3458f892e 0x6c14345c78736) (w 0x17242e385cd8026 0x131c190858e8b8f 0x1422c7c1550b8e 0x552028c4c700aa))) (q (q (w 0x17122e3c58f055e 0x55426385c30b9a 0x16fc2e2c5c70b1e 0x31c0d284ba8b7f) (w 0x122426981c90632 0x111422082fb05f2 0x125c16484ad01e6 0x171415b84d10642)) (q (w 0x6c17281550b1e 0x6960aa85bf002e 0x134a2c7c0c101b1 0x16fe1e683cf081a) (w 0x133c20a851d09a5 0x90c1228393022a 0x132c11e810f021a 0xb24079834b0502))))) (q (q (q (q (w 0x43e00d8221034a 0x16da1a5c24305c1 0x125c19084c705e2 0xae417382dd0126) (w 0x2c08781a502aa 0xb722dbc1a5005e 0x5542db82b905ee 0x694017800b021e)) (q (w 0x5542b7858e8b6f 0x131a2c7c00b0b6e 0x125c2d6c3210b5a 0x16b22c7c2c90b1e) (w 0x15dc25d45ad8592 0x104076819103f2 0xb2407984a90212 0x133401980350012))) (q (q (w 0xadc0d2858f04c6 0x15de0aa810f05ba 0x5ec26a83cf0af9 0xf8425d82070862) (w 0x64420a81f909a6 0x3ac07681150716 0xe74265810d064e 0xa8c06e847d0aee)) (q (w 0x134419282490542 0x98c26682dd056e 0x43c256844105ee 0x125c10c80330012) (w 0x163c01a821b0b5a 0x14a40aa82c9034a 0xb72086c58f034a 0x97410f82af05e2)))) (q (q (q (w 0x163c086810f02aa 0x72428f410d834a 0xbec17c848909a6 0xb9426584cf05d2) (w 0x12b40aa839b0722 0x43400b810f0592 0x5542dd85ca821f 0x43400b8013034a)) (q (w 0x43c2638321092e 0x111421e8570821b 0x5561bd836c821f 0x696163824d043d) (w 0x1334129843d02a9 0x9ac13e826482ab 0x14dc29942c98066 0x9940d2822d003a))) (q (q (w 0xc942138033021a 0xc7426382570592 0x69618882e70992 0x8b6019828104c9) (w 0xd3c0a583af099d 0xffc10384cb0a06 0x68411c82e909a6 0x14dc19282f9079a)) (q (w 0x125c2648427085a 0xa042638321063a 0x5540d2822d04d6 0x87a0aac441086e) (w 0xb840d2c2f105ee 0x131c18e83110992 0x992116c25b04be 0xa061168033073e))))))) (q (q (q (q (q (q (w 0x6840b6814b040d 0xa041368427085a 0x55409281290952 0x12ec11684cd021a) (w 0x7240dd84ac82ab 0xa342b442c9837e 0xffe2b384a886db 0x11f41b684cf0726)) (q (w 0x8e407084d30996 0x14dc19282e705f2 0xc7418884970992 0x111421e84c70642) (w 0x7f411684cd0166 0x124425d825704d6 0xffa1b6c15509aa 0x13540fe836d0502))) (q (q (w 0x111421e849102aa 0x12ec11684cd0166 0x8b611a82e682ab 0xc4405b85270a66) (w 0x125c19084c68503 0x125a140c0b70502 0xdb62638321018e 0x324299822d0015)) (q (w 0xffe0198311018e 0xdb2218c51f099d 0x556140815507fe 0xb941358241043d) (w 0x36424b4281864a 0x15aa1b6c1550642 0x87c00582e5049a 0x98415782b904b2)))) (q (q (q (w 0x95c086819d04ae 0x160a126c36d098e 0x20412cc4450882 0xffe183821e86db) (w 0x36429945038586 0xa0c0aac155049a 0xa0e07b836c849b 0x133c1a7828d0a01)) (q (w 0x43421b838f069a 0x3ac0ee436d88fa 0xf3c21384d48a03 0x132c193859f079a) (w 0x14c266832f06da 0x9b412d84d3008e 0x69417c84d10016 0xb9415382b70572))) (q (q (w 0x554017844105ce 0xc742648321092e 0x13521b6c24d098e 0xae418b451f8ac6) (w 0x5429b85278016 0x125c0aa802f06da 0x131c18e84c90642 0x6941724155849a)) (q (w 0x164c215851e849b 0xa407580ed040e 0x16a4063801d0592 0x43422084370632) (w 0x122417484d102aa 0x125c06e80e109a6 0xc8c14384c70642 0xc621b6c21902aa))))) (q (q (q (q (w 0x12ea28fc15501aa 0xb2421845298252 0x131c1cd84cb0722 0x43428f84970642) (w 0xdb4269848905d2 0x93417282fb05f2 0x9360aa8313056e 0x6ec26982830959)) (q (w 0xb1408e81210826 0xa542e184890052 0xa1c032832301be 0x16a42658055003a) (w 0x131c189839b0a5a 0x9342648533063a 0xf8a032c155021a 0x4862068415033e))) (q (q (w 0x81a087c129021d 0x10ac1e28389032e 0x43c26a83d1084e 0x12441cb84cd0656) (w 0x14b418782370976 0x16a406380b7098e 0x14cc15f831d01be 0xb0c16a821f0992)) (q (w 0xc4c05980730486 0x1940aa8319064a 0x8de0aa8312821f 0x194087827f098d) (w 0x4942d2816c849b 0x10dc0fe837d0b02 0x5140b6427f821a 0x10b40d082070296)))) (q (q (q (w 0xe8413f84d5084e 0x124425d810d099a 0x1040ab427f899e 0xde425484fd024a) (w 0x11f4267827f0732 0x87c137829f053a 0x8dc15b82af065a 0x31c05b80150472)) (q (w 0x55422280b30a6e 0x19408782410512 0x93418e84c904e2 0x672032c1550632) (w 0x131c2e18291055e 0x19424b85330642 0x95c2634065821e 0x125c16e8321034a))) (q (q (w 0x1ac005856f0032 0xadc18983170066 0x95c14340b780ca 0xbdc17881a50a62) (w 0x1ac005801905ba 0xb72087c4c70b12 0x95c0d2832504f6 0xc84263810f062a)) (q (w 0x43e032856f092e 0x43c18b80330625 0x131c2e18286821f 0x31401584970642) (w 0x16fc1da41558066 0x75a0cec441087a 0x109c20a83dd0232 0xe9c1a8837b09a6)))))) (q (q (q (q (q (w 0x13540b784370752 0x4341d0816d033a 0x132c19384cf0512 0x924150834d099a) (w 0x26c0448325021a 0x87c1978321092e 0xd40178263098e 0x55418c826104ba)) (q (w 0xb6c15380b709a2 0x43c157806505ae 0xc842e18324816f 0xabc05b856f092e) (w 0x2de032810f05ae 0xd8a086c0f704b1 0x43e2068411023e 0x2dc29980d300c9))) (q (q (w 0x4342694155862e 0xe6c19284cb0a06 0x95c03d827d0a5a 0x15fc25680850912) (w 0x19418e84c704c2 0x2dc26481550a66 0x2140698318810b 0x19603280b70a66)) (q (w 0x14ba042c37d0745 0x14140de40b7852a 0xe741cc832a821b 0x676150821e82ab) (w 0xea211bc1890379 0x6240fc424d86a2 0x9ee163842684b3 0x9f614e83ab043e)))) (q (q (q (w 0x103213fc3d1084d 0x90c11d428386be 0xb2615b82e08477 0x142a16ac25b0631) (w 0x47c20842f585ea 0xd2c1734315881a 0x5f60be80e88697 0xdb621e843b059d)) (q (w 0x104e03881eb0199 0x111a218c1890795 0x2d40f2443787ce 0xc4c0198264816b) (w 0xefc1f041e5862e 0x31c0fa443d8332 0xc24181821e8883 0xc2618083fe8607))) (q (q (w 0x7ca0cec29d0339 0xb9a14ec1990342 0x6241e243ff8466 0x142e03d82d08a07) (w 0x96228fc08305a1 0x894168452f8276 0x119e23382168a63 0xb8227fc35109fd)) (q (w 0xb72299c2dd0032 0x43a2b1c533047a 0xbe4192456785f2 0x6dc00b810a8ad3) (w 0x1fc168456b836a 0x15de13683128ae3 0xe8a137c26f0649 0xb14206457d851a))))) (q (q (q (q (w 0x160e12d83128b03 0x10542c4c11706c5 0x85e23282168b1f 0x9da232c2f90ac5) (w 0x32c18d459f807e 0x169611982dc8637 0x2d22d4c213034d 0xfe428f40b5841e)) (q (w 0x147e190859e841f 0xa2adc0650ab5 0x1154074400388a2 0x114623b846881d3) (w 0x85a074c47501d1 0x1184001421788e2 0x10f6162843c8007 0x83a13ec2a104f9))) (q (q (w 0xbac10b420f863e 0x5411e421785da 0xa8600981bc847b 0x4f2175c385084d) (w 0x1cc2bc42ed8062 0x97418c44558012 0xc9406f830e88c3 0xf1416283ca88d3)) (q (w 0x11d604185a888e3 0x109c21581510715 0x167e016813c88ef 0x15e22d6c1130369) (w 0x9ac18945b78312 0xb9a2ddc569056e 0xc9c1da45bf8472 0xbbc03f82ce876b)))) (q (q (q (w 0x1716162842a8b87 0x161a2e3c2050855 0x7922e4c2e10a66 0xdf421145cd871a) (w 0x108e1d6858086fb 0x66c078458183ca 0x17461ed84768b9f 0x15622e9c3db084d)) (q (w 0x22417045d581ba 0x9ee13d859a8113 0x175e1eb82b10785 0x60c2ecc3d90789) (w 0x177613682648bb7 0x2742df45df805e 0x178613183188b7f 0x80c09e45e38196))) (q (q (w 0xefc0fa45e583f2 0x2f40fa45e78856 0x17ae0d083e48bd3 0x6422f6c23905c9) (w 0x7e42f7c1f7032e 0xf640c283c48be3 0xc6403982be8be7 0x87412d85830beb)) (q (w 0x115603a84548bef 0xe142cd45f9857e 0x17f613283188bf7 0x79415f800900e6) (w 0x18060c481b48bff 0xb92301c0990bd9 0x6540c946058462 0x87a303c1bd0376)))))))) (q (q (q (q (q (q (q (w 0x17b2179c2fd05e6 0xc1410f4609813a 0xd6c0904305861a 0x17d4189430d8436) (w 0xb941a181ba8beb 0xd0e0e9808f082a 0x42205cc0b9062d 0xd3400b81150362)) (q (w 0x734207410985ca 0x42420a460b87ba 0x80c2164109845e 0x7fc215460d8706) (w 0x7b41bc460f87ba 0x96c16a8381085a 0x7dc03881908c23 0xe54196461383e6))) (q (q (w 0x39a30bc6110c2b 0x61c0de4619811e 0x18760e684108c37 0xd6430fc1d10829) (w 0x188e1c4842c8c43 0x7ca30ec3d50c39 0xf2a312c189026a 0x5442154627857a)) (q (w 0xadc2bb82f28c53 0x18b60c481f48c57 0x15aa315c62b04fd 0x95c2fa462f8312) (w 0xcd619383348c63 0x18ce10d83db021d 0x11602580450015 0x12e1ae83550215)))) (q (q (q (w 0x18c22e8c5d1043d 0x174c10f4631843a 0x18d60d081f48ba7 0x18de10f83810b35) (w 0x14ba217c43d085d 0xf4c1e1452f8196 0x18ee0f583168c73 0xf5c159842b0792)) (q (w 0xad615a83168793 0x169205cc2bd0171 0x18f611982e500de 0x17ea31fc3cd0771) (w 0x8741c545fb843a 0x190e17c85f48c83 0xc22322c3dd0821 0x53421446478522))) (q (q (w 0x192e16383e28c93 0x2a326c1a1081d 0x194600b864f80de 0x7da329c23505c9) (w 0x4ec0fc4655826e 0x7dc0cb81f88caf 0x196e05e81f68cb3 0xf0a32ec30301cd)) (q (w 0x10aa32fc2c70586 0x1cc1894661832e 0xf541e246638632 0x1c40f943d5830a) (w 0x474014466583ee 0x65c10440298162 0x7e208ec14b0163 0x1b400546678366))))) (q (q (q (q (w 0xf0c0cc818e8cd3 0xadc1e5466b8796 0xf0c0cc83ca8cdb 0x63c1e5466f856e) (w 0x17c2338c2b70cde 0x4140dd4673826e 0x8b416182e48ceb 0x8bc10f422d846a)) (q (w 0x4540c981b6845f 0x8d6303810b01da 0x19de125824505c9 0x75a33cc04102b1) (w 0x19ee20883150336 0x16ca0f0c12903c1 0x16ce17382e1002a 0x19f6060806f01b1))) (q (q (w 0xcaa2f2c5e503e9 0x24052467f8736 0x25c3344681800a 0xc5a341c1bb036a) (w 0x90c11f45c58b8a 0x1a161c084268487 0xdbc21581eb0631 0x92c2078521084e)) (q (w 0xf0c03a8685043e 0x197e32f83d1078a 0x3c41c182030851 0x104418a8521032a) (w 0xf141e180750cbe 0xa3428f438387a2 0x10402184788cbf 0x126401e847e8d0f)))) (q (q (q (w 0x89413b447f8d0e 0x1a2e14683a88d13 0xb3a2a1c5430959 0xf0a346c08307f2) (w 0x10c24b468f856e 0x8542964691898e 0x1a5606381f68d27 0x7e234bc28d0b79)) (q (w 0x15ec20046998192 0x110c21c81890946 0x10e4200469b894a 0xf14251469d8886) (w 0x1a6c34e83cd0af6 0x11e2251c4a506a2 0x2c02483a3051a 0xdec0a6816d0056))) (q (q (w 0x169c24c84390852 0x7cc33281f7035a 0x12841a884a30406 0xe741c98155093a) (w 0x1294078812f073e 0x6fc2218439092a 0x74c0e585590a72 0x3c223cc509039e)) (q (w 0x10e42e04499825e 0xe7426544a18886 0x74c26981bf0942 0x1562251c5090ab2) (w 0x15f423e457b873a 0x10a4005837b0092 0x19240b686930056 0xf342bd84cb06a2)))))) (q (q (q (q (q (w 0x7dc0d680f10946 0x134c21c81f30cca 0x72c0e7849903a6 0x11e425d85590a12) (w 0xe4c26744798a72 0x12ec10184790947 0x73c07885590a72 0x1a5a0e5c5090396)) (q (w 0x11c428c44798872 0x140c268457b878a 0x133c25083cd079e 0xe741c981550996) (w 0x12ec26981cb09aa 0x14e42ac850903a6 0x14c00541cb837e 0x72e06f81ca8943))) (q (q (w 0x12822bec0710379 0x16408544a1809e 0x30c005410b8026 0x141c25d45a7817e) (w 0x19260d685a08b83 0x1a4e26582250991 0x7ca34bc0c70975 0x80c309469b8336)) (q (w 0x18a631484268d3f 0x1a860fc813508a9 0x7e2351c05301b1 0x65434d416982d2) (w 0x46408a816c8d37 0x1a9e17c81dc8d4b 0x1aa62d9810500b5 0xf12085c3ff0215)))) (q (q (q (w 0xe742da43ff82aa 0x13c00580590572 0x170429b809b0a2e 0x40c0ca81bc8d57) (w 0x1ab60e585c103ba 0x4fa357c6ab0136 0x1704029816d0732 0x140758119022a)) (q (w 0x1abe35586af0d63 0xb9400e82fd0051 0xb8420583c28053 0x181c0aa82b70d67) (w 0x1c35785c10206 0x12b2355c09b0d56 0x1aac25d820b8416 0x6540cd81f08d5f))) (q (q (w 0x4dc0f8c6a503ae 0x26404d80d30016 0x118c25086af0396 0xb8235ac6af0942) (w 0x13423e407980f2 0x1ad405f809301b2 0x264351404d8d5e 0x4dc293c0c70a4e)) (q (w 0x133c14680848d6f 0x6f2042c43909aa 0x1adc35746b98206 0x13c28b81f08d77) (w 0x3540fb41f18186 0x1c354861a8d7b 0x1afc17c81d88d7f 0x7c4026806105c2))))) (q (q (q (q (w 0x2fc06c80590d76 0x72c35a80930d5e 0x13403a81f8809b 0x1abc35d86b5017e) (w 0x150c32486ae809b 0x177c2cd4061809a 0x8241cd83950632 0x4820f8c1dd01d6)) (q (w 0x3c41728203067e 0x8dc0f881d105f2 0x72c0de81eb032a 0x91411e41f18a86) (w 0xb941018121050a 0x8dc0e882f901e2 0x8f62a181bd032a 0xa04142c26d0349))) (q (q (w 0x3ac10483190b36 0x17540f8823d03ba 0x6f40f58195046e 0x36415785430396) (w 0x1abc04d81bd03d6 0xc6a0f8c04d0a86 0xb9c00a800b005e 0x186c0f580d903e2)) (q (w 0x150c04d81bd0d5e 0x1abc03086bd009a 0x184063851680c3 0x18602685430d5e) (w 0x7c601680150015 0x7bc00585cb0379 0xb9c0f885170186 0x36c354423d8136)))) (q (q (q (w 0x1e406c81150216 0x2405f81870c36 0x1e604d823d000e 0x1a8406dc57301e1) (w 0x186c08a8543030e 0x18403c809b017e 0x72c357804d0a86 0x2fe0e586a680f3)) (q (w 0x4f4085c2d50349 0x6f40ca80bf01d6 0x7c400582e50026 0x18404d80d9005a) (w 0x31c03c804d0a86 0x5406c404d8d5e 0xba420140618132 0xe341c7832a80f3))) (q (q (w 0x7c61e88428817f 0x27a11ec06f062d 0x5b204fc2e10a66 0xa8c10f42818092) (w 0x92c2c4433f853e 0x163a2e5c40f0822 0x172c1f182c70436 0x17560bb80f08b1f)) (q (w 0x3322efc2050cb5 0x67419240cd8066 0x196e1c283088c93 0x72350c57b036d) (w 0x1aa602980970206 0x6641df80750325 0x2c06280d88d5f 0xcda35ac5390942))))))) (q (q (q (q (q (q (w 0x36402c84c7044a 0x40c26586b500e2 0x6dc0dd80f3020a 0x135219bc5390886) (w 0x1334296816f08f2 0xe640b683d1099e 0x77c0d981930726 0x2440058131041a)) (q (w 0x162223cc539012e 0x1ad619286490492 0xc94124839306c5 0x3c423c81b5020a) (w 0xcdc06b80e108fa 0x13242088415069e 0x41435a43378a72 0xcdc0cc83df036a))) (q (q (w 0x21219bc4150822 0x64c266852d07a2 0x6ec0da83990122 0xcdc07680fb06ba) (w 0x77c2088415069e 0x14e4070847d041a 0x14b40b7868a810b 0xe4c09884cf02da)) (q (w 0x11f404880970016 0xd3c0e881cd01e2 0x93c35485348263 0x1c41c98363048a) (w 0x74409881bd01b2 0xe6419a84cc8263 0x62c26884c7044a 0x128402c80d7037a)))) (q (q (q (w 0x110c21c84cb0262 0x14e407084c9041a 0x1661ce834f010a 0x4c610d821d0549) (w 0xcd6090824f864a 0xc942fa826b0bfd 0xe7c1c9833507b6 0x14e420680e10732)) (q (w 0x13341be84ce866b 0x10fc21c83990726 0xcd41e884d503fa 0x124402c840d079a) (w 0x36202cc53901ba 0xcd6081816b0a6e 0x134c04280590362 0x82c17484c905de))) (q (q (w 0x145a02cc4890a72 0x40c250800b018a 0xb840db81bb00ea 0x14e402c809b0d56) (w 0x16610581df05d2 0x158a042c0950015 0x64a122c2dd048a 0xcde0dd81b500da)) (q (w 0x17021bec2890649 0x14e406f81df00b2 0xf7e2d3851680b3 0x16f223cc2070859) (w 0xc7c34645358896 0x1a3625085428b7b 0x10da354c09d0d71 0xc7c2e144378892))))) (q (q (q (q (w 0xc7e18f85708893 0x1a9a2b8c31d0599 0xc7429840af815e 0x190e18086428b87) (w 0x17602e800500bd 0x17e0518007014d 0x19ca051c68d0a11 0x105c21b40a78012)) (q (w 0x19ce1fa85c2886f 0xf12346c1490715 0x1702353c47107ca 0x6da355c1df0726) (w 0x1c40c946b5832e 0x1aee11285708d73 0x1af626c822509d1 0x172a35fc0110375))) (q (q (w 0x1cc1e546c1820a 0x6dc0cc86b88d87 0x1c418b46b981b2 0x5140b684a10d8b) (w 0x6f40e886af01e2 0x82c0d083350376 0x1b1e0ef85c10a72 0x82a364c6c10375)) (q (w 0x77c2e08539066a 0x1b1603a86c48d97 0x6f40b686cd8942 0x74407881450d96) (w 0x1aac36386c9039a 0x77c2e085390416 0x79e21f81e68d57 0x79c0fe80dd0921)))) (q (q (q (w 0x5240c981f109aa 0x5b40598071024a 0x5e407886cd01b2 0x6ec0de81cd03a2) (w 0x77c2e085390416 0x14e410583350d56 0x13220c9c1df0b82 0x64c03d809b0a62)) (q (w 0x1704296839d0996 0x77c22284430a72 0x64e1058059041a 0x25c34186b10d59) (w 0x314060800b0206 0x77c2e085390416 0x1114221850a83cf 0xe74265822500b2))) (q (q (w 0x83429681df0b82 0x5ac36681bc80b3 0x82c0f3805901b2 0xcd60ef85c10a72) (w 0x6ec0b581e701b1 0xcd4264804d0136 0x77c2e085390416 0x2820c9c19302d7)) (q (w 0xec03141e78022 0xcd61aa840e8077 0x111634181030015 0x83423e828d0a59) (w 0x1054269420d81c2 0x83610685388a17 0x936265824d09a5 0x1352298c2070855)))))) (q (q (q (q (q (w 0x7c42e0c4cd0a6a 0x40c04b86070732 0x5bc10581df0016 0x64c0a6814b041a) (w 0x3620a6c5390a0e 0x13402cc4c900b2 0x12840a680c50a72 0x73407885390a0e)) (q (w 0x5360c981190416 0x58c0b0857d01b1 0x82c269814d0122 0x53629c85070326) (w 0x57c29b809101b1 0x11120afc6830016 0x1620afc15f000e 0x13c10580c50a2e))) (q (q (w 0x82c0af85390a0e 0x53429c85070326 0x1641fd816a80b3 0x53602681b680b3) (w 0x141c1c98059099d 0x57e16282e080b3 0x7d20b0c06b03e9 0x6242bd416385da)) (q (w 0x64e146853482d7 0x82e31781130c01 0xf8a106c17f01e1 0xadc29942ed858a) (w 0x14d605e83188a0f 0x7da29cc0cb03f1 0x8060fc820d0402 0x6da2bec61506f1)))) (q (q (q (w 0x18560c48601002e 0x5c07e820d036d 0x1aae10180f08c5f 0x212356c30f0649) (w 0x19041f040858d52 0x1afa320c42b085a 0x91c20a46b18026 0xc2420a46bf8492)) (q (w 0x1b2601783188d8f 0x7e2365c0cb0015 0x5c434546cd80d6 0x1b461cc85588d9f) (w 0x6da369c1670ab1 0x3fc10646d5812a 0x6ea36bc1b70376 0x192c20a46d9813a))) (q (q (w 0x7242b246db881e 0xf8c16285328393 0x7fc0fa43e38c96 0x140e31a85028acb) (w 0x16e601880350b71 0x157231ac0590a29 0xf44207455d807a 0x78e20f81e28dbb)) (q (w 0x1b7e20f841d0981 0x122e041807d0915 0x122c243807f095d 0x122e15b8316890f) (w 0x91e120824709f5 0x894370c32104f1 0x3dc0e446e38086 0x1b9e10a84968dcb))))) (q (q (q (q (w 0xf1a27ec4fd099d 0xdd409e46e98312 0x3bc280437582aa 0x71c0e184528a03) (w 0x71e09d845e8387 0x111a229c30b0821 0x2dc19246eb80b2 0x78e02c81e28ddb)) (q (w 0xe0a377c3d10855 0x121c24d43838652 0xe54197834c8937 0x163601e858c8de3) (w 0x163e2e581990b1d 0x104226ec3e709b9 0x182c1ee83630496 0xca619485da8b97))) (q (q (w 0x65e0cb819b0369 0x189a305c3030649 0xfc427a46278316 0x4bc10646f387d6) (w 0x1bde05e82008deb 0x7d40fc81450411 0x1bee17485bc8df3 0x13b620c841709d9)) (q (w 0x11d219cc2250671 0x106425c447587f2 0xfe41fa84b08973 0x16c62d884888dfb) (w 0xb2c24380810909 0xd561aa8414890b 0x17720b1c16303e5 0x11f22eec03506e2)))) (q (q (q (w 0x159237fc4c70082 0x130a380c0f1041a 0x1042381c4f30836 0x137426f470587b6) (w 0x41c00544dd8de6 0x106427544df8656 0xfe419c46f389e6 0x136c1fb84ae8673)) (q (w 0xfc427244af8dfa 0x127226dc55f09b6 0x87a24ec4a507d2 0x1524223455f86be) (w 0x1c1e20f84ba8dfb 0x12c61f983ef0961 0x2d2384c41d09e1 0x108424a40b58252))) (q (q (w 0x6841e2470b893e 0x130620d84c08343 0x131621084190989 0x1c3625584210965) (w 0x127e24f8419094d 0x125625e80430929 0xcda387c1cd0c89 0x13142604197832e)) (q (w 0x13ac21084c2866f 0x130e112831e8983 0x13da275c011046d 0x13c2276c4ed0e12) (w 0x16d219bc4c5066e 0x13160dd82e70036 0x2a1a4c34905cd 0x13de04a84f1813a))))))))) (q (q (q (q (q (q (q (q (w 0x13961f383e909c9 0x139427383ef09e9 0x8ce11982e489cb 0x57e2c9815f07c1) (w 0x139e00c82d90475 0xe82270c41709c1 0x41c341459382a6 0x31424546838016)) (q (w 0x1c46017805a8e13 0x13f20a6c09b0299 0x68c24244fd82a6 0xc7618e8688890b) (w 0x76a0b0c06d02c1 0x5fc28141db87d6 0x78621081e08a07 0x93a344c19b0d69))) (q (q (w 0xfb40e4424f8586 0x84610885948393 0x782190c321088d 0xf5c23b41e180b2) (w 0xc8610a83208d6b 0xc5c15f821d0bf9 0x1c4e0a480f08bfb 0x4f238ac5af0631)) (q (w 0x89425e41438286 0x10642404717897e 0x1c660b881928903 0xc7238dc2250cbd) (w 0x61c005471d851a 0x13ce20b84f28e3f 0x1114081804f07bd 0x53402681870376)))) (q (q (q (w 0xeec18d414d8136 0x160c0d285628637 0xadc18943bb856e 0x1116110865e87bf) (w 0x15aa390c5770859 0x61c36a45ad8b5a 0x1c96348815a8e47 0x984393c0c50631)) (q (w 0x18040b3829c8e53 0x5541ff816b0d4e 0x141411b41678312 0x9841d0416b8312) (w 0x25408643ff84c6 0xd418c4505830e 0x1c02395c1f90d4f 0x14e2396c1f70406))) (q (q (w 0x1cc60c4872f826e 0x1c02395c1890e55 0x7d2380c72d0266 0xac41e3472d8e3e) (w 0x1cce04a861a8563 0x4e439ac18703f1 0x133420e84d08e6f 0x1cee20f84bc8e73)) (q (w 0x145a027c04f0a2d 0x1cb239ec49700a2 0x1cb239fc6950d4e 0x66433046558caa) (w 0x14fc2a282648333 0x151634984c68a7f 0x198635e841b0e2d 0x1362361c0710d85))))) (q (q (q (q (w 0x115403b47178836 0x18a42984077830e 0xa1a396c3d10a63 0x95c1844741816e) (w 0x1d1605683248e87 0xac2393c2630e4d 0x167423b42b187ae 0x1d2606583188e8f)) (q (w 0x1d2e15782d70dd9 0x39a3a6c25d0625 0x30415a474f867e 0x87413685f4856b) (w 0x1d4e017800a8ea3 0x1ab610c826b0d59 0x1d22230c0c508c1 0x95c0d2475584ba))) (q (q (w 0x165e15c85968eaf 0xc623a6c74d03c9 0x1d661ce87118e22 0x1d223adc6c90015) (w 0x121424d475d84c2 0xa4435a80b6890b 0x69415b85828523 0x79224dc2f10c6e)) (q (w 0x3623afc21d0566 0x8bc27d47618d02 0xf4433d86ee8ec7 0x1d9e12082dc8ecb) (w 0x2643b4c05501b1 0x111e03284468ed7 0xb923b6c5b10959 0x120a00ac0150022)))) (q (q (q (w 0x264334476f807e 0x1dc61fb84468cd3 0x187a375c0650dd5 0xfa4265477386ba) (w 0x112c267477589a6 0x103419e83c28eef 0x113622684ce867b 0xf2a37ec0650df9)) (q (w 0x1b6170866b00da 0x1352302c09d0c09 0x64c23e45518aa2 0x1262335c4fd0327) (w 0x1de60fb81f5030a 0x1dee083809d046d 0x1a4426582110959 0x1dde3bb84d48efb))) (q (q (w 0x19e23bfc1370015 0xa5a33cc47d09fa 0x13d2018c62d0062 0x12da1f6c3ed07e6) (w 0xf9e1f684b507ce 0xb32042c0850379 0x19416842cd80ca 0xb4e03282d285a3)) (q (w 0x9d2167c065059d 0x19413b427580ca 0x9ce032827284ef 0x10da13cc06504f1) (w 0x10d418f406580ca 0x10de32d83ae87db 0x125a25ac19d0c92 0x2fc1e144f5863e)))))) (q (q (q (q (q (w 0x121c24284928787 0x151421a82cc890b 0xe4417c82e90992 0xf0e1e182a7071e) (w 0x10d4243c08105a1 0x196e15382ce8927 0x15da31ac6350975 0xb3621a82cd054e)) (q (w 0x124c256820b0c69 0x151416683af02de 0x1bfc17484c9099a 0x13d2166c489033a) (w 0x122416680e10a8a 0xe4c25483090992 0xba421a838f0722 0x102c203830b05f2))) (q (q (w 0xb36324838d0786 0xf0e16683010649 0xf4c1e183ad0819 0xb3626882cd0602) (w 0x124425d81fd03c1 0x16020f0c4d5099a 0xe443248325043a 0x10d416841fd871a)) (q (w 0xf0e21a85c2875b 0x12a2249c22104ed 0x8ec1a644f5873a 0x1b5211dc3590c42) (w 0x74437a41818302 0x1aa40dd860702da 0x1606003809d0206 0x5b22e1c09d0ca5)))) (q (q (q (w 0x181e09b80cb0cce 0xd8a31ac0cb0e01 0x2405046538cee 0x112c2234667800a) (w 0x195e06186568897 0x12a236ac5f709d9 0x1b9c2c646f58732 0xdf4139458d81a2)) (q (w 0x1e06063831886fb 0x2a3c1c71d099d 0x24404b85a70bc2 0xa86150810c8f0b) (w 0xe741c987830995 0x1b9c339852c8f0f 0x72c244807f0996 0x1c6c23e4673892e))) (q (q (w 0x14b40b684cf02e6 0x74407884990726 0x19cc17784d3039a 0x1b9c24b80590976) (w 0x72c24485090ab2 0xa9c37446738996 0x1b360c386cc8dd3 0x1bda38dc39d0d25)) (q (w 0xbbc16844998932 0xe7c2ac478980fe 0x61c0f785fc8f17 0x1e36064823c83df) (w 0x4dc3c581ef0369 0x14242ac80fb0c02 0x142a3c7c0590976 0x46c2ad82e905de))))) (q (q (q (q (w 0x44045816d0912 0x1c6c26480fb0886 0x1564284878b098e 0xfc3c3450b80f6) (w 0x5b40ba855b88fa 0x142c00580cb0d92 0x132407d84970d9a 0x1e2c26380590976)) (q (w 0x6ec2ac85090f1e 0x142e284855901f6 0x142a38dc28d04ed 0x1d22285c5590732) (w 0xfc146827504a6 0x131c24b817508fa 0x12ec1c984cf073e 0xc6a0bac55900b2))) (q (q (w 0x132c1938443087e 0x5d40b6802f073a 0x2c36884cd026e 0x13440da81790e46) (w 0x27402c84bb0c02 0x142c2ac80fb0376 0x1b240b641758a12 0x1c0432a81b3023a)) (q (w 0x142406586f703f2 0x12ec09b800502ea 0x12ea18dc55900b2 0x5b2285c0590196) (w 0x134c36483930d82 0xc9c1db83cd079e 0x135408e8399099a 0x142c38082010caa)))) (q (q (q (w 0x132c0028443087e 0xc6c0db81790cea 0x14242ac813709a2 0xc6e02c84bb02ea) (w 0xc6c193c1890a71 0x156402c84bb026e 0x1cdc195431b8a12 0x414328806b0862)) (q (w 0xede30a86010016 0x16425d872309e1 0x142e0dd850889e3 0x142c08185610015) (w 0x156402c84bb0636 0x5cc2ad450b8a12 0x125c10681ef02da 0x40c00883990992))) (q (q (w 0x1424138878d0016 0x6d402c84bb0ab2 0x13c43c6800b0206 0x12ec18d850b076e) (w 0x5d4284855900b2 0x1a620bac6e70a5a 0x6f4081800b0da6 0x14242ac80590976)) (q (w 0x11f43c3855883df 0xe402b8049098e 0x5d40d685590ce6 0x12ec28481870016) (w 0x15640f7839d00b2 0x10141a884a28093 0x6fc2ac84430872 0x135202bc4d302ea))))))) (q (q (q (q (q (q (w 0x1a740f4842b079e 0x57c0ee83510d4a 0x12426481bf09a6 0xe742658393099e) (w 0x15640ba81cb02fe 0x14240f7818909a2 0xa218dc0590976 0x3c40b9847d088a)) (q (w 0x14b40e88581099e 0x1b9c24b831b0726 0x5fc0d681870016 0x14240ba81ef0312) (w 0x132402c84bb0ab2 0xbe402b40298092 0x1324014801505d2 0x2c1ce84cb0092))) (q (q (w 0x16425d81ef030e 0xc62014c5090ab2 0xa4015c02f0056 0x6b408e816c8093) (w 0x126438081f90caa 0x1a9400285090196 0xa409b869b0092 0x16425d81750ab2)) (q (w 0xb2c0f386728053 0x142401481b10396 0x1262ac839d02ea 0x1ccc04e872f0015) (w 0x6bc0d880590976 0x15640ba85090052 0x13243c6804880af 0x16425d802900ae)))) (q (q (q (w 0x1643c684ba8053 0x15e187826e8093 0xb4a0bac39f0a85 0xb2c221839d0a8a) (w 0xc5c153807b0a86 0x5d6014817501a6 0x25c2d380490eb5 0x16425d81750052)) (q (w 0x1243a4800a8363 0x16425d8175012e 0xeac19241cb8052 0x167412782c3084e) (w 0x98412e874d0bfe 0xb2c07080dd0412 0x7dc3c280490016 0x169c0fc817f04b2))) (q (q (w 0x16425d8175012e 0x72e0e580eb0052 0x37410487470e99 0x133c33584c683cf) (w 0x1e14266838f01c2 0x4740b684a909aa 0x72c0d982010e02 0x169c0d881f703f2)) (q (w 0x25c00580590976 0x7be024802902ea 0x151407086ff04f1 0x12a416584c703de) (w 0x804380811d02da 0x53c01b82530366 0x7dc0fc81cb041a 0x16425d85a70362))))) (q (q (q (q (w 0xa40ba80970016 0x25c005875d0092 0x16425d81750092 0xd43a440378052) (w 0x25c024800b006e 0xa402c84bb02ea 0x1261e686e8806f 0x3fc344814501e1)) (q (w 0x47611b82590c5a 0x9c40bac3950bf9 0x3fc30d80510d92 0xb2c36b857301e2) (w 0xa406380d9023a 0x6c602c84bb006e 0x14003805502e9 0x61c3ad4175818e))) (q (q (w 0x72e39f814503f2 0xb2c08e81b102ea 0x16425d80c701b2 0x72a08ec029006e) (w 0xe343c14175818e 0x11c02885fd08fa 0x5d4002800700aa 0xdc06c80390596)) (q (w 0xa402c84bb018e 0x1612023c11d0996 0x94c13c41758b3a 0x36401c87810363) (w 0xdc02c84bb018e 0x15402885450052 0xdc06c82cb000e 0xa402c84bb018e)))) (q (q (q (w 0x7440db4055823a 0x9b429f80768397 0xad4034859b06e2 0x37410487810b0a) (w 0x7e434480f10396 0x15439f875b030e 0x31c01b80d9008e 0x11e01480590976)) (q (w 0x8dc12c81650541 0x36408e80470312 0xdc02c84bb018e 0x5a42a140478052) (w 0x12ec06380d9008e 0x156014803700b2 0x28c02a8075062d 0x31c01b804701b2))) (q (q (w 0xde02c84bb0052 0x11e01480590d2d 0x145c13886b10e21 0x3440a687230e7a) (w 0x132402380e1009a 0x16425d8029006e 0x15624580a6809b 0x36418b80750145)) (q (w 0x1adc0fc80550cd2 0x1324023804d0a86 0x16425d8029006e 0xde1d886428053) (w 0xe441c78545063d 0xbe4264830b0912 0x10d43bb82e90aa2 0x13633e82be808f)))))) (q (q (q (q (q (w 0x1bfc02ac3930951 0x1ddc023849701c2 0xb340d88036808f 0x15140238777098e) (w 0x1ddc1c7855105f2 0xec417c83090c62 0x7f42a88777059a 0xc9201bc5510eee)) (q (w 0xe3c2b186490846 0xe6c31940478722 0x1bb41c8844d006e 0x1132034c2f900b3) (w 0x1a603480778722 0xc5420886290b9d 0x476183844c8147 0x11320a6c0590722))) (q (q (w 0x16412b83910612 0x81c0cc83c482d3 0xe2407387810cfe 0xf443778685019e) (w 0xc642fa821f04fe 0x1a4226830b0602 0x5a401b814d00b2 0x1d0c18940598722)) (q (w 0x132403f82cf054e 0x1dc17c84970912 0xc9417480e101ca 0x162034c059086a) (w 0x173202cc0690536 0xf341da40698586 0x53601c827480ef 0x12b20b4c6ff04e9)))) (q (q (q (w 0x1a2040c4890102 0x17fa034c21d00b2 0x17ec1c68059034a 0x17fa0d8c069006e) (w 0x6c417c806900b2 0x65c2fc863a8397 0x52c2d680f10226 0x8142c280e6832f)) (q (w 0xeb20f7c0370bf2 0x7bc10380dd090a 0x12d4185814b032e 0xe4c175840b080e) (w 0xe3c1c28599085a 0x6c417c81cb006e 0x8942ea82e900d2 0x101c25a814b0b32))) (q (q (w 0x10b403481b105d6 0x65e01b81cb070a 0x65c0e5c059098d 0x132c0d882f90992) (w 0x81a0cbc38d071e 0x122c0f581b1819e 0x1664034830f0cda 0x3ac1958037085a)) (q (w 0xec4166833106ca 0xf0a034c24b032e 0x125c0dd84ad0106 0xbec06f80ad0992) (w 0xd9408f811700d2 0x16426382e90662 0x92c0cb83b1059a 0x2b61c784ca80d3))))) (q (q (q (q (w 0x1654256406980d2 0x5dc02c86ff0996 0x1664216814b01e2 0x10e41c984a9006e) (w 0x1a41c783af02de 0x145425d41178646 0xe3c26681170416 0x16437f811902de)) (q (w 0x10b40a580f102ee 0xebc01b81970b32 0xc8c03483930952 0x38434840698872) (w 0x15141d641178dfe 0x10f40f2411980b2 0x6f411b82070856 0x12ea08fc059006e))) (q (q (w 0x3cc07e816b0aea 0xdc2ed80f1023e 0x20421c84a9099a 0x125c06e811900f6) (w 0xe3c05f8545063e 0x10d42548489022e 0xc0c1c3805905d2 0x1a41c281a50992)) (q (w 0x65c1d882cd006e 0x1a0a034c38d0726 0x196c2bb4117839a 0x12a409587248233) (w 0xd34001839d01e6 0x89c111854508ce 0x10e406883ed0442 0xc2c24482e900b2)))) (q (q (q (w 0x101c1b3832f04ce 0xc0410f8751084e 0xaa41558037023a 0x113417c84c909a2) (w 0x78c256400380d2 0x3542c286b90976 0x109c20584d101a6 0x10b418b80b303f6)) (q (w 0xc0410f82f90ea2 0xdc034811d089a 0x1fc00182ce8167 0xba421a80b3092e) (w 0xbe418584890992 0xb3a001c069089a 0x1324174843500fe 0x113417c830b0912))) (q (q (w 0x1d6402640b380d2 0x125c07085710a8a 0xc4415f80070166 0x10d42fa8003054e) (w 0xbe426482e900b2 0xe034844d0602 0x153c207833b0655 0x31c39681990336)) (q (w 0x9b418c80cf07a2 0xc0410f86ef04fe 0xdc034811d089a 0x125c03f81188167) (w 0x10d4001827f0166 0x122417c84c905d2 0x1134180821f0616 0xd9c01b8069023a)))))))) (q (q (q (q (q (q (q (w 0xe0413f85f68007 0x87c0e58003099a 0x113408e82f90602 0x9d2001c03700d2) (w 0xa2419f847d007e 0xfe001832504a6 0xfc1ed80a30b89 0xdc18c844d0006)) (q (w 0xa7c1ca85d080d3 0xc9422680370546 0x9bc2e840a38006 0x155413f83830492) (w 0x15140518131057e 0x10d4153807305a6 0xc9401b844d00b2 0x19ea039c4c90006))) (q (q (w 0xf6c098842b01ca 0x1640398313007e 0xc01b8325089a 0xe54319407380d2) (w 0xcc135803f04ca 0xdc192844d00b2 0x3c2059c0690006 0xafc1e8861d0c52)) (q (w 0x151405186210262 0xc4c33182a705a6 0x16421a80730166 0xc01b8325089a) (w 0xfc2fa40738992 0x3940e9813108b2 0x1fc0418489095a 0x113402c84c900e6)))) (q (q (q (w 0xfe0018037064a 0x23c04e852501cd 0x10ac0bd863e80e7 0x10cc29a80cf0976) (w 0xdc18982a7086a 0xee40bd84ba8147 0x2c1e6821f0eaa 0x2ac04684110d7e)) (q (w 0x1cc25680a301ce 0x11f428f822105ca 0xa9c15784d1067e 0x10cc189866307be) (w 0xa24068844d086a 0xfc0348003064a 0xcc18885c880e7 0xc034803f00e6))) (q (q (w 0xe542a2837c8067 0x34c188826505be 0xa941208253018a 0xcc24b80e104d6) (w 0xfe001832500b2 0x9940eb80350d49 0xe6425083dd0136 0xae435f840d05ca)) (q (w 0x9ac01b800300b2 0x132034c2410492 0x37c1448069029a 0x9242aa82530262) (w 0x125c070826b054a 0xc19280590066 0xdc01f8317089a 0xfc0b484a8807f))))) (q (q (q (q (w 0xc94144805904a6 0xcc24b800301c2 0xa2424982e4807f 0xfc18c80d3064a) (w 0x38402c84a90dfe 0x13601984970006 0x11343b2861d0e59 0x1332034c003006e)) (q (w 0xe64265810f00ee 0x17d42f6804d0a36 0x34c005806909a2 0x198c3c082a7018a) (w 0x4c401f83130632 0xc9406e80df01c2 0xc02c84350866 0xce0198497089a))) (q (q (w 0x10aa01fc0410de9 0x1732026c60f0d56 0x164189832504d6 0xeac21340598006) (w 0x1641928649058a 0x72c01b80030066 0xce06187008007 0x111a01bc3f5088d)) (q (w 0x10242b540598006 0xf441ac804c80d3 0x1ce1018622809b 0x1de0018029088d) (w 0x1932051c4db088d 0x167c3b040b38336 0xaf400540c5827a 0xe9c1b5858c819f)))) (q (q (q (w 0x642069c171088e 0xf6c05b407580ea 0x10a206ac3250856 0xd5208cc1ff053a) (w 0x58a08ec3350c96 0x3bc1c680bf0342 0x9b42cd411f830a 0xc5c18c82af04ca)) (q (w 0xae415b81908257 0x53617b849a8263 0x33618980cd062d 0x17ba0b4c1ff0d55) (w 0x121a09dc6570276 0xb04156416f85de 0xb4a0b8c2d105a6 0x115418b417b8106))) (q (q (w 0x114c05041978192 0x1da0d0c64b05f2 0xb0c20841cb89b6 0x111a0ebc2ed057e) (w 0x153422341e38a96 0x4f20f7c0290006 0x7ba100c067028e 0x624276871f013a)) (q (w 0x2dc323863283df 0xc9431883088417 0x1742105c3a10416 0xd641ab80f100e6) (w 0x18ec39042238de2 0x17fa113c21d057e 0xe7c11383090c66 0x6240f782230416)))))) (q (q (q (q (q (w 0x2740d9817f030e 0xc920f7c71f0032 0xc24319821f0d7e 0x1b54223420b8bee) (w 0x82c26d80290006 0x1c7c04e81ef072a 0x9d2111c1af0312 0xc4c12984c70d22)) (q (w 0xa240c381d70952 0xe541cb820b064a 0x25c04e81ef0732 0x88c184818902fe) (w 0x72a0f7c71f035e 0x5fc0c484ed023a 0xe3438f81af013a 0x5dc07341cb83de))) (q (q (w 0x101c0788205075e 0xe141758073085a 0x72c2a9830904fa 0x1c7c04b808b03de) (w 0x18d20bbc1af02fe 0xbe426d41cb81d6 0x1ce422341ef8ee6 0x7bc01480030417)) (q (w 0x5fc0c481cb01e2 0x72e1c6838f02ee 0x7be17983050141 0x61c0bb80050341) (w 0x5fc0d781890396 0x168c23280a28343 0x13b41ad80290006 0x68420882ed071a)))) (q (q (q (w 0x5fc0e5811d0db6 0xc5a051c1af0312 0x26c0c381d70186 0x6bc0bf81770146) (w 0x5d4207411d8312 0x26c08e803306ba 0x6bc0c381890146 0x75c2c240a382ee)) (q (w 0x61c1ff823b0066 0x140d981af02fe 0x30c2f0832f0146 0x62404d875d0e92) (w 0x52c0f3411d82ee 0x1d7412e811d0c0e 0x178439f86c90e92 0x61c0c4809b0186))) (q (q (w 0x28c0bb800502fe 0xae01581768187 0x46c20a875503dd 0xac303814b01e2) (w 0x5fc0c380cb0caa 0x6bc0618177000a 0x1bc41d0402b8952 0x10ac21684070702)) (q (w 0x46e00281ef09ce 0xe2407886210741 0x28c015815302fe 0x474346845e823b) (w 0x30c01581530236 0x61c0d981770146 0x157c078411d8312 0x10b408e860d0702))))) (q (q (q (q (w 0x46c20883db082a 0x30c015815302fe 0x61c0d981770146 0xe8208dc1af0312) (w 0x28c015815306b2 0x46c0bf81af0db6 0x4cc22f411b8312 0x5dc0bf811b01e2)) (q (w 0xbb208dc177038e 0x7bc31084110e02 0x1d542f183170742 0x46c0f5817f000a) (w 0x28c061802b02a6 0x6240c381af02ee 0x28e18087048057 0xac00280cb0e29))) (q (q (w 0x111a015c18702ee 0x106c27440c3866e 0x45406d411b897e 0x74c185841481b7) (w 0x4ce16c8242823b 0x6ea0bac1490859 0x6411b41778056 0x4c275401b8036)) (q (w 0x1b340a281608343 0x9640a280da8367 0x5860b0800a838f 0xc26981db0911) (w 0x6cc1ba84308397 0x75e00486cd00de 0x6dc0de81c70c59 0xd1c0b541c78312)))) (q (q (q (w 0x6f40e386c302aa 0x5ae0c4800703ae 0xa4c27e85c1099d 0xde41d082870512) (w 0x7b410181510622 0x12a42188471038e 0x3c408381a10036 0x6dc08a83c5033e)) (q (w 0x1d020ebc189037a 0x76e21884710622 0xe840d0801b0312 0x41c07881d70c4a) (w 0x67c0de8115038e 0x75e0c481b7078a 0x2a0f3c72b0015 0x79c06581ef82d6))) (q (q (w 0x124224422382d6 0xcac0ed85b68093 0x62426383970736 0x6e0d0801b000a) (w 0x88c00d81530a59 0xc2406a85fe8037 0x1a61af806881ab 0x1a7a0edc43b0985)) (q (w 0x274116422381de 0x11dc21e81f8844f 0xc5c18c8755006a 0x5dc0da40358196) (w 0x6d6157831682ef 0x31c029809701b1 0x8ee389842c845b 0x90607e81d102ed))))))) (q (q (q (q (q (w 0x582124c41d0999 0x6cc09e40318062 0xcac00581050d9a 0x41639c86510862) (w 0xc40f686010d4e 0xc9c39c81b70c2a 0x185430081b7020a 0x12426941058e72)) (q (w 0x122426481d10396 0x80c24b81bf01e2 0x106439c843b09aa 0x22c04b8105099a) (w 0x1a6c36686cb013a 0x41439c829704b2 0x3c40e881668093 0x13520b0c005027a))) (q (q (w 0x6ce26681678832 0x3bc2ec81550279 0x15a0e5c739000a 0xe4c216838b0432) (w 0x1409e815508e2 0x7b40d9808b0e72 0x4142808049013a 0x1c4c0f840578116)) (q (w 0x6cc0e580570482 0x15e024873903da 0xe7c18c86ad04c9 0x5840aa84710a9e) (w 0x18b42b98579028a 0x1404e808b00ae 0x15e02481050e72 0x1ce402b813703dd)))) (q (q (q (w 0x16e4333409d8092 0x1240f6809d0af2 0x27639c80570062 0x7b404e809103cd) (w 0x66c0a280f1039e 0x1ce402480570062 0x7f40eb4031820a 0xcac1e286a10816)) (q (w 0x3240058103020e 0x71c11b81050196 0xa5a024c7390062 0x17cc07882030476) (w 0x71c06580c909be 0x1ce40188237022a 0x1332018c049020a 0xc4024c4bb0842))) (q (q (w 0xadc1a4832a8063 0xba416740578cda 0x41610285e8813b 0x1ad208ac393023d) (w 0x1c282411f843a 0x5862ab874c828b 0x55a0e5c3f902f5 0x8540ad4157842a)) (q (w 0x75e10981a8839f 0x4ea034c35700d1 0xc37e413b8012 0x7b6014867883cf) (w 0x172a099c0190265 0xbe40a641ef839a 0x79e01481e6829b 0x72a0f8c4b90965))))) (q (q (q (q (w 0x21c35141fd844a 0x13bc20c84f8810f 0x48c10c83608427 0x1e041cf815d04ca) (w 0x80c078839d0726 0x159401881d9026e 0x5c0d981f503f2 0x153a00bc0d9001e)) (q (w 0x80c39c801706ea 0x7e409b81b303ea 0x36401882cb014a 0xc5a00bc0d9047a) (w 0x5c02980a5819e 0x31c0fc81370e72 0x7e410180c4802f 0xc400b80c70882))) (q (q (w 0x179200bc2cb0366 0x31c0fc81b30d4e 0x4dc04380a4818b 0x1ce406381f9018a) (w 0x10aa00bc049002e 0x1ce41e8831502d2 0xba426980490366 0x12942de84b6810f)) (q (w 0x21c15380170062 0x3162de84ac814b 0x33e39c86ef0365 0x5a40ea848506d9) (w 0xcac02686dd019e 0xa9c04380a50a9e 0xb2c0d980310e72 0x134a026c049002e)))) (q (q (q (w 0x6cc02680878a46 0x17400e404d8e72 0xc3c0728745004e 0x9ac0808345064a) (w 0x86418980f10016 0x1cc1ce80cb0192 0x76195831703ca 0x72013c76d0805)) (q (w 0x5c024827107b2 0xb2c1e381b307ae 0x1ce41e5804d07f6 0x75c08880f8803b) (w 0x3c400681fd01a6 0x1664267800b08fa 0x192401a80e50512 0x116c039832504de))) (q (w 0xba417782170912 0x99c266808307f6 0x10fc21982cf043e 0x1240d980830876) (w 0xacc15e82a7009a 0xc42568739003a 0x1b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,129),(6,579416391244133580940350259231),(10,118761685377159),(11,1053940180010885207),(13,133603213631566),(14,8634022080282607935567),(19,614073271218727807665795137624),(20,63),(21,1121499123834839191),(24,128655142830203),(25,9334894775043940933771),(26,9335169525961721340043),(27,576527829425643582),(29,2951834862553510510599),(31,129197918003215),(34,113809252556943),(35,1121528812863676616),(36,15704998011),(37,9187564044322335940742),(38,1053940177594941527),(39,7932924206644854997131),(40,87420973473870),(42,1974318),(43,8966171580345093513366),(44,8188248126),(47,963870386419859607),(48,968383331963191431),(50,68727597850686),(52,75264672225056010184048814),(54,73450582442805770187129014),(57,139101979762861),(58,1089987120515678387),(59,999542),(60,8006463455270622101560),(64,100065759387671),(66,7932924208295196278922),(67,1139544310481830008),(68,972895731106177177),(78,977345996164579350),(79,65289927304997658451706002),(81,139104932765880),(83,8929066404873044705419),(86,1974374),(87,977399329055998120),(88,1135011021960085660),(89,136904768463029),(90,36876185371726380062203933),(91,14228791503),(92,16308740243),(95,1974499),(97,9298212957725590995006),(98,819703516532195359),(102,945858186933665938),(105,2596440617272787531677230591893521),(106,626472924439951521415282917564),(109,842274846687944858),(116,218256548134952),(130,139100771729565),(132,616564265785070719723181252782),(133,129207180648602),(134,8486326530506415587462),(135,9187577558973267247304),(138,133606837543093),(139,75264155491030968220926090),(140,1139540460647653546),(141,1135033562417815654),(142,136904768413849),(143,1139544312495554773),(144,9298280542513307254996),(149,626472622208496618307341992074),(152,968389930576674995),(153,126458401448087),(157,73148682898672905106964619),(161,1053939631262097546),(162,8486470650642897944723),(166,139103993274583),(170,1859759),(171,216198623455862798),(175,9150688575523980214422),(176,15705194635),(177,8633923006042299809964),(179,16912441451),(181,133603213631635),(183,4464643538427195088921),(184,102158585702495751690698770),(186,139100838797483),(187,1121499123901980838),(189,4353823459647710224415),(190,34456525915544702910005266),(192,968375087236817043),(198,1094477525801844870),(201,5313225305311360442416),(203,128655411232915),(204,16980025523),(206,16174973137),(208,1094477526070321287),(210,14564384972),(216,851282596235411611),(217,16913350779),(218,14430150810),(225,1842038771873669164),(227,1094477526070411414),(228,4464503913093844484121),(229,391858252256043039),(231,211692274780987406),(235,4353683833213707083798),(237,37178269378793632556113945),(240,9298212957727469486127),(241,1089941486755831870),(242,128656954998988),(243,16644489338),(246,1080943080708104230),(247,76473745650164369345388712),(248,1135035761172635702),(254,3800421137437027655711),(256,4746598883509989897574609851596936),(261,1089999761275011134),(262,842273747646120104),(263,396364600662482975),(264,463901001410535438),(265,1135043461243691128),(273,9335142475223409205418),(275,968391031766048903),(278,842273747377578119),(279,1040449725651321031),(281,1040450275608486038),(282,599232499111764944048062873734),(283,1094477526070509718),(288,1121499123834757255),(289,1035947225669755014),(290,8597218685024632193230),(291,133605092892873),(292,15704481907),(294,9150620958850560950320),(295,1080981022718935184),(300,1094477526070542490),(313,43985767317574),(315,43985767284750),(317,1139547061408858329),(319,139104933011692),(320,6494042137350181625991),(321,1121530462131003561),(322,130306692276427),(328,9335147007963584667855),(331,1094478076094898346),(344,1139544310817661106),(356,133605160050838),(359,531473140380483606),(360,531473140380385302),(361,531472590289027094),(362,15772262554),(373,139104597450957),(377,136903762043084),(378,968386083359498375),(383,1695790),(388,16711885004),(390,9298280542513911234761),(394,136905573990569),(398,463918595744325646),(400,4722915986900672438303),(404,9335147005214604058805),(411,138554170097787),(412,3800470679781707800623),(414,75264635376620353927921863),(415,14228791441),(417,9187518998982964994201),(421,118211594494102),(446,118752558006342),(449,9335174031210683621558),(477,8966176092193541439688),(484,1139544311555858619),(490,1121529913046163637),(495,16309215434),(497,9298262528113656627335),(499,136355683680375),(521,6973675491067398676618),(535,9335169523761154588851),(539,76473745654669070766309552),(542,136355885244595),(544,103366643826847),(547,70376932425790),(549,563017031550378046),(551,213310893555784),(552,3187015),(555,13892796555),(556,1139547611231617208),(560,13758619787),(561,102815008735374),(564,9150548947442387714207),(566,3187019),(567,3187027),(568,133605831123122),(570,391843957598208031),(571,1139544862251368652),(572,9335115453075754942620),(575,927828394320977935),(576,1053921486031511568),(578,963870386419859479),(581,16309215386),(586,7600896314764337471503),(590,1117019162029252638),(591,1135035759562022942),(599,126458199982199),(600,126456051982451),(608,1080992565912625264),(610,69521167673662056447795350),(621,133056343752823),(622,136355683942519),(623,8634098644228005576842),(624,1135024762096869462),(626,136355684073591),(633,1135039055748030576),(634,1892398),(635,118209782145162),(637,133605160050886),(638,131951059410991),(639,544997684231815238),(640,136351858401432),(641,8966135536155247419546),(643,133605160050823),(646,136354878636151),(647,136353804632183),(648,136354878374007),(649,85770296074299),(651,968374535870169230),(652,1135043461982617785),(653,118211527385238),(654,544997684231585830),(655,360331405596811281),(656,837771247731761298),(657,1139547611231568050),(659,968376735967207562),(660,102261762416683),(661,13893214362),(663,1094503914618151051),(664,1139544858627047580),(665,118761685926023),(666,13557522589),(667,10671579270),(669,14362787959),(670,1121496924475826326),(672,842269348257251467),(674,126458200178759),(675,16644980855),(676,16644489335),(679,1139547611231699122),(681,1139547611097399480),(686,216198623187427345),(689,8486475169637500305608),(690,1139513522210095258),(691,9187577558973267239112),(692,16711868624),(694,118211661627592),(695,118208171532426),(699,15906521293),(700,8633918497494601515146),(701,9298276039463032791218),(702,1090000867967975594),(703,100615985488010),(705,15772303565),(706,14094393503),(707,85222285721734),(708,1080992019110232231),(709,139104597450987),(710,508932599234945041),(711,623997044361407791257462661287),(712,118211057508499),(713,1080992568866095151),(715,14429937811),(716,16980476085),(717,1139547061408858324),(718,1103514963975757970),(719,1053937981860438159),(720,102816283967647),(721,16175005903),(722,1040450275608510671),(723,102815008776326),(724,4353683833214512390166),(725,1925198),(727,113813077770374),(728,136349642858551),(729,8486470663288824971407),(730,8486470663288824971398),(733,136905506873549),(734,396364601467789343),(735,1040449725516931207),(737,972895730905047175),(739,139104597008541),(743,103916265373864),(744,9335174029561348849864),(745,1139547610761756872),(747,1139544311555875029),(748,1139544311555596466),(750,130305953980587),(751,139100771664029),(753,15772115083),(755,9335146992017578877082),(757,1135043461982617789),(760,8929066404872709161106),(762,133055269994698),(766,73148646126795141430788234),(769,1040450275608092807),(770,972895730502393991),(772,1040450275608289415),(773,13960315033),(774,139103993028781),(775,139104932552885),(776,1139539913509281979),(777,8929070911221921120426),(779,1139543762403958971),(780,7932924197298804809872),(781,842273746773524627),(783,1121523865061089449),(787,133605830877331),(788,16980541613),(789,1139547611231625431),(790,1094478076094898330),(791,6899911046515666509959),(793,9335174029561080512725),(795,9335169527061300281544),(796,1121529913046376658),(798,1040450275608486035),(800,626472622208523650349258932396),(802,1139547609419415733),(804,16175005908),(807,116008611299462),(809,8855486620552029077654),(811,1058448728715944075),(812,102816485294234),(813,950324398467506198),(814,977393279929909392),(815,508950193300037649),(816,76170813065839330475040839),(818,103366643761299),(821,72540862402183061842812975),(822,133605831139506),(823,133605831139509),(824,8966135551548611543186),(827,128107534688406),(829,9187577545776375971992),(830,116009148244110),(832,963870386017198219),(834,139104597401805),(835,711647911263723535),(837,4722875446807444717585),(839,134156727894231),(840,113260301246479),(841,126458199138375),(842,103366643761311),(850,833262149740863630),(852,968374537145409671),(855,134704335896755),(856,101167351849095),(857,75264598406562216347639958),(859,968376735967305887),(861,4353895520541424107599),(862,9298194954321929101383),(865,133605830647955),(866,1466515),(867,136904768585912),(871,4722875446807444709393),(876,968375087236694151),(878,1139547611231748280),(879,128655343706227),(880,355825057190371342),(881,3800421135787424604191),(882,299617156619161784526542594073),(885,70376932425787),(886,14497251535),(887,139104933011644),(889,1135039063197180016),(890,1925166),(892,9298001285247925452954),(893,977328953398583327),(895,113259361722383),(897,1135039059975954544),(899,12483256435),(900,133605092483211),(901,1053944577990287390),(902,1053944579600900150),(903,1139547609419407541),(907,1135020364050055227),(908,4612194984014454841361),(909,508950193299922958),(910,4169428079254035374094),(911,842273747645841542),(913,968376736571383955),(915,15771885707),(916,13892837515),(919,102816284008587),(920,1094477526070583435),(922,842273747041992851),(924,16242262139),(925,927843786075037774),(933,118211661652119),(935,954878030572126360),(937,111610229284998),(938,13758849163),(939,119311441715403),(941,84672194404486),(942,13893066891),(943,133606367994062),(945,8966158070098450612428),(946,9335174031209408151704),(947,972895731106586825),(948,932332544376094855),(949,968387730009702535),(950,136351656902713),(951,9297807599670978142223),(952,576527829425438775),(953,1121528812863414441),(954,16644882551),(956,8965964399368870363290),(957,8966158069546815512711),(958,8486430115495793786927),(959,842269349062525062),(960,13557522591),(964,4464643538427194892313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a02ec0310959 0x29602e801d054e 0x1a4c1a680f303ad 0x88404182cb069e) (w 0xf341de80a50802 0x1ce421d843308ee 0x86400e804d0366 0xacc324805d001a)) (q (w 0x16f41748739003a 0x125c00e82a700ba 0x34c254400d802e 0x19241ce8289099e) (w 0x132c2de82e9064a 0x1334072847d03fa 0x343b68497095a 0x10cc00e82a70566))) (q (q (w 0xc439c843b087e 0x3602683fb002e 0x762d182910649 0xa9c18982570cb9) (w 0x1ce4082801d0df6 0x12b402480170366 0x17600684c70062 0x39400e876d00f1)) (q (w 0x10cc15383c7079a 0xfec0d987390876 0x342638031009a 0xc4062404d80ba) (w 0xba400e404d809a 0x6cc39c84c7009a 0x3600b8497001a 0x161a00bc2390015)))) (q (q (q (w 0x1d8c18b831304ba 0x19b428382e10656 0x13240d982b1056e 0x5a00ec739001a) (w 0x1c2424582e70182 0x2340134017856e 0x165c1a2800b05ce 0xcac21d843302c2)) (q (w 0xf3400e82e90cda 0x3426482b7078e 0x12401883fb0e72 0x6cc15b8086803b) (w 0x7439c800d0992 0xb400a800a803b 0x9ec1428318804f 0x13628684468063))) (q (q (w 0x1c7202ec76f094d 0xd0420a40798082 0x2361e9833c810f 0x29627e847f02ad) (w 0x75a060c043039d 0x33e07b80c580fa 0x12fa07cc2c707c9 0x9fa080c4ab07ee)) (q (w 0x1342088c6ef02a2 0x2a091c4bb083e 0xfc19b415d8c0a 0xd8c1948382807f) (w 0x11620b4c0ed0166 0xbf427d41d58496 0x8841ca86610992 0x12f20ebc3370246))))) (q (q (q (q (w 0x13ec26441d98e2e 0x46a0fac2210cc2 0x160c153843b0d76 0xe5c0ec82e90612) (w 0x46e19b8395066e 0x7f623d841b0905 0x13241ef825b05e5 0x46e19b81230236)) (q (w 0x98c1708587062d 0x8561ef82b70a66 0xdf210bc373066d 0x97c0ec82530236) (w 0x75e10f81d7066e 0x96c09182170c72 0x75a10bc33704be 0x96c09182170566))) (q (q (w 0x1c6a0ebc33704be 0x1c0c0fe81d9007e 0xacc324833f016e 0x48c08d83250626) (w 0xe5c0fa403f83ae 0xcdc08d803f072a 0x6c418c403f8246 0x92c1ae85d104da)) (q (w 0xc54377827f0dba 0x44400e819901e2 0x46e091803f07a2 0x74429080b9040d) (w 0x740cc80f10236 0xfc09186ef0222 0xf4418483148237 0xfc13f811b0702)))) (q (q (q (w 0x7540b441b18246 0x6c4078819b0166 0x9fc377811b06fe 0xfe091803f0222) (w 0x46e001824d099d 0x133c23e84c7051a 0x5a61e883148247 0x5720cdc7890911)) (q (w 0x32c06a85d10612 0x1834314807307b6 0x5240fb8665070e 0x13206ac203085a) (w 0xa4005839b044e 0x1cc001803503ca 0x19941c3860d0e72 0x10b40a481f3087a))) (q (q (w 0x18a406a83e10406 0x5d414b407381de 0x133a039c20300e6 0x51c14b40d58cd6) (w 0xec41864147829e 0x1ce40c2801c8293 0x11640b485ce829f 0x534192415d8dde)) (q (w 0x4d406d416989aa 0x5d6017878081b7 0x1cd400981858016 0x5d428b41b18a2e) (w 0xc4324803482eb 0x80c10681d10256 0x134a01ac4d5036a 0x19601481d100ca)))))) (q (q (q (q (q (w 0x19405780150309 0x5fc1388695006a 0x186c0de81bb00a2 0x71c26885170362) (w 0x543a940358136 0x7dc0a880af0afa 0x1460bf820d026a 0x19604d80650375)) (q (w 0x6d410f851b02d1 0x1344028806505aa 0x186c0dd81bd038e 0x7e2028c5170136) (w 0x2c391818701b6 0x145c028801302ea 0x9c05786b080a3 0x61c0bf80eb0016))) (q (q (w 0xb435b85790b3e 0x9e28b8051006a 0x13f2016c11102b9 0x132a01ac29b0532) (w 0x14626483f50736 0xc01483970415 0x124223406580a2 0x2be0018029072e)) (q (w 0x2ba06dc0490dd5 0x14403282710036 0x12ec00180da80a3 0x2be0a1820080cb) (w 0x170a06dc50d00ed 0x122075c05105f2 0x44639c801d0312 0x1c242b7412b872e)))) (q (q (q (w 0x1d9c2b14017802e 0x1b410a832a826b 0xfe426482b705f2 0x14440ef83f309a2) (w 0x134400b806d8346 0x5e1fc84c907e6 0xbcc10f808d05b9 0x7e00f803a811b)) (q (w 0x1612013c5a7004d 0x51201dc0a7056e 0x54005805b0c7a 0x50e33684d0814f) (w 0x740cc86c5031d 0x1f603e848882a3 0x13420aec57b09a1 0x1ac18b41698ebe))) (q (q (w 0x5d629184d080d7 0x13420c2c2f30c89 0x11c426841b1878a 0x740c687388377) (w 0x123a0eac009000e 0x135a0ebc48d0832 0x138a0ecc4d90832 0x76411286bd0832)) (q (w 0xde001803683e7 0xc820fac0030751 0xabc18941fd8006 0x80e14d82868403) (w 0x1342026c0030099 0x60c268420b856e 0x85e1e384d08307 0xcba0c6c18d09a1))))) (q (q (q (q (w 0xf04268421d8762 0x6461d88190844b 0x1012113c3d109a1 0xc20042398006) (w 0x8f615984d08477 0x1342125c3b1057d 0xaec268424d857a 0x97e1df84d084bb)) (q (w 0xe8a131c003074d 0xc1d242658006 0x6260c484d084cf 0x151a0c5c18b09a1) (w 0xec42ce426f8762 0x9e61d8832c84eb 0x1342090c3b10241 0x47c2684237846e))) (q (q (w 0x9ee2dd84d0823f 0x134213ec3b10b35 0x18ac268427f8bae 0xa461d885f4850b) (w 0x1342149c3b10c2d 0xec431b429b8bce 0xa861e484d0853b 0x134205cc0b909a1)) (q (w 0xec411a42a38ce2 0xa9633784d0846b 0x1342154c3d509a1 0xc34542ab8d66) (w 0xac62a784d0855b 0x1342159c68f09a1 0x17642684297852e 0xade1d883e2856b)))) (q (q (q (w 0x134215dc3b10c81 0x91c26842bd8a06 0xafe24584d0848f 0x163a163c6ef09a1) (w 0xec426e42cb8762 0xb661d88612859b 0x139216fc3b109b5 0xec40af42e78762)) (q (w 0xbb600186ce82bf 0x134217bc3bb09a1 0x189c26843018e12 0xc1639884d08607) (w 0xf9a183c6c309a1 0x1dec268430d8762 0xc6e1ef84d0861f 0x134218fc77909a1))) (q (q (w 0x1d9426843218ec6 0x96612c84d08647 0x34a193c3b10bf9 0x18b426840d38006) (w 0x45608a84d08653 0x78a09dc3b10275 0x13420f1c3b10006 0xec4018401b8036)) (q (w 0x71e0e384d08063 0x1342196c3b10be1 0xc061405780ae 0x5ae0b584d08187) (w 0x88a0d0c1a109a1 0x18e426842238762 0x85610a84d0865f 0x1dc20a3c14709a1))))))) (q (q (q (q (q (q (w 0x23426840038006 0xb601684d0811b 0x134219ac52f09a1 0xec403a42c98592) (w 0xcf61f9805880eb 0xea1a0c4b100b1 0xee0638527009e 0x922027c0ed03dd)) (q (w 0x92402c41ef8732 0xc4c1618290868b 0x87c17882148523 0x91c105826b03ca) (w 0x1c410b42478636 0xbc6258807680e3 0x12ba1a3c2470649 0x9221a4c51105f2))) (q (q (w 0xc1c15f434d871a 0x144c26a42a38546 0x22617d8088869f 0x80a1aac41900b1) (w 0x6a022c06f008a 0x4a402c84bb07de 0x11f426584cd0b1a 0xe7c1cb84a9099e)) (q (w 0xa402283910736 0x11624b812b04e2 0x98416b85c30c9d 0x97c0344045808a) (w 0x1da02cc411082a 0x11402840698256 0x1461f88076808b 0x90c02681d300b1)))) (q (q (q (w 0xa41cf839b047e 0xfc4169404d8256 0xa9c03d84c9009a 0x1bc00c80a10442) (w 0x8f2022c04505b6 0x13601480b7068a 0x16614382570c15 0x641cb805f009a)) (q (w 0x1bc054850f0022 0x2ac208404d808a 0xc2c02c80b7058a 0x4400c805f009a) (w 0x46022806f0152 0xd02026c34f0975 0x92402280290736 0x4600883970416))) (q (q (w 0x12c402cc24900ed 0x402054c39b00bf 0x43c08d40ab80da 0xb1414a82890736) (w 0xe7c16184a9006a 0xc9201ac0b70532 0x13241cd84af013a 0xd4153807b0e96)) (q (w 0x16bc06b8286806b 0x1bc192839b0266 0x1be0088035012e 0x4ac01481e30479) (w 0x4404d84c8813b 0x4404e80b68023 0x63a008c03500de 0xd600e83370332))))) (q (q (q (q (w 0x3bc0e6862f02ed 0x1694008823280df 0x1bc12080f0813b 0x35e0b98280816f) (w 0x11ea080c41709a9 0xe5c39d804101c2 0x107c23182490952 0x1252020c1ef0072)) (q (w 0x107c12484a9072e 0x46e020810f83de 0x174c17282310015 0x464213815f05e6) (w 0x4041bb836f0b2e 0x466124825b0236 0x942094c201043d 0x19dc1188025034a))) (q (q (w 0xa4c094847f0a36 0xe642548041072e 0x40408d81190492 0x46c08c85910016) (w 0x2c15c806a804b 0xddc18c4041804a 0x466157833e80d7 0x4040a682dd064a)) (q (w 0x2641cc84a908fe 0x940208019072e 0x1c9c08740198492 0x642f180190492) (w 0x160c0d240198492 0x1da012c20b042a 0x177413e40418a22 0xde0148036821f)))) (q (q (q (w 0x2a08dc03f00ed 0xa41aa41298606 0x57e01481a68267 0x7720b9c34b05ed) (w 0x1b920c7c2b1056a 0xa40ac41998052 0x56e014815a82b3 0x6aa0d3c0290351)) (q (w 0xa40e441a98052 0x34e01480d28357 0x30a0e4c0290895 0xa400140c38052) (w 0xa6014833c8007 0x2aa0f1c0bd04b1 0xfac0b740ab8346 0x6661f4819882df))) (q (q (w 0x782052c0d10149 0x5e435781830a62 0x141cd8397021a 0x2ec02282710036) (w 0x1161cf84a90e52 0x125c25d80b50921 0x2ec06640b5899a 0x1ca4138801b0012)) (q (w 0x1da022c457008a 0x4411a40bb84de 0x43616f80768023 0xc4a0f0c2e700ed) (w 0x24002839b0022 0xe7c3ae804504c2 0x11602884c88023 0x1da028c1cb03e1)))))) (q (q (q (q (q (w 0x32c0088009006a 0x12ba01ac39708ae 0xd40e5c4b10546 0x115c06583970656) (w 0x1da008c39b0022 0x8942df403587de 0xccc0ac42018656 0xfac03b41f583ea)) (q (w 0x92a10ac4d30407 0x14a42664225849e 0x8ce04181a88463 0x1da11ac4af00ed) (w 0x65410b423f861a 0x54403b4195833e 0x67e00e807682a3 0x1c210bc10100ed))) (q (q (w 0x2ac03b407184ba 0x5b60b684a88483 0x90e15c809305c1 0xbcc046821b0641) (w 0x86e1248028811b 0x1da097c12f0951 0x8f4197424b859a 0x93e0b0800a847b)) (q (w 0x94610580b98172 0x2ea101c2030991 0x96e1ca82578492 0x25402b85010371) (w 0xbec0668413040e 0xc941288599085a 0x7942df81610aee 0x2561058247057e)))) (q (q (q (w 0x1c402b85190371 0x2e406684f70316 0x16fc0b482bf02c2 0x12410180950416) (w 0xe54068825b09a6 0x1240f340718736 0xc6a024c071072a 0x162038c09d0eae)) (q (w 0x1c1c0f04095871a 0x9b423b409d8092 0x95400081708173 0x9a4227846d08de) (w 0x1da066c6e1063a 0x3940cd40d18eea 0x13242a2865f08fa 0x13220b8c4c7004a))) (q (q (w 0x82c0b94037806e 0x134c04e817082e7 0xe3426780490eea 0x1243ba8065072e) (w 0x2760e681808093 0x4220b8c03f0069 0xbf40a4410985fa 0x6060e580768293)) (q (w 0x66e03b83950e19 0x236105827b0119 0xb8417282af045d 0x60619581808373) (w 0x72e03b838f0961 0x12a207dc0fb0951 0x40c25441398272 0x14e02984a88207))))) (q (q (q (q (w 0x4f202dc15300b5 0x4dc254413d82a6 0x5960b284a8826f 0x12a20aac1550951) (w 0x1aa425441e78d4a 0x12e0a9804a840f 0x12a20a2c1530289 0xc7c254422f8a82)) (q (w 0x9460a98578848f 0x58a042c0850951 0x54c0cb416382a6 0x95639784a8832f) (w 0x2ba116c22d0951 0xc1425440af82a6 0x29e0a980a684b7 0x12a212ec77f0951))) (q (q (w 0x35c254403b8076 0x7be0f784a881af 0x125a084c1530211 0x37c24441538092) (w 0x3dc01284c90356 0x54c37a84cb0e0e 0x2ac08d84d30482 0x1b7c01440ab872a)) (q (w 0x68c0a840298156 0x14ec03b41518156 0x6ae17c802c8347 0x54a036c08d00d9) (w 0x1b425d42418236 0xfe426481530052 0x54406140298482 0x12ec01480170156)))) (q (q (q (w 0x14443868076802f 0x342014c397002e 0xa61cd80290256 0x132a036c0170959) (w 0xd6014803f006a 0x1b407580110251 0xd41cb832b0052 0x9340ba40298736)) (q (w 0xd5c08440358316 0x77409f81e68157 0x80410340c38a02 0x13142da82ab0dea) (w 0x16fc29b40d18416 0x1da084c20b057e 0x1da094c6f50982 0x546173813f83de))) (q (q (w 0x1da0b8c4cb02e2 0x1b1a0bac049093a 0x9ec0a18245035e 0x55417c80d10416) (w 0x62e185802c81a3 0x1b40ba80d1006d 0x1c2a01bc02902e2 0xdc01f80490dea)) (q (w 0x65406140378996 0x13142d981730602 0x12b4105809b0112 0x13fa044c029002e) (w 0x1334132827306d2 0x38423e828d0dea 0x132c269854506a2 0x5c40448029098e)))))))) (q (q (q (q (q (q (q (w 0x2242868129006e 0x60201bc03702e2 0xfd4265403f807e 0x46c01480d10992) (w 0x5c401b86f5007e 0xfe1f784ca806f 0x12424e40898482 0x82c09a85688187)) (q (w 0xfd426480d185f2 0x90406180290996 0xbb423e40898112 0x132c269835101c2) (w 0x30e01484cf098e 0xda094c0e10111 0x30e08d80890186 0x11f437f828d03e9))) (q (q (w 0xa426784c70996 0xdc061812909fa 0x66a061c4f5006f 0x1c2a094c037002e) (w 0x1260248077072a 0xda0b8c3950dbd 0x9ac2344175872a 0x97c0f283130432)) (q (w 0x4240c180dd0a62 0x5d419b801d023e 0xa4024807702e2 0x12608d80370252) (w 0x134c1f581090991 0x1240a9806d04de 0xabc0f24109806e 0xa42b4833f053e)))) (q (q (q (w 0x132401b83950212 0x147a08dc04907e2 0xd4c23984510456 0x7c15680230042) (w 0x131c23e828d00c6 0x13f423f8029092e 0xbe41a184890236 0xcc401483f10992)) (q (w 0x4241fd8049006e 0x13200fc0c300da 0x38c05a81fb058e 0x30c1ca80490876) (w 0x7e00f80370212 0xa424b82310149 0xdc0618395003e 0x11840dc401f899e))) (q (q (w 0x90c036809b0016 0xfc426482f90c06 0xdc00f81090092 0x8e070801e8043) (w 0x11f4266871909a9 0xe54024c029098e 0x8408484f5005a 0x14c2026c023006e)) (q (w 0x1241138035022e 0xc24230806d072a 0xdc06e84f5009a 0x8c010801f0212) (w 0x861c7801f899e 0xe3400f40238112 0xd436f8076806b 0x1c32010c021007e))))) (q (q (q (q (w 0x144400f8077071a 0xe340324017802e 0x140423c4035803e 0x69426280f9070a) (w 0xb2410582b3054a 0xcac01480dd01be 0x26c00f8021071a 0x5c01a850d0046)) (q (w 0x131200bc01f071e 0xde04d820b0556 0xdc26483f50069 0xa41c780bf0996) (w 0x1b40108017003e 0x7e0ef80178046 0x41418b85dd085d 0x5c05e82050a6a))) (q (q (w 0x8e258813e8043 0x19640fc8075062d 0x5fc00b4029802e 0xde0ff8016806b) (w 0x5a01fc139002d 0x32c00b4049831a 0x18e0648016809b 0x5a032c0bd002d)) (q (w 0x7ac00b406d818e 0x2960fb80168113 0x4b205ac1f9002d 0x62400b40bd803e) (w 0x31e09780168187 0x5a064c137002d 0x7a400b40cb830e 0x3e611b801681c7)))) (q (q (q (w 0x5a082c5e3002d 0x183c00b41098c22 0x46e14d8016822f 0x5a08fc2a1002d) (w 0x177c00b41298552 0x4be1068016825b 0x5a09bc297002d 0xaf400b41398aca)) (q (w 0x5160a28016827f 0x5a0a9c755002d 0xc3c00b4171845e 0x5fe123801682eb) (w 0x5a0c0c6f9002d 0x96400b418384a2 0x62616c8016830f 0x5a0c6c657002d))) (q (q (w 0x58c00b40338066 0x656194801682c7 0x5a0cbc197002d 0x4ec00b4115822a) (w 0x6e00d80168277 0x5a0cdc255002d 0x5dc00b41af845a 0xae015801682ef)) (q (w 0x5a0dcc1c7002d 0x7c0be41c7865a 0x5f62208016803f 0x5a0b5c16b002d) (w 0x88c00b41a18342 0x1ce039801683bb 0x5a0a7c14f002d 0x171c00b4147828e)))))) (q (q (q (q (q (w 0x79e19a801683bf 0x5a0eac1d5002d 0x196400b4027804e 0x7ae12d801683d3) (w 0x5a0f7c5a1002d 0x97400b40a7814e 0xee01d801683eb 0x5a037c06f002d)) (q (w 0x2dc00b41f78e3e 0x78e0f18016816f 0xb1a00bc463002d 0x3ec0bb40898112) (w 0x44403b41f983a2 0x6840b641fb8dea 0x824005814b0206 0x7340bb41038336))) (q (q (w 0x7e4063816501e2 0x31c05b81f482cb 0x73601d82348337 0x3240b2857f002d) (w 0xac0b881f682cb 0x5960d7816503de 0xa4288803f00b1 0xfe08783188053)) (q (w 0x1dc24f81f300a1 0x67a028c511054e 0x43e18b811b01c6 0x1bd40878051062d) (w 0xa417f82bf0992 0x2e418c40518a22 0x7c205cc055084e 0x10424f81f302f6)))) (q (q (q (w 0x14405a843d0172 0x132437a8317054e 0x144401482ff057e 0x14607182ba8053) (w 0x38e07185eb0361 0x10637a82490081 0x10b412f857703c9 0x13403284130856)) (q (w 0x46e288819f021f 0x14440bdc1b300ed 0x10417f86f50236 0x22415840298052) (w 0x121417c82c88083 0x10405c408980f6 0x46e0aa86f5044e 0x9dc02e865f0901))) (q (q (w 0x1dc0ec86f303e6 0x12bc144833f092e 0x15406883250992 0x55411e86f505fe) (w 0x17601480230236 0x132403b81f305a1 0xbe418583490112 0xbfc08d805d05d2)) (q (w 0xa601480230dea 0x97c05c405d839a 0x5bc0eb4089862e 0x22410981f103e6) (w 0x132406f805d003a 0x8c37a82ff0076 0xa2011c02900da 0x19ec0bf408981be))))) (q (q (q (q (w 0x1ec16782e9062a 0xa9c12f8053002e 0xec26483170092 0xec3408170802f) (w 0x92400b801c8093 0x12bc044804900ba 0x1bd401180290076 0xb2a00bc02900da)) (q (w 0x1440614023835a 0x21406d4029806a 0xa409c80f101f6 0x31c37a80170222) (w 0x6ec07140298192 0x5c0a880c3032a 0xa601486f50656 0x5c0148257030d))) (q (q (w 0x27408640298dea 0x31c0cd80f102d6 0x5c0fc86f50222 0x6d43298120806b) (w 0x8c0b6403b85f2 0xec18c8327005e 0xac09780730296 0x7e405280b50196)) (q (w 0xb2c0bb4023830e 0xa401a80228057 0x15437a82ff002e 0x36c103800a8047) (w 0x544061830703d6 0x5c01181110656 0xbe01a80298dea 0x2a01ac1fb002d)))) (q (q (q (w 0xb7c1038063009a 0xd60118017006a 0xac40f183070205 0xcac01a81370252) (w 0x5c01480230dea 0x35c0734035805e 0xbc032804d03ee 0xac0d681d30046)) (q (w 0x30c0fc812f00e6 0x15401a80170052 0x8c0b280288047 0x135200bc4f5002e) (w 0x133426784c70326 0x12b404081a88047 0x136435e871a8053 0x17a015c4f30906))) (q (q (w 0x394244402f80d6 0x5c25680f7018a 0xc5c03a80b4806b 0x1ec329402f805e) (w 0xbcc0df840d034e 0xee1ee80ed030a 0x16aa024c211002d 0x5c12480490086)) (q (w 0x10e17884cb092e 0xe5c09280c109b1 0x12620b824903d2 0x45c01a80e50b61) (w 0x124265801709fa 0x132c07b84b1069a 0x10c00b802f05e2 0xbc2017c4ad092e))))))) (q (q (q (q (q (q (w 0xbd42d840438202 0x131c1d983388093 0x5c26580f70352 0x20c17883970962) (w 0xa0c212837880a3 0x87c0c480f10622 0xbcc319803b0a66 0x9e4084838d0962)) (q (w 0x884024403b83ba 0xec269851d006a 0x13f409284cf0016 0x132c07b815902b6) (w 0x42402884c90032 0xbc4031804d071a 0xbc2588279002e 0x16425684970086))) (q (q (w 0x86c25640198962 0x4b200cc019072a 0x3fc0bb40218042 0xd7c2c4402f83a2) (w 0xd60e8861f02ee 0xd4027807301e1 0xadc2b3403585f2 0x2c17c806f0c0a)) (q (w 0x5c0a28035020a 0xcfc30c851a806b 0xc9409a82af053a 0x6401a8021029a) (w 0xd41738217072a 0xc92010c3950032 0xc7412982890522 0x131c34884c90dc6)))) (q (q (q (w 0x841ca80170996 0xdc0784021892e 0xd6039812f02c6 0x2c2b4811902c1) (w 0x182406a8017032e 0xbc01a84d505f2 0x92402284cd002e 0x15b201bc0190042)) (q (w 0x131a01dc16102a6 0x8400b8593006e 0x8601082490176 0x1c3c0784037871e) (w 0x1cc16f82f90ee6 0x641c6824900ee 0x11a021c0370042 0x25416f814905f2))) (q (q (w 0x10e01080370086 0xb9c02c838d0041 0x1a4010c043006e 0xe6c01040378032) (w 0x2c00880208087 0x640758017028a 0xdc02182df0042 0x440fb8182806f)) (q (w 0x10c0f04047802e 0xdc00c80210256 0x860e981768033 0x71c0c880ef0279) (w 0x4ec00540378306 0xe3c08640438032 0x13e09e80a48093 0x19f4028c0e100b5))))) (q (q (q (q (w 0x1c9c00b8043062e 0x14406c40438032 0x1c9c021857f00a3 0x10e1cb8019002e) (w 0xdc2c980ab0075 0x9240e5821d002e 0x10c124823f0086 0xee0218249008a)) (q (w 0x14e004809300a1 0x92400c803b008a 0x1d6a01dc0170086 0x10da022c51700a6) (w 0x154c1ae8113033a 0x7442c981770146 0xcc1258017005e 0x8a019c0190492))) (q (q (w 0x8e124804909fa 0x2c0708033002e 0x64021803b008a 0x2440284033802e) (w 0x5c01d80330012 0x10c05440098032 0x10c00480470012 0x5617c80148013)) (q (w 0xb8c157803f042d 0x1843b582d5034a 0x71c00b8005006e 0x36400a830d000e) (w 0xce00480190132 0x3841c68225062d 0x6400480070066 0x1400b8037072e)))) (q (q (q (w 0x1382019c009000e 0xb7c03b84170056 0x36401c8395071a 0x2dc00a80730046) (w 0x25c06c876901c2 0x5c08580a6802b 0x892011c01901b2 0x85c18b82750b16)) (q (w 0x1c0028023059a 0x5404b876901c2 0x5c00c80090066 0x1404058804e8047) (w 0x29c36c81bd0062 0x4c06e80e1000a 0x924125809701b2 0x2401980150046))) (q (q (w 0x62004c019002e 0x133a004c00901be 0x131c265847d00f2 0x6403680088027) (w 0xb434283088013 0x132a00ac009044e 0x6624b84ad019e 0x1222011c0090049)) (q (w 0x77c3a740198032 0x8ec17483cd064a 0x1e2426440258472 0x125c244854509a6) (w 0x541ca80230a1a 0x132c1fb8018802b 0x405e4019895a 0x3a40d4845d003e)))))) (q (q (q (q (q (w 0x3dc3be81cf0282 0x71403e81c107ee 0x122434884cb0032 0x5c0048497095a) (w 0x5ca000c367072a 0x6600481e709ee 0x76c14582c10199 0x151403f831d05a6)) (q (w 0xd9c0e480190992 0x132c244801b09aa 0x125c004838d099e 0x41ca80170d22) (w 0x642644015802a 0xe54265801507ea 0xa143b640018002 0x5e4098815f013e))) (q (q (w 0x7f400e814f03aa 0x152200ac009002e 0x131c03e80150356 0x560008009095a) (w 0x5ea00cc13309a9 0x132a00ac0150002 0x12b42a483f7011a 0xc8a00ac0150012)) (q (w 0xc5c3b682a70df6 0x340bc810f0b52 0x24256817b00ee 0x5424284c90002) (w 0x3624b80150a76 0x164a00ac0bf0285 0x540048017011a 0x93a00ac0090186)))) (q (q (q (w 0x2400b820b032e 0x2400a877502ea 0x4006811100ee 0x2c02681b8802b) (w 0x5a419f400b8142 0x240a58067003f 0x4dc00f80ae8047 0x3e40a3800f0046)) (q (w 0x140d08107016e 0x5400d80d50016 0xbc01a84d502d6 0x2400680170b26) (w 0x2b2002c001099a 0x5c0fe800507ea 0x3408880090036 0x125c00a84c90002))) (q (q (w 0x5408884c9042a 0xafa000c001001a 0x2e004800580da 0x2c26480e10025) (w 0x400b838d072a 0x11f41468262801b 0x109c070837b09fa 0x2426784c7044e)) (q (w 0x38406a400f802e 0x131c00b800f09aa 0xc240164013899a 0x56004822705d6) (w 0x2c29d80130032 0x36000800d099a 0xbbc036865b062d 0x400584c90102))))) (q (q (q (q (w 0x3426985490912 0x1b42bf81b88017 0x572006c18d0012 0x1c07e84df031e) (w 0x26c01380f9036e 0x44410180c30602 0x24061800c800f 0x2cc19d813e801b)) (q (w 0x30c036817d0302 0x5c007859301ba 0x602007c00d0012 0x37400a811500da) (w 0x3e00480c3001e 0x3c269800d000d 0x600080090016 0x6642694007872e))) (q (q (w 0x132424484ad0996 0x361cd80008017 0xe25680030995 0x2400082710036) (w 0xcac11382b2801f 0x4e0048007001a 0x132c26983510049 0x9c400d85110eda)) (q (w 0x9fc00980090002 0x1c267800d0656 0x4e00083910012 0x89c020852b08ed) (w 0x400680070656 0x5c006800b0012 0x4138801b0026 0xe44000400b8012)))) (q (q (q (w 0x59c007400b8016 0x34003800b099a 0x13240bc80288017 0x1b400880050306) (w 0x9c400d800b002e 0xfdc07b80090002 0x9c400d84ad0996 0x40068007002e)) (q (w 0x3940f640018012 0x12b426580f70002 0xe54263838d002e 0x840914005872e) (w 0x9c4000815901e6 0x13f4004801b0d0e 0x40728395002e 0x1322002c005071a))) (q (q (w 0x15c07c40078466 0x240618001011e 0x134c1f584c88017 0x4004818a801b) (w 0xbec0388346801f 0x83a008c0010012 0x70c1fe846b0452 0x49c147828d04ce)) (q (w 0x55c06980f506d6 0x4426484750aba 0xe3c01e84cf09fa 0x12b4266847d09a6) (w 0x740bc843b002e 0xcc400080e5000a 0x4d4192400f801e 0x2417d820b0dda))))))))) (q (q (q (w 0x47c07b80070002 0x2400b84ad0996 0xcac00e81790876 0x140d98005001e) (w 0x143c03b8007892e 0x2340d1400f8022 0x3e0078009000e 0xe00780070005)) (q (w 0x22c02580870b25 0x14f40e98021023a 0x30c00080170616 0x34004801b04e2) (w 0xc002811100ee 0xe00180050016 0x180df0001 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h80 h95 h96 h109 h110 h111 h112 h123 h125 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1534,(R Z3093 u188 188),(R u1 Z12 1)⟩,⟨Z522,(R u119 Z1996 119),Z3913,Z522⟩,⟨Z953,(R u112 Z2261 112),Z953,Z953⟩,⟨Z1264,Z2787,Z1264,Z1264⟩⟩,⟨⟨Z158,Z1746,(R u63 Z3139 63),Z158⟩,⟨Z560,(R u112 Z2054 112),Z3977,Z560⟩,⟨(R u82 Z1012 82),(R u63 Z2402 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1332 82),(R u119 Z2855 119),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z310,(R u98 Z1826 98),(R u63 Z3242 63),Z310⟩,⟨(R u109 Z657 109),(R u34 Z2119 34),Z4060,(R u109 Z657 109)⟩,⟨(R u18 Z1077 18),(R u119 Z2627 119),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1397,Z2958,Z1397,Z1397⟩⟩,⟨⟨Z353,(R u109 Z1893 109),Z3613,Z353⟩,⟨(R u112 (R u80 Z812 80) 112),(R (R Z2219 u111 111) u123 123),Z4123,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u119 Z1162 119),(R Z2694 u114 114),(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R Z1469 u157 157),(R Z3015 u114 114),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1552 u96 96),Z3112,(R u65 Z28 65)⟩,⟨Z545,Z2011,(R (R Z3925 u32 32) u96 96),Z545⟩,⟨(R Z964 u81 81),(R u112 Z2267 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1274,Z2799,Z1274,Z1274⟩⟩,⟨⟨(R Z193 u66 66),(R Z1769 u33 33),(R (R Z3225 u125 125) u128 128),(R Z193 u66 66)⟩,⟨Z564,Z2067,(R (R Z4019 u32 32) u96 96),Z564⟩,⟨Z1038,Z2525,Z1038,Z1038⟩,⟨(R Z1366 u155 155),(R (R Z2884 u55 55) u184 184),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z332,(R u98 Z1837 98),(R u63 Z3265 63),Z332⟩,⟨(R u109 Z663 109),(R u98 Z2158 98),(R (R Z4068 u32 32) u96 96),(R u109 Z663 109)⟩,⟨(R u82 Z1109 82),Z2636,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1404,(R Z2963 u125 125),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1906 34),Z3642,(R u65 Z441 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2223,Z4157,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u119 Z1171 119),Z2706,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1478,(R u63 Z3023 63),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1571 63),(R (R Z3120 u123 123) u128 128),(R u65 Z125 65)⟩,⟨Z550,(R u112 Z2039 112),(R (R Z3946 u32 32) u96 96),Z550⟩,⟨Z970,(R u109 Z2320 109),Z970,Z970⟩,⟨(R Z1285 u81 81),(R u127 (R u119 Z2840 119) 127),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1781,(R (R Z3229 u110 110) u128 128),(R u65 Z237 65)⟩,⟨Z611,Z2093,Z4044,Z611⟩,⟨Z1052,Z2594,Z1052,Z1052⟩,⟨Z1375,Z2912,Z1375,Z1375⟩⟩,⟨⟨Z341,Z1850,Z3327,Z341⟩,⟨Z724,(R Z2195 u171 171),(R (R Z4076 u32 32) u96 96),Z724⟩,⟨(R u82 Z1120 82),Z2652,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1429,Z2992,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z449 65),Z1958,Z3756,(R u65 Z449 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u112 Z2250 112),Z4161,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2736,Z1192,Z1192⟩,⟨(R Z1494 u95 95),(R u63 Z3030 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1735 98),(R u63 Z3126 63),(R u65 Z129 65)⟩,⟨Z556,(R u112 Z2045 112),Z3969,Z556⟩,⟨(R u82 Z1007 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2847 119) 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z300,Z1792,(R u63 Z3236 63),Z300⟩,⟨(R u109 Z651 109),(R u109 Z2103 109),Z4049,(R u109 Z651 109)⟩,⟨Z1064,(R (R Z2620 u55 55) u179 179),Z1064,Z1064⟩,⟨(R Z1391 u123 123),(R Z2935 u185 185),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z346,Z1882,Z3496,Z346⟩,⟨(R (R Z776 u95 95) u111 111),Z2205,Z4113,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2682,(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R Z1443 u96 96),Z2998,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1984 u55 55) u167 167),Z3897,(R Z511 u66 66)⟩,⟨(R Z940 u17 17),(R u112 Z2255 112),Z4167,(R Z940 u17 17)⟩,⟨Z1235,(R Z2751 u125 125),Z1235,Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3037 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1535,(R Z3094 u188 188),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z531,(R u119 Z2000 119),Z3917,Z531⟩,⟨Z960,(R u112 Z2262 112),Z960,Z960⟩,⟨Z1265,Z2788,Z1265,Z1265⟩⟩,⟨⟨Z159,Z1751,(R Z3199 u190 190),Z159⟩,⟨Z561,(R u112 Z2055 112),Z3978,Z561⟩,⟨Z1021,(R u112 (R u80 Z2479 80) 112),Z1021,Z1021⟩,⟨Z1341,(R (R Z2880 u55 55) u184 184),Z1341,Z1341⟩⟩,⟨⟨Z320,(R u98 Z1827 98),(R u63 Z3243 63),Z320⟩,⟨Z658,(R u98 Z2145 98),Z4061,Z658⟩,⟨(R u82 Z1103 82),Z2630,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1398,(R (R Z2959 u123 123) u125 125),Z1398,Z1398⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u109 Z1898 109),Z3632,(R (R Z378 u16 16) u136 136)⟩,⟨(R u112 (R u80 Z818 80) 112),(R Z2220 u123 123),Z4153,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u119 Z1165 119),(R Z2696 u114 114),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1470 u157 157),(R Z3016 u114 114),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z1566 63),Z3113,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z546,Z2017,Z3929,Z546⟩,⟨(R Z966 u81 81),(R u112 Z2268 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1277,(R Z2802 u114 114),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z231 65),(R Z1770 u33 33),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R u80 Z597 80),Z2080,Z4034,(R u80 Z597 80)⟩,⟨Z1039,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1039,Z1039⟩,⟨(R Z1367 u155 155),(R u119 Z2888 119),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z333,(R u98 Z1839 98),(R u63 Z3266 63),Z333⟩,⟨(R u109 Z664 109),Z2170,(R (R Z4073 u32 32) u96 96),(R u109 Z664 109)⟩,⟨(R u82 Z1113 82),(R u119 Z2639 119),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1423,(R (R Z2964 u123 123) u125 125),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1932 98),Z3651,(R u65 Z443 65)⟩,⟨(R u82 Z906 82),Z2226,Z4158,(R u82 Z906 82)⟩,⟨(R u119 Z1174 119),Z2709,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1479,(R u63 Z3024 63),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1572 63),(R Z3121 u123 123),(R u65 Z126 65)⟩,⟨Z551,Z2041,Z3964,Z551⟩,⟨(R u82 Z997 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1286 u81 81),(R u127 (R u119 Z2841 119) 127),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1789,(R u63 Z3232 63),(R u65 Z238 65)⟩,⟨Z618,(R u109 Z2096 109),Z4045,Z618⟩,⟨Z1057,Z2603,Z1057,Z1057⟩,⟨Z1381,Z2930,Z1381,Z1381⟩⟩,⟨⟨Z343,Z1852,Z3328,Z343⟩,⟨(R u80 Z751 80),(R Z2196 u171 171),(R (R Z4077 u32 32) u96 96),(R u80 Z751 80)⟩,⟨Z1129,(R Z2671 u50 50),Z1129,Z1129⟩,⟨Z1430,Z2994,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1979 u55 55) u167 167),Z3793,(R u65 Z450 65)⟩,⟨Z917,Z2252,Z4164,Z917⟩,⟨Z1211,(R u119 Z2738 119),Z1211,Z1211⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3031 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1736 98),(R u63 Z3128 63),(R u65 Z130 65)⟩,⟨Z557,(R u112 Z2046 112),Z3970,Z557⟩,⟨(R u82 Z1009 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z307,(R Z1794 u97 97),(R u63 Z3237 63),Z307⟩,⟨(R u109 Z653 109),Z2106,(R (R Z4050 u32 32) u96 96),(R u109 Z653 109)⟩,⟨Z1069,(R u119 Z2621 119),Z1069,Z1069⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2938 u185 185),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z349,(R u109 Z1886 109),Z3505,Z349⟩,⟨(R u80 Z805 80),Z2211,Z4118,(R u80 Z805 80)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2690,(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,⟨(R Z1445 u96 96),Z3003,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z512,Z1985,Z3902,Z512⟩,⟨Z948,(R u112 Z2256 112),Z948,Z948⟩,⟨Z1248,Z2753,Z1248,Z1248⟩,⟨Z1500,Z3071,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1536,(R Z3096 u188 188),(R u65 Z24 65)⟩,⟨Z539,(R u119 Z2003 119),Z3919,Z539⟩,⟨Z961,Z2265,Z961,Z961⟩,⟨Z1268,Z2793,Z1268,Z1268⟩⟩,⟨⟨Z174,Z1763,Z3221,Z174⟩,⟨Z562,Z2060,Z3979,Z562⟩,⟨Z1023,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z1023,Z1023⟩,⟨(R Z1363 u155 155),(R (R Z2881 u55 55) u184 184),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z330,(R u98 Z1828 98),(R u63 Z3246 63),Z330⟩,⟨(R u109 Z659 109),(R u98 Z2151 98),Z4064,(R u109 Z659 109)⟩,⟨(R u82 Z1107 82),(R u119 Z2632 119),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1402,(R (R Z2960 u123 123) u125 125),Z1402,Z1402⟩⟩,⟨⟨(R u80 Z397 80),(R Z1901 u97 97),Z3639,(R u80 Z397 80)⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R Z2221 u111 111) u123 123),Z4155,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1167,(R Z2697 u114 114),Z1167,Z1167⟩,⟨(R Z1471 u157 157),(R Z3017 u114 114),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1568 63),(R (R Z3118 u123 123) u128 128),Z88⟩,⟨Z547,Z2021,Z3935,Z547⟩,⟨(R Z967 u81 81),Z2269,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1280,(R u127 (R u119 Z2834 119) 127),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z232 65),Z1777,(R (R (R Z3227 u110 110) u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R u80 Z598 80),(R (R Z2089 u33 33) u45 45),(R (R Z4035 u32 32) u96 96),(R u80 Z598 80)⟩,⟨(R Z1048 u17 17),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1369,(R u119 Z2891 119),Z1369,Z1369⟩⟩,⟨⟨Z334,(R u98 Z1840 98),(R u63 Z3269 63),Z334⟩,⟨Z665,(R Z2191 u171 171),(R (R Z4074 u32 32) u96 96),Z665⟩,⟨(R u82 Z1115 82),(R Z2644 u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1424,Z2965,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3661,(R u65 Z446 65)⟩,⟨(R u82 Z907 82),Z2231,Z4159,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R (R Z2724 u55 55) u181 181),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1481,(R u63 Z3025 63),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z1573 63),(R (R Z3122 u123 123) u128 128),(R u65 Z127 65)⟩,⟨Z554,(R u112 Z2042 112),Z3965,Z554⟩,⟨(R u82 Z998 82),(R (R (R u109 Z2324 109) u110 110) u111 111),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2843 119) 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1790,(R u63 Z3233 63),(R u65 Z239 65)⟩,⟨Z621,(R u109 Z2097 109),Z4047,Z621⟩,⟨Z1058,(R (R Z2615 u55 55) u179 179),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2933 u185 185),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z344,(R (R Z1877 u33 33) u45 45),Z3491,Z344⟩,⟨(R u80 Z752 80),Z2198,(R (R Z4078 u32 32) u96 96),(R u80 Z752 80)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2678,(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1440,Z2995,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1982 u55 55) u167 167),Z3854,(R u65 Z452 65)⟩,⟨Z934,Z2253,Z4165,Z934⟩,⟨Z1214,(R u119 Z2739 119),Z1214,Z1214⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3035 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1739 98),(R u63 Z3135 63),Z139⟩,⟨Z558,(R u112 Z2051 112),Z3975,Z558⟩,⟨(R u82 Z1010 82),(R u63 Z2399 63),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1328 82),(R u127 (R u119 Z2850 119) 127),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z308,(R Z1795 u97 97),(R u63 Z3239 63),Z308⟩,⟨(R u109 Z654 109),(R u109 Z2109 109),Z4053,(R u109 Z654 109)⟩,⟨(R Z1072 u81 81),Z2623,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2946,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z350,(R u109 Z1887 109),Z3521,Z350⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z2217 u111 111) u123 123),Z4121,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u119 Z1159 119),Z2691,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R Z1446 u96 96),Z3004,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z518,(R u119 Z1987 119),(R (R Z3903 u32 32) u96 96),Z518⟩,⟨Z951,Z2257,Z951,Z951⟩,⟨(R Z1260 u17 17),Z2755,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1510,Z3091,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1547 u96 96),Z3111,(R u65 Z25 65)⟩,⟨Z543,(R Z2006 u111 111),Z3923,Z543⟩,⟨Z963,(R u112 Z2266 112),Z963,Z963⟩,⟨Z1273,Z2794,Z1273,Z1273⟩⟩,⟨⟨Z175,Z1764,(R (R (R Z3224 u110 110) u125 125) u128 128),Z175⟩,⟨Z563,Z2064,Z3980,Z563⟩,⟨Z1027,Z2499,Z1027,Z1027⟩,⟨(R Z1364 u155 155),(R (R Z2883 u55 55) u184 184),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z331,(R u98 Z1836 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z331⟩,⟨(R u109 Z660 109),(R u98 Z2157 98),(R (R Z4067 u32 32) u96 96),(R u109 Z660 109)⟩,⟨(R u82 Z1108 82),(R u119 Z2633 119),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1403,(R (R Z2961 u123 123) u125 125),Z1403,Z1403⟩⟩,⟨⟨Z402,Z1905,Z3641,Z402⟩,⟨(R (R u80 Z824 80) u96 96),(R (R Z2222 u111 111) u123 123),Z4156,(R (R u80 Z824 80) u96 96)⟩,⟨(R u119 Z1168 119),Z2700,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R Z1472 u157 157),(R u63 Z3019 63),(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z1569 63),(R (R Z3119 u123 123) u128 128),(R u65 Z116 65)⟩,⟨Z548,Z2030,Z3939,Z548⟩,⟨(R Z969 u81 81),Z2273,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1282 u81 81),(R u127 (R u119 Z2837 119) 127),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1780,(R (R Z3228 u110 110) u125 125),(R u65 Z233 65)⟩,⟨(R u80 Z610 80),(R u109 Z2091 109),Z4039,(R u80 Z610 80)⟩,⟨Z1051,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1051,Z1051⟩,⟨Z1370,(R Z2911 u128 128),Z1370,Z1370⟩⟩,⟨⟨Z340,(R u98 Z1841 98),Z3324,Z340⟩,⟨(R u80 Z700 80),(R Z2193 u171 171),(R (R Z4075 u32 32) u96 96),(R u80 Z700 80)⟩,⟨(R u82 Z1119 82),Z2647,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1428,Z2966,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1943 98),Z3697,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2233,Z4160,(R u82 Z910 82)⟩,⟨Z1182,(R u119 Z2729 119),Z1182,Z1182⟩,⟨Z1490,(R u63 Z3029 63),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3125 63),(R u65 Z128 65)⟩,⟨Z555,Z2044,(R (R Z3966 u32 32) u96 96),Z555⟩,⟨(R u82 Z1000 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2846 119) 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z244,Z1791,(R u63 Z3235 63),Z244⟩,⟨(R u109 Z648 109),(R u109 Z2102 109),Z4048,(R u109 Z648 109)⟩,⟨Z1063,(R (R Z2619 u55 55) u179 179),Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2934 u185 185),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z345,(R u109 Z1880 109),Z3493,Z345⟩,⟨(R u80 Z755 80),Z2200,Z4109,(R u80 Z755 80)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2681,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨(R Z1441 u96 96),Z2997,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z455,(R (R Z1983 u55 55) u167 167),Z3866,Z455⟩,⟨Z935,(R u112 Z2254 112),Z4166,Z935⟩,⟨Z1227,(R u119 Z2742 119),Z1227,Z1227⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3036 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z146,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3137 63),Z146⟩,⟨Z559,(R u112 Z2052 112),Z3976,Z559⟩,⟨(R u82 Z1011 82),(R u63 Z2401 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z309,(R Z1796 u97 97),(R u63 Z3240 63),Z309⟩,⟨Z656,(R Z2114 u97 97),Z4059,Z656⟩,⟨(R Z1074 u81 81),(R u119 Z2626 119),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1394,Z2948,Z1394,Z1394⟩⟩,⟨⟨Z351,(R u109 Z1892 109),Z3559,Z351⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z2218 u111 111),Z4122,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1161,Z2693,Z1161,Z1161⟩,⟨Z1447,Z3007,Z1447,Z1447⟩⟩,⟨⟨Z519,(R u119 Z1990 119),Z3906,Z519⟩,⟨Z952,Z2258,Z952,Z952⟩,⟨Z1262,Z2781,Z1262,Z1262⟩,⟨Z1533,(R Z3092 u188 188),Z1533,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
