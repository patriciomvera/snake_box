import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399648923) (lf 136905641107641) (lf 141838208024582)) (node (lf 14429659287) (lf 14564270217) (lf 126454307012636) (lf 14429659287)) (node (lf 11879653513) (lf 118761685926086) (lf 138554572243056) (lf 11879653513)) (node (lf 100617462112403) (lf 7248363562) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 9597722763) (lf 106115557187757) (lf 139104597410012) (lf 9597722763)) (node (lf 10537361547) (lf 15906611405) (lf 105565330604086) (lf 10537361547)) (node (lf 102266125508746) (lf 51683221127194) (lf 102266125508746) (lf 102266125508746)) (node (lf 16443187381) (lf 1695919) (lf 16443187381) (lf 16443187381))) (node (node (lf 9731956875) (lf 4228341807) (lf 8658034753) (lf 9731956875)) (node (lf 10335993998) (lf 132505178595473) (lf 113262583201856) (lf 10335993998)) (node (lf 97318524477583) (lf 194621209362531) (lf 97318524477583) (lf 97318524477583)) (node (lf 100617260679318) (lf 134156727763122) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5570256915) (lf 127008023060679) (lf 131951059927056) (lf 5570256915)) (node (lf 100617059377319) (lf 14832804051) (lf 126458199326806) (lf 100617059377319)) (node (lf 106114751783057) (lf 1044962122311188646) (lf 106114751783057) (lf 106114751783057)) (node (lf 136902151184565) (lf 8121147507) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 9799024774) (lf 103366643826858) (lf 136905573990584) (lf 9799024774)) (node (lf 14429642899) (lf 113813212455051) (lf 138548935098396) (lf 14429642899)) (node (lf 15637749897) (lf 1777753) (lf 15637749897) (lf 15637749897)) (node (lf 133603213631667) (lf 13429788193594314162220) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11476885643) (lf 139100906021037) (lf 1139544861982818492) (lf 11476885643)) (node (lf 12550627475) (lf 423382350740144198) (lf 126456051843126) (lf 12550627475)) (node (lf 15906218155) (lf 8389369885) (lf 15906218155) (lf 15906218155)) (node (lf 4353710855362368127014) (lf 16175177937) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 113809185431687) (lf 576496490592534576) (lf 3350935) (lf 113809185431687)) (node (lf 1253521) (lf 1080978823360118928) (lf 131954281152576) (lf 1253521)) (node (lf 11745452175) (lf 531481937547378758) (lf 11745452175) (lf 11745452175)) (node (lf 66524279136281) (lf 68727597867123) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161191059) (lf 127008023044231) (lf 113259898847256) (lf 14161191059)) (node (lf 100617059360903) (lf 14564368533) (lf 138552827412566) (lf 100617059360903)) (node (lf 132503030833297) (lf 136904835915977) (lf 132503030833297) (lf 132503030833297)) (node (lf 136901614182553) (lf 7986896999) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11208417415) (lf 1548349) (lf 576529479565672540) (lf 11208417415)) (node (lf 14429905047) (lf 1679437) (lf 113261375242286) (lf 14429905047)) (node (lf 3959808043) (lf 136903762043081) (lf 3959808043) (lf 3959808043)) (node (lf 1089973376620331187) (lf 138554573168812) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 95117487743115) (lf 139101174472861) (lf 974943) (lf 95117487743115)) (node (lf 10537361549) (lf 13893165199) (lf 138550679928886) (lf 10537361549)) (node (lf 1433647) (lf 121510263619740) (lf 1433647) (lf 1433647)) (node (lf 101717107957927) (lf 1990771) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13892706443) (lf 12953526449) (lf 3318163) (lf 13892706443)) (node (lf 105563586494608) (lf 133605092925651) (lf 117661569302606) (lf 105563586494608)) (node (lf 35737416622097) (lf 15638257891) (lf 35737416622097) (lf 35737416622097)) (node (lf 136901614297269) (lf 139104664576213) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013756563) (lf 1035945575462789254) (lf 131951596797976) (lf 12013756563)) (node (lf 1035923583082487942) (lf 1761367) (lf 2031736) (lf 1035923583082487942)) (node (lf 132504104607889) (lf 136904835670185) (lf 132504104607889) (lf 132504104607889)) (node (lf 9150449853405433495704) (lf 7986798647) (lf 9150449853405433495704) (lf 9150449853405433495704)))) (node (node (node (lf 92918464454791) (lf 68723839311925) (lf 563013732344234044) (lf 92918464454791)) (node (lf 14564139161) (lf 15906480331) (lf 131953073193006) (lf 14564139161)) (node (lf 102815948431499) (lf 977398781112287384) (lf 102815948431499) (lf 102815948431499)) (node (lf 12416622771) (lf 1974479) (lf 12416622771) (lf 12416622771))) (node (node (lf 43431850270731) (lf 4362592315) (lf 8658067577) (lf 43431850270731)) (node (lf 8117414155484147122316) (lf 132505178595533) (lf 126456320278586) (lf 8117414155484147122316)) (node (lf 279249568330465294) (lf 778319) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 828762948696850582) (lf 134706483585203) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 7600842263877932630150) (lf 1745101) (lf 95667175669776) (lf 7600842263877932630150)) (node (lf 1482925) (lf 1089988771796639890) (lf 133054732320846) (lf 1482925)) (node (lf 106114751783085) (lf 128108608413863) (lf 106114751783085) (lf 106114751783085)) (node (lf 101717107875993) (lf 1135043461982863540) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1237015) (lf 14564335817) (lf 105563585773596) (lf 1237015)) (node (lf 11879653543) (lf 4353854987594686316566) (lf 136354877866086) (lf 11879653543)) (node (lf 1466419) (lf 1117024664621220008) (lf 1466419) (lf 1466419)) (node (lf 279256166205636634) (lf 4722911483303528431672) (lf 279256166205636634) (lf 279256166205636634))))) (node (node (node (node (lf 1138823) (lf 103916399583387) (lf 136904835801273) (lf 1138823)) (node (lf 118207768879239) (lf 15638012041) (lf 131951865233436) (lf 118207768879239)) (node (lf 15637815465) (lf 118761685926038) (lf 136355683172466) (lf 15637815465)) (node (lf 133602945179827) (lf 6577274922) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10403045515) (lf 139101174472891) (lf 139104597409980) (lf 10403045515)) (node (lf 12550643867) (lf 14832738445) (lf 113261912113206) (lf 12550643867)) (node (lf 4094009387) (lf 50583038410778) (lf 4094009387) (lf 4094009387)) (node (lf 16443220149) (lf 131956832059566) (lf 16443220149) (lf 16443220149))) (node (node (lf 113809185431691) (lf 4228309039) (lf 8657969217) (lf 113809185431691)) (node (lf 1286297) (lf 132505178579089) (lf 117660629778496) (lf 1286297)) (node (lf 11879702695) (lf 1884387) (lf 11879702695) (lf 11879702695)) (node (lf 1515577) (lf 1099011914909499570) (lf 1515577) (lf 1515577))) (node (node (lf 5570453523) (lf 118210990497927) (lf 95667712540696) (lf 5570453523)) (node (lf 96218610196615) (lf 16443416787) (lf 131955757547606) (lf 96218610196615)) (node (lf 132504104607919) (lf 1908841) (lf 132504104607919) (lf 132504104607919)) (node (lf 136901614280857) (lf 8121147495) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10134610055) (lf 103366643826842) (lf 136904768684216) (lf 10134610055)) (node (lf 118209782145171) (lf 13826097355) (lf 100067235512366) (lf 118209782145171)) (node (lf 8560118009301034123400) (lf 66526426882073) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133602945163411) (lf 139104396091597) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624369291) (lf 139100906021021) (lf 1056887) (lf 13624369291)) (node (lf 12550627467) (lf 423382350740144142) (lf 131953610063926) (lf 12550627467)) (node (lf 12685025453) (lf 139103053717661) (lf 12685025453) (lf 12685025453)) (node (lf 4353710855362368126998) (lf 16175177905) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 11745239183) (lf 576496490458316848) (lf 3178789) (lf 11745239183)) (node (lf 1581209) (lf 1080978823360086160) (lf 133053792796736) (lf 1581209)) (node (lf 11745419407) (lf 531481937547378726) (lf 11745419407) (lf 11745419407)) (node (lf 66524816023577) (lf 139104933028083) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10403111059) (lf 1035945575865450695) (lf 117657945423896) (lf 10403111059)) (node (lf 127005875364007) (lf 16443482325) (lf 1884262) (lf 127005875364007)) (node (lf 106114751733905) (lf 136904835915945) (lf 106114751733905) (lf 106114751733905)) (node (lf 7084382990303170461848) (lf 7986896983) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 13355901063) (lf 35738222026781) (lf 576529479565672508) (lf 13355901063)) (node (lf 118209782145159) (lf 7315529805) (lf 117659421818926) (lf 118209782145159)) (node (lf 3154468875) (lf 136903762043033) (lf 3154468875) (lf 3154468875)) (node (lf 1089971177462849682) (lf 131957301805228) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 95118293049483) (lf 7084401006900703232156) (lf 974911) (lf 95118293049483)) (node (lf 12684861595) (lf 936862535504150670) (lf 105565599039546) (lf 12684861595)) (node (lf 34637770743847) (lf 138553297895580) (lf 34637770743847) (lf 34637770743847)) (node (lf 101717107957911) (lf 531488535422451794) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11745222791) (lf 106115490054320) (lf 3342691) (lf 11745222791)) (node (lf 160532187676712) (lf 133605092909203) (lf 1687630) (lf 160532187676712)) (node (lf 62126769446959) (lf 128108608643271) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115288719529) (lf 139104664576181) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161240211) (lf 14027399367) (lf 136349643374616) (lf 14161240211)) (node (lf 1035927981128999046) (lf 4353854988144777773126) (lf 2064508) (lf 1035927981128999046)) (node (lf 8855301943827497320616) (lf 1117024664621465800) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9150449853405299277976) (lf 7986667575) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 900803498022609030) (lf 68723839311917) (lf 139104664527069) (lf 900803498022609030)) (node (lf 119309428007049) (lf 14832771277) (lf 133052584837166) (lf 119309428007049)) (node (lf 102816082649227) (lf 1117012018828214424) (lf 102816082649227) (lf 102816082649227)) (node (lf 12685058227) (lf 1974447) (lf 12685058227) (lf 12685058227))) (node (node (lf 43431850270727) (lf 4362592311) (lf 8658067569) (lf 43431850270727)) (node (lf 1269911) (lf 114912858316945) (lf 131953878499386) (lf 1269911)) (node (lf 279249018239107086) (lf 6376054863) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 101167352135846) (lf 133605898215603) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1187857) (lf 14228750536) (lf 100065222246416) (lf 1187857)) (node (lf 12081004712) (lf 133055135768722) (lf 136353267253326) (lf 12081004712)) (node (lf 97318524526737) (lf 15504007367) (lf 97318524526737) (lf 97318524526737)) (node (lf 136901614297257) (lf 1117027414004367540) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 47832447000599) (lf 15638077641) (lf 113260167282716) (lf 47832447000599)) (node (lf 12416524455) (lf 119311441748167) (lf 138553901154406) (lf 12416524455)) (node (lf 63225610018867) (lf 7315677259) (lf 63225610018867) (lf 63225610018867)) (node (lf 279256166205571098) (lf 4722911483302723125304) (lf 279256166205571098) (lf 279256166205571098))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 136905574121688) (lf 1204359)) (node (lf 118209782161559) (lf 1663051) (lf 133051376877596) (lf 118209782161559)) (node (lf 12416524425) (lf 118761685827734) (lf 138555109113976) (lf 12416524425)) (node (lf 133603213615283) (lf 1941613) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476787339) (lf 139100906021045) (lf 139104597278908) (lf 11476787339)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 117659958689846) (lf 102814874558611)) (node (lf 11879686315) (lf 51682550038554) (lf 11879686315) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 1974385) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 9731956871) (lf 576496490592567352) (lf 3162371) (lf 9731956871)) (node (lf 1286289) (lf 132505178546321) (lf 1572928) (lf 1286289)) (node (lf 96218744414351) (lf 1982691) (lf 96218744414351) (lf 96218744414351)) (node (lf 35737953558553) (lf 133605831098546) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10134659219) (lf 127008023109831) (lf 100065759117336) (lf 10134659219)) (node (lf 100616656707719) (lf 14832836821) (lf 133055269191766) (lf 100616656707719)) (node (lf 106114751766673) (lf 66528037642343) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115288604825) (lf 8121147479) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 11208351879) (lf 103366643761306) (lf 1121530463204868280) (lf 11208351879)) (node (lf 12282159239) (lf 13691871370) (lf 102266258800686) (lf 12282159239)) (node (lf 1400875) (lf 136903762043093) (lf 1400875) (lf 1400875)) (node (lf 133603213598867) (lf 139104396091565) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624500363) (lf 139101174472885) (lf 1056863) (lf 13624500363)) (node (lf 837755303000948874) (lf 423382350740111374) (lf 133053121708086) (lf 837755303000948874)) (node (lf 15906250925) (lf 139103053652125) (lf 15906250925) (lf 15906250925)) (node (lf 4353710855362368028694) (lf 16175145137) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 13892722831) (lf 12953559225) (lf 3326245) (lf 13892722831)) (node (lf 1581201) (lf 1728595) (lf 136352327729216) (lf 1581201)) (node (lf 792729753094504590) (lf 531481937547149350) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115288719541) (lf 136905641320661) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 12013723795) (lf 963883583378350214) (lf 1245208) (lf 12013723795)) (node (lf 127005875298439) (lf 14832803989) (lf 1966192) (lf 127005875298439)) (node (lf 132504104607913) (lf 136905372803273) (lf 132504104607913) (lf 132504104607913)) (node (lf 9150449853405433594008) (lf 7986896951) (lf 9150449853405433594008) (lf 9150449853405433594008)))) (node (node (node (lf 13356032135) (lf 68723839311931) (lf 576529479565541436) (lf 13356032135)) (node (lf 12416393367) (lf 14027432139) (lf 1425454) (lf 12416393367)) (node (lf 10994520702001000833034) (lf 136903762026649) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089973376486105234) (lf 138554371571884) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 774704907479523466) (lf 9298010295745849426076) (lf 778303) (lf 774704907479523466)) (node (lf 14832345243) (lf 1712209) (lf 113262180548666) (lf 14832345243)) (node (lf 279249568330498086) (lf 138553297830044) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 101717107859607) (lf 531488535422451762) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892706439) (lf 1679561) (lf 3342701) (lf 13892706439)) (node (lf 1417385) (lf 133055269994707) (lf 126457662455886) (lf 1417385)) (node (lf 62125695688721) (lf 15638257863) (lf 62125695688721) (lf 62125695688721)) (node (lf 106115288719513) (lf 139104933028053) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161436819) (lf 14564270279) (lf 100066027552796) (lf 14161436819)) (node (lf 1035927981531652230) (lf 4353854988144777773078) (lf 131956831289446) (lf 1035927981531652230)) (node (lf 8855234388183685070992) (lf 1080992019110232232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531963) (lf 2039929) (lf 1531963) (lf 1531963)))) (node (node (node (lf 900812294652502150) (lf 68723839311901) (lf 139104664527037) (lf 900812294652502150)) (node (lf 1269787) (lf 15906513101) (lf 136351119769646) (lf 1269787)) (node (lf 102266259734699) (lf 51683221192778) (lf 102266259734699) (lf 102266259734699)) (node (lf 16443154611) (lf 1892559) (lf 16443154611) (lf 16443154611))) (node (node (lf 43433863553039) (lf 4362592303) (lf 8658067521) (lf 43433863553039)) (node (lf 1269903) (lf 132505178595529) (lf 136351925076026) (lf 1269903)) (node (lf 97318524510375) (lf 1859683) (lf 97318524510375) (lf 97318524510375)) (node (lf 101167352135830) (lf 134156727894226) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 360314359609671692) (lf 1630279) (lf 105562780467216) (lf 360314359609671692)) (node (lf 1368103) (lf 133055269986450) (lf 138552290541646) (lf 1368103)) (node (lf 106114751783081) (lf 15504007335) (lf 106114751783081) (lf 106114751783081)) (node (lf 136901614297241) (lf 1135041812513849524) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 100615582834835) (lf 14027399305) (lf 117658213859356) (lf 100615582834835)) (node (lf 15637749927) (lf 119311441748119) (lf 133057014022256) (lf 15637749927)) (node (lf 63225878470707) (lf 7248560202) (lf 63225878470707) (lf 63225878470707)) (node (lf 279255615845777434) (lf 136905641238745) (lf 279255615845777434) (lf 279255615845777434))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 136905574121656) (lf 1204363)) (node (lf 12282159251) (lf 647243) (lf 136349911810076) (lf 12282159251)) (node (lf 15637881001) (lf 118211594469526) (lf 15637881001) (lf 15637881001)) (node (lf 102816619585683) (lf 8389533805) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624270987) (lf 103916399599773) (lf 139104060407996) (lf 13624270987)) (node (lf 102814874558603) (lf 1695823) (lf 1490998) (lf 102814874558603)) (node (lf 12684992683) (lf 1810525) (lf 12684992683) (lf 12684992683)) (node (lf 1499191) (lf 16175177961) (lf 1499191) (lf 1499191))) (node (node (lf 96216999387271) (lf 576496490592567344) (lf 3293443) (lf 96216999387271)) (node (lf 1581213) (lf 941365585509941392) (lf 126456722931776) (lf 1581213)) (node (lf 11745452199) (lf 1892455) (lf 11745452199) (lf 11745452199)) (node (lf 66524816023607) (lf 2007157) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10403094675) (lf 118211393151111) (lf 105563317338136) (lf 10403094675)) (node (lf 127005875314855) (lf 16443449557) (lf 136353804124246) (lf 127005875314855)) (node (lf 132504104607917) (lf 136905372803303) (lf 132504104607917) (lf 132504104607917)) (node (lf 136902151184553) (lf 8121147447) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 2072701) (lf 13355835527)) (node (lf 14429642887) (lf 13826089098) (lf 105564793733166) (lf 14429642887)) (node (lf 3154485291) (lf 119311441764505) (lf 3154485291) (lf 3154485291)) (node (lf 837769598330101906) (lf 139104127393965) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7453250302387237781643) (lf 139101174472877) (lf 1056831) (lf 7453250302387237781643)) (node (lf 51131384569869) (lf 423381800648753166) (lf 136351656640566) (lf 51131384569869)) (node (lf 15906349229) (lf 138553297895628) (lf 15906349229) (lf 15906349229)) (node (lf 4353710854812276670486) (lf 1085497268139327664) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 11745222795) (lf 12953559217) (lf 3309867) (lf 11745222795)) (node (lf 12953264273) (lf 7718232147) (lf 138551351017536) (lf 12953264273)) (node (lf 1450033) (lf 531481387455791142) (lf 1450033) (lf 1450033)) (node (lf 101717107974297) (lf 136905641320629) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 14161207443) (lf 1035941177416278150) (lf 126454038577176) (lf 14161207443)) (node (lf 1035927981531660455) (lf 16443416725) (lf 1982578) (lf 1035927981531660455)) (node (lf 132503030800529) (lf 136905372803241) (lf 132503030800529) (lf 132503030800529)) (node (lf 9150418326558640242840) (lf 7986798679) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 7305658333200028598407) (lf 68723570860061) (lf 576529479028670524) (lf 7305658333200028598407)) (node (lf 14563877015) (lf 14832738507) (lf 126455514972206) (lf 14563877015)) (node (lf 102816082665643) (lf 136903761928345) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089973376620322962) (lf 1974503) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 1171471) (lf 9298023808193998979228) (lf 70376663793726) (lf 1171471)) (node (lf 14832607389) (lf 62127843434513) (lf 1523770) (lf 14832607389)) (node (lf 279249568330498062) (lf 778327) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 100617327796375) (lf 531487984525656114) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13892968591) (lf 1745097) (lf 3187075) (lf 13892968591)) (node (lf 1482921) (lf 117661972979858) (lf 131955220676686) (lf 1482921)) (node (lf 62126769446929) (lf 15638257831) (lf 62126769446929) (lf 62126769446929)) (node (lf 136902151184567) (lf 139104933028021) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 954848893111279762) (lf 15638012103) (lf 102265050841116) (lf 954848893111279762)) (node (lf 1384489) (lf 4353854988144777674774) (lf 133056342933606) (lf 1384489)) (node (lf 8855301943827363070096) (lf 1117020816129196200) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 279256166205636650) (lf 4722911483303528562776) (lf 279256166205636650) (lf 279256166205636650)))) (node (node (node (lf 900812294652559497) (lf 106115557187765) (lf 139104664395965) (lf 900812294652559497)) (node (lf 3959660571) (lf 14027432077) (lf 102266795671606) (lf 3959660571)) (node (lf 95669055742090) (lf 51683221192730) (lf 95669055742090) (lf 95669055742090)) (node (lf 12685090997) (lf 1892527) (lf 12685090997) (lf 12685090997))) (node (node (lf 43433863536647) (lf 4228341815) (lf 8658034801) (lf 43433863536647)) (node (lf 1237135) (lf 114912858284177) (lf 138550948364346) (lf 1237135)) (node (lf 11879702699) (lf 7718363235) (lf 11879702699) (lf 11879702699)) (node (lf 101167352037526) (lf 134156727894194) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 1179664) (lf 7674638247921714299016)) (node (lf 56628540203047) (lf 14564368595) (lf 1753174) (lf 56628540203047)) (node (lf 97318524493969) (lf 15503777959) (lf 97318524493969) (lf 97318524493969)) (node (lf 106115288703129) (lf 1135043461982617780) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 12282175639) (lf 15638143177) (lf 1277980) (lf 12282175639)) (node (lf 12416589993) (lf 119311441649815) (lf 136355548954736) (lf 12416589993)) (node (lf 102816619602099) (lf 7248560170) (lf 102816619602099) (lf 102816619602099)) (node (lf 103916399648939) (lf 136905641238713) (lf 103916399648939) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141e22f81550929 0x14260aa8157091d 0x142422c815308b9 0x142613c825a88b3) (w 0xd3a285c3e30691 0xd94278450d81be 0x9e418d450f89d6 0x8f411d848a8a23)) (q (w 0x144e07d81bc8917 0x96a28ac3e3086d 0x96a15dc2bb057e 0x37c09a42bf854a) (w 0x14660a982488a2f 0x138228dc241091d 0x139a28ec3e307ca 0x147628e84f907de))) (q (q (w 0x12a228fc33709bd 0x13e2290c3e307ce 0x148629084af07e2 0x1232291c111026d) (w 0x22246c23d0472 0x2440604525831a 0x14a60d083de8a4f 0x9ce13982790609)) (q (w 0xfea295c3650699 0x6640c7452d86ca 0x49c09484228a5f 0x14ce189840a8a63) (w 0x36a29ac3cb0781 0x8e412341df83be 0x14de21e84f2848f 0x134a0efc1e503bd)))) (q (q (q (w 0x12520f2c00900a2 0x123a29cc4d300ae 0x13c229dc4c10742 0x3f406d453d87f2) (w 0x137c1f284f08a7f 0x150e0ac80da8a83 0x112606984490899 0x822226c3cb0811)) (q (w 0x15161108253024a 0x102420583cf0a7d 0x151e111820a8a7f 0x3022a4c025041d) (w 0x1536055854b809e 0x129a247c243091d 0x1546262854f8476 0x13c22a9c0570181))) (q (q (w 0x155e253855587ce 0x13322acc3cb077d 0xc7a2adc43d0872 0xf2c202455d859e) (w 0x10fc22184cc8abf 0x158e21c84f08ac3 0x13c22b2c43f09e1 0x13da2b3c4c50882)) (q (w 0x84c2444569859e 0x84c2404489842a 0xfa4272456b8972 0x1594276456d87de) (w 0x87c0bf82088acb 0x15c60c381bc8adf 0x15ce23f832909e5 0x15d610b811103f5))))) (q (q (q (q (w 0x7b60f880d703d9 0x7c606a80d903dd 0x5a2bbc17d03f1 0xb341d9457984ce) (w 0x15f61c384108af7 0xed22bfc17d0769 0x85c0fd458182f2 0x6640cf820a8b07)) (q (w 0x161e088813a8b0b 0x11122c4c33909a5 0x34c000844b08ae 0x1052069c10f0226) (w 0xe1c20b4113842e 0x112e1e38412888b 0x6b222bc1c90359 0x71c239458b838a))) (q (q (w 0x9f400f41c7838a 0x94a077c0ef0af2 0xaf412d427d846a 0x11ce06f8138857b) (w 0x15e22c6c0df0351 0x6a2080c0f90202 0xdc09b457982fa 0x164628381368b1f)) (q (w 0x10822c9c2e707b5 0x14322cac4270346 0xe141be450d867e 0x16660e982528b2f) (w 0x1624153805503c9 0x167617584268b37 0x11822cfc2230849 0xfea2d0c49902a2)))) (q (q (q (w 0x54c2d045a38616 0x44409a45a18262 0x7260e484cc8b4b 0x11e2289c51301e1) (w 0x5418345a7842e 0xb9412d45a98022 0x3400a82b28b57 0x160e21a85828b5b)) (q (w 0x115a2d7c267060d 0x7ca2d8c4350862 0x4442c145b381aa 0x7f60bc81fc8b07) (w 0x83a2dac1270299 0x37c2d845b782f2 0x16e60cc81ea8b63 0x1014204810706e9))) (q (q (w 0x16f628981c08b77 0xd0a2dfc2e10601 0x68c1ef45c1873e 0x6240e0441f883e) (w 0x17160c4820e8b87 0x10822e3c2210419 0xca420b45c985ce 0x10b42e6c3870b97)) (q (w 0x9b613a826c8b9f 0xcce19982590669 0x91a19ac2eb0779 0xc4420245d18426) (w 0x41c20445d386e2 0x6241e245d5880a 0x6060c081bc8baf 0xf6a2ecc3e1086d)))))) (q (q (q (q (q (w 0xdf22edc19d0772 0xa1c1c145dd870e 0x6740d182088bbf 0x178e13283068bc3) (w 0xbda2f2c189077d 0x3e407845e780f2 0x17ae12f82f68bd3 0x302285c3650a15)) (q (w 0xdbc20345ed80a2 0x17c600d810a8bdf 0xc0a2f9c25f0551 0x94a2fac3010026) (w 0x9bc18045f782da 0x4407845f98bea 0x17f60dd81bd0bf7 0x6ec0de80d70bf5))) (q (q (w 0x17fe12f82f28bf7 0x6f2300c1d30375 0x60c1df460380de 0x27418f4605879e) (w 0x18260eb81be8c0f 0x6f2305c3cb0841 0x3f41ba460d8802 0xf7a308c40b0c1f)) (q (w 0x184e1de83c5033a 0xd941f1843f07ed 0x185604f832087ef 0x10da30bc10704a5) (w 0x16406046198876 0x18760e282488c37 0x107a30fc1d70811 0x10f421b441f85d6)))) (q (q (q (w 0x188e1f984368c43 0x622884470001 0x15d2223c2e30bb5 0xcdc2ae44518482) (w 0x15d614385f28abb 0x7022edc1b30a5d 0xa1c18e45f3801a 0xb5c03a83be8c4b)) (q (w 0x6ec04685e88c4f 0xa408f45e9837a 0x1403785bc8c53 0x82c093811e8c57) (w 0x1c039862d841e 0x18c610a82468c5f 0xcd2319c2870649 0xb8c1e2433585c2))) (q (q (w 0xa1c2ee4635877e 0x18de1ad83008bbb 0x18e6212812f0725 0x112231dc0a30415) (w 0x85c2e5421b8436 0x23404380088b97 0x18fe03782d68c7b 0x47a320c33d0789)) (q (w 0xb343204643804a 0x21c0de464182f2 0x109a323c18b0c8b 0xb4c18346498446) (w 0x7840f380da8c97 0xecc1bd84108c9b 0xf1c1d9437b863a 0x19461cb85f88c9f))))) (q (q (q (q (w 0xdf22ffc2cf0bfd 0xa1c154437d867e 0x44e19481128553 0x173a31cc6390841) (w 0x1d43154653843a 0x1956143837c8c57 0x96a32bc0810605 0x115232cc32b065a)) (q (w 0xb942e444498892 0xc0403782da88ab 0x196e13085c9860a 0xef2042c0850609) (w 0xefa32ec3d105a2 0xf242be465f87a6 0x19861e383f68afb 0x198e1078229023d))) (q (q (w 0x17ea332c2230419 0xc122fdc3df0a52 0x66c0c9466784d2 0x19ae107820d0cd3) (w 0x6f2336c0a70419 0x1d4317466f80e2 0x196e12b865a8c5f 0x36a338c1890375)) (q (w 0xa1c15546738452 0x19de0e182448ceb 0x108233cc1d704a5 0x6640ca467b8716) (w 0x3b433ec1c1037e 0xc44182467f811a 0xc3412d468184c2 0xc5412d46838622)))) (q (q (q (w 0xa6c2844317862e 0x744203450985ca 0x894212468587ae 0x1c40c9468787ae) (w 0x702344c209041a 0x68c1ee468b830e 0x1a3e0ed840a8d1b 0x3fc205469186d6)) (q (w 0x1a5619386068d27 0xefa2ffc3e90bfd 0x4bc212460d8c1a 0x1a660c4820a8d2f) (w 0x1a6e1e781850781 0x182c211822b0661 0xe34211469d8796 0x189e31383bc8d3f))) (q (q (w 0x17f2350c22104a5 0xa9c1d146a38312 0x1a9e08183748d4b 0x1aa612b83d50b75) (w 0x1aae1b7836701e1 0x1052356c06d0415 0x95c19846af8792 0x1ace14b85aa8d63)) (q (w 0xc0a0d4c1c30351 0xef235ac2d30116 0xaf235bc2d1079a 0xb4c18142b98572) (w 0x1ae60cd818e857b 0x178a35dc2df05b5 0xe4a2f1c07300d6 0xb3c17a46bd84b2))))))) (q (q (q (q (q (q (w 0x1b0628e84368d7f 0x6ea361c5250415 0xf5c20446c582f2 0x157604f855c8d8f) (w 0x108a364c1e70815 0x8401a46cb825a 0x1b3617383dc806b 0x68c20346cf880e)) (q (w 0x6fc04381948da3 0x10bc20946d38376 0x10cc21783fa8827 0x4403780088dab) (w 0x1b6613383048daf 0x12ba36dc11b0419 0x66c10746dd8396 0xb7c1de46df841a))) (q (q (w 0x8ac10646e185ce 0x1b9616f82d68dc7 0x82231fc2df0c7d 0x2a400446e7830a) (w 0xcec2ba46e98156 0x1bae0c6820a8aeb 0x1bb60c283cf077d 0x1bbe10480ab023d)) (q (w 0x1bc610680710411 0x114235fc3eb0d7d 0xa1c1904451813e 0x26c082801e8de7) (w 0x1bd6088837e8137 0x12613380490565 0x64a37bc0dd0271 0x193c20246f9833a)))) (q (q (q (w 0x1bee0e585188c9f 0x1b5e18086d70609 0xe0a2c5c0df0b15 0xa5416346fd8222) (w 0x1bfe06384c4852b 0x66c11b470188fe 0x1aec18247038256 0x1c1e13385af0e0b)) (q (w 0x22384c08f0011 0x6740c7470b80da 0xd3a386c3c5077a 0x944068470f867e) (w 0x9d4137471183ba 0x1c5618383030e27 0x19aa38bc3a10b11 0x55c318466b8236))) (q (q (w 0x1c6607581be82af 0x99c2d782df0609 0x10c421a81ac8e37 0x1c7608884b6835b) (w 0x6b21a7c25d069d 0x10c438741ad81be 0x6540de471f81be 0x19f407880d701f6)) (q (w 0x10d40fe85bc8e43 0x12540888347013a 0x2ec00480ab096e 0x33426241fd8e2e) (w 0x1c5c24a850702a6 0x1c9628b84a68e47 0x125421a811103fa 0x1c5c00480ab096e))))) (q (q (q (q (w 0x13ac1cc84ed0e46 0xf1427741fd873a 0x13ac38f83430e4f 0x16f42538717092a) (w 0x2ec183825d0e2e 0x7f42f1807100e6 0x108c150833083fb 0xefc10085e3884a)) (q (w 0x4040f382528e3f 0x18c438040ef81de 0x1254391842d0b06 0x1bec27841018e2e) (w 0x11b426284250796 0x31c05980b505b6 0x125421a842d0186 0x40427980ad0e2e))) (q (q (w 0x14001809d096e 0xe6427685af0e36 0x13c2059c1fd0176 0x1c7c1e383cb07ee) (w 0xc8a080c0a309d6 0x6240774285850a 0x104410883c7077e 0xa1415985110b9e)) (q (w 0x194c26280cb019a 0x4042798573070e 0x2cc05182db08fe 0xe641ce834309da) (w 0x16bc18282cd0612 0x7f400282670e36 0x1c5c216809d0176 0x6bc08685b68167)))) (q (q (q (w 0x10d422884b7026a 0x125406f87230862 0x16c427840ef8e2e 0x24407784a68203) (w 0x30423f80b300f2 0x1022077c4f30166 0x6b425341af8896 0x1c5c24a80b30a4e)) (q (w 0x31c07741ad80f2 0x11b40d681c5098a 0x2cc29384a70102 0x1872077c0b30182) (w 0x149c25341ad82a6 0x1aa416d41c58166 0xd3c18041fd85fa 0xa1619f80df0862))) (q (q (w 0xbc111822f0239 0x142414e829f084e 0xbfc34182890566 0x9341988424853b) (w 0xf2c2dd840904aa 0x13ba191c6a9018e 0xe9404481fd050a 0xc8c07781c5068e)) (q (w 0x2cc38b8101053a 0x13140778347074a 0x10d40e28079035a 0x1c5c2368495085a) (w 0x22404780090102 0x1252059c0b30182 0xe7427540ef8e2e 0x53c09a40b38166)))))) (q (q (q (q (q (w 0x7160b386a08203 0x2ce059839909d9 0x7f613f82770609 0x17540cf824d03d5) (w 0x4440fb42858812 0x2ce0598588853b 0xc1c181800f0e25 0xd3e0fe83728647)) (q (w 0x5542de8473094d 0x166c22f84eb00ea 0x1c5c21a80ef09da 0xe6402a804d006e) (w 0x16241588307073a 0x82a026c0b3017e 0x37409a40b38cc6 0x556086858e81df))) (q (q (w 0x4d40fb80dd0d89 0x6ec046870a8563 0xd0c1df4373837e 0x104606f84ea87ef) (w 0x35c06a80f904f9 0x6f40dd808d01e2 0x136026851e84fb 0x9c2216c07b08ad)) (q (w 0xf2c2f2427184ea 0xab612f82ac8863 0x112e245848f0941 0x189a208c411094d) (w 0x3fc20344578dc2 0x122e04081ea88e7 0x608a8001089d 0x48208ac15d0a85)))) (q (q (q (w 0xe7c079444f824e 0xb8416d40f3829a 0x142615b8674891f 0x111228fc21d0b99) (w 0x45c06d4543885e 0x142621a85088b07 0x16261df86350a51 0x13122cdc0530011)) (q (w 0x2a406045b18196 0x166e027859a8b6f 0x222e6c0990cad 0x49c10545cf8156) (w 0x146c259461d841e 0x194e0cf82088a37 0x10d4331c287055d 0x8a434446c584be))) (q (q (w 0x1c0617082d68df7 0xe4a2cec59d07b5 0x108c08f82a10736 0x47a389c531084a) (w 0x109c09483930736 0x1c4e389825905d6 0x1c5e2d88239096d 0x36a391c1c1030e)) (q (w 0x73c2d8848d0c3a 0x187639181b103b2 0x187438b8583041d 0x7640e787230362) (w 0x1c5e02980c08c3b 0x187630e859b0181 0x16c4391c23d0929 0x16c411d84a70c3a))))) (q (q (q (q (w 0x664329461d812a 0x1ca61d084a28ca7 0x532395c0cb0aa1 0xf62396c0ff01f6) (w 0x147c23f43d98b3a 0xf6421184f309da 0x12dc03f842f0b86 0x534095812d0186)) (q (w 0x16c411c80e90736 0x147e39581dd039e 0x147c2cec6e9096d 0x2f430e85b10472) (w 0x16c411e84950c3a 0x1cac0ec81cf01b6 0x36c08b87228a3f 0x1cac0e781d90a3e))) (q (q (w 0x16c411c84b70b62 0x5404c86d6839f 0x2a410280090382 0x9ba0ecc07f0052) (w 0x1c40e080eb0742 0x1cc183830304ea 0x167228fc0910012 0x16f230ec4950482)) (q (w 0x70428f835f86be 0x24039830700e2 0x3ac02c451f8122 0x17041df47238646) (w 0x131411c859c8e57 0x1cac1e3853c8e5f 0xb6c30e8433085e 0x1c0e1830905be)))) (q (q (q (w 0xadc154453d8362 0xe6c27684d308be 0xc1412e861d0742 0x3340eb84350a7a) (w 0x14f6048851f0e5e 0x3ac397c3a10e29 0x14f4183835f0122 0x146a1afc0910362)) (q (w 0x56c068448d891a 0x1cb40a6825101b6 0x7040cc861d0a37 0x8c01480a106be) (w 0x8e04881cf0a3e 0x7021afc1fd06ed 0x15c19180750296 0x149c048804f0012))) (q (q (w 0x1252011c39f0046 0x8c25b851f8482 0x3a40cc81c08047 0x14f60e7848d03e6) (w 0x123402981210299 0x3540e980ff01f6 0x2b4060461d8006 0x1254002800300a6)) (q (w 0x14f425b80c70482 0x14f601180910c3a 0xc1400b83110135 0x4a416582be8e63) (w 0xe8435b8121051e 0x4860a6839b0b82 0x170435b828f057d 0x4840bb82cb025a)))))))) (q (q (q (q (q (q (q (w 0x1cc405a80b104c6 0x14c060800301a2 0xc0c20083bc8163 0x2b406280b08243) (w 0x19f4060839b0742 0x75c24680e900a6 0xc002861d0a7a 0x8e0e780910046)) (q (w 0x1cba058c23f094d 0x8fc25b4177873e 0x1c5211fc023094e 0x1cb407942bf85a6) (w 0x6640cf82068a7b 0x1cb4079825103d6 0x2ec004811b01e7 0x8fc0e7808f0122))) (q (q (w 0x54382461d8b36 0x33422f46b78b52 0x56c06d472f8aa2 0x664102851a8e67) (w 0x1cbc00480e90382 0x187406080ab0146 0x146e11f81cf0b36 0x61c0e08145041d)) (q (w 0x1cbe0a4820c8c3b 0x116c11d845d049a 0x224060804b0c3a 0x116e11f851b0152) (w 0x30222ec08f0e2d 0x117400480890292 0x189228dc23f0236 0xb34319461d8ae6)))) (q (q (q (w 0x1cd607481c08e2f 0xc1400b82810135 0x1cde21a82a88137 0x134c39b82b709d9) (w 0xe840a3809b04ba 0x2422d805b0736 0x146c05e80bb0152 0x3ca04dc23f0236)) (q (w 0xc055804f0a4e 0x117405180d081e7 0x3cc22d805b0012 0x146e0e7823f0136) (w 0x2402980e90299 0x134c21a861c8e6f 0x7bc0c984010e3e 0x194c10482cd05be))) (q (q (w 0x17042d480150dae 0x1174396814d0742 0x1cdc12680c700a6 0x8fc079851b04a2) (w 0x83230ec09b039e 0x1cdc30e853d017a 0x3cc28d8251049a 0x146e0e7823f0136)) (q (w 0x22406081310a71 0x198c28d823f0152 0x9740608037086a 0x2a41038075060e) (w 0x8fc04d824d0112 0x1c8c34545398a36 0x116c02d8551000a 0x30402b809b01e6))))) (q (q (q (q (w 0x146c044823f0152 0x83a02dc1cf0a72 0x2a402d80f380ea 0x16e11f809b0a36) (w 0x26e05586b70011 0x125422dc23d0989 0x2229cc05b0a37 0x1876020853d808a)) (q (w 0x129a331c1e101b5 0x75c35bc4950486 0x302391c05b0a72 0x1c2c30d4737801e) (w 0x1cde04787368c37 0x832384c0890e11 0x8fc00480ab0232 0x36a39cc539049a))) (q (q (w 0x1ce435b81d3039a 0x47a39cc53900b6 0x834105818703e2 0x1ce40548007039e) (w 0x934391805b047e 0x3b41a147398a72 0x1cee0c485c30b12 0x1cda1fcc30907f1)) (q (w 0xb6c16f83050c0e 0x23c0028435059a 0x181c1fc85f48c0f 0x1cec27783c90ae6) (w 0x10bc27884f30d6e 0x16c11f81c30866 0x23c29c80c70e46 0xb9421243f98e72)))) (q (q (q (w 0x170c13a85930636 0x181e2d485f5060e 0xcc406d81290c91 0xc6c0c482550412) (w 0x1cee00282df05b6 0x70424784470849 0x1cec18280150b86 0x140e981cd0c0e)) (q (w 0x16c0e786b7011e 0x14e412680c70e46 0x8fe11f83f90e72 0x108a1fcc3970685) (w 0x4fc32945398796 0x108c15083928c0f 0x8ec23c4723884a 0xa1c1c0447588ea))) (q (q (w 0x133c11d84b08e73 0x1cf619e837e8e77 0x57c07180470299 0x196414d8330808f) (w 0x9fc30740e385d6 0x1d0620384090e7f 0xf7417382570c21 0x95416546118e82)) (q (w 0x88c12942c98592 0x108c07184268597 0x19d619c867481c7 0xdde1d7839706ed) (w 0x1d0e1eb82250845 0xb2a3a2c1e70595 0xb3c1db474782da 0x1d2e0f384068e93)))))) (q (q (q (q (q (w 0xd22162c2c504b5 0x14137434987d2 0x1b922e4c2db0b92 0x9fc1bc474d8d06) (w 0x1a82083c403020e 0x158c279437983ae 0x14de29b84c48807 0xdd22b1c1d70375)) (q (w 0x102a3a7c399073a 0xc2c236475183ae 0x1d40ca475389e2 0x1d5e0ce83b90eab) (w 0x13123acc25f0699 0x1d4c26f475b8472 0xd323afc1d70ebb 0xc140df825d01ba))) (q (q (w 0x13c426f83650046 0xc243a984eb09da 0x150c27940238866 0x8bc1a6c57309da) (w 0x67412980db0422 0x6fc0de80e10286 0x2ec01181d70c3e 0xe7c1cd8309018e)) (q (w 0x150e0ce81ba8047 0x1d6c05881f50045 0xc0413b85f88047 0x16e02d875e8ec3) (w 0x6f402780750011 0x244293845d0606 0x3040a581be8ebf 0x93c2da82348ec7)))) (q (q (q (w 0x8d408a8252846b 0x6dc0ce81950796 0x16d61a183c4846b 0x13ca3b2c39b0c21) (w 0xf1c217847f0226 0x1d7c3ae861f018e 0x1d6c058805b0046 0x8bc06d41138612)) (q (w 0xf5c0a182530ecf 0x8d40dd80e10226 0x7d43b18087017e 0x1d7c3ae861f018e) (w 0x2c43ad802300b6 0x8bc12940238612 0x8c24a405b82b2 0x8e42d840238482))) (q (q (w 0x1ba429340238046 0x8d604385708227 0x16dc00480ab0181 0x16c621a86328ae3) (w 0x82c106811b0e15 0x18ce17e863e8b6f 0x18c2247c073091d 0x10e43574631887a)) (q (w 0x111621d84448873 0x1cd231fc3370d7d 0xce42ff46af8126 0x19fe002867e8bff) (w 0x6b20abc44302ad 0xcdc19241ad8476 0x1afe11e8136866f 0x1462179c33b05e5))))) (q (q (q (q (w 0x10ec0d74735847a 0xac612082b0835f 0x15f2327c3ed0c9d 0x1c335443f887e) (w 0x6b622181ac8afb 0x1cd2335c339086d 0xfac21b47358886 0x1d7e09483928eb7)) (q (w 0xa323b1c1f10d41 0xf7c1df402b8056 0x3a433e43df8c6a 0x113e227814c8ed3) (w 0x94a3b5c1f104a5 0x1dbe0e6876d845a 0x6023b8c1cd04a5 0x17fc2604181810e))) (q (q (w 0x1c5202bc0c100ae 0x8fc0de800900ea 0x1dd603881948ee7 0x1dde0ca800501e1) (w 0x1de626e825f09f5 0x9043bdc39b0929 0x1dfe13783048efb 0x1d023c0c00b037d)) (q (w 0x1cc1e2478381d6 0x6f40ce87748f0b 0x1d9c3b247758182 0x1b4c28f839f01c2) (w 0x68c05881d703ea 0x1d941e5834c8ecb 0xc623b2c0c70422 0x35c04886d30dc2)))) (q (q (q (w 0x17043c18375037e 0x1254203827f073e 0x7d406587650c3e 0x19e405881d70482) (w 0x132a3b2c0b10efa 0x166c0c5807100ae 0x8e43b284c480af 0x904143853a8ecb)) (q (w 0x19841de47878472 0x17fc19b84cb059a 0x17042668023013a 0x7d4246839f098e) (w 0x1e1c11c82410a76 0x10d421985e68cc3 0xe7c263825f0046 0x90429d81f5091a))) (q (q (w 0x15c0e045e78472 0x19842f380c10296 0xe7c26380b10046 0x15e11c81f5091a) (w 0x3040bb809d0e2d 0x2440df814b01d2 0x14ec02b84c3047e 0x12340588241086a)) (q (w 0x8e4264823903ea 0x14b202bc7650efa 0x13b2296c433085e 0x10cc2f545e78efa) (w 0x14b42784661886a 0xe7c27587650046 0x113a296c1c30bce 0x14b40df8253017e))))))) (q (q (q (q (q (q (w 0x14b602b80b103ea 0x134c2f5c5eb09bd 0x13ac01184350866 0xa4060852700f2) (w 0x2c4296804f029a 0x1b52296c3a1073e 0x1d6426946d58046 0x1d6628784eb09be)) (q (w 0xadc3c3c3a109a5 0x1c3b9478988be 0x10cc3ac4773810e 0x14ae219852a8eb3) (w 0x3743b287730eb1 0x2c429680eb01d2 0x1c523acc3a10bce 0x3ac07480910e0a))) (q (q (w 0x9bc12b82da8e0b 0x137c04887150e0a 0x2c429680eb01d2 0x13ba382c7590742) (w 0x1c1427584d30bfe 0x2c429680eb0046 0x97c29547058742 0x179c06e84eb09a6)) (q (w 0x2c429683a101d6 0x36a2f3c76509e2 0x94c108834d00b6 0x8fc04881bd0306) (w 0x31c29680e10efa 0x137c058870500ae 0x15e12084950bce 0x101a1a6c35d077d)))) (q (q (q (w 0x3340ba452d86ce 0x222f3c0d701b2 0x147a382c37301d2 0x58426247598f12) (w 0x147c02b82390eb2 0x117c15b84d28eb3 0xcde1678336856f 0x1d96203819d0379)) (q (w 0x60c1e787830375 0x1df60e681148ee7 0x15d429d4789898e 0x1e2411c87590482) (w 0x15c058851f073e 0x1e2611c823f0986 0x1e223acc7590ae9 0x147c02b80b10efa))) (q (q (w 0x19be043866e8efb 0x90611c82410a75 0x3a438a87570f05 0x7d404881bd037e) (w 0x14ee1d2851f0162 0xa9c29d87590985 0x90611c83470482 0x8e4120839f098d)) (q (w 0x1df411c84cd0a3e 0x133605d81be8483 0x14ee277863f09bd 0x1dcc04880790046) (w 0x15c0ae815901b6 0x147c1d282410efa 0x36a3acc4f10162 0x13c43c18773833a))))) (q (q (q (q (w 0x5743ac81bf037a 0x2c43be824102b2 0x9061d2851f00ae 0x143c275833f0695) (w 0x9041fa843309de 0x6fc0de80dd0306 0x147c05881cd0e32 0x15c0ae815901b6)) (q (w 0x1c5c18347598a3e 0xe84260825f0986 0x14ac12e80c1013a 0x6fc26380dd0282) (w 0x2c411c84350e32 0x9043ac851f00ae 0x70407584c68283 0x7cc36a819906ca))) (q (q (w 0x5040e181cf01fe 0x15c05882390eb2 0x15e12083f50a3e 0x10cc26985eb09d5) (w 0x8c1cf83a1086a 0x15c04880790a3e 0x8fc0de40238162 0xe6c01184ec80af)) (q (w 0xb8c18140238a3e 0x76141801c8163 0x82a0a0c16706f1 0x87c06c856f0c52) (w 0x9060b685988473 0xd0a141c1890b11 0x1a7a1fac3df01ce 0x19c221ac38d07b2)))) (q (q (q (w 0x82228fc6a301f2 0x36a295c14d0362 0x564350459982fe 0x18a619f83b68bd7) (w 0x87c2b7813d04a5 0x79c0ae82528adf 0x1c5e10e84448dab 0x81a38cc1890411)) (q (w 0x440de4759814a 0x6f23bec1890ce2 0x4600880e50b32 0x10921ecc3d90845) (w 0x16aa3c4c447091e 0x16ae181830704ea 0x1c8c1ec86bd07b5 0x1e023c6c1a10f17))) (q (q (w 0x9e4205400d801a 0x5fc1ee427b84f6 0x1ac0de47818312 0xf623c7c187040e) (w 0x16623c8c78b025a 0x1e4e0de81bf01ce 0x1d423cac1ff04a5 0x1e661b787978d9e)) (q (w 0x1e6e20386cd0815 0x198a3cec1e706d6 0x36a331c4070e96 0x17d23a5c1d103b6) (w 0xf7636683dd05c6 0x10223cfc2250415 0x23400441eb83d6 0x1e8e31783c08f43)))))) (q (q (q (q (q (w 0x6f40cf80fb01b5 0x74c06d47a58382 0x7ee01181fa8f4f 0x148a3d4c0910631) (w 0xcfc37a47ab8046 0x101c1eb80da8deb 0x17dc1298167075a 0xa76011829c8bef)) (q (w 0x17dc3b3c22d0ecd 0x42c3ba80f48f5b 0x1418c801b0112 0x96c16180590196) (w 0xebc15c839b04f6 0x10741e583d5072e 0x1400384070816 0x5b42fb836f0446))) (q (q (w 0xf2c203401b8f5a 0xe0608883808573 0x1c523d7c28709a5 0x1ec6001802f017e) (w 0x240478737060d 0x1c523d8c2db0f62 0x2ec16d80ad0006 0xb1c18c829f0f62)) (q (w 0x9ec14a840b023a 0xf541cb83af0736 0x32c1cc8407083a 0x17dc118822f0446) (w 0xdbc15c801b02da 0xb0c12d401b8f5a 0x10741ea83af04f6 0x1eb41b7816d0bee)))) (q (q (q (w 0x4742f787ac823b 0xe3406d401b8036 0x47600d81e703c2 0x15e214ac2230411) (w 0xa7e12183f101be 0x108a163c64d0035 0x31c19845798446 0xffc1d7829b07aa)) (q (w 0x59c00d822f0846 0x6aa2f7c11d058e 0x109a0d5c17d07da 0x474163822f0bde) (w 0xb1e0118618823b 0x197a0fcc02303f1 0x21c38245ef830a 0x1eb601184368bef))) (q (q (w 0x11662d084590991 0x13fa0b9c0ff02e5 0x1c622d0c4430882 0xf023d8c2210232) (w 0x170408f47b38312 0x16ce06c85b28f6b 0x6ea10cc2190435 0x180c1e2421b8b32)) (q (w 0x18d416b47b78316 0x78420447b9878a 0xb8419847bb879e 0x15de01185768f7b) (w 0x18c23dfc3cb0849 0x8c33b463182a6 0x7da21ec215087a 0x19de0be81f78046))))) (q (q (q (q (w 0x63a331c36b0cc5 0xd141b047c180ea 0x15de10885768f87 0x1842161c2c30589) (w 0x1392162c741033a 0x9fc35344e587c2 0x1962353c44d0572 0x113415c87bf04fe)) (q (w 0xdd413f84088f8b 0x197a3e3c68507ae 0x11241c447c98306 0x66c0cf81ba8713) (w 0x1f2e07086d28893 0x1f3609c80dd0da5 0x140a35fc03d0d7d 0x19b23e7c3e507d6))) (q (q (w 0x49c11b466d8236 0x11ea11bc20b041e 0xbac3c047d1843a 0x1f5621d84ec8fa7) (w 0x1f5e1f983ef0951 0x101c172827f0631 0xc6420547d98812 0x71c36e84648fb7)) (q (w 0x71c0e4846688cb 0x119c11e8462838f 0x119e1e586268393 0x5be0b4816f01b5) (w 0x140235fc1510d7d 0x7e2241c483043a 0x27c23d41f982f2 0x1f7607386d28dbb)))) (q (q (q (w 0x92406e81c3037d 0xd9c20542498272 0x1f8607386708fbf 0x120a3f1c5990bf9) (w 0x1e7a241c2450a32 0x9ba28cc0db0b32 0x44415847e58006 0x1fa63c084088fcf)) (q (w 0x13963e784e509cd 0x1f3e1a180ed0011 0x135a0c2c1850415 0xfc425247eb870e) (w 0x101a252c7d709c2 0x13da0f4c1e906d6 0x13862b684e107d6 0xef41df80750a5d))) (q (q (w 0x1f5e1e7852c8adb 0x18a23f6c66b09a5 0x112c21b47ef87d6 0x1fce1e784068fe3) (w 0x109a3fac33f0e91 0x49406d47f78662 0xfb41f484a88ff3 0x1e2c0b680da8953)) (q (w 0x8bc21a47fb8446 0x36411687228ffb 0x117c01e85228fff 0x3640ba452389a6) (w 0x25c0df480181ae 0x201608182ca9007 0x10e2403c16704a5 0xf9427f44398ae6))))))))) (q (q (q (q (q (q (q (q (w 0x28c10643e589c6 0x202e22486d29013 0x105e26e87eb082d 0xae4226827f0e9d) (w 0x1b841b883188e9f 0x1efa406c2b9089a 0x203e1e587d90ece 0x1c523fec0d90ff9)) (q (w 0x20460df8307002a 0x12f2409c757080d 0xc6a25cc4b907c6 0xfd430044bd84b2) (w 0xd741a143f581ae 0x170c0eb8283102b 0x2240bc189037a 0x13da40cc08b0126))) (q (q (w 0x140a27bc3e107c6 0x1d943cb481b87d2 0x13dc21b476583ae 0x1f7606b87dc903b) (w 0x1f8e0eb81410fc5 0x13de27b881b09f1 0x1e5a11cc17f0471 0x206e0eb823906ae)) (q (w 0x9a4333810706c1 0x61c0d881190012 0x10da083c20b041a 0x35c3cc481f89ee) (w 0xf8427f479983a6 0xfa427a482189fa 0x1362412c4fd1047 0x201a413c4d507d2)))) (q (q (q (w 0x9cc0714807845e 0x8bc1c68167075e 0xd7c1fc87c901b6 0x1d1a139c397023a) (w 0x18cc1de435f83a6 0xd5c1a881bf0e8f 0x20a61e582b9089a 0x1132365c6cb0e45)) (q (w 0xc6a3a3c3cb0e8e 0x20ae181830704ea 0x16b2416c3cb0e81 0x144412a828d851a) (w 0xc13386d70636 0x17f407c82528b5b 0x2c41ed482f8376 0x16ac21240b18b26))) (q (q (w 0x3e42cc43db8162 0x164e16581bd037e 0x1d1a418c1d71051 0x1e643f148338686) (w 0x4c17f826c906b 0x3be08880ee85ff 0x1d4241bc12d02e9 0x68c33c483986ce)) (q (w 0x1844369483b9002 0x20fe00a80f0907b 0x1dde2fe87770da5 0x754226882d1005) (w 0xc5418986269007 0x11341e5880306a2 0x75400d81d50572 0x151411c80da8037))))) (q (q (q (q (w 0xc5633880e70312 0x19c411c835d07bd 0x9ec07145458312 0x1c337861a9007) (w 0x4c41d14195832a 0x1e5c41d84068c37 0x2407683728cdf 0x21061ca83ae9077)) (q (w 0x14fc18c825504f6 0x5042b1851f06de 0x24403f81d70fc6 0xfe440b83df0c6a) (w 0x210e0c483970472 0x1e4a41ac3971069 0xa5c01541c5838a 0x76084801c8057))) (q (q (w 0x116202bc09100ad 0xcec15641098262 0xaa619c82a8852f 0x1e72156c11d0ff9) (w 0x4743cc433b81ae 0x10d606c843488b3 0x1e92216c3e70859 0x6343d14799824e)) (q (w 0x1e5e0eb87968f3b 0x148a157c339055d 0x8c0d545238046 0xce619c86f28357) (w 0x10da0e6c1cd0add 0xacc1d1456f847e 0x9d413d8009005a 0xc543a083cd0632)))) (q (q (q (w 0x83c338877d0a7e 0xb60c4820b0442 0xb42a2834307bd 0x2fc05d820b043e) (w 0x62406581bd0c8e 0x82c05d8816805b 0xb60c4802d049a 0x9d635081250b8d)) (q (w 0x86e19d881b0435 0xe8a04dc0910135 0x61c083800900aa 0x8341058643004a) (w 0x1fda083c5270122 0xf5418c82550ebe 0x36c08184070816 0x31c111866504ea))) (q (q (w 0xf3608e82cb0196 0x1e4229fc12901b5 0x20043b845459002 0x20543dc4643845a) (w 0x82c05d80a90382 0x2032379c2230312 0x1d7e414880f0686 0x16aa3d1c125023d)) (q (w 0x94c1508107091e 0x15141ec8345084a 0x88c32180910162 0x3b42d683a2820f) (w 0xa438980a90012 0x6242e187190416 0x3340488223020e 0x1e9c2c941078196)))))) (q (q (q (q (q (w 0x35413984348b57 0x9ce11182390b56 0x16ae0de87551021 0x104c02e80af087d) (w 0x134c15b8619007a 0xf24098850708be 0x15cc21f405d870e 0x31c27784f109e6)) (q (w 0xb1c25b40af89da 0x4c427680af005a 0x134a057c4f30a82 0xb3c1bd44138bfe) (w 0x13bc1e484df0ae6 0x150427880c709e6 0x10fe04f81fa86f7 0xdec4218451096d))) (q (q (w 0x11fc09884f3015e 0x151416540af818e 0xbca1bdc0cd0446 0xe741b084d304ba) (w 0xb3c1fd83630a1e 0x14fc10481b1068a 0xf641bd81c303a6 0x32c3a984f10446)) (q (w 0x334276864309de 0xdee3d684b685e7 0xb2a179c13105e6 0xd7c06d43fb83a6) (w 0xd7e11184350472 0xdea2a2c363075d 0x150409882f306be 0xdea179c0af09be)))) (q (q (q (w 0x150405782f30de6 0x4a43fd83fa815f 0x88c1ec86650a7e 0xdfc099834a85e7) (w 0x2ac13a4133867e 0x75c1ab821b06e6 0xd8c21b813309d6 0x20d4276866f070e)) (q (w 0x4c427784f303ae 0x9f41cb84ec8437 0xa7415881790a0e 0x86c25b82170222) (w 0x75c06380cd08fe 0x86e09884f3015e 0xac198829b0565 0x4b400a83a30c92))) (q (q (w 0x2ac2c981bf1076 0x2ec05e859d0152 0xf540fa80c7079a 0x88c0eb82cb0d96) (w 0x8c077427d823a 0x75c13e84b70da6 0x47427685070c86 0x33409880af0436)) (q (w 0xdec421802c8437 0x1d7a016c1310436 0x75c10d802d0036 0x141c158401b815e) (w 0x11fc1cb821709da 0x12dc08880c7019a 0x13cc0eb8131062a 0xfbc27784eb1062))))) (q (q (q (q (w 0x2bc26f801b07d6 0xe1c09984368037 0x2be1948476805b 0x13c4277843909e5) (w 0x35c08187968267 0x9f60ae84948437 0x6fc0ff80bf0299 0x125407086d30376)) (q (w 0x6c13e825301ae 0x6dc103427d83a6 0xd2e266820c862b 0x3a42b880bb0629) (w 0x4fc3c7859b0696 0x207c01184b704a2 0xd2e0c38008862b 0x13c05e8053040e))) (q (q (w 0x12da1abc1170a56 0xd5c36083638046 0xc543b8825301b6 0xe7c00d849504fa) (w 0x36a18ac01b092a 0x20721abc21f0442 0xe7c278835706c6 0xc5413e801b092a)) (q (w 0xf7c0e6867084fb 0x12542e08283062b 0x9f400d83630312 0x12541cf851d086e) (w 0xfd42fe427d8036 0xd0c0c482830736 0x13cc287802c86f7 0x13dc27784ed09d6)))) (q (q (q (w 0x141c276402d892a 0x8e41ef43cd819a 0xb601681890686 0x1c14074804f0225) (w 0x15c11f8187037e 0x9f421b80578122 0xc521fdc4f7005a 0xd0c1fd82830312)) (q (w 0x3e43bb402d805a 0xb41b143158da6 0xf8c275402d886e 0x2440de402d805a) (w 0x10e61f187ac87f7 0x1f2a016c02d09e1 0xe7402e44cd81ae 0x10cc066847f09de))) (q (q (w 0x143e2ec84ee80bb 0x13cc24a802d00ba 0x176016839f09da 0x11fc25b82170265) (w 0x74c3ee413389e6 0x36c3d880088a83 0xfd411c80930116 0xfd60c4839f102e)) (q (w 0xf3425b839d0a45 0xfd41e6c495019a 0xe7c13e802d00ba 0x12da016c0c7005a) (w 0xb4278405d8a46 0x2042291c399005b 0x13ac19f80910af6 0x13bc1e485230ade))))))) (q (q (q (q (q (q (w 0x13c4279827d09ee 0x8fc04881c48793 0x9f401683c90a1e 0x4ce27880c70266) (w 0x12dc279845108fd 0x184a1e4c495038b 0xdec1e44451866a 0xdee0638133005a)) (q (w 0x71624a80c70389 0x7121e4c14f0f55 0x9f4099837b07ea 0x7160e984cc8267) (w 0xb6016839b0265 0x70c0ea85a308c5 0x8e43c587910d42 0x127424c83650446))) (q (q (w 0x125c016801b0926 0xf6a099c4f70036 0x14fc14a81b30f12 0x1e4406a86a1071e) (w 0x8e4179878b07b2 0x4ce01681330446 0xb409981070de5 0x23413986f28267)) (q (w 0xf14014862b0012 0x62438c83430416 0xb4111813306be 0x14fc05e852a8267) (w 0x1dc40e983d905e6 0x6e20eac2230596 0x16643cf81cd0176 0x9440ac815d0f22)))) (q (q (q (w 0x4cc016822303aa 0x45c30080da8373 0x1c641a1865f028e 0x4cc1cd81b90312) (w 0x13c2099c02d0446 0x4cc1b184eb0a2a 0x6e604f83388267 0xb4083801b0929)) (q (w 0xb601e81368037 0x6c1e6410788be 0xe5c099839f0266 0x4f4104401b8266) (w 0xb9c41541338376 0x1ad40c5808b0782 0x72c39a41cd85a6 0x19c40a385e083ab))) (q (q (w 0x1704395828307be 0x144c2e141478312 0x22c2de42738312 0x1534004427d830e) (w 0x8f424c42f3846a 0xd0c3dc435f8992 0x834114851886cb 0xf3602580d086f7)) (q (w 0x14621b2c18906c9 0x3421bdc37b0232 0x30402080250dc6 0xf7e1a5820a87b7) (w 0xf021fac1890f71 0x13c29343c185a2 0x126603f80d088c7 0x1dfa05cc2ef0171))))) (q (q (q (q (w 0x1c5416d825705be 0x62c31583c485bf 0xf7e36d83de85df 0x1e12266c0750c05) (w 0x804129450f80e2 0xa0e141877c8a27 0x83a28cc0050e0d 0xf441e045238236)) (q (w 0x62c16983c48783 0x14ae39681f287a3 0x142a059c1870165 0x4440fd450b867e) (w 0x2440c864a83f7 0x2ac2a4456f868a 0xaf2089c1130312 0x16e41df42bd8112))) (q (q (w 0xf0a2a4c4090baa 0x6aa1e1c2e105d6 0x85422241ab80f6 0x166e02a80c08af7) (w 0x128221bc04d086d 0x2c18241c7838e 0x134312400b801e 0xc14005826e8b47)) (q (w 0x19aa005c0910a4e 0x55c22f426f87e2 0x13142bd84ec8b5b 0x16e606383328af7) (w 0x1eb2163c04d058d 0x44435f45d9809a 0x95412b832e8c03 0xe0c320831c865f)))) (q (q (q (w 0x1341438111053a 0x180e19e84508707 0x1a3a309c33909a5 0x2d4005464186de) (w 0x19be169818e8c97 0x1a3e26a83f10945 0x1a8620283530779 0xef41df81e10cdd)) (q (w 0xc0230fc61f0812 0x8541c1466f8d42 0xe0e1c384ec842b 0xc6a1c3c3e309e9) (w 0x1312350c2e50186 0x134c1cd8495042a 0x149a10ac3270af6 0x16e410a457b816a))) (q (q (w 0x84c0fd421589e6 0x7ee26086dd08f6 0x1c3223dc0230cd5 0x16e615e83030122) (w 0x15ac10983e3090d 0xc7e026831e8427 0x121e2b085a10991 0x24405687e50609)) (q (w 0xc9c312400b8016 0xe7c24a4561809a 0x11fa0fdc1fb0ad7 0x1ebc30a41b98372) (w 0x7ea2d0c04d08fe 0x11ec26941b98372 0x954005852103f7 0x6e41a1865d0662)))))) (q (q (q (q (q (w 0x159c0fa8215064e 0x98432c41b9857a 0x19ac2ab8091060a 0x6e401184d30ace) (w 0x10e426d41b9842a 0x15842b384d5009a 0x6e41a185b9059a 0xe1c27f41b983ea)) (q (w 0x84e0fa821284c3 0xc121c3c2550d61 0x122a1aac09106aa 0xd4c2f18305033e) (w 0xd5429785590782 0xf2c2ea8405089a 0x14bc1df4355857a 0xaf41aa83430016))) (q (q (w 0x7d41c3844d0796 0x176a15ec2150372 0xd0c3b083bf05a6 0xaf432c836903fa) (w 0xf2c202844d03ea 0x129a0dcc2150372 0x2c0c742bd87e2 0xefc32e85e3045a)) (q (w 0xe5c1a183bd05a6 0xe1c10a81b903ea 0x134c2ab847a8017 0x63e2b2801b0aca) (w 0x2e0dc800b009a 0x2c1aac0c70371 0xddc30b83ae8017 0x5b40b380da8873)))) (q (q (q (w 0xe1c07184398872 0x2c1e9841f0836 0x19aa005c1b9042a 0x11ee269841b8aae) (w 0x1340dc800b031d 0x63e08884948017 0x96a005c3550015 0xa841b483530b7e)) (q (w 0x187c3b385390686 0x2c1e584050baa 0x2e10a81f50372 0x13aa0dcc3270b41) (w 0x7ec1f18353872e 0x15ea1aac56709e2 0x12540a981110b1e 0x155c1f184eb073e))) (q (q (w 0x13b4278802303f6 0x6e41aa8487098a 0x7ec06381b883f7 0x85432c81b883f7) (w 0x2e00581fb0622 0x156c2828441099d 0x7ee246866a8373 0x51c2f281890bf5)) (q (w 0x8563e884dc828f 0x12d425f85dd0975 0xc041ad845086ab 0x1d441b787e287c7) (w 0x114608980088883 0x199a243c66d0d85 0x149431640838106 0x3b404985c28917))))) (q (q (q (q (w 0x2960528008891b 0x156e38c86990052 0x7ee25a84b903f5 0x148402681b90fe1) (w 0xcd41cd81fb028e 0x2c1cb81b90686 0x7ee00584b6828f 0x9be275826f094d)) (q (w 0xe6c22584d30a6e 0x2443064561872e 0xcbc2b0864b0312 0xe5c1a1814703f6) (w 0x13418e41478666 0xccc0638146863b 0xaf615e84ea828f 0x168c16686030bb9))) (q (q (w 0xc9c25a84bf0976 0x179420f855a8ac3 0x2dc31d457b891a 0x51c2b083e30776) (w 0xcbc350800b0666 0x6e423d432f8666 0xe7c197857b0896 0x51c199800b0ac2)) (q (w 0x13cc2ee84ec8373 0x13743f5837e865f 0x19b4052848686ff 0x834086837e87c7) (w 0x128c0d6846886ff 0xcba23dc4c109ae 0x156c24a847b067a 0x23c183432f8626)))) (q (q (q (w 0xd5431b832f04d2 0xccc0dc839f067a 0x1a52197c00b028e 0x13ca243c20b009a) (w 0xeec24344a38706 0xcf41aa832f059a 0x105a197c00b028e 0x39c0dd43558a6e)) (q (w 0xcba1ddc1890e96 0x292197c333016e 0x3dc10c40a5814e 0xd0408c845301b6) (w 0x1bac106837f0012 0x13741a383b1014a 0x1bb423d84450106 0x124426b84c109ba))) (q (q (w 0x29e246855a814b 0x8441aa40a5814a 0x41a052c327014a 0x3141068109021a) (w 0x294083c4950146 0x12dc053844b096e 0x41c23d40a5816e 0xc4c2ad844b092a)) (q (w 0x4240aa80c0814f 0x28c062808f041a 0x29c246844b092a 0xcbc25b80a5016e) (w 0xccc00581b9073e 0x29619980c7028e 0xf8a053c0a308b9 0x2205bc0a7016e)))))))) (q (q (q (q (q (q (q (w 0x2dc25b41078236 0x83a005c3330016 0x2c1d140b7820e 0x17e2005c147014a) (w 0x12aa052c2e105ca 0x13ca084c4f501be 0x17540f541478faa 0x55617082eb0d36)) (q (w 0x134c2ab85670cd5 0x9bc26941b98aa2 0x7ae1cf839b0aca 0x8661cb85650835) (w 0x88c39186cb0ec5 0x86610c84d284df 0xcc414d82a10871 0xd0c05283a30bde))) (q (q (w 0x864197c00b0446 0xe1c0fd81b903d6 0xb2a0f5c1b9018e 0xee411f8295027e) (w 0x19741c3831b0bf2 0xe7c1cd85c104de 0x2c0dc81fb03d6 0x6e406581eb0d6e)) (q (w 0x3020dcc1b9018e 0x3fc35341eb879a 0xc4c31981ea8433 0x19741de871f0b76) (w 0x7ec1cd839f0686 0x2c0dc83870796 0x2402280d083d7 0x152431980c107b6)))) (q (q (q (w 0xfe405283bd0e3e 0x7ec1c383cb072e 0x552022c00b0372 0x187402f415585ca) (w 0x36c15c8173020a 0xf6c29e417386a2 0xef438f86330182 0x894068828502e6)) (q (w 0xe8c1e585e30452 0xf2c0f5879d008a 0x55419882a30536 0x11600581b903f6) (w 0x2940aac6730bc5 0x2c0dc83cb03f6 0xb840aa40a5870e 0x17540f180a50cde))) (q (q (w 0x7ec0228313089a 0x11600581b90796 0x178c2dd82e10cdd 0x15e41508683070e) (w 0x7ec022811d0446 0x11600581b90796 0xd0c2a4809503f9 0x1a0c20283690f8a)) (q (w 0x196419683cb0456 0x14fc05a8664812b 0x1f142e9809503c2 0xcac115869d0cb2) (w 0x6e41e58045065a 0x16ca022c00b03f6 0x2408f877d03b2 0x107c34c87190052))))) (q (q (q (q (w 0xe6c1fc83d10bca 0x1a640148718812b 0x7ec24684508053 0xa400440a5808a) (w 0xe8c2f286af083e 0x2540c480a50686 0x1c5204ac04503f6 0x1f41e8856f06b6)) (q (w 0x1400381cd05a6 0xcba03ec045012a 0x15941cb839b070e 0x1f402281fb0036) (w 0x62410580b5009a 0x1f40fd8223008a 0xeec06d407d8016 0x2401482250452))) (q (q (w 0xf2c3d982d3091a 0x1f40fd84310686 0x140a005c00b008a 0x12ba022c3e707da) (w 0x11602284ad07c2 0xbda03ec04d0641 0x13417c4095809a 0x55602682f4814b)) (q (w 0xaaa0b9c04d0649 0x13431041b9809a 0x78e0268622839b 0x1d6a0f5c04d0c31) (w 0x13428a41fb809a 0x6e026801a850b 0x1b3c026c36f0d91 0x47406b836f03ce)))) (q (q (q (w 0xaae1fc83bc8547 0x36a00fc01f002d 0xf3c06d42f58306 0x97c04a42f78c4e) (w 0x88c0f0868885f3 0x7842c143218596 0xc9616587450642 0xcae0e885430811)) (q (w 0xd82197c2e305b5 0x9b61b5869104da 0xdd21a0c0930db1 0x61c3ac41fd83fa) (w 0xd561cf84f6868f 0xd86002862b0e29 0xaba1bfc7510035 0x17cc2de42af806e))) (q (q (w 0xf363be809a8777 0xf3e0c3806b041d 0xd2a052c2cf0149 0xf460df81bd01d2) (w 0x5321a3c227068d 0x76c0de43db8e06 0x9b6073826c87c3 0x6fa015c02b0565)) (q (w 0xf3604780a9079a 0xcda1f1c3270639 0xa1c0b94417850e 0x13b422184c482e7) (w 0x129a20fc3990837 0x10e627584ef053e 0x14dc3a186730845 0x13bc2ae847e8887)))))) (q (q (q (q (q (w 0x11461b784428897 0x10e2229c6530d11 0xcb42d0447b8e96 0x159c20f85370d06) (w 0x107c2694487864e 0x13bc1e58456891b 0x159c18485370bfe 0x1a0c22bc4df091a)) (q (w 0x76c29744918716 0xef40cc807501b6 0x12b62b385370ab2 0x159c20381c308f6) (w 0xe6c24a83f9072e 0x110a23dc4b70836 0x11ea221c56708e6 0x121c33d44738256))) (q (q (w 0x159c29b84570d06 0x106c1cb84eb07f2 0x1bd42774457896e 0x14dc25b84570796) (w 0x12541cb84eb0ace 0x123222bc41b0736 0x106c1cb84eb0caa 0x159c29b83cb09de)) (q (w 0xeb41d5844288f7 0x11441d744438836 0x1244228c41b0ace 0x14dc22b847b0886) (w 0xe5c27583f90ace 0x119c22544578836 0xcb425b848709be 0x1084228825b064e)))) (q (q (q (w 0x159c1d783fd04fe 0xe1422a841b07f2 0x108a196c53708ae 0xeb429b844308e6) (w 0x10ac2bf43ad8836 0x110c18a84a68887 0x13ac277833f096e 0x110e01e845e862b)) (q (w 0x1c92225c42b0b01 0xe6c24a844b0bd2 0x10041e3814f085e 0xeb41e584ef067e) (w 0x14dc22b8385065a 0x106c1cb84eb0ace 0x1a0c14b84de8897 0x34c1488293007e))) (q (q (w 0xed4031817b0712 0xe94207842b0766 0x13ac277833f091a 0x3dc2538495021e) (w 0x112c08686fb01b6 0xf1c1e58401062a 0xf5c20d83970736 0x115c1c2832d075a)) (q (w 0x123201fc5370ace 0x16042f440638886 0x1004277833f007e 0xcb41d683c70796) (w 0xe6c2758457070a 0x159c29b842b072e 0x19d4246403f8836 0xfa069c03f056a))))) (q (q (q (q (w 0xb0c22a841b0752 0x18c20d8537007e 0xdc0dc403f81a6 0x106c01f877a80c7) (w 0x34e23281c6807f 0xd0a07bc2cf02a9 0xf40dc410f86a2 0x13aa0e3c28702f7)) (q (w 0x10ac23684a70b16 0x1e40488291885e 0x125401f86570606 0x137c20d83970736) (w 0x131a149c2cf059a 0x125421583970a1a 0xb0e01f830104ba 0x130c18180910942))) (q (q (w 0x106c01f839b0526 0xb0a149c2cf059a 0x1254328865b0522 0x129c03c83b10736) (w 0xc0c0488657083e 0xf2c1554291807e 0x159c155c53709de 0xa4e166841b0526)) (q (w 0xb6429380910775 0x12540e184390c56 0x157c1cb839b0816 0xb0e29b8567007e) (w 0xe6c161862d096d 0x123c16d800700ea 0x159c01f855f05c2 0xb0c25b42d98a6e)))) (q (q (q (w 0xb6c03a80730c5e 0x157c1cd842107aa 0xb6429b8567007e 0x172416a42c38836) (w 0x108416cc3d505ab 0xfc20f85370c16 0x106c161836706da 0xfe423343158ace)) (q (w 0xc5417082d50016 0x14dc161836d06ce 0x159c20d803f083e 0x14dc256844c8587) (w 0x13ba16ac567007e 0xb8434382d506fa 0x36c275834307aa 0xdb41b7836704b6))) (q (q (w 0xa1c2b3841b0a6e 0x157c32a84ee85ab 0xd4c29b8567007e 0xe141c6838b05aa) (w 0xb0e20d85370586 0xd2216ac3970835 0x36c12f812b0a8a 0xa44213859509be)) (q (w 0xb54275833f0a6e 0x106c2b382c30556 0xa442ba84de862b 0x13ac18a82b50523) (w 0x159c16182ab05aa 0xa4427543158836 0x159c16182ab05aa 0x1a4c1d742918836))))))) (q (q (q (q (q (q (w 0xc541b78291056a 0xf8c20d8567007e 0x195201fc293050e 0xb54275803f070a) (w 0x106c2b382c30556 0x16f403880c0807f 0x21c003800500b2 0xfe01f848c8523)) (q (w 0x10da149c0ab06f5 0x67c36842ab807e 0xb560f087f28587 0xb5a18ac1e104a5) (w 0x1d40c9432d80e6 0xd9e36a80da8693 0x45c391819d0f16 0x3641eb872286db))) (q (q (w 0x8942f0842286fb 0x14b436687de8713 0xea6377820a8717 0x82c1e2850f05ad) (w 0xb86170832c875b 0xf7a196c3290671 0x19ca1d9c0e90dd2 0x3841d983bb844a)) (q (w 0x36c0cf81bc8767 0x1ba21eac0e10b32 0x73428043e381d2 0x1b1426b441b904a) (w 0x3042a984e3006e 0xf8c2e2841b00ae 0xf5411081270992 0xece1d980eb09ea)))) (q (q (q (w 0x45c10381b105e5 0x302179c3b301d2 0xbcc2cc8207028a 0x3a437483b301c2) (w 0xe7c412843685e7 0xe7c31484f48767 0x138c167843302f2 0xbcc2e184fd00ae)) (q (w 0x6a1eac2f30382 0xbcc304841b8aca 0x107c01f83b2883f 0xbce17985c307aa) (w 0x23400486e90a45 0x6cc1d9c2f3010e 0xc2c07b43d585e6 0x1fc048847109c6))) (q (q (w 0x13f417984ff00f2 0x3de1d981891042 0xece1ea85f705e5 0xdec30881a30f05) (w 0xbcc0db80e1040e 0x1ba42e280f707aa 0xecc08d839f0006 0x102c184863e86f7)) (q (w 0x83409580db0206 0xdec0dd814d02fe 0x13c27185c509fa 0xbcc03c80910dd2) (w 0x46c00180f707aa 0xab42b240f78766 0x1dc2179c03f0806 0x12dc07380db043e))))) (q (q (q (q (w 0x13ba1bdc0230d6e 0x9fc1ba43b387d2 0x1ae03586ac87ab 0x178a115c22b1011) (w 0xecc21b441f85ca 0x95c13f87e88873 0x5fc0c4879b06ea 0x114622c87e28897)) (q (w 0x136426a87f509a1 0xcfc275445589c2 0x11661f584ee88af 0x119608a87950299) (w 0x1e02052c25f0149 0xa2a05cc7d30172 0x18fc249428b8582 0x15a40aa42c18936))) (q (q (w 0x734261415585f2 0x116c22a815509d2 0xc2427083990582 0xe6c228807902f2) (w 0x6cc0bf838b0122 0x114424c41558312 0x6240bf838b0736 0xcc05c41cd8366)) (q (w 0xa2c0174033844e 0x5bc020803100be 0xc03f801d0156 0x7340bf80db0232) (w 0x10243c082590066 0x1e6c1b780db02aa 0x2ac0d9817f0312 0x116c21b401d8c7a)))) (q (q (q (w 0x138401f82c1005f 0x1e41cc82ff0f86 0x1904184811d0122 0xe6c00e829306de) (w 0x7631e81b70312 0x14ea017c03f005d 0xc6048818900f2 0x6ba019c8050525)) (q (w 0x13b427984a30422 0xcc225821b04a6 0x18f40d981890ea2 0x244270802f003a) (w 0x125401883090312 0x36a018c39d0742 0x2ac0d9817f04ea 0x11941d140338c7a))) (q (q (w 0x6dc0d9817f017e 0xc019826d003a 0x2440c483450c7a 0x10dc22c84de8067) (w 0x24401f851b00bf 0x2e60c480310066 0x57c3cd822b01a1 0xf7c09580db0206)) (q (w 0x2e408d804f029a 0x6cc0bf81890066 0x2ac03f8003036e 0x112a018c0310c7a) (w 0x13c1cf814d0206 0x6cc0bf81890f36 0x18f408d801d036e 0xce15b84ec803b)))))) (q (q (q (q (q (w 0x2e60ed836f0f35 0x2e40df87930589 0x5fc0c480db03b6 0x86436940b98062) (w 0x115c1da40bf81f2 0x117c01e85868257 0x168425b4155896e 0xb3c3f7415f8ae6)) (q (w 0x63c25b416f89ce 0x7360ed87e0835f 0x133429483e105ed 0x175c3dc863500de) (w 0x36a10cc1890bca 0x1f5a115c0fb0b0a 0x1e1c24a426d83a2 0x1d2426f428b8486))) (q (q (w 0xe7428c84ef08ae 0x134c25b859d0312 0x10cc01181bd02f2 0x2ec217801b03ae) (w 0x3f410c879a8583 0x87c1bd80db0686 0x75c12782230442 0x6ec105842f0036)) (q (w 0x8c04884b70062 0xb04217801b03ae 0x12dc0c381e48433 0x86406081bd001a) (w 0x8c00d81d70582 0x1254253845b085e 0xa2c39441e58516 0xe840f2421983ca)))) (q (q (q (w 0xb0634580088517 0x115217bc0530296 0x3a42e181c102f2 0xbdc06080a90012) (w 0x8c25a8057073e 0x1534145821903ca 0x8c14584b503ca 0x136c185863e85ef)) (q (w 0x15c268820f0062 0x136403f846900f2 0x12d408d80ab0b8a 0x23404380090046) (w 0xa2c0f2821905ee 0x17ac070859883cb 0x137a10cc1bf037a 0x141c2d2428b87de))) (q (q (w 0x33424a84b709da 0x84414e42f781ba 0x1b2a17fc4b7053b 0x85c15843458796) (w 0x444063847f09e6 0x19e40a781d7096e 0x19e440086d3068a 0xbdc066801b03ae)) (q (w 0x158c0bc82ff092a 0x1e1c24a82f70036 0x19403b421783ca 0x8b436381a505d2) (w 0x59433c406587ae 0xdc2c34165845e 0x125406e8775096e 0x39c3a0882d037e))))) (q (q (q (q (w 0x74c0f281bf01c2 0x141c3f384b68563 0x3e424a82530422 0xbde0e980cd01c2) (w 0x1b4c15c836b1065 0x74c06b82b105ee 0x51c10b41d389da 0x74e10b856503a6)) (q (w 0x1dda158c565042d 0x75c321839d0e9e 0xac40e980cd09a6 0xbfe1eb87fe85ef) (w 0xdee0eb805b01b6 0x74e15881d305ee 0x1eec16a873f0ac5 0x74c0a341838306))) (q (q (w 0x100c00d41d3842e 0x134c1cc81d2842f 0x5e41e3812a83a7 0x13ac36583b309de) (w 0x134c1ce851f0bd2 0x88c00d81d70cf2 0xaa095c78703a6 0x9d400686491006)) (q (w 0x3e441f80f1025a 0x17a401881bf0b26 0x19e40eb84d3073a 0x4ac2b281d30446) (w 0x86c225402b8f0e 0x75c33c882f0a3e 0x7ac17e828a8257 0x3f4308837f0bae)))) (q (w 0x36c05c83e10376 0x13ac1a1812b0442 0x85c0eb839d0472 0x134c0a384f309da) (w 0x3f60e9802b03ca 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531121683048928624328710),(5,133605495595214),(6,101167351849095),(8,6899911046515666509959),(13,136352395354240),(14,76171513956544093009338519),(15,4056972195766900522854823616430215),(17,516155),(20,1094478076094898315),(21,1139542660073578574),(22,2914864813214439653393),(23,12885868591),(24,1121499123834839191),(25,131955220938833),(26,774704907479539853),(31,1572993),(34,136355683680375),(35,788223404620783751),(36,7933036814230610911367),(38,1121528812863496361),(43,968376736504209471),(45,1139516820946280621),(46,927843787483775023),(47,133055269306430),(49,78620450742346),(50,5132066182200896750109936692953239),(53,103366643605651),(62,6174621722),(65,1040450275608043655),(66,972895730301067417),(74,531473140380385302),(77,73147945028910507017592978),(82,4353949571983289737238),(83,968376735967191175),(87,837755300987248698),(88,9150688575523980214422),(89,76471457997163262328856714),(91,6899884020518647644294),(92,9298280512273448853676),(95,42041886280970012701146392644845707433),(105,1116998272919207993),(113,1139540462124204220),(119,752135226591150127),(121,950362337122140307),(123,1080966727188471920),(126,1080970025723347022),(128,797171222059499558),(131,842269349062525062),(132,8855473083357954695207),(135,1908963),(137,8966085996559346000006),(138,106114953126063),(142,139104932995265),(144,75264598406562216347639958),(153,56826413432934087280435375),(160,9187564022332975931565),(163,16913399937),(170,6862837357201164984358),(171,563012080190840849),(175,138552291049628),(178,9335174003719402791057),(183,9150548896858610917426),(185,5503574042),(187,968389380350853254),(189,360331405865377809),(192,101167352160403),(193,75264598469620856327168181),(194,1094478076094881946),(199,11677425707),(202,40213325509441369353630309240347426950),(212,6825826766117115674662),(213,4243142982560129671193),(214,508942495712141337),(215,12483674155),(220,43985767317518),(226,8929093428670369226921),(227,43985767096337),(228,864786796167815192),(230,9187573050422951600297),(231,12416393279),(233,106115355828302),(234,544997681681260569),(236,64986662719836433367130265),(239,106115288629401),(241,70374583156791),(242,639039),(244,1121530463137374361),(245,68727396507710),(246,1116998273120780440),(248,1116994424628682904),(251,32989308665898),(252,98410317701146),(253,70376462409790),(254,8855486620552029077654),(265,74961887021007882399752251),(266,9298086840439994327101),(267,138555109679287),(268,7121285486749557317782),(277,842274846687944858),(282,102816686727315),(283,76169411027718040785748122),(284,869297544702107822),(287,14429921343),(288,1085473625686335657),(291,576496490458341424),(292,453131393819343980140637315086),(304,1117024664419229808),(310,9187573055923462529205),(311,626472622282310604104041676952),(312,1035947225669755014),(313,73450729886136376067539078),(314,869297544769151130),(317,136903225057464),(318,69521167570066619963170950),(321,76171477315281164759916679),(322,70376865194046),(326,7674777891947433508999),(328,8486430116046624153744),(329,1139513522344231051),(330,1139516821147631786),(331,463918595744325646),(334,103907808657455),(335,4243215040154167599151),(337,1121529364297031849),(340,5369356358),(341,12885868606),(342,1139543762806513837),(343,78620383592518),(347,113259362263121),(348,1139547611231748280),(349,116562259992721),(350,15436529783),(351,73450730012249808406995078),(352,6899906533568713670790),(353,136904768463029),(354,623997044361407791257462661287),(355,68727396507707),(356,131955422773392),(357,1139516821147680944),(364,5132066197919072448109942425632968),(367,73148498557346151113310342),(368,121510397894811),(375,8966153571994233585811),(377,136355683606657),(378,1094475326778867880),(380,4353895520541424082966),(383,1139547611030102197),(394,1121502422705283248),(395,136903761952921),(398,6174687306),(399,6174687258),(400,626472924439766858985140256938),(401,8486470663288824971407),(402,626472924439766858985140256943),(405,1121515066753458342),(406,68724778573850),(407,134706416476306),(409,16913244316),(410,133605831188693),(411,63227757674522),(412,6174662682),(413,9298280542513239957673),(416,972895730905047175),(418,9335174031211018813617),(419,6899906537418346700947),(420,1089987120515678387),(421,842273747645841542),(422,1099011915244781735),(423,9150666052579047956630),(425,1974374),(426,136355683623031),(427,106115557187752),(431,1080969475363045439),(432,69521167655635012883234963),(433,1523775),(434,8966153565397432328338),(435,9187347846801613250732),(438,5132048865245557208181454417551531),(441,101167352037514),(443,74962293209714411527602344),(444,9187347846252058771629),(445,76473745650144028380225704),(446,1139547611030061237),(448,59378594439215),(449,16107151469),(451,14832705692),(452,1139540460647653546),(468,846779546229653676),(470,73450582433796920188559538),(477,139100906021032),(480,1139544310817661106),(481,1094498969097773234),(484,97310738866190),(486,7932942225992777425031),(487,842273747041968275),(488,6899911046515867697290),(490,1080992019110371496),(492,9335169527061367193780),(493,5111642646223656232253289531670670),(494,9298262528113656627335),(495,6936818045462168944774),(496,1121496924475957398),(497,842273747377643675),(498,1117024663345487984),(506,8966135550998922846354),(507,134156727926962),(508,1974499),(509,118209849516210),(513,16913465473),(520,126456051392551),(521,927804752069853271),(523,63227757715482),(525,136355549552823),(527,9335151501116710551708),(534,4464503913093844484121),(536,9335174031210079281335),(538,9335169527061702738093),(539,8590901310),(540,133049497739326),(542,101713214709819),(543,32989308600349),(544,616566985831226315848868618414),(545,79170139185167),(546,68727060791356),(547,136355885244595),(548,103916131229862),(550,1139547611231617208),(551,57128607958316401283940490),(553,8929070911222122463402),(554,8929260077251287433266),(555,15435980899),(556,16241320023),(557,12885418031),(558,118209245298823),(561,968374536943911051),(563,9335174031210079502548),(570,864791194482761756),(577,623994321104969183787613618223),(580,1134992872366907451),(581,8965959888621007880326),(593,16913399917),(594,126458199982199),(596,126456051982451),(604,1117019163908300858),(606,1117012018358452376),(614,116010826260627),(624,133056343752823),(626,136355683942519),(635,136355684073591),(643,95667176218673),(644,508950192830160910),(645,544998784414572614),(647,133605830647955),(648,1117012018828288152),(649,7121285486749288890523),(651,3800308532600855978026),(652,1089989321216409735),(653,12886327359),(654,136354878636151),(656,136354878374007),(658,1094477525801844870),(659,118209782169742),(661,614076294750996169974489481358),(663,837771247731761298),(664,139104596893867),(665,1121523864993988761),(666,1139547611231568050),(668,1139547611231781052),(669,133055268978710),(671,130304208887976),(672,8929264569304701395113),(675,1139516821147631770),(677,96217603424395),(678,102816082477195),(679,12214345791),(680,12886392895),(681,113811198787734),(682,16643973175),(683,16644489335),(684,1139547611231699122),(687,1139547611231748312),(689,1121502422369714342),(690,16644964481),(693,1892398),(694,9003105606937009922230),(696,102814404690054),(697,16912711773),(699,851243555451494426),(700,1139544861982597307),(702,8929066404873044705419),(706,102816753819802),(708,9298276039463032791218),(710,35667111987164711735410735),(712,52593586324470443358371854),(715,15905603658),(716,842273747646120104),(717,113809789468807),(718,10402971706),(719,1139544860908855483),(720,113260167397435),(723,7084252354570109820987),(724,118211594215559),(725,4908912641489139218137072927146134),(726,648587073401921595),(727,968389382498336903),(728,45085278855194),(730,133606099534002),(731,6936818041062713122950),(734,8486326530506415587462),(736,1859759),(737,1094477526070509718),(738,1094477526070542490),(739,869297544030929050),(741,576529479028400157),(742,118211594363033),(743,102814740267142),(744,576496490391142429),(746,136905573990569),(747,1094498968359362743),(748,8590901307),(751,6577315882),(752,134702725243050),(753,1139544860371943580),(754,1099011914909311159),(755,1080970025589153966),(756,8486331036855090684078),(757,869297544769167533),(758,113809789468811),(759,1139544311555645621),(760,4706014259679983407852216439144582),(762,118761685926023),(764,8486475169637500305608),(766,8486331036855090659496),(768,355820108649979921),(770,1121529913046130869),(771,842274847292006575),(773,1139547611231781084),(775,1080992019110232231),(776,623997044361407791257462669479),(777,13825179674),(781,131956832059439),(790,842270998531358858),(792,563012080190840879),(794,133605831123122),(796,1139544862251253964),(798,12282159242),(801,76473413397076021429518480),(802,101167352135827),(803,133603012305043),(804,1139540462862344379),(806,136902151184556),(807,75264192533101615365374007),(814,1139544311555875029),(815,1139544311555596466),(816,3800425643785434161174),(817,9187577554022981533865),(818,1139516821147566234),(820,1089975025887764626),(821,70376663670846),(824,1094477526137757862),(826,5369356302),(827,517946946456313898),(828,1121502422705299632),(829,1139544862318362829),(830,8929061901822569136274),(831,1089998115900416135),(832,1121523315238314134),(833,136903762043084),(834,1139547610493149365),(835,1139547609687875765),(836,8929070911221921120426),(837,842273746773524627),(838,1135041812513849533),(839,1035941176207663182),(843,1139544862049927341),(844,1094478076094898330),(847,1139544862318100653),(849,73450729886136926427529384),(850,131956831797327),(852,9335174029561080512725),(853,9187564044322335940742),(855,968374537145409671),(857,121510599155912),(859,12215238719),(860,851282596369686674),(861,133055471313042),(862,131957301878956),(867,1139547609419415733),(869,1139544862250991793),(873,8929061902373466046630),(874,1121502422705234089),(875,972895730300936330),(879,102816485294234),(880,133605831155925),(882,119311374639250),(883,1094478076094881962),(884,12550627462),(885,1094478076094660755),(886,1121529913046163637),(888,103366643761299),(891,752135225852944398),(892,1103514961828012178),(893,76473487157030168680571050),(894,53881036300335),(895,1286208),(896,121510397894802),(900,14429642890),(901,98416425255046),(903,531487984861102118),(904,9187311815255613735056),(905,1139527816330961034),(906,8486470663288824971398),(907,563012082002829341),(908,1094478076094898346),(909,968391031765778567),(910,12482633771),(912,599232499111764944048062873734),(913,1139544862250991788),(915,124258908258418),(917,134156727500975),(918,833262149740863630),(919,846779546028163215),(920,5050852365374812762992500056113287),(921,810745251451175057),(922,62126769504303),(923,118210855911559),(924,7248404522),(925,1135012671428460607),(926,15234596906),(928,9187577558973266985127),(930,9335174003719671251113),(931,9335174031210079256727),(934,1121515618388508818),(939,134704335896755),(942,136353804386393),(946,76171514204269011489185942),(948,73146875099735434166681735),(949,74960522106096258035064984),(950,1139516820946329776),(951,1139516820879220912),(952,869298094457921712),(953,134702188298408),(956,9298194954321929101383),(957,1974318),(958,1094477526137757831),(964,76473708765672976156090523),(965,76473708765688919074701484),(966,626472622319213125289305907372),(972,851280946833744022),(973,9298280542513306992820),(974,1099011912291958931),(976,100615448576138),(977,97318457401482),(980,8006841801074392891543),(983,1687627),(986,124806113878154),(987,1094498966614499475),(988,1094498968627724434),(990,121510196510876),(991,1139547611231649980),(992,950361788171845811),(995,626472924366146514227314466984),(996,1139544311555612853),(998,4908803693395658425343438026563598),(999,1022417731935420554),(1004,9187577548526832779416),(1005,75264192524147749270519960),(1014,113258288562238),(1018,531487984861241394),(1020,98967926169768),(1023,1139544862251032757),(1027,1139543209829400749),(1029,8929075414271926919334),(1030,626472924476808980763803721880),(1033,9187523499831867146419),(1034,1859751),(1041,1080990362393010288),(1043,1089997567486255182),(1045,9150553451042148909206),(1046,76473745663680668939780263),(1051,8855504605810728960144),(1052,9187564043225643098295),(1054,5111783787408652625982233968566452),(1055,1035937327380496551),(1056,76171219011314642461261996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc409e80bb040d 0x6ec07080db043e 0x3f42f582190172 0x74c015821703ae) (w 0x3f61ac860e8057 0x158c095c031037d 0xe64269413d83ae 0xeb2015c02b03a7)) (q (w 0x8a41c684270016 0x10da10cc1890c6a 0x22c183421b83ca 0x170a132c26505a6) (w 0x1aa009c0150026 0x8aa145c3cf024e 0x22093c5c5024e 0x1ed42eb422b80d6))) (q (q (w 0x1c1e7806f0516 0x70409386988517 0x9ca093c189037a 0x49c28785c106ba) (w 0x624002828b0382 0x62440a81c084e7 0x100418287b88517 0x4c13982290506)) (q (w 0x3ec1df81a101b6 0xa0e0c481c1037a 0xd0420081d903e5 0xa0c38c83a307ea) (w 0x3ec093827301da 0x6f41df81a10382 0x74c01585cf0312 0x686145812704e6)))) (q (q (q (w 0x49c0d080e90b9d 0x68613981890382 0x89c11b80ab0f41 0x62401580d90452) (w 0xd3407841d984e6 0x35c0d184490e56 0x7340ea84da8347 0x135c26080db08d2)) (q (w 0xac1cf839d092a 0x68c03f81d303b2 0xd940c481a1011a 0x68e0d082730122) (w 0x68c014808d0455 0x1fd426541a18342 0x68e27084c70986 0x6ea0e6c0d90df5))) (q (q (w 0x6ee0ed812b8256 0xa411541d381ca 0x7561e583bc8053 0x145a0ecc00504f9) (w 0xc08942278486 0x2ce00380b28227 0x792115c73903c9 0x19840f242378a12)) (q (w 0x9ce41c84408487 0x79204ac3eb0129 0xf0c1d6427d8b62 0xa2e11e84828507) (w 0xb62032c1e100c9 0x8f412442b187fa 0x9260e887c6847b 0xd8204dc0a90135))))) (q (q (q (q (w 0xf2c15842d58116 0xb661d084948563 0x14e217bc22501b5 0xeec12d84250542) (w 0xd361e5836b06d2 0x36a09dc03d0275 0xe3420e83598482 0x12dc1c2838086c3)) (q (w 0x11fa1b2c59f0842 0x8c425b81af087e 0xd8421386490422 0x12543e487af06ca) (w 0xac153839b07f2 0x63c2ef4361842e 0x88c06d84b7038a 0x109a0c7c02b045a))) (q (q (w 0x115c3d7818f0b2e 0xa9c1b082ad09de 0x15941cb82170056 0xd0c10c418f8036) (w 0x88c01582a7086a 0xd8606686428433 0x53c0fa81af026d 0x1dbc0b8845f007a)) (q (w 0xe6c24a802b042e 0x4de20d801b085e 0xe6c09b8239096d 0x8641ac41378836) (w 0x106c1cb82170446 0xa6c1bb4171826e 0xcd40638331070e 0x36c1798167071a)))) (q (q (q (w 0x6c1a18137031e 0x6e20d8397042e 0x6c12082310b41 0x106c10b8171096e) (w 0xac153818f064e 0x4de21d84f28037 0x35c00d81d7017d 0x3e40a18174817f)) (q (w 0x6c0eb812b0596 0x63e12480da82e3 0xac15382b7052d 0xae42a041af819a) (w 0x13ac0b8821786d6 0x86600d81d701b6 0x85e00d81d7042d 0x8640b584eb0596))) (q (q (w 0x5ae00d81d701b6 0x1f6418c86bd0851 0x33e00d81d7019e 0xda4067839f0c85) (w 0x1a14363822d0492 0x75c0b580d707ae 0x2fa067c2f10036 0x33c09b40bf842e)) (q (w 0x1bdc09540cf835e 0x1f34217801b03ae 0x125441b814f0a72 0x594117805b04a6) (w 0x33c06a80d9085e 0x10ec279801b03ae 0x3f613b80fc819f 0x4b413a85390135)))))) (q (q (q (q (q (w 0x137c165822302e2 0x75c09580cd028e 0x19fc0ca409b8036 0x16c09685390b56) (w 0x6f401582a701b2 0x4de00d81d70122 0x4dc0ba80eb031d 0x6fc066824f01f2)) (q (w 0x4de00d81d70122 0x38441682910e41 0x8bc06d821701ca 0x6fc09b86790ede) (w 0xac15380cd0122 0x51c26f801b03ae 0x26e067809b026f 0x16c0b284430929))) (q (q (w 0x33e00d81d70056 0x7120b5c747037d 0x75c10b8343101a 0xe7c0c741718036) (w 0x117c01e849502e2 0x13cc06780cb019a 0x4dc178801b0056 0x4cc11c41378876)) (q (w 0x33c07c859901b6 0x4ac27982cb0446 0x75c21d809b026e 0x3840b5409b8036) (w 0x36c10b8343038a 0x33e00d81d700b6 0x4ce10b86a50055 0x14e204dc09b09d9)))) (q (q (q (w 0x5943698253106e 0x36406a822f00b6 0x4de00d813d03ae 0x4f409b813301b5) (w 0x87c06d41338036 0x4de00d83790cf2 0x12dc27580230871 0x85c04d8133105a)) (q (w 0x1dbc33c822f01b6 0x33c00d81d70596 0x6c0eb876f0596 0x2fc1bd801a819f) (w 0x5961b080bf819e 0x8c0b280ef0265 0x53c05f8495096e 0x3e414940bf819e))) (q (q (w 0x6c06781d70256 0x1bc40768009017e 0x3e40a182390ff2 0x33c00d81d70256) (w 0x50c1d180bf0446 0xa9c06780bf0256 0x2fe00d81d70056 0x12dc26f83ef058d)) (q (w 0x1a8c1dc81b7060e 0x35430885fd107e 0x13ac27984ed01b2 0x6c0eb8741017e) (w 0x17f417a82c4819f 0x3be05f801b03ae 0x39430886470011 0x75c06780ef01ae))))) (q (q (q (q (w 0x75c1b980bf0036 0x75c1b940cf8036 0x116416340e58036 0x12dc07e830709be) (w 0x6dc0c581870eca 0x133405f84f309da 0x24322801b03ae 0x75c06780e501da)) (q (w 0xf5420340cf8036 0x20f40e2819d0656 0x33c1cf80bf03ae 0x39600d813d0ac6) (w 0x3408a844f0cf1 0x3940c1813d03ae 0x2400d80cf073e 0x75c2b181bf00da))) (q (q (w 0x75c3db400d8036 0x3407480090036 0x396067839f0686 0x39430881810011) (w 0x6c1cf81d7017e 0x36067800d01d2 0x1c54067c7570e81 0xa9c04881bd037e)) (q (w 0xc00d81d70056 0xfbc27540e5801a 0x39607280ef89be 0x26c07285d9096d) (w 0x81c12781368137 0x153408d801d01c2 0x6c0eb812b017e 0x26c1d1800d0156)))) (q (q (q (w 0x172006c02b054e 0x125427680cd0a0e 0x6c09e802b054e 0x5ea00ec00d073e) (w 0x33422f82b70f5e 0x1254276802b054e 0x36006801d01d6 0xe5c1ca85e9075d)) (q (w 0x4740eb825504f6 0x3200ec01b001a 0xb9c3d4405d8736 0x1aac04b8407003a) (w 0x2e40de805d04e6 0x75c09581410022 0x76006801b023a 0x8c01580cd02a9))) (q (q (w 0x17600e80dd096e 0x340b3816d05e9 0x25c14e8678812f 0x7425b856302f2) (w 0x94a04bc05d0036 0x75c04b880b0792 0x117c01e801d096e 0xac02e801b019a)) (q (w 0x10da006c00d0ef6 0x5cc269401b87ce 0xae34b8420803b 0x176169818d0789) (w 0x1fb204bc027051d 0x4bc06d409b828e 0x182a05cc7bf0c16 0x12fa05fc7bf025e))))))) (q (q (q (q (q (q (w 0x3962448477043a 0x3ae0b081e10ed9 0x65a07cc1c307f5 0x9942da406d80da) (w 0x142a07ec18b05a6 0xf2c2ea413384be 0x13dc15f851c826f 0x4dc0cf80da827b)) (q (w 0xc0a0a0c7bf089a 0x10220a1c2d1061e 0x27430941558ada 0x584106815e82c3) (w 0x14fc06d812f0ae6 0x10620b0c1e703c2 0x94c2038211078e 0xeac1c2857302c2))) (q (q (w 0xaac09883a3074e 0x10943de83bc82c3 0x50605f814082cb 0x1b9a0b5c21f0309) (w 0xa9c10d4171843e 0x6820b9c00d007e 0x18c4279417b854e 0x1da20c0c4b709da)) (q (w 0x183c4094183800a 0xe740018373037a 0x6c41fb41858732 0x1540c287310802) (w 0x16bc133817b073a 0x5ee1a083110126 0x16bc0df80cf0379 0x33e1cc839d0126)))) (q (q (q (w 0x33c25b843d09e5 0xa6435d81a10c16 0x1415d80490d66 0xc44049871b0b5e) (w 0x12615383410d06 0xd04002817b0d75 0x12602480930b5e 0x12426f83ef02e5)) (q (w 0x1312024c39d09d6 0x12602480cf801a 0xae212802b0465 0x1ee4039806f024d) (w 0xc120b9c1890bae 0xfc41a9417b907e 0xc3416885f8830b 0xb4c35c418d84ae))) (q (q (w 0x63e1e581d5077e 0xa920cac3f109d5 0x1efa01ac097006a 0x55c37f4097831e) (w 0x172c23f80c508be 0x2c04b84f30946 0xfb4277842b073a 0x614276819503ea)) (q (w 0x69c1f984df0aaa 0x55e1cf8194812f 0x1ebc0ab86fd0929 0x65404b833d073a) (w 0x55e06285ac812f 0x3020c2c39f0a35 0x1d7429d418f811a 0x152c10780790062))))) (q (q (q (q (w 0x28c08d85c50186 0xd1c06d419580ae 0x1d741f081d1028a 0x104c0c382350d16) (w 0x14c00484df09de 0x79415381270182 0x28c061819500ae 0xd8c0ca863d06c6)) (q (w 0x61c0c284ea830f 0xabc06041878aa2 0x6560f2828704be 0xf6a0cfc3e30381) (w 0x2ac1ef820f036e 0x18f4046804f0236 0x82a0d3c187081e 0x6be1a5820f0f32))) (q (q (w 0x69c0d7834b033d 0x6fc0e1824a835f 0x67c102814d029e 0x3a4262821d085e) (w 0x3040d381af00a6 0x6be0d381af00a6 0x120402b819508f9 0x170c20b8484832b)) (q (w 0x65404e86e901d2 0x69c2a681af08fa 0x61c0c281e500ae 0x69e38b84c4832b) (w 0xca40d3839b0955 0x131411d819508ea 0x111425d4195830e 0x39401180af0736)))) (q (q (q (w 0x13140c3840f032a 0x3435b40af8a36 0x18403e4187815e 0xec01c8001063a) (w 0x111411b822b0246 0x8c1c1845f050e 0x31c2b981870262 0x103c0f280cd074a)) (q (w 0xe6c2764001815e 0x7c2000c001030e 0x10b427840398196 0x1a7a01dc4a708da) (w 0x1861c683af07fe 0x16643c580e10375 0x1f639182090bc2 0x1cba057c78d0e45))) (q (q (w 0x9541354123817a 0x2432480170726 0x88c102850f0506 0x90c00d41878182) (w 0x159425384f109d6 0x46c3ae818700f2 0x3ec0828123029a 0x77c39180db0796)) (q (w 0xe84111825309be 0xe7c2e085ef0736 0xb840ea401b801a 0xee42cf41058f7e) (w 0x41401c412385c2 0x170400d81170b8e 0x6e1118253001a 0x56406d83d30e45)))))) (q (q (q (q (q (w 0x88c00d816302ba 0x58c11187228037 0x41609f85e08073 0xe60ae80db0072) (w 0x94c192839b015d 0x6c111800d0072 0xe408b81cc8073 0x17a00dc00d0036)) (q (w 0x141c01640398d6e 0x125422f84ed09a6 0x33401c842f005b 0x73408682ad0036) (w 0xb3c3274039801a 0xe7400684a708ae 0xffc26f84ef0072 0x4a41ec85310802))) (q (q (w 0x734092825301b2 0x1daa01cc223001a 0x3429881250796 0x78c253405f8446) (w 0x4b429c85650d6e 0x3426f82cb100e 0x2be11180390036 0x241ad835d003d)) (q (w 0x2ac05e80bb070e 0x2d437880d5019a 0x1efc0ea83430b8e 0x82409180af03de) (w 0xe4065805f0b8e 0x88c00680d901aa 0x88c1e58722803f 0x1da01cc11d003e)))) (q (q (q (w 0x69202fc2ed00ce 0xb94206406783c2 0x178c3a280ff0206 0x17c03380af81b6) (w 0x17e11180c70416 0x2be11180c7015d 0x66416580cd106d 0x15e402f80af01ae)) (q (w 0xe1c3ed405f823a 0x1d1407f810305d6 0x31c02f83d701b6 0xea202fc01f0036) (w 0x2be111801b003e 0x2bc37c8007023d 0x17c2cf86870d12 0x6c111800d0072))) (q (q (w 0x104401d401f803e 0x7c00684df092a 0x6c00686b70036 0xee00684a68073) (w 0x78a01cc3970071 0x3400d84df0d6e 0xe400f85650076 0xea410283888037)) (q (w 0x88c0b683ab01b6 0x6e065801a803f 0x1a0c0b2810f0abd 0x14e43df82a1016a) (w 0x19941be86890796 0x51c2b282230036 0x43401cc03f001a 0x37c1a9405f8e3a))))) (q (q (q (q (w 0xfa05ac05f015f 0x1634275403b8076 0x17c0b3801e817b 0x43420186650262) (w 0x20aa00fc03f0e3a 0x2c32e859f088e 0xb2c229839907f2 0xa5433280bb003e)) (q (w 0x100c06582230036 0x1c7402f810d001a 0x6a4129401f807e 0xfc217842b0402) (w 0xc8c06040d582f2 0x23c07a85f081ff 0x101c18883b901fe 0x36c126836f009a))) (q (q (w 0x32c00685c7041a 0xe640b88397019a 0x37c06a80f5807e 0x43401d839709d6) (w 0x7c02f871d0262 0x804229825281ab 0x36a07fc03f001a 0x40e01f86df0b8e)) (q (w 0x43406a82a301fe 0xfc02f801f0e3a 0x95413c884081ab 0x13420382e70632) (w 0x171c081824d06de 0x13601f811d041a 0x94c1cb81c30179 0x5e406a804d0402)))) (q (q (q (w 0x43401d842f0856 0x17c00f80cb0e3a 0x5841d740d5807e 0x10ac0dc84f3056a) (w 0x1ebc1cb80c7085e 0x82411080db06de 0xe64269803d02e2 0x117c38e810d01aa)) (q (w 0x17c00f811d019a 0xd5c01f40ff807e 0xfc15182090207 0x17c00f80d501fe) (w 0x4e200fc10d0e3a 0x7c01e814f016a 0x117c01d842f09a6 0x17c1cc803f019a))) (q (q (w 0x53c2178134803f 0x3400f84a7015e 0x2be0a3805f807e 0x1a2437c80070f45) (w 0xfc00686cb06fa 0x179c0c840b5868a 0x342b28345016a 0x2bc02f8131007e)) (q (w 0x10ac1cb80bc80bf 0xfc00684a7085e 0xfc12981c302f2 0x1cf40ea40af80be) (w 0x14fc01c852f00ea 0x340cc8539070a 0x2d601f856503ce 0x1ac29884010605)))))))) (q (q (q (q (q (q (q (w 0xd2400d832101b6 0x79c05a81910326 0x7c00680af0aca 0x17c01f82530332) (w 0x17c057814680bf 0xd0c33180da80bf 0x1d41e581d500d7 0x88c11786b90322)) (q (w 0xfc0068565028e 0x7dc25b40af8336 0x8440bc8223016b 0x5e405a40bd807e) (w 0x3d402640b58422 0x40c0b680cb0546 0x100c05a81ff0402 0xfc02f80af017a))) (q (q (w 0x117a026c01f0262 0xe6406684d30276 0x37c01f801f085e 0xea202fc3530076) (w 0x10bc2c840b58446 0xfc066801f0262 0x2f402f84ec817b 0x35602f8564817b)) (q (w 0x146206fc0cd007d 0x6c2a386e90176 0x1564277829f0976 0x135c1ce834309ea) (w 0x13aa05dc461007a 0xf4269839d044e 0x7c098850708be 0x37c00684a7017a)))) (q (q (q (w 0x70c05d40f5807e 0x129c05e804d04a6 0x51c07a80df001a 0x2ee02f80d5007e) (w 0x8441118677096d 0x34253801f0176 0x1341a1855909de 0x118401e84d7073a)) (q (w 0x35401f814701be 0x40407a805f017a 0xf426b839d0212 0x2f406f80f508c2) (w 0x7c01f800d085e 0xf2c035401f80be 0xf4c3ff404d8ab2 0x1ae0d584de80bf))) (q (q (w 0xfa05dc53509dd 0xe6c2b240bd8c9a 0x1b1a06ac01f092a 0x45c01c40df83c2) (w 0xfa01cc01f092a 0xe7c27540f5818e 0x10ac1e383b5067e 0x129c0be801f092a)) (q (w 0x134a07fc03f001a 0x137c03d809504be 0x108c275838f0d06 0x35400684a7073e) (w 0xc2401f801f092a 0x12541d080cb08da 0x1aa03dc03f003e 0x9dc1db82cd0602))))) (q (q (q (q (w 0xe7c2758375067e 0x5f407f807b080a 0x12dc253842b09de 0x32c236805b0386) (w 0x35400686d5023a 0x16e01f801f092a 0x125400685c102a9 0x107c1e5803f003e)) (q (w 0x3d402d83cb0f7e 0xaa4269405b81aa 0x1a4019830704ba 0xba418c8077073a) (w 0x47407a806700ca 0x7c24a803f01d6 0x134a032c0d507ae 0x154c01b80330cea))) (q (q (w 0x1b40cb80710182 0x101c13f837500ca 0xf5c02f80df0196 0x16c05e80db01d6) (w 0x7c24a86d5001a 0x16e01f80d5023a 0x16c17f803901b5 0x47400f84950daa)) (q (w 0x13ba01cc03f01aa 0x2bc117804d0aee 0xe411680d5023a 0x8c423f809f007e) (w 0x12dc01d803f0072 0x51c01f80390446 0x7e00f84950736 0xee2908039886e)))) (q (q (q (w 0x12ba01fc5c506a9 0x22c09e404d8aaa 0x14740c486af0012 0x2ac1cf852109ee) (w 0xfe026803f0742 0x1412026c01f086e 0x8ec26282230002 0x1714257820d009a)) (q (w 0x16e029818e809b 0x834002804d0cd2 0x13e438a816e80bf 0x5e402684ef0742) (w 0x17c00480750e16 0x139c03c80a480bf 0x136c2be84630a9a 0x13bc27c803f0742))) (q (q (w 0xfe107804d00be 0x1762026c01f0cd5 0xf4c277405f803e 0x1a61df84ee80cb) (w 0x92a035c52509dd 0xec40c9406d803e 0x22e1d882da80f7 0xb7204ac3cb09dd)) (q (w 0x7c20a409f8762 0x2be0c484ee814b 0x91205ec18b09dd 0x7c12340d5803e) (w 0x3ae2e184ee81bf 0x13ba07ac01f03c5 0x7c2e540ff866a 0x40e37084ee8203)))))) (q (q (q (q (q (w 0x19f2084c3b10e41 0x10c4277410f8762 0x47e37684ee823b 0x1a32091c3b10af9) (w 0x7c2e841258762 0x48609084ee8253 0x13ba096c6eb09dd 0x156427741358b12)) (q (w 0x4ee00f81fa8273 0x13ba09ec77d09dd 0x19c427741478bca 0x56629c84ee82ab) (w 0xf720b0c65f09dd 0xec43c441638762 0x59e1d8833a82cb 0x13ba0b6c5ef09dd))) (q (q (w 0xec4272416f8f3a 0x5f61d884e082e3 0x13da0c3c01f0509 0xec405841898762) (w 0x62e1d888268163 0x13ba0c7c74709dd 0xf04277419185de 0x6561d882de8327)) (q (w 0x112089c11309dd 0x2c27740458762 0x65e24584ee8017 0x8f20d2c5c509dd) (w 0x119c27741a7803e 0x6ae0ea84ee8353 0xdb20d7c55f09dd 0x68427741b18762)))) (q (q (q (w 0x6de13684ee8343 0x1e6a0d1c3b10345 0xec422a41b98762 0x7161a684ee8377) (w 0x13ba093c12709dd 0xec435d40298052 0x7e00f828a839b 0x13ba0eac3b1065d)) (q (w 0x4c27741d78c0a 0x2fe05f84ee8027 0x13ba05cc0b909dd 0x3f42774137826e) (w 0x17602e84ee81fb 0x60a0b5c16b09dd 0x50427741838762 0x50e0a184ee8283))) (q (q (w 0x13ba0c6c18d09dd 0xec403e417382e6 0x6060c084c480fb 0xe8400ec09d0039) (w 0x77e22e85a9059a 0x11720f0c0010e75 0x7616683a1003a 0x45406d81170299)) (q (w 0x78e11182ff0daa 0x58c092810504a5 0x77c0f1830d0802 0x101a082c0530736) (w 0xe6c0ae825103fa 0x19c1b34125873e 0x53408b82050406 0x1dc0478105024a))))) (q (q (q (q (w 0x77c0028313061a 0x19e053845d00a6 0x1c9c09081150a25 0xc4c0688067023e) (w 0x29c22e801d0bea 0x5a00ec5c1011e 0x20ac18d82fb0502 0x19e00084f2802f)) (q (w 0x9bc03bc5730c25 0x416006801705ce 0xb2c0ea80650229 0x8fc18f857304de) (w 0x41418182cd000a 0x77c00e80cb001a 0x29c04e839b0742 0xe422e8053011e))) (q (q (w 0x741cf800d0a42 0x15441cf803a80cb 0x3ac0c480388197 0x7403280cb00ae) (w 0x760ef839f011e 0x1abc0cc82050a55 0x1c8c0f04057837e 0x11c0ad87730072)) (q (w 0x1961008205029a 0x56c01c82f703c1 0x32e0a68209008e 0x1c4c0b681d51055) (w 0x4160f080db0e46 0x36c415808b02d9 0x26c00280030e26 0x14840028003020a)))) (q (q (q (w 0x22c00c810a8117 0x32c09f81170406 0x15c29081ed00ca 0xe7c1cd85c1069e) (w 0x3240ef845d0742 0x14c047801d019a 0xff4158830280af 0x42c20085f480cb)) (q (w 0x1c8c09c806503aa 0xce43474065800a 0xe7c2b981e10072 0x98c032408b8742) (w 0x75406d83070032 0x22c391813906fa 0x1409f81170406 0xe7c1cd85c1013a))) (q (q (w 0xb0c06d40198742 0x824023815b03fa 0x11740538019029a 0x3340ef839f0736) (w 0x23c00e805700a6 0x36c30384068033 0x11c0ad81fd0ee6 0x117400c8205029a)) (q (w 0x740ef839f0736 0x6602b8053011e 0x74410287330299 0x640df86af03a6) (w 0x11740ef801d00ae 0x1aa00cc053011e 0x88c2a3811b0362 0x761cd80190cca))))))) (q (q (q (q (q (q (w 0x11e09681070419 0x341cf80670075 0x11401c403b803a 0x15e1f684a6808b) (w 0x3402b80670071 0xdc406d4065803a 0x1ae12d86830816 0x5343a083c70149)) (q (w 0xe440358035020e 0x844110824d049e 0x5ac1648019008e 0x1742b984f30016) (w 0xe7c063818d0686 0xe6c01d80cd00ca 0x6437483a1003a 0xd600c86e8803b))) (q (q (w 0x640a480f302ed 0x2401a80890182 0xaf401c40198032 0x740f0803b873e) (w 0x11e01a801908c6 0x34c262854f01a9 0x170406d872d031e 0x1b7c0918081003a)) (q (w 0x118c2a6804f0422 0x46c10680470452 0x75a00cc0350032 0x92201ac1b70686) (w 0x95425e404781ae 0x7600e801a80bb 0x69a032c0670135 0x169c2674067807a)))) (q (q (q (w 0x24c0c1406b81ca 0xa9c04f81a08117 0x10c15d82b28127 0x1ac07284b28087) (w 0xb8c31c818080d7 0x24c16b870104b2 0x1254048800d00de 0xe2037c3990742)) (q (w 0x1bc15e82a703ca 0xdbc299406f873a 0x8c006803a8127 0xe7c15e403b896e) (w 0xe6c032409b801a 0xea032c3a10136 0x4aa00ec065003a 0x4606c81d10022))) (q (q (w 0x9c201dc2890e99 0x19ec341406585f6 0x3aa04dc0950282 0x5440d3409f86ba) (w 0x26e005809a814b 0x12ea053c1d301b5 0xb9441540c781ee 0x31c1af40cb8606)) (q (w 0x1ada011c023001a 0x9f200ec00d003a 0x740c240c7859e 0x39600c849481a7) (w 0xd8c00e80190a35 0x3ce00e851a8033 0xd8c079854d07a1 0x13ea082c63d01ef))))) (q (q (q (q (w 0x427487790e1e 0x6940f282a70866 0xd8c082811b0526 0x38406e801901a6) (w 0x2ac31e40dd81e6 0x3dc1b180dd020f 0xd8c08380f681bb 0x45609981e48217)) (q (w 0x11bc036c1cb00d9 0x53c00e84c5022a 0x1b423541158422 0x8c2db8211022a) (w 0x5341cd803f029e 0x42c082811b009e 0x131406e812b02aa 0x3cc00c80d306c6))) (q (q (w 0x7407b807f011a 0x8e08383628033 0x67a01fc09d018d 0xd8c011803f015e) (w 0x4600880a68047 0x1c42011c02301e5 0x53403e81f302b6 0x5fc10282010e5a)) (q (w 0x3ac274839b033e 0x18f402980e90002 0x28c01184930012 0xd8c22d80ab0152) (w 0x640e7801d047e 0xd8a011c05b0003 0x116c24980230ae2 0xfe00e8019047e)))) (q (q (q (w 0xfc04381b3016d 0x124c011800106c6 0x7400c823f08b6 0x18f401182c0807f) (w 0x124c01f804f00a7 0x741b1823f08b6 0x4107405b8032 0xd8c01f804f0696)) (q (w 0x8fc22d84930046 0x16a027c01d0032 0x124c01f804f028a 0x7400c823f08b6) (w 0x13e2ef81e4807f 0x14e1b1811b00a5 0x79421982f9092d 0x116c00080c100f2))) (q (q (w 0x640e781c90616 0x12742b5803f003a 0x18f408c80db03b6 0xd8c22d80c10b0a) (w 0x14c00e80190002 0x43419f804e807f 0xfc012863d024e 0x116c24b800106c6)) (q (w 0xfe0698053003a 0x83c0d9854d0695 0x41b1803f0032 0x15c2000c0f30046) (w 0x40da80230296 0x154407983630032 0x6601c8001803a 0x3d200ec1310b79)))))) (q (q (q (q (q (w 0xdc0d340238002 0xfe04b80188073 0x13e09c816103e5 0x132029c00101a9) (w 0x40f5404d8002 0x1b6000813a80b7 0xb203cc001030d 0x4022402d8002)) (q (w 0x1160c480188003 0x6f203ec1c300a5 0x25e057813d0052 0x1ae05580a100d5) (w 0x7f2053c17d0031 0xc1a05bc1af026e 0x62063c305039a 0xc4c0a040d38952))) (q (q (w 0x376097839081ab 0x134a074c1710031 0x129400c404d809a 0x3d63d7833681e7) (w 0x352036c06d09bd 0xbf40df40d58016 0x2e40d581db01c2 0xaf400c40b98282)) (q (w 0x3de1a181aa81c3 0x6aa02fc05f093d 0x12da082c1390f82 0x4c402c403f807e) (w 0x12e025849480b3 0x3c2083c13102e9 0x4c408440f18262 0x42e09886aa8213)))) (q (q (q (w 0x642086c13102dd 0x4c40ec41158262 0x46e098862c822f 0xb5208fc131032d) (w 0x4c405941218262 0x48e098817a8167 0x2d2016c1310059 0x2e424a40b58262)) (q (w 0x22e04584948173 0x34092c03f094d 0x4140cd837c825b 0x4b426241058272) (w 0x13ac03c84f0825f 0x4b4290802e80f3 0x1c4084402f85b2 0x1c60488527003a))) (q (q (w 0x21e04380bd0039 0x17b4050821301bd 0x54c07e80910012 0x6413084b90a3a) (w 0xb64017812f008a 0x14441468016808b 0x1c6c05680c300ba 0x166c00c851d0682)) (q (w 0xc002808d00aa 0xe741cc802f008a 0x5e08186a88007 0x2dc032803b0085) (w 0x1240d5801700de 0x1b943808140805f 0x5e00b81a88077 0x54c048803900e1))))) (q (q (q (q (w 0xfa4411817d098e 0x12416c812d0032 0x12c201cc00301a6 0x127c2558631020a) (w 0xb6401f812d0942 0x10e1a180390006 0xbc18980a101a1 0x24400480b70bda)) (q (w 0xb640968017022a 0x7e200bc0030092 0x149c00e809d00d6 0x12dc00480510122) (w 0x12401c8343002e 0x4b416c80030086 0x124043801901de 0xc16c80390086))) (q (q (w 0x17a001c399073a 0x15ac2544017807e 0x18c2934017802e 0x1c540ca828700e6) (w 0xcc00c818b0122 0x65403985270096 0x24404580030e2a 0x5e036856b002e)) (q (w 0x54c269806708bd 0x4a423f402f89da 0xe4062802e8073 0x129c00184b70122) (w 0x4b42628153007e 0x5e036801709da 0xbe02383430171 0xd0c03480750075)))) (q (q (q (w 0x6fa021c09501ee 0x16c27940458246 0x13ac26f804307de 0x10e276801700f2) (w 0x128c080815708fd 0x13b4005802f09e6 0x131425b80790086 0xfc2538003025a)) (q (w 0xc30d400b802e 0xe2005c56b0016 0x54c088802d018a 0x4b4262800b09da) (w 0x43a005c003096e 0x4840638195002a 0x5e0be80030122 0x77418980930089))) (q (q (w 0xbe1cb800a805b 0x2a01cc03d0149 0xe422f403d8ef6 0xf400b80188073) (w 0x117a00bc02f01a6 0x1e2017c4d30c02 0x6aa01fc00b072e 0x3fc0d440438076)) (q (w 0x26c04a802b07f2 0x5c01a8003025a 0x2e092800b007e 0x12dc09780c5005d) (w 0x57a00bc003007a 0xe00b800b0006 0x5fc001400b83ea 0xae10f8002802f))))))))) (q (q (q (q (q (q (w 0xa017c2250005 0x80400140358156 0xfe0518002807b 0xa022c0a90005) (w 0x83c0014047841a 0x12e05780028093 0xa028c2210005 0x8a400140558232)) (q (w 0x176075800280b7 0x167202fc11d0005 0x51c001400b8016 0x1960aa800280c7) (w 0xa033c10d0005 0x46c0014069822e 0x1be08f800280d7 0xa038c3cd0005))) (q (q (w 0xeec00140738166 0x1e6095800280eb 0xa018c0310005 0x49c0014087838a) (w 0xa601480028117 0xa009c0130005 0x5cc00140938a8e 0x6e00d80028137)) (q (w 0xa050c1130005 0x39400140a3816a 0x27e04f8002814b 0xa054c34b0005) (w 0x25c00140118022 0x25e05280f28007 0x2941a180a70135 0xcb42674097812e)))) (q (q (q (w 0x25a052c4c108f2 0x6743ff40978ad6 0xc52051c0d90146 0xbc1be402b8056) (w 0x3c406b81b8805f 0x31a03cc0790216 0x15c00c40ab84d2 0x16438480c080af)) (q (w 0x54c27640ad812e 0x33c01b8091034e 0x25c1f584df0a4e 0x137a01bc01900ae) (w 0xfac31e80090156 0x11400c83e909d6 0xde02b8037006a 0x140478737018d))) (q (q (w 0x29c0488194815f 0x2ce1cb809700e6 0x30400780c7014d 0x1cc1cb80b3011a) (w 0xe5c0ca4073812e 0xe5c03440b38122 0x15c01b80970166 0x36c02a804880d3)) (q (w 0x6ea018c0310c7a 0x2a402081a30072 0xc400e80c102f2 0xe5c03c81d103b6) (w 0xdc02b8073012e 0x7603480e900d2 0x3c0638397014d 0x74002808d0182))))) (q (q (q (q (w 0xda002c03700ae 0x2aa002c0050732 0xda007c08f008a 0x38c030401d872e) (w 0x32a018c011071a 0x2c40b284250b9a 0x70400b803d00e2 0xd400480c7002a)) (q (w 0x34200bc091008a 0x44016803102d2 0xfc01b8097002e 0x70401e826300e2) (w 0xd400480c7002a 0x852008c091008a 0x15cc05280530672 0x2403881c30022))) (q (q (w 0x11401f8035013a 0x4600e8057000a 0x27400880f509bd 0x1601b8399000a) (w 0x34051807b0125 0x41c01580da8023 0x5e02a8167002b 0x5c00a8051008d)) (q (w 0x334056800102ce 0x1404b800d0022 0x340694001872e 0x600280010023) (w 0x22406080cd00b1 0x1404b8001000e 0x132000c0af00da 0x600084df07d6)))) (q (q (q (w 0x3c06940078016 0x14003800d0002 0x1c00d8076800f 0x14000809d007e) (w 0x41ce80108003 0x1cd42764001800a 0x21c17e8404800b 0x2ec04a8343013e)) (q (w 0x4025819300be 0x3e1fc809a800f 0x25405d80670075 0x46000804b012e) (w 0x129a00ac3430135 0x13b404b846d035a 0x8c2534017898a 0xe5c070401b89be))) (q (q (w 0x1cd41f24017802e 0x8e03e8064803b 0x12c04b80f90009 0x1c00840058002) (w 0x1f3c07d804e800f 0x1ac02e81bd008a 0x12c04b80a10122 0x62008c001002e)) (q (w 0x39c03a401d803a 0x740e180650006 0x1c008809b0686 0x400b84c5012e) (w 0xfc0e1801e8007 0x12c04b808b037a 0x131400b80030002 0xd0c1ae80228007)))))) (q (q (q (w 0xc04680290422 0x5c26280050136 0x4400a40038002 0x160008017072e) (w 0x18c09a84010dad 0x11400487cf0026 0x244035805d037a 0x402580970142)) (q (w 0x5c0018005001e 0x71c22f40038002 0x25c26980cd0066 0x16001839d072e) (w 0x14001800d01c1 0xa8418b81ae8007 0x16c021815906a2 0xe7406d80d5017e))) (q (q (w 0x25401781e900ce 0x160008003012e 0x9415280dd008d 0x1bc06080270042) (w 0x1a040a1800b04b6 0x25c04083130106 0x6c00280030002 0x30c19980c90592)) (q (w 0x161ce80050006 0xe5c00285570031 0x21400a400581c2 0x2400980ed0132) (w 0x22c0de8035008a 0x14025807f00ba 0x30002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h79 h80 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u61 := (R u63 (R u53 (R u45 Z3138 45) 53) 63)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1479,Z3113,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z545 79),(R u98 Z1840 98),Z3955,(R u79 Z545 79)⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),Z4164,(R u82 Z1008 82)⟩,⟨Z1264,(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z221 65),Z1528,(R (R Z3224 u125 125) u128 128),(R u65 Z221 65)⟩,⟨(R u79 Z646 79),(R u98 Z1948 98),Z4035,(R u79 Z646 79)⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R (R u45 Z2300 45) u61 61) u173 173),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1568 63),(R u63 Z3271 63),(R u79 Z328 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2047,Z4067,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1161,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1161,Z1161⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),Z1780,Z3914,(R u1 Z424 1)⟩,⟨Z948,(R u98 Z2148 98),Z4118,Z948⟩,⟨Z1216,(R Z2644 u123 123),Z1216,Z1216⟩,⟨Z1433,(R u63 Z3019 63),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z551 79),Z1882,Z3960,(R u79 Z551 79)⟩,⟨(R u82 Z1012 82),Z2223,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1274,(R Z2779 u50 50),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z237 65),Z1535,(R Z3229 u128 128),(R u65 Z237 65)⟩,⟨(R u79 Z656 79),(R (R Z1979 u55 55) u167 167),Z4044,(R u79 Z656 79)⟩,⟨(R u82 Z1109 82),(R u45 Z2339 45),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1363 u155 155),(R u119 Z2888 119),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z333,(R (R Z1631 u16 16) u160 160),Z3328,Z333⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z2061 u112 112),Z4075,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u119 Z1171 119),(R (R Z2615 u55 55) u179 179),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1404,Z2966,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z441 65),Z1792,Z3928,(R u65 Z441 65)⟩,⟨Z960,(R u98 Z2158 98),Z4123,Z960⟩,⟨Z1224,Z2681,Z1224,Z1224⟩,⟨Z1440,(R u63 Z3029 63),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1500,(R (R Z3198 u61 61) u190 190),(R u65 Z128 65)⟩,⟨(R u79 Z557 79),Z1905,Z4022,(R u79 Z557 79)⟩,⟨(R u53 Z1038 53),Z2257,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1283 u81 81),(R (R Z2801 u114 114) u117 117),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨Z276,Z1542,(R u63 Z3242 63),Z276⟩,⟨(R u80 Z699 80),(R u119 Z2003 119),Z4049,(R u80 Z699 80)⟩,⟨Z1129,(R (R Z2377 u109 109) u112 112),Z1129,Z1129⟩,⟨Z1369,Z2912,Z1369,Z1369⟩⟩,⟨⟨(R u79 Z341 79),(R u80 Z1649 80),Z3756,(R u79 Z341 79)⟩,⟨(R (R u80 Z829 80) u112 112),Z2093,Z4103,(R (R u80 Z829 80) u112 112)⟩,⟨Z1190,(R u119 Z2621 119),Z1190,Z1190⟩,⟨Z1424,Z2997,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z449 65),(R Z1796 u97 97),Z3936,(R u65 Z449 65)⟩,⟨(R Z966 u81 81),Z2170,(R (R Z4139 u48 48) u112 112),(R Z966 u81 81)⟩,⟨Z1228,Z2693,Z1228,Z1228⟩,⟨Z1445,(R u63 Z3036 63),Z1445,Z1445⟩⟩⟩,⟨⟨⟨Z173,Z1513,(R (R Z3202 u61 61) u190 190),Z173⟩,⟨(R u80 Z610 80),(R u98 Z1937 98),Z4030,(R u80 Z610 80)⟩,⟨Z1057,(R Z2271 u112 112),Z1057,Z1057⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2840 119) 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z304,(R u63 Z1557 63),(R u63 Z3265 63),Z304⟩,⟨Z722,Z2040,Z4059,Z722⟩,⟨(R (R Z1154 u55 55) u151 151),(R u63 (R u45 Z2396 45) 63),(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R Z1388 u95 95),Z2948,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z349,(R u98 Z1739 98),Z3900,Z349⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z4111,(R u82 Z910 82)⟩,⟨Z1210,Z2630,Z1210,Z1210⟩,⟨Z1428,(R Z3013 u114 114),Z1428,Z1428⟩⟩,⟨⟨Z512,(R u98 Z1836 98),Z3946,Z512⟩,⟨(R u82 Z997 82),(R Z2196 u171 171),Z4156,(R u82 Z997 82)⟩,⟨Z1235,(R Z2699 u114 114),Z1235,Z1235⟩,⟨(R (R Z1470 u61 61) u157 157),(R Z3094 u188 188),(R (R Z1470 u61 61) u157 157),(R (R Z1470 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1481,Z3117,(R u65 Z24 65)⟩,⟨Z547,(R u98 Z1841 98),Z3957,Z547⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z4165,(R u82 Z1009 82)⟩,⟨Z1265,(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z231 65),Z1530,(R (R Z3225 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R u79 Z647 79),(R u98 Z1949 98),Z4038,(R u79 Z647 79)⟩,⟨(R u18 Z1081 18),(R (R (R u45 Z2301 45) u61 61) u173 173),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R u119 (R Z2855 u117 117) 119),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z330,(R u63 Z1571 63),(R u63 Z3273 63),Z330⟩,⟨(R u80 (R u79 Z804 79) 80),Z2053,Z4068,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u119 Z1162 119),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨Z1394,(R Z2962 u123 123),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z426 1),Z1781,Z3922,(R u1 Z426 1)⟩,⟨Z949,(R u98 Z2151 98),Z4120,Z949⟩,⟨Z1217,Z2647,Z1217,Z1217⟩,⟨Z1436,(R u63 Z3023 63),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R u65 Z125 65)⟩,⟨Z554,(R (R (R Z1899 u97 97) u109 109) u117 117),Z4017,Z554⟩,⟨Z1021,Z2233,Z1021,Z1021⟩,⟨Z1277,Z2793,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z238 65),Z1536,(R u63 Z3233 63),(R u65 Z238 65)⟩,⟨(R u79 Z658 79),(R (R Z1982 u55 55) u167 167),Z4046,(R u79 Z658 79)⟩,⟨(R u82 Z1113 82),Z2374,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1364 u155 155),(R u119 Z2889 119),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1632 u16 16) u160 160),Z3488,(R u79 Z334 79)⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z2062 u112 112),Z4076,(R u80 (R u79 Z809 79) 80)⟩,⟨(R u119 Z1174 119),(R (R Z2616 u55 55) u179 179),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1413,Z2992,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z443 65),(R Z1793 u97 97),Z3929,(R u65 Z443 65)⟩,⟨Z961,(R u98 Z2160 98),(R (R Z4135 u48 48) u112 112),Z961⟩,⟨Z1225,Z2682,Z1225,Z1225⟩,⟨Z1441,(R u63 Z3030 63),Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1503,(R (R Z3199 u61 61) u190 190),(R u65 Z129 65)⟩,⟨Z558,(R u34 Z1917 34),Z4023,Z558⟩,⟨(R u53 Z1039 53),Z2259,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1285 u81 81),(R (R Z2802 u114 114) u117 117),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z281,Z1547,(R u63 Z3243 63),Z281⟩,⟨(R u80 Z700 80),(R Z2006 u111 111),Z4050,(R u80 Z700 80)⟩,⟨Z1140,(R (R Z2378 u109 109) u112 112),Z1140,Z1140⟩,⟨Z1370,(R (R Z2933 u61 61) u185 185),Z1370,Z1370⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1654 u95 95) u128 128),Z3774,(R u79 Z343 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2106,(R (R Z4105 u48 48) u112 112),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1191,Z2623,Z1191,Z1191⟩,⟨Z1425,Z2998,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1826 98),Z3938,(R u65 Z450 65)⟩,⟨(R Z967 u81 81),(R Z2191 u171 171),(R (R Z4140 u48 48) u112 112),(R Z967 u81 81)⟩,⟨Z1230,(R Z2694 u114 114),Z1230,Z1230⟩,⟨Z1446,(R u63 Z3037 63),Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z1515,Z3220,(R Z189 u66 66)⟩,⟨Z611,(R u98 Z1942 98),Z4031,Z611⟩,⟨Z1063,(R Z2275 u112 112),Z1063,Z1063⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2841 119) 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z307,(R u63 Z1560 63),(R u63 Z3266 63),Z307⟩,⟨(R u80 (R u79 Z751 79) 80),Z2041,Z4061,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1155 u55 55) u151 151),(R u63 Z2399 63),(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2958,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3901,Z353⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2115 u97 97) u109 109),Z4112,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,(R u119 Z2632 119),Z1211,Z1211⟩,⟨Z1429,(R Z3015 u114 114),Z1429,Z1429⟩⟩,⟨⟨Z522,(R u98 Z1837 98),Z3949,Z522⟩,⟨(R u82 Z998 82),Z2198,Z4157,(R u82 Z998 82)⟩,⟨Z1239,(R u53 Z2706 53),Z1239,Z1239⟩,⟨(R (R Z1471 u61 61) u157 157),(R Z3096 u188 188),(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,(R (R Z3118 u123 123) u128 128),(R u65 Z25 65)⟩,⟨Z548,Z1852,Z3958,Z548⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z4167,(R u82 Z1010 82)⟩,⟨Z1268,Z2753,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z232 65),Z1533,(R (R Z3226 u125 125) u128 128),(R u65 Z232 65)⟩,⟨Z650,Z1955,Z4039,Z650⟩,⟨(R u82 Z1103 82),(R (R (R u45 Z2302 45) u61 61) u173 173),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1337,Z2859,Z1337,Z1337⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1629 u16 16) u160 160),Z3317,(R u79 Z331 79)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2056,(R (R Z4070 u48 48) u112 112),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1167,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z1167,Z1167⟩,⟨Z1400,(R (R Z2964 u123 123) u125 125),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z434 65),Z1789,Z3923,(R u65 Z434 65)⟩,⟨Z951,(R u98 Z2154 98),Z4121,Z951⟩,⟨Z1222,Z2652,Z1222,Z1222⟩,⟨Z1437,(R u63 Z3024 63),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),(R Z3123 u128 128),(R u65 Z126 65)⟩,⟨(R u79 Z555 79),(R (R (R Z1903 u97 97) u109 109) u117 117),Z4018,(R u79 Z555 79)⟩,⟨Z1023,Z2252,Z1023,Z1023⟩,⟨Z1280,Z2794,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z239 65),Z1539,(R u63 Z3235 63),(R u65 Z239 65)⟩,⟨(R Z669 u109 109),(R (R Z1983 u55 55) u167 167),Z4047,(R Z669 u109 109)⟩,⟨(R u82 Z1115 82),Z2375,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1366 u155 155),(R u119 Z2892 119),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R u80 Z1644 80),Z3496,(R u79 Z335 79)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2064,Z4077,(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1176 u95 95),(R (R Z2619 u55 55) u179 179),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1421,Z2994,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z446 65),(R Z1794 u97 97),(R (R Z3931 u48 48) u112 112),(R u65 Z446 65)⟩,⟨Z963,(R u98 Z2161 98),(R (R Z4137 u48 48) u112 112),Z963⟩,⟨Z1226,Z2690,Z1226,Z1226⟩,⟨Z1443,(R u63 Z3031 63),Z1443,Z1443⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1504,(R (R Z3200 u61 61) u190 190),(R u65 Z130 65)⟩,⟨(R u80 Z597 80),(R u98 Z1932 98),(R (R Z4025 u48 48) u112 112),(R u80 Z597 80)⟩,⟨(R Z1044 u17 17),Z2265,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1286 u81 81),(R (R Z2804 u114 114) u117 117),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z294 u66 66),Z1551,(R u63 Z3246 63),(R Z294 u66 66)⟩,⟨(R u80 Z701 80),Z2011,Z4053,(R u80 Z701 80)⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2379 u109 109) u112 112),(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1375,(R (R Z2934 u61 61) u185 185),Z1375,Z1375⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1735 98),Z3817,(R u79 Z344 79)⟩,⟨(R u82 Z906 82),(R (R Z2111 u97 97) u109 109),Z4108,(R u82 Z906 82)⟩,⟨Z1192,(R u119 Z2626 119),Z1192,Z1192⟩,⟨Z1426,Z3003,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1827 98),Z3944,(R u65 Z452 65)⟩,⟨(R Z969 u81 81),(R Z2193 u171 171),Z4154,(R Z969 u81 81)⟩,⟨Z1231,(R Z2696 u114 114),Z1231,Z1231⟩,⟨Z1447,Z3071,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1516,Z3221,(R Z191 u66 66)⟩,⟨Z618,(R u98 Z1943 98),Z4032,Z618⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R (R u45 Z2297 45) u61 61) u173 173),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z310,(R u63 Z1562 63),(R u63 Z3268 63),Z310⟩,⟨(R u80 (R u79 Z752 79) 80),Z2043,Z4063,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1156,Z2488,Z1156,Z1156⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1746,Z3903,(R (R Z377 u16 16) u136 136)⟩,⟨Z917,(R (R Z2116 u97 97) u109 109),Z4113,Z917⟩,⟨Z1213,(R u119 Z2633 119),Z1213,Z1213⟩,⟨Z1430,(R Z3016 u114 114),Z1430,Z1430⟩⟩,⟨⟨Z541,(R u98 Z1838 98),Z3950,Z541⟩,⟨(R u82 Z1000 82),Z2200,Z4162,(R u82 Z1000 82)⟩,⟨Z1248,(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),Z1248,Z1248⟩,⟨(R (R Z1473 u61 61) u157 157),Z3111,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),(R (R Z3119 u123 123) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z550 79),(R u53 (R u45 Z1866 45) 53),Z3959,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1273,(R u53 Z2755 53),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z233 65),Z1534,(R (R Z3227 u125 125) u128 128),(R u65 Z233 65)⟩,⟨Z652,Z1958,(R (R Z4041 u48 48) u112 112),Z652⟩,⟨(R u82 Z1107 82),Z2329,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1341,(R u119 Z2886 119),Z1341,Z1341⟩⟩,⟨⟨Z332,(R (R Z1630 u16 16) u160 160),Z3325,Z332⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z2059 u112 112),Z4073,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u119 Z1168 119),Z2594,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1401,Z2965,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z437 65),Z1790,Z3925,(R u65 Z437 65)⟩,⟨Z952,(R u98 Z2157 98),Z4122,Z952⟩,⟨Z1223,Z2678,Z1223,Z1223⟩,⟨Z1438,(R u63 Z3025 63),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),Z3177,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),(R (R (R Z1904 u97 97) u109 109) u117 117),Z4019,(R u79 Z556 79)⟩,⟨(R u53 Z1027 53),Z2253,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1282 u81 81),Z2799,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z244,Z1541,(R u63 Z3236 63),Z244⟩,⟨Z691,(R (R Z1984 u55 55) u167 167),Z4048,Z691⟩,⟨(R u82 Z1120 82),(R (R Z2376 u109 109) u112 112),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1367 u155 155),(R Z2911 u128 128),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨(R u79 Z340 79),(R u80 Z1646 80),Z3524,(R u79 Z340 79)⟩,⟨(R u80 Z820 80),(R u45 Z2076 45),Z4078,(R u80 Z820 80)⟩,⟨Z1182,(R (R Z2620 u55 55) u179 179),Z1182,Z1182⟩,⟨Z1423,Z2995,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z447 65),(R Z1795 u97 97),Z3934,(R u65 Z447 65)⟩,⟨(R Z965 u81 81),(R u98 Z2163 98),(R (R Z4138 u48 48) u112 112),(R Z965 u81 81)⟩,⟨Z1227,Z2691,Z1227,Z1227⟩,⟨Z1444,(R u63 Z3035 63),Z1444,Z1444⟩⟩⟩,⟨⟨⟨Z139,Z1510,(R (R Z3201 u61 61) u190 190),Z139⟩,⟨(R u80 Z598 80),(R u98 Z1936 98),Z4028,(R u80 Z598 80)⟩,⟨Z1051,Z2269,Z1051,Z1051⟩,⟨(R Z1287 u81 81),(R u127 (R u119 Z2837 119) 127),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨Z300,Z1552,(R (R u63 (R (R Z3247 u55 55) u61 61) 63) u191 191),Z300⟩,⟨(R u80 Z713 80),Z2021,(R (R Z4056 u48 48) u112 112),(R u80 Z713 80)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u63 (R u45 Z2394 45) 63),(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1381,(R (R Z2938 u61 61) u185 185),Z1381,Z1381⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1736 98),Z3866,(R u79 Z346 79)⟩,⟨(R u82 Z907 82),(R (R Z2112 u97 97) u109 109),Z4110,(R u82 Z907 82)⟩,⟨Z1202,(R u119 Z2627 119),Z1202,Z1202⟩,⟨Z1427,Z3004,Z1427,Z1427⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z1828 98),Z3945,(R Z507 u66 66)⟩,⟨Z970,(R Z2195 u171 171),Z4155,Z970⟩,⟨Z1234,(R Z2697 u114 114),Z1234,Z1234⟩,⟨(R (R Z1469 u61 61) u157 157),(R Z3092 u188 188),(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z1527,Z3222,(R Z193 u66 66)⟩,⟨(R u45 Z628 45),(R u98 Z1944 98),Z4034,(R u45 Z628 45)⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R (R u45 Z2299 45) u61 61) u173 173),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2850 119) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z319,(R u63 Z1566 63),(R u63 Z3269 63),Z319⟩,⟨(R u80 (R u79 Z755 79) 80),Z2044,Z4064,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u119 Z1159 119),(R u53 Z2499 53),(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z402,Z1763,(R (R Z3909 u48 48) u112 112),Z402⟩,⟨Z935,(R u98 Z2145 98),(R (R Z4115 u48 48) u112 112),Z935⟩,⟨Z1214,(R u119 Z2639 119),Z1214,Z1214⟩,⟨Z1432,(R Z3017 u114 114),Z1432,Z1432⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1839 98),(R (R Z3952 u48 48) u112 112),(R u79 Z544 79)⟩,⟨(R u82 Z1007 82),Z2205,Z4163,(R u82 Z1007 82)⟩,⟨Z1262,(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),Z1262,Z1262⟩,⟨Z1478,Z3112,Z1478,Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
