import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 138554706460786) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1116994424628740264) (lf 6376087639) (lf 3473755)) (node (lf 102815008792731) (lf 14430052551) (lf 1630362445917274154) (lf 3539325)) (node (lf 15503532199) (lf 102158438002440724053245970) (lf 134706483601589) (lf 12482723875)) (node (lf 63225610002451) (lf 136904298930329) (lf 3490079) (lf 16912449603))) (node (node (lf 13892968591) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 32438747504683) (lf 7852499029) (lf 16712016057) (lf 117659421818926)) (node (lf 7852204085) (lf 121510733439131) (lf 3457327) (lf 126458199326806))) (node (node (lf 30238650343447) (lf 8389107741) (lf 57731273482311) (lf 3244397)) (node (lf 87421510402190) (lf 15906611405) (lf 132506990739632) (lf 10469531676)) (node (lf 1417261) (lf 47834326425623) (lf 1139544861982818492) (lf 123157516910646)) (node (lf 1396146674501828646) (lf 53332555767837) (lf 3440955) (lf 15369764960))) (node (node (lf 10330573028832560988180) (lf 1459221260487196738) (lf 66527500754985) (lf 3309941)) (node (lf 1876137) (lf 7584096335) (lf 2007157) (lf 102265185058846)) (node (lf 166029410254886) (lf 66526426882073) (lf 3326211) (lf 126456320278586)) (node (lf 8120639543) (lf 139103053766813) (lf 3162439) (lf 16644874360)))) (node (node (node (lf 1368215) (lf 1531963) (lf 6376054815) (lf 3211615)) (node (lf 102265185861787) (lf 15503909063) (lf 130307900137643) (lf 3441023)) (node (lf 15503646887) (lf 133605361361107) (lf 66528306077785) (lf 15033172003)) (node (lf 102816619602099) (lf 9150593986187708924056) (lf 3227941) (lf 13825253454))) (node (node (lf 3422740499) (lf 102816283967642) (lf 128658297356515) (lf 3539303)) (node (lf 157232243359766) (lf 128656686547147) (lf 132507057873069) (lf 15369175064)) (node (lf 58827831894059) (lf 14295916693) (lf 2072701) (lf 15369355310)) (node (lf 12685058227) (lf 120960977617050) (lf 3277107) (lf 136353804124246))) (node (node (lf 47830836371475) (lf 139100906021037) (lf 1612345848116297766) (lf 3375473)) (node (lf 123705863938201) (lf 5302214727) (lf 1666395641519816786) (lf 123155772080156)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 2072801) (lf 128655075131446)) (node (lf 101717107957927) (lf 68725718556701) (lf 3408193) (lf 133055940280416))) (node (node (lf 972878685320454294) (lf 1745101) (lf 13282196226605860028456) (lf 3408249)) (node (lf 125356406571176) (lf 794701) (lf 68727329415253) (lf 119857371365406)) (node (lf 96768768688270) (lf 66526963769369) (lf 3482023) (lf 136351925076026)) (node (lf 3825639449) (lf 123709890863261) (lf 3342667) (lf 131956831289446)))) (node (node (node (lf 335897) (lf 32439015923739) (lf 6510321753) (lf 3440993)) (node (lf 1286173) (lf 1663051) (lf 129758144315562) (lf 85772107743256)) (node (lf 7046897705) (lf 133055538430163) (lf 1693419988130267224) (lf 16107044899)) (node (lf 102266796671155) (lf 51133398278219) (lf 3211559) (lf 131955220676686))) (node (node (lf 5570453523) (lf 4094124061) (lf 860261) (lf 3309929)) (node (lf 1288081172555055126) (lf 630859) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 90068884478223274941366282) (lf 1761367) (lf 68726792364093) (lf 133052584837166)) (node (lf 16443187381) (lf 53332555817045) (lf 3359031) (lf 15369715802))) (node (node (lf 118208171548823) (lf 21475328056) (lf 127558852821190) (lf 3482023)) (node (lf 319523) (lf 1504253957890457670) (lf 134706483716275) (lf 128653330300956)) (node (lf 12685025453) (lf 118761685926038) (lf 138555110064352) (lf 138550679928886)) (node (lf 101167352135830) (lf 123709890978005) (lf 3522881) (lf 15436914790))) (node (node (lf 32437539397651) (lf 1630279) (lf 136904835915945) (lf 3187075)) (node (lf 56628540153895) (lf 50033618231379) (lf 112434528969722038816768052) (lf 126454441230366)) (node (lf 132503030849705) (lf 123709622509769) (lf 3424537) (lf 14630469699)) (node (lf 8120639513) (lf 8265136760400524181660) (lf 3162451) (lf 131957099724906)))) (node (node (node (lf 11544002701) (lf 11584825526706189451290) (lf 15101272225) (lf 3162467)) (node (lf 121506840682651) (lf 58829979607051) (lf 68727060930667) (lf 100065759117336)) (node (lf 12416589993) (lf 7852433491) (lf 16712114409) (lf 100067235512366)) (node (lf 3825639475) (lf 12765570287955625000986) (lf 3326251) (lf 119861129461846))) (node (node (lf 116560313417877) (lf 68723570860061) (lf 1908965) (lf 3441003)) (node (lf 87421577519247) (lf 7315628109) (lf 202317723697256) (lf 10469269532)) (node (lf 129205167055019) (lf 52232775721031) (lf 1711436585126035516) (lf 12214362166)) (node (lf 1499191) (lf 68725718605909) (lf 3522871) (lf 133055537627226))) (node (node (lf 12282224791) (lf 581699) (lf 127008761233574) (lf 3424627)) (node (lf 434217) (lf 13893157006) (lf 134156727894194) (lf 138548935098396)) (node (lf 1433647) (lf 53332287348821) (lf 3227907) (lf 119859250413626)) (node (lf 1515577) (lf 139103053766869) (lf 3227973) (lf 16108003440))) (node (node (lf 32437673615371) (lf 118211393167559) (lf 59930565173323) (lf 3416479)) (node (lf 11745435815) (lf 50033618214931) (lf 136905641320661) (lf 136350046027806)) (node (lf 32439284441139) (lf 119311441666201) (lf 3359007) (lf 15704342595)) (node (lf 136901614297269) (lf 6510338139) (lf 3490135) (lf 133057014022256))))) (node (node (node (node (node (lf 1237135) (lf 138555109113976) (lf 1237135) (lf 1237135)) (lf 1116994424628740248) (lf 6376087631) (lf 3490139)) (node (lf 120407194837147) (lf 127008023109831) (lf 13355929156955920744490) (lf 3359103)) (node (lf 12282355879) (lf 102158438020455122562727954) (lf 9150688575524852891828) (lf 13825064995)) (node (lf 63225878437907) (lf 9150593986187843240136) (lf 3522847) (lf 117661569302606))) (node (node (lf 113811198828687) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 8117414157133615939724) (lf 129207314784459) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 58827026571307) (lf 14564368595) (lf 16711884985) (lf 119858445107246)) (node (lf 7852236853) (lf 121510733373595) (lf 3506479) (lf 128657222615126))) (node (node (lf 47830836387863) (lf 103916399665309) (lf 57731273482279) (lf 3309933)) (node (lf 88521357631641) (lf 15906480269) (lf 1990771) (lf 113260167282716)) (node (lf 4094009387) (lf 12617996333166656897094) (lf 3129438) (lf 12214640694)) (node (lf 1396146674501828630) (lf 68725987057741) (lf 3522875) (lf 126458870415456))) (node (node (lf 119309428072601) (lf 1679561) (lf 66528037642281) (lf 3342709)) (node (lf 1482925) (lf 794703) (lf 68727597867123) (lf 10603749406)) (node (lf 97318524510375) (lf 66526963769429) (lf 3350935) (lf 128655343566906)) (node (lf 31339772715033) (lf 139103322218709) (lf 3211591) (lf 16912449637)))) (node (node (node (lf 1630359) (lf 33539064487979) (lf 6375989279) (lf 3318163)) (node (lf 119857371906203) (lf 14564270279) (lf 129207851638955) (lf 3473791)) (node (lf 1384489) (lf 133605361377491) (lf 66528306077753) (lf 1876003)) (node (lf 133602945179827) (lf 1794139) (lf 3260709) (lf 15369617486))) (node (node (lf 5570224147) (lf 1548349) (lf 133056343867619) (lf 3178857)) (node (lf 1288081172555055126) (lf 128657491853515) (lf 139104127639757) (lf 126454038577176)) (node (lf 58827026554891) (lf 14832836821) (lf 68727329366109) (lf 126455514972206)) (node (lf 12148170901) (lf 120960977551514) (lf 3309875) (lf 138552827412566))) (node (node (lf 47832447049751) (lf 139100906021021) (lf 1612345848116068390) (lf 3408241)) (node (lf 123156108132508) (lf 6375989323) (lf 1666395641519816754) (lf 10469810204)) (node (lf 12684992683) (lf 119311441748167) (lf 2040049) (lf 131953610063926)) (node (lf 101717107957911) (lf 68725718491165) (lf 3440961) (lf 136354475212896))) (node (node (lf 1269787) (lf 1876173) (lf 132506789404873) (lf 3424633)) (node (lf 1368103) (lf 925773) (lf 68727329415221) (lf 123155906297886)) (node (lf 96768768655502) (lf 123709622509781) (lf 3514795) (lf 138550948364346)) (node (lf 8120639541) (lf 139103322218653) (lf 3457359) (lf 133056342933606)))) (node (node (node (lf 2885902347) (lf 1414163272303001642) (lf 1585320401457348696) (lf 3490145)) (node (lf 51131384569877) (lf 58829979623499) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 11879653543) (lf 1744981) (lf 1693419988130267192) (lf 16241279011)) (node (lf 133053122248883) (lf 51133398278171) (lf 3326247) (lf 133054732320846))) (node (node (lf 29139004497941) (lf 8389107771) (lf 893029) (lf 3342697)) (node (lf 88521357615255) (lf 6241755211) (lf 9298240007367613317292) (lf 136349643374616)) (node (lf 102816082665643) (lf 52232775721043) (lf 1711436585663037532) (lf 136351119769646)) (node (lf 16443220149) (lf 53332555817037) (lf 3408183) (lf 126458467762266))) (node (node (lf 12282175639) (lf 2621500) (lf 127558852821158) (lf 3539313)) (node (lf 352291) (lf 13893189830) (lf 134706483585203) (lf 131951865233436)) (node (lf 15906250925) (lf 118761685827734) (lf 3162371) (lf 12482797626)) (node (lf 828762948696850582) (lf 123709890977997) (lf 3547567) (lf 15704342629))) (node (node (lf 50031738724379) (lf 56630687948871) (lf 9150634525732254580904) (lf 3219847)) (node (lf 56628540203047) (lf 63227757764691) (lf 112434676543674628493180980) (lf 128653464518686)) (node (lf 97318457409704) (lf 136904298930391) (lf 3244315) (lf 15033172035)) (node (lf 66524279021593) (lf 9298167940976811344028) (lf 3195219) (lf 133056611369066)))) (node (node (node (lf 13691617421) (lf 1414162721943142426) (lf 123709823844512) (lf 3260771)) (node (lf 121508719730843) (lf 99739700883462732043010058) (lf 68726792478765) (lf 102264782405656)) (node (lf 15637815465) (lf 5704933397) (lf 16712114361) (lf 102266258800686)) (node (lf 4094074931) (lf 12765570287955624935450) (lf 3359023) (lf 123159664394326))) (node (node (lf 1237015) (lf 8389107765) (lf 1941733) (lf 3457387)) (node (lf 87971601793174) (lf 14832738507) (lf 16175177961) (lf 95667980976156)) (node (lf 102266259734699) (lf 52232775720983) (lf 16980549853) (lf 113261912113206)) (node (lf 31339772796967) (lf 68725718605901) (lf 3211577) (lf 136354072559706))) (node (node (lf 14429708439) (lf 614467) (lf 1908841) (lf 3473779)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 134156727763122) (lf 10603487262)) (node (lf 166029410254886) (lf 66526426882133) (lf 3260675) (lf 123157785346106)) (node (lf 3825655861) (lf 121510733455517) (lf 3260741) (lf 16241279077))) (node (node (lf 50029859659787) (lf 127007486189767) (lf 59930565173291) (lf 3441021)) (node (lf 127005338443943) (lf 63227757748243) (lf 136905641320629) (lf 138549069316126)) (node (lf 63225610018867) (lf 136903762043033) (lf 3408159) (lf 16107044931)) (node (lf 101717107875993) (lf 6510338135) (lf 3539287) (lf 136355548954736))))) (node (node (node (node (lf 1368207) (lf 1116994424628641944) (lf 6376087583) (lf 3539291)) (node (lf 120409073885339) (lf 14430101703) (lf 1630361895557480490) (lf 3383707)) (node (lf 127005875364007) (lf 120410953392339) (lf 9298276040562678857908) (lf 14362001443)) (node (lf 92484965266054652776169490) (lf 8265118743802991411352) (lf 3178789) (lf 119860592590926))) (node (node (lf 1543675923) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 139104396091627) (lf 123155503644696)) (node (lf 58827831877675) (lf 14832804051) (lf 136904835801273) (lf 123156980039726)) (node (lf 93091568025198314593337364) (lf 120410684874907) (lf 3522863) (lf 131955757547606))) (node (node (lf 47832447000599) (lf 139100906021045) (lf 57731273252903) (lf 3342701)) (node (lf 123705863954589) (lf 1062970472097464460) (lf 64329148555315) (lf 117658213859356)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 2072825) (lf 15369420854)) (node (lf 1396146674501730326) (lf 53332555702301) (lf 3350935) (lf 128657893703776))) (node (node (lf 828750302635278484) (lf 1745097) (lf 13282160193960349040680) (lf 3252619)) (node (lf 1876141) (lf 925775) (lf 66528306159701) (lf 113260301500446)) (node (lf 96218744414351) (lf 53332287332377) (lf 3416479) (lf 131953878499386)) (node (lf 66524279136297) (lf 123709890928797) (lf 3162443) (lf 16913309820)))) (node (node (node (lf 1630375) (lf 33539064487963) (lf 105784551419033653416149022) (lf 3375457)) (node (lf 119859250954395) (lf 15638012103) (lf 129758144512202) (lf 3506559)) (node (lf 3825541159) (lf 119861130461395) (lf 66528305946681) (lf 15435874339)) (node (lf 133603213615283) (lf 52233044189267) (lf 3309861) (lf 126457662455886))) (node (node (lf 3422773267) (lf 4094124085) (lf 133056612303075) (lf 3211625)) (node (lf 157236471259162) (lf 128657491869899) (lf 139104127639725) (lf 128653061865496)) (node (lf 58827831861259) (lf 16443449557) (lf 68727329366077) (lf 128654538260526)) (node (lf 16443154611) (lf 120410617757850) (lf 3326259) (lf 123159932829786))) (node (node (lf 10671562903) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3441009)) (node (lf 123156108132504) (lf 6375989319) (lf 1666395641519685682) (lf 15369207836)) (node (lf 11611234445) (lf 119311441748119) (lf 2040033) (lf 133053121708086)) (node (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3473729) (lf 138553498501216))) (node (node (lf 32437673631771) (lf 1876181) (lf 132506789404841) (lf 3449251)) (node (lf 30239724216359) (lf 925793) (lf 68727597867093) (lf 10604027934)) (node (lf 96218677297294) (lf 136903762043093) (lf 3547567) (lf 13825065027)) (node (lf 3825541145) (lf 139103053652125) (lf 3490127) (lf 136354877866086)))) (node (node (node (lf 5033385995) (lf 1414163272303001626) (lf 15101305049) (lf 3514795)) (node (lf 10478164998020038606868) (lf 58829979639883) (lf 129207784521898) (lf 10200834072)) (node (lf 12416524455) (lf 5973385299) (lf 1693419988130136120) (lf 16643981347)) (node (lf 133053390684339) (lf 52232909905995) (lf 3162411) (lf 136353267253326))) (node (node (lf 117108525703317) (lf 68723570860085) (lf 958565) (lf 3359083)) (node (lf 88521357615247) (lf 761933) (lf 1974385) (lf 138548666662936)) (node (lf 129204361732267) (lf 48934106587207) (lf 1711436585663037500) (lf 138550143057966)) (node (lf 16443154581) (lf 68725987057755) (lf 3424567) (lf 128657491050586))) (node (node (lf 14429659287) (lf 2621496) (lf 1044962122311188646) (lf 3359091)) (node (lf 417827) (lf 113813011087502) (lf 133605898215603) (lf 133051376877596)) (node (lf 15906349229) (lf 118211594469526) (lf 3187075) (lf 113262180548666)) (node (lf 101167352037526) (lf 139103322218715) (lf 3178821) (lf 15705350250))) (node (node (lf 32437673615379) (lf 1468220762757849154) (lf 9150666052578913616040) (lf 3375485)) (node (lf 10846928735012546469922) (lf 63228026200147) (lf 112434676557187076642734132) (lf 131951999451166)) (node (lf 131953275011240) (lf 123709622509721) (lf 3375389) (lf 1876035)) (node (lf 94300641405253634983526424) (lf 9298167940976811278492) (lf 3359063) (lf 136355146301546)))) (node (node (node (lf 11745353871) (lf 103916399648939) (lf 1859683) (lf 3309923)) (node (lf 121508719763613) (lf 99740291179273090748661770) (lf 68727060930637) (lf 10201096216)) (node (lf 15637881001) (lf 6241853525) (lf 136905641238745) (lf 11677491246)) (node (lf 7852171315) (lf 12765570287405265141786) (lf 3408175) (lf 14362124374))) (node (node (lf 17044108140563) (lf 4094009373) (lf 2007269) (lf 3539307)) (node (lf 87971601793166) (lf 15906480331) (lf 16175177905) (lf 100066027552796)) (node (lf 128654538801323) (lf 48934106488855) (lf 16980549821) (lf 117659958689846)) (node (lf 31339772698647) (lf 68725718605853) (lf 3359035) (lf 138553095848026))) (node (node (lf 118209782210711) (lf 680003) (lf 66528037642343) (lf 3539315)) (node (lf 1417385) (lf 6510207053) (lf 1099011914909499570) (lf 95668115193886)) (node (lf 20267261994) (lf 66526963769431) (lf 3285391) (lf 12483076154)) (node (lf 3825655849) (lf 139103053766861) (lf 3293509) (lf 16242221170))) (node (node (lf 50031738740763) (lf 13893181639) (lf 1630362445917470794) (lf 3473789)) (node (lf 12282306727) (lf 63228026183699) (lf 139104664576213) (lf 11677319203)) (node (lf 63225878454323) (lf 123709622493337) (lf 3440927) (lf 16241279043)) (node (lf 136901614297257) (lf 6510338127) (lf 3359067) (lf 138554572243056))))) (node (node (node (node (lf 1630351) (lf 1116994424494424216) (lf 6376054863) (lf 3244381)) (node (lf 120409073901723) (lf 15503843527) (lf 130307900334283) (lf 3408255)) (node (lf 15503581351) (lf 133605092925651) (lf 2039929) (lf 14630469667)) (node (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3195173) (lf 123159127523406))) (node (node (lf 1812127763) (lf 103366643761306) (lf 133606435250403) (lf 3457383)) (node (lf 1302559) (lf 119860593524939) (lf 132507057873101) (lf 10201374744)) (node (lf 32438747488267) (lf 16443416787) (lf 1121530463204868280) (lf 11677769774)) (node (lf 12416622771) (lf 120960977617098) (lf 3162419) (lf 133055269191766))) (node (node (lf 30238650327059) (lf 103916399599773) (lf 1612345848116297798) (lf 3285391)) (node (lf 123705863954585) (lf 1695823) (lf 64329148424243) (lf 119857237147676)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 2072817) (lf 126456051843126)) (node (lf 1396146124410372118) (lf 68725987057693) (lf 3375425) (lf 131956428636256))) (node (node (lf 972878684850667668) (lf 1876169) (lf 13282196222757368004648) (lf 3375481)) (node (lf 1876149) (lf 7584096333) (lf 66528306159669) (lf 117658348077086)) (node (lf 96768768688294) (lf 66526426865689) (lf 3449251) (lf 133053390143546)) (node (lf 66524279136281) (lf 139103322218701) (lf 3244363) (lf 128658296356966)))) (node (node (node (lf 108862792450190) (lf 33539064422427) (lf 1843297) (lf 3408225)) (node (lf 119859250970779) (lf 15638143177) (lf 129758144512170) (lf 3539327)) (node (lf 7046766631) (lf 133055269994707) (lf 66527500640313) (lf 15704342563)) (node (lf 133603213631667) (lf 52233044189259) (lf 3326245) (lf 128656685744206))) (node (node (lf 5570256915) (lf 4094124077) (lf 827491) (lf 3260777)) (node (lf 157236471259158) (lf 1679437) (lf 130307900154029) (lf 131951596797976)) (node (lf 90067113590792198824411146) (lf 16443482325) (lf 68727329235005) (lf 131953073193006)) (node (lf 12685090997) (lf 1810525) (lf 3391797) (lf 14630559834))) (node (node (lf 100615985504407) (lf 21475328056) (lf 127008828350631) (lf 3457393)) (node (lf 123156108116120) (lf 52232104534087) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 15906218155) (lf 118761685926086) (lf 1974497) (lf 136351656640566)) (node (lf 101167352135846) (lf 105181121517887267174711324) (lf 3506497) (lf 15435874405))) (node (node (lf 50029859676187) (lf 125358554317000) (lf 136904835915977) (lf 3539321)) (node (lf 56628003282983) (lf 1728595) (lf 68727597867061) (lf 15369224222)) (node (lf 132503030849709) (lf 119311441764505) (lf 3383707) (lf 14362001475)) (node (lf 8120639529) (lf 9298167940976811344076) (lf 3539279) (lf 138553901154406)))) (node (node (node (lf 5033517067) (lf 1414163272302936090) (lf 15101304993) (lf 3539297)) (node (lf 1279072875734867994) (lf 58829174300683) (lf 1941613) (lf 95667712540696)) (node (lf 15637749927) (lf 6241820755) (lf 1693419987324829752) (lf 16912449571)) (node (lf 1482805) (lf 12765570287955625001034) (lf 3309867) (lf 138552290541646))) (node (node (lf 116560313385109) (lf 68723570860077) (lf 1876195) (lf 3391851)) (node (lf 88521357582479) (lf 893005) (lf 7584194665) (lf 86871887822876)) (node (lf 129205167038635) (lf 48934106587159) (lf 1711436585662906428) (lf 102266795671606)) (node (lf 9002857885867424759956) (lf 53332555816989) (lf 3473719) (lf 131956025983066))) (node (node (lf 118209782161559) (lf 21475328056) (lf 127558852591782) (lf 3391859)) (node (lf 811043) (lf 13893189774) (lf 134156727894226) (lf 136349911810076)) (node (lf 15906218125) (lf 1777753) (lf 3195139) (lf 117660227125306)) (node (lf 100617260679318) (lf 123709890977949) (lf 3195205) (lf 16107044965))) (node (node (lf 50029859659795) (lf 1468229558850871362) (lf 1925227) (lf 3391869)) (node (lf 100617059377319) (lf 63228026216531) (lf 139104933028083) (lf 133051511095326)) (node (lf 1466419) (lf 136903762043081) (lf 3522845) (lf 15435874371)) (node (lf 101717107974297) (lf 9298154428528259072156) (lf 3424599) (lf 138554169589866)))) (node (node (node (lf 13892837519) (lf 103916399648923) (lf 63229100089443) (lf 3342691)) (node (lf 8117288054694580748428) (lf 120410416455883) (lf 68727060930605) (lf 113259898847256)) (node (lf 1400875) (lf 7852466261) (lf 16712016089) (lf 113261375242286)) (node (lf 4094107701) (lf 121510733439179) (lf 3440943) (lf 15369683030))) (node (node (lf 30238247673875) (lf 8389107757) (lf 1892455) (lf 3178861)) (node (lf 87971601760398) (lf 13758980237) (lf 16175145137) (lf 102265050841116)) (node (lf 128655344107691) (lf 52232641470487) (lf 16980484317) (lf 119858981978166)) (node (lf 30239992635415) (lf 68725987057749) (lf 3391803) (lf 15033213024))) (node (node (lf 14429905047) (lf 811075) (lf 62129454243881) (lf 3277173)) (node (lf 1482921) (lf 7583948877) (lf 133605831098546) (lf 100066161770526)) (node (lf 20267261990) (lf 53332287348761) (lf 3293443) (lf 15369453626)) (node (lf 3825655833) (lf 121510733389981) (lf 3342661) (lf 16643981413))) (node (node (lf 85232590957988797898440714) (lf 127008023060679) (lf 1630362445917470762) (lf 3506557)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 139104664576181) (lf 12214255651)) (node (lf 63225878470707) (lf 123709622395033) (lf 3473695) (lf 16643981379)) (node (lf 136901614297241) (lf 6510338079) (lf 3391835) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a402c30b069d 0xb843ca48078866 0x202e3fd87cb1013 0x20360e884d306a1) (w 0x1882407c05506a5 0x204e2e388118d0a 0x171c2bcc6850af1 0x167a40bc0ab102b)) (q (w 0x56c31288198cda 0x1f0c22e87ca9037 0x207e34285c6903b 0x9542e8c56d0ba1) (w 0x9542b585ce9043 0x1ac11248238b02 0x209e336866a904b 0x95428988298b96))) (q (q (w 0x19ac336864c9057 0x20be00182d8905b 0xd5c418c28506a6 0x20d603e875a9067) (w 0xd5241bc42708a1 0xde41374839905e 0x20f6342859a9077 0x20fe335866d0c21)) (q (w 0x1832420c45d0a21 0x1a342a148438af2 0x1604423c56b108b 0x150a425c0af1093) (w 0x199c426c56f0d06 0x21463428666909f 0x1a0a429c6850c19 0x150c30688558d0a)))) (q (q (q (w 0x2166408866690af 0x216e22e8841088e 0x1bd242ec6850b79 0x172c12a485f85da) (w 0x1454430c66b0ace 0x219633685ca90c7 0x1134433c5690c4d 0x21ae00282d890d3)) (q (w 0x21be13d886d88b2 0x210242ac8550ccd 0x207c2cd4871909e 0x214642885b090e7) (w 0xe9a43ac00305b5 0x9c41694877854a 0x21ee14182d290f3 0x192243ec11708e9))) (q (q (w 0xbb43f8487f8d0a 0x160e2b685829103 0x128c2c486650c81 0x220e09c816c8947) (w 0x742442c0f302b5 0x40c0ea4887831e 0x1eda445c0531113 0x20f4324488d85da)) (q (w 0x1684328857e911f 0x224e11886d29123 0x1d9244ac2710685 0x22663ad889785da) (w 0x213c28a489b8a8e 0x113407581d6913b 0xfe41fd8798913f 0x1e6c20087ac9143))))) (q (q (q (q (w 0x1f405648a19142 0x115c08e81ce9147 0xffc37448a581fe 0x101437548a787f2) (w 0x572453c8a70f5a 0x41c22b48a98252 0x169e33885a69157 0x702456c05d0181)) (q (w 0xcb426b48af83c2 0x93a458c30706a2 0x6c428248b38466 0x13bc11a8534916b) (w 0x22e623184b8916f 0x145c416c82d0971 0x22f624c845d1177 0x2b4412c22b1049))) (q (q (w 0x15a42e3857f04a2 0x166e2cd85a10ade 0x176245fc85d0b8d 0xf3413086070cca) (w 0x23060828452879b 0x230e1298815015d 0x231633b86790c1d 0x184a463c051017d)) (q (w 0x232e2e788c98c2a 0x17b2466c6510bd5 0x159c2da45ed8c2a 0x19dc33c85c8919f) (w 0x1ba2469c25311a3 0x1a142fe48d58802 0x16fa46cc60d11af 0x23762bd88db8cf2)))) (q (q (q (w 0x98446fc5630bbd 0x1a242a148e18b1e 0xf9c1f1826e91c7 0xf7414f83aa91cb) (w 0x20ee1b7883a91cf 0x23a639180230f09 0x23ae20184070f31 0x57c476c5690b41)) (q (w 0x1e6a478c5cd11df 0x1c92479c3fd080e 0x1eaa47ac72107f6 0x1e0a47bc6fb0812) (w 0x1b9a47cc6e50812 0x23e647c840b080e 0x23ee39e84010e7d 0x145247ec6850b61))) (q (q (w 0x23f42e348ff9052 0x17da481c1c51203 0x241e2be89058cda 0x15f2484c6850be9) (w 0x1944345490b919e 0x16862a185a1121b 0x15b42d2490f82be 0x1cf40f087a88b4b)) (q (w 0x244e08281d69223 0x1d3a48ac3dd04dd 0x245e3a0873d06ba 0x160248cc6790ced) (w 0x207c2fa456b8ad6 0x1d040f087ca9237 0x61c2ae85a8923b 0x1e7c074455d8b16)))))) (q (q (q (q (q (w 0x24862ea8260923f 0x163a491c7e501d1 0x1baa2b1c0db0ac6 0x13622c7c40907f6) (w 0x249e21b8925887a 0x302494c8cb04a5 0xfec3ab492b810e 0x4e4248492d8eb6)) (q (w 0x240e4818256925f 0x36a498c0230181 0x236c2d944a38946 0x24d6213848e9267) (w 0xb6249bc6790bfd 0x9e416c49398506 0x24f6466857e9277 0x24fe07d846d08ad))) (q (q (w 0x1c822dac8190b69 0x1e7a40cc6dd0812 0x1b724a0c6ef0812 0x1b9a4a1c71f0816) (w 0x10143cc48d591aa 0x1b6246ac8d50812 0x1a0a4a2c2330462 0x207e2a18253103e)) (q (w 0x8c436749478482 0x90439a49498ec2 0x10143dd494b8d76 0x1174225494d8df2) (w 0x1be42058794929f 0x1be420487a892a3 0x255641180ae92a7 0x163c3cd83ff0dcd)))) (q (q (q (w 0x1f0c1ff86f08b1f 0x256620f86f292af 0x107c3e2495b8dee 0x256c1ff87c912bb) (w 0x25860d5803892bf 0x258e37783ff0f81 0x259621b843d09ad 0x259e0af8891015d)) (q (w 0x1604346c6150d19 0x25ae2b4864e92d3 0x25b6390835d0e65 0x1b243e683bd0f59) (w 0x25c6271851492df 0x199c4b9c6850c69 0x25de14382d892eb 0x25e611c8129042d))) (q (q (w 0x80e10280df0405 0xeb2102c8f104a9 0x812478c29105de 0x171c12a497b81e6) (w 0x12e24bfc56f12fb 0x19b432c488f911e 0x12e443f86348cb3 0x21fe34286548c6b)) (q (w 0xa1416c49818b8e 0x261601082d89307 0x30c05d4987850a 0x5ca4c5c0511313) (w 0xa1400741738232 0x263e4688250931b 0x25cc33a49918a6e 0x9ba4cac47d1327))))) (q (q (q (q (w 0x19e42d94997860a 0x10ec25849998cae 0x266e00582d88963 0x26760d381af0449) (w 0x144c29989190cd1 0x267e45f82148cd3 0x16d40b049a184a2 0x1e1c20187ac8b6b)) (q (w 0x269633885529347 0x269e06d80010b0a 0x8924d4c4e30df1 0x19e432b49ab8456) (w 0x26be43f8666935b 0x26c626589990385 0x16cc28a833b0385 0x195c2b785650cce))) (q (q (w 0x214428a45b38caa 0x133419f83330386 0x19e4311433f8b66 0x16740b045b38cae) (w 0x195e2e382528c47 0x1bea4d9c1e10fe9 0x21cc12949a99352 0x26de11989b582ba)) (q (w 0x24dcc1770399 0x188a2a9c5550aa6 0x155610b85bf0aca 0xb62311c9190c95) (w 0x138c26649bb801a 0x26fe4cd80c0937b 0x27060e288510a2d 0x7144bfc97f0b61)))) (q (q (q (w 0x4fe0a4813e9387 0x16fc4e2c6790b39 0x27261198252938f 0x5b24e5c8d30a6d) (w 0x25fc0e149cd9376 0x77c0f086b2939f 0x22fe45f821693a3 0x78438c49d384a2)) (q (w 0x1f241fe879293ab 0x1d041fe873a93af 0x1f2c1fe879493b3 0x1e5c1fe87cc93b7) (w 0x277e04383a893bb 0x268c1fc83fd0f09 0x27860bf821a9347 0x27842b6c56d0b85))) (q (q (w 0x27960ef86a093c7 0x10aa4f3c0f30899 0x217433a442b886e 0x27ae00f80be93d3) (w 0x85a4f6c497091d 0x15bc0b685bd023e 0x27be15282da8b7b 0x26660e089990999)) (q (w 0xcfa4f8c2e50f8d 0xfec3c1433f89c6 0x228415289f38f0e 0x78412a49f591e6) (w 0x27e6176879093ef 0x123a4fdc45d0a2d 0x15a42e649fd894a 0xff41ff86e48ad3))))))) (q (q (q (q (q (q (w 0x1e1c20586ea93ff 0x229c15289ff93fe 0x280e11889a09403 0x193a4c6c1131319) (w 0x7022b4c2550ad2 0x5fc501464f9266 0x1a4c1ff86a49267 0x281e05a82d6940b)) (q (w 0x28263a083ff0dbd 0x2452505c17f099d 0x28361d3891587b2 0x27ca507c9f90f0d) (w 0x24040e148f391e6 0xffc36e490184a2 0xffc37949f38e4a 0x194431d4a118f8a))) (q (q (w 0x52c0a881688c77 0x285608981689427 0x84a50bc6790c6d 0x271431b4a198ada) (w 0x9424e2c48502ba 0xff43ad486590ca 0x7c4d14a1b8eaa 0x287e17687f8943b)) (q (w 0x28863e183fd0f19 0x17c2511c1e113b5 0x28962ea85f18ce2 0x1792513c26105fe) (w 0xa6c2ea85e58ce2 0x1143524a2984c2 0x28b627187969457 0x145a517c2a50759)))) (q (q (q (w 0x126429c4a3188b6 0x28d600682d29467 0x28de00f80090181 0x113251cc00d10d5) (w 0x18dc3128485059e 0x16742cf85650ace 0xb3e20f812902c2 0xeb22b2c419017d)) (q (w 0x19b431245678616 0x223e447815e8c6f 0xeaa51dc4190175 0xf4c1374a3d87a6) (w 0x29061e983a6947f 0x290e004800d06a9 0xd4a522c32b04dd 0x38c0ba4a47801a))) (q (q (w 0xdac1b8826e9493 0x293614283549497 0x81a527c9af0a29 0x26bc2664a5181ba) (w 0x1322529c4e30a2a 0x9ba32ac56f0caa 0xf4451f4a55864a 0x29661b0851494af)) (q (w 0x14e252dc29f05a9 0x18ec2404995932a 0x297e476815c94bb 0x1ec2530c02305b5) (w 0x14e2531c78b0806 0x17522b7c56f0cea 0x26961308001134a 0x29963ca84030f75))))) (q (q (q (q (w 0x299e39f84030e75 0x29a634f84030d45 0x1eda535c41d09b1 0x63c0eb4a6d85ca) (w 0x1e14200878294df 0x271c4f04a7191d6 0x1e7c203878a93c3 0x29d60c7822894e7)) (q (w 0x1922470c8e101b5 0x101c3d14a7790ba 0x101c3904a798f1e 0x101c3c84a7b8e3e) (w 0x10043ac4a7d8f4a 0x16d40e34a7f8eae 0x1e8420087b29503 0x2a060798a809507))) (q (q (w 0x2a1639084010e45 0x2a1e35084010d45 0x2a2638c81df0d2d 0x2a240ef80f30d55) (w 0x1eda544c1c3038e 0x10a2545c7a50802 0xff43e24429886e 0xff43924a8d8f1e)) (q (w 0x24a42094a8f8e3e 0xfcc13483f49253 0xfd6185835087e7 0x1c7c548c2e50e5d) (w 0xf7415183aa9527 0x203e41d880e952b 0xea454bc32f09ad 0x267c1294a998612)))) (q (q (q (w 0xb4a54ec2311537 0x9cc38f8a9f854a 0x2a8613884270e56 0x25a2aec55d01b5) (w 0xaec1d445758aea 0x10c0554aa3875a 0x63c26f4aa58812 0x2aa633c857a954f)) (q (w 0x8cc10a88dd0159 0x2276271889c9557 0x1a1a42bc8570825 0x150c1cb8aad926e) (w 0x2ac61fc83b5155f 0x15d6120806f0ae9 0x942559c2a9074d 0x134c2814ab58482))) (q (q (w 0x23fc12844d3835a 0x23fe04382248a07 0x8462428211099d 0x15be1cb856f0bf9) (w 0x135c22d84e10a21 0x122c1144ab788a2 0x11f255cc087075a 0x1f40554abb8932)) (q (w 0x2aa655485fe957b 0xbc617c82f11349 0xbe61bf837d04dd 0xe6a55fc1f104a9) (w 0x12e2560c29500de 0x2b163428ac38c92 0x1f2a563c3970bfa 0xd52564c7cd0a8a)))))) (q (q (q (q (q (w 0xed41cd4acb8506 0x285650a816c959b 0x104a567c5490499 0x2b461cc88d991b2) (w 0x25a62a189690159 0x2b4e34b81f10a2d 0x163406d845f0971 0x8fc13085dd0c16)) (q (w 0x14cc29c831f0346 0x136256ac6490cea 0x6841284ad7831e 0x2b6611d85350476) (w 0x11d256dc0830179 0x140427c80e90952 0x2b7e170872495bb 0x2b86270817709b5))) (q (q (w 0x70a571c22b044d 0xed439a490b9216 0x1294170872e95cb 0x16040584ae78e6a) (w 0x11b422940b18c2a 0x177e2ef82608b03 0x2b9e42b83b515cd 0x18342528ae50825)) (q (w 0x17d417086850e5e 0x150c34685f895cb 0x104a574c3470d1b 0x14cc33b86790c1e) (w 0x1a1c2a1460f876a 0x2bb61e3885695d7 0x138427e860f0e69 0x3f40fd81d48c1f)))) (q (q (q (w 0x2bc61da885695df 0x19de33b86790d0d 0x2bd62998af38a86 0x12a457bc0fd01d1) (w 0x764397803b03aa 0x17dc28a8841068e 0x1a24342866d0cce 0x138428085430d06)) (q (w 0x4042c04af98e52 0x114a2c0c0e90966 0x2bf62288afb801a 0x13f42c080dd15ba) (w 0x9a421384d70a02 0x2b7620e84948b03 0x189a423c8470c05 0x189e2238543121a))) (q (q (w 0x1a5a486c72f08ba 0x53c56e4aff80ae 0x1ca439784b310b6 0x111c42c851695bb) (w 0x2166395872f08ba 0x70c20988530b61 0x234429c45b18082 0x2c06345854290a7)) (q (w 0x1cd2486c90d0e55 0x8cc38d4b038a92 0x2b9e2018ae6960b 0x1c92583c2ed0e5d) (w 0x18542fc4b098a9a 0x150c33b85388bf3 0x2ba60258ae89617 0x138427e854f15b9))))) (q (q (q (q (w 0x2b7638f827304d2 0x10744ea854f10b1 0x1c7c1398add09ae 0x2b1431048598e56) (w 0x1cac397845d088e 0x125420e86268c43 0x1cbc259845d029e 0x2b7627e82690e52)) (q (w 0x153c3974b0d8a9e 0x15b43474b0f85ca 0x183a10dc5430436 0x17ac1684b11892e) (w 0x194634585eb8ca2 0x1a2e30b85d11569 0x16e2589c2e10e3d 0x70c3478b158ba6))) (q (q (w 0x2bc43924b178a86 0x17c1a88a4b1633 0xd4258dc2690e52 0x1c7a58ec34f0016) (w 0x16c5268ae795ce 0x1c640f385b10dba 0x1ccc1b786971636 0x292c39283b506da)) (q (w 0x136c0bb82690e52 0xd5c1fc8b1d065a 0x1ca458e8a4b0e4a 0x21e456e45b184d2) (w 0x13e4399872b0a9e 0x1c7c1398b0c95bb 0x1ccc588872515ba 0x2c6256ec72b09f2)))) (q (q (q (w 0x1c8c2d88723150a 0x1b7403e8aaa961b 0x188413882db003e 0x2aae2a6854f0e66) (w 0x1ccc31082730e3d 0x2c342a6854f1556 0x10740bb818f0e36 0x125c56e84d709b6)) (q (w 0x1c8c2d88721150a 0x1c16946218e56 0x2b765738aab85ae 0x2aac42c854d0e65) (w 0x1c843108add0e4a 0x2c1a310c7230b62 0x2b764b688598a96 0x2c3c38f45b18b62))) (q (q (w 0x16c43928aab15cf 0x150c56286828b63 0x1c8c2d88620958b 0x293414288748b63) (w 0x21d656f871e8c43 0x2b7e3978aab1625 0x1cd42a48725094a 0x20b442045b18b62)) (q (w 0x1cbc586c45d105b 0x1cac30787250a9e 0x183e27c873309c2 0x27542a188550a25) (w 0x150c33b85349623 0x63c38d82330cef 0x153c397845d1622 0x183c4b68b118e4a)))))))) (q (q (q (q (q (q (q (w 0x2c743998735150a 0x138419684f909fa 0x16c424384d709be 0x16c639584970e46) (w 0x184c30a867f0a71 0x1c92307c94b0826 0x125c307461395be 0x2b7439283fb0e6a)) (q (w 0xcac3928b1d0e42 0xebc1ed83d107b2 0x140a307c5b1074e 0x27540c880851296) (w 0x9cc399896d15f2 0x1cac27c84fd0e42 0x29ec58884e10a02 0x13f458e87330e6a))) (q (q (w 0x1c7c270832d09f2 0xa9426b84df1532 0x125c2d8860f090e 0x219433545b18e56) (w 0x88409d460f8a2e 0x2196111871a8cff 0x1602328c6510a85 0xd3a2c0c5b10e52)) (q (w 0x129c58345b186ae 0x2aac5494add84de 0x9bc15e84a71527 0x7422c0c5810e52) (w 0x1c7a56fc1cf0012 0xe9c3914af985ca 0x2c662388afc9623 0x2196115823310c9)))) (q (q (q (w 0x1cbc58dc2ed0e49 0x9cc5728342963f 0x152c4b68aab0e3e 0x129c13783070e42) (w 0x16041778729163e 0x2b9639283f90e56 0x18342a5896d0825 0xed41cb85fd0d0a)) (q (w 0xc1c58384a50e6a 0x2b9414882bd04de 0x1604177872907f2 0x12c0554ae58e4a) (w 0x1c8c1848adc9643 0x1c94394858115ca 0x145a572c54d15bb 0x213e38c81e7109e))) (q (q (w 0x98430c86710ba9 0x2a4e15e8a929647 0x23c1b0818f109d 0x32406280a50d2e) (w 0x2b1c26c83bd0d76 0x11745558291090e 0x1c8419383290e5e 0x2b943998307150a)) (q (w 0x106c24b82ef0e56 0x55418487230e6a 0xc942a484b302ae 0x2b742c0826f0646) (w 0x1cbc57c87291526 0x1982243cadd0a9e 0x98427985dd0c16 0x2a4e22e8446909f))))) (q (q (q (q (w 0xd12563c11903a9 0x2c4a56ec611120a 0x3a2572c2bd10f6 0xc9c27d826f095e) (w 0x2c9609d849495f3 0xc32593c0ff08a5 0xeaa572c26f15ca 0xb0425784950cfe)) (q (w 0x109c184826f057a 0x17662ec82608cff 0x1ca41c58ae5090d 0xb9c1304ae58b02) (w 0x13c432f86470bb6 0x1a1433a85330346 0xa441cb856f0bfa 0xc4c259814f092a))) (q (q (w 0xfe41da8ae504d2 0x125c26187270e3a 0x1cbc243842705de 0x16042a287350a0e) (w 0x2be22edcb090e52 0x1c8c33f84d91632 0x109c2c087290bb6 0x23641cb45db890e)) (q (w 0x37423a8afc8bfb 0x236614384588cbf 0x21f6228887d08b1 0x16fe2df867915d5) (w 0x1602572c1b30449 0x21f4144838b061a 0x176c2438729084e 0x197c2a484b295f3)))) (q (q (q (w 0x2c1c3928af904d2 0x176c2438729084e 0x37c23a8afa95f3 0x19fc25584d90a0a) (w 0x2be4391830904de 0x160439485db10fa 0x21b2255c487084e 0x19fe21385db850e)) (q (w 0x3a40c682a71649 0x19fc2138afd08da 0x9bc184832709b2 0x1ca425584a9094e) (w 0x121e24384270b02 0x2c22255cb130e5d 0xa845554581960e 0x9ba436cb130cff))) (q (q (w 0xa8c5204af98cfe 0x21d2584c7231483 0x21b43974b199556 0xd5402b838890db) (w 0x17741304b25869e 0x2ca615183a68bbb 0x150a595c1f10d2d 0xa843104b2d880a)) (q (w 0x2cb442a8516965f 0x107426b485583ce 0x1894420844709c2 0x1a24342866d0cce) (w 0x1412598c45d0d06 0x2cce26b84df035a 0x1cbc3998b310a85 0x237c2c94b318e56)))))) (q (q (q (q (q (w 0x13b40f980f504c2 0x189442085170892 0x1a24342866d0cce 0x1b7442a8b2d0d06) (w 0x117439386fd0e3a 0x14a4599841d0e66 0x9c41aa805b0e52 0x1cac39784031662)) (q (w 0xd5c1ba86971612 0x2c7c597871f163a 0x1604394826f055e 0x1c7c13986268b27) (w 0x1ccc22e840115f2 0x2ccc20e872b0e5e 0x1c8439485810a52 0xf4c58c45818b26))) (q (q (w 0x160439182a3074e 0x1606397872904de 0x28322c9c1f104a1 0x275412846278546) (w 0x21b42a4872490ab 0x1ca413785810e6a 0x113408784688b03 0x152c2c0410f888e)) (q (w 0x2c741ab885688d3 0xfe442b486d8e4a 0xfe41da886d12da 0x16042a784690e4a) (w 0x11a42a3873488d3 0xebc43644698b02 0x1c8c15183a707a6 0x2a3c394826f08d2)))) (q (q (q (w 0xa8c1d383d30c42 0x11a4391872904de 0x237e512826090db 0x9418d8a258606) (w 0x17d404a8343068e 0x18342e986850aee 0x1c7c20982730c2e 0x1c845558a7b12da)) (q (w 0x1aec392824110da 0xebc1ef83d30e6a 0x2a8c1d3862700d6 0xabc26187270e3a) (w 0x11a4391854b0546 0x1cac394826f0b02 0x2561b68b1c804b 0x184a18dc6150c05))) (q (q (w 0x12dc56a44698a96 0x215c19a82e7088e 0x19b431286830d0a 0xa441cb85430d12) (w 0x1a1c33c85ff08d2 0x1cd439783b50a86 0x1c7439285450a96 0xe2c54287270dfa)) (q (w 0x2542a6872b0e42 0x9427c84d7083a 0x88410d871a88d3 0x12441d6811f00d6) (w 0xa94589458182ee 0xfec27c84db0b02 0x1c9439780950e42 0x11a4391854d0a96))))) (q (q (q (q (w 0x70a04ac025090e 0x21c439744698096 0xdac58e45818e56 0x180e5478a7b0beb) (w 0x145a309c54f1219 0x1c644ea81c3067a 0x31402c80ba867b 0x1cc03e86bb0dba)) (q (w 0x1c6c119821500d6 0x16e42e1833d031e 0x1a3c34285d30cce 0x1cbc22e85430d06) (w 0x5dc395854f0c26 0x16e63458412867b 0x170e392896d15e1 0x1c8404a8733067a))) (q (q (w 0x185626b841d09b6 0x151c39785491635 0x123230ac6150e6a 0xeec2994627854e) (w 0x19d42ea8261093a 0x1a0c30c86850ce2 0x1c7419e8543084a 0x11dc26187270dfa)) (q (w 0x2fa19ec54f0e5e 0x1a2e0eb85d5800a 0x7644ea80eb039d 0x199c31285130892) (w 0x1a0c34486850cda 0xcf426f841d0a86 0xc4c2a7872f08ba 0x138439580950e66)))) (q (q (q (w 0x21b601284fd0e6a 0x2c261da86110825 0x13f439a886d0b85 0x1c8404a80250c2a) (w 0x16fe2df82148b87 0x184e26b841d0c25 0x2bc230ac5f50049 0x18543928b1d06ae)) (q (w 0x7c457f46158b86 0x2c742e1486d93aa 0x8ac0f8860e95ff 0xcac41d85410d2e) (w 0x1cbc22e8aff06ae 0x185439a854709fa 0x9a424387290b86 0x1cac04a8733004a))) (q (q (w 0x1c7c13986128b87 0x184e39583d110ee 0x1c7c30ac2a51555 0xac16e8a2495ff) (w 0x19b42fb83470686 0x1c742a182730d12 0x17de18984c30e4e 0x184c392896d15fe)) (q (w 0x1cac04a8733004a 0x184e39085c30e46 0x170c39585f70049 0x1c7c587872512da) (w 0x94309832f10ee 0x1c842e18723012a 0x17dc2fa88748bef 0x1882309c72f004a))))))) (q (q (q (q (q (q (w 0x1c8c3098621854a 0x942309c5f70b86 0x1aec2e38085160a 0x215c34183c70d0a) (w 0xea434b81f10a86 0x2c741ab832b1076 0x21d639a82690e52 0x21d2512c32b1639)) (q (w 0x25439986130a8e 0x1c8c2fb85f50e4a 0x1c9204ac0250b86 0x2a141fd887707a2) (w 0x180c2fa85c38e42 0xfe431087228bef 0x180c2e185f70e4a 0xe62012c025012a))) (q (q (w 0x2ab41cc409580d6 0x7c16c45f78a86 0x88432f813a8c07 0x21f414382a70752) (w 0x135c134832f09f2 0x52c09d461389be 0x153c3094621843a 0x153459946138e52)) (q (w 0x123439486130a92 0x121c0128935084e 0x25b422d85108c27 0x86232fc73315fa) (w 0x19ac33685c10466 0x88438d8b1d0cbe 0x138408f8a9900d6 0x13e419684df02ee)))) (q (q (q (w 0xa9c26b84fd0e6a 0x2ada10cc72504d2 0x2c24336866b050e 0x17061fc873312da) (w 0x170432fc283069d 0x1cd410c82a50e46 0x24d419684fd09f2 0x121c213848d09ae)) (q (w 0x8663098725004a 0x12ac2a3854b1665 0x1c9410c826f0542 0x109c24687290c26) (w 0x1122012c487004a 0x7c4281421981d6 0x17060ef82548957 0xe5c19e852b0971))) (q (q (w 0x1a1433c86490bfe 0x11742a186830d0e 0x15342a087330e6a 0xa442a786210e5e) (w 0x121c26a848f091a 0xc4c391872b05de 0x1ca41378325064e 0x2434399433d804a)) (q (w 0x9cc2ffc54d0a9e 0x75c42a46138e56 0xb64245800310ca 0x189422480eb1556) (w 0x1a1433682710b8e 0x1a0c344845d121a 0x1cbc2a685430e66 0x1c84309871f0a9e))))) (q (q (q (q (w 0x1cd420e8a850e56 0xc9c19e84d90a92 0x1c84012872904de 0x10f445a433d950a) (w 0x141621e85048c27 0x12ca23ac43908e9 0x10e423944b38876 0x189650e88a688e7)) (q (w 0x4c2269c43d09a5 0x10c4232413181a6 0x13ce21a84f288cb 0xa6a14ec25b0539) (w 0x10c4233429b84b6 0x13d621a84f488cf 0x61a278c43509e1 0x3540c2418781aa))) (q (q (w 0x3d606880f481ab 0xc0a0c2c4330941 0x97417f430384ba 0xc0612e830085ff) (w 0x9da097c0d3025d 0x96413a427784b2 0x108e06b842284eb 0x1092210c0d70841)) (q (w 0x101455e442581ae 0x19ae0298aee8943 0x2bc2341c3f91599 0x974178468587f2) (w 0x1a1e1fc8ad085e3 0x22afc55f0001 0x155c00045618ac2 0x15662ac80008aaf)))) (q (q (q (w 0x36a000c55b0001 0x161c06d455b8b0a 0x161e2c480da8b0b 0x36a2c4c58b01b5) (w 0x16bc0d240db8b1a 0x9862eb8260834b 0x150a206c6090819 0x19e40d245438d1e)) (q (w 0x15c63368570834b 0x18622bbc5d30aed 0x19c42f0458b8ce2 0x165633885948b1b) (w 0x155a2d7c6730be5 0x19cc2c245578ce6 0x98633982608b0b 0x161a2acc6650ab1))) (q (q (w 0x19942ec45878cca 0x175e323861a8ba7 0x22ecc6470c5d 0x191c2c440018c8e) (w 0x157e305855e8b13 0x16622eec60b0bb9 0x17142d645998b8a 0x15862e285608b5b)) (q (w 0x1082211c25f0845 0x97c212442184be 0x108e2178422884b 0x1092210c42f0841) (w 0x10dc2164425885e 0x134e19384d2885b 0x2ba22e2c4091641 0xc2419e45e18812)))))) (q (q (q (q (q (w 0x1ca4012826f060e 0x17ce1ad85dc867b 0x1094482861d0686 0x1534399890d11c6) (w 0x130c38e87270a9e 0xcf415782ef08ee 0x2be438f8273004a 0x1cac3948a850e42)) (q (w 0xb5a304c33d04d2 0x1b74150860b803e 0x186620184050e3e 0x32405281ab006d) (w 0x106c1de806b0d76 0xaec1cb839d0c42 0x12342478291057e 0x186413482ef09aa))) (q (q (w 0x14b42978ad48c37 0x21b428b851304a2 0x1074486827106a6 0x1c74393861b09b2) (w 0x213422e82af0dfa 0x150c2e88aeb126e 0x1cbc30c88e3104e 0xdd4569461b8e56)) (q (w 0x209c30d862f86ae 0x1cac397845d11c6 0x20344ea461b8c32 0x1384309851310da) (w 0x238c413862f0c36 0x1cd4397873308ba 0x1cac2a4854f0a9a 0x9430c848704d2)))) (q (q (q (w 0x18263918609067a 0xa8c246841d0bfd 0x2be42468aa114f6 0x182418582a30e42) (w 0x9a401284870e52 0x153443e433d867a 0xc24153854f050e 0x4240c845ff84de)) (q (w 0x1866144830c8c13 0xa8c2a7854d10fa 0x9439485ff04d2 0xcf42438427091a) (w 0xcf624c8ac2804b 0x2a222ffc96b0971 0x144c38c866f162a 0xec436805d00a2))) (q (q (w 0x2a1420288b10dba 0x138422e8499158a 0x1cd4397873302ee 0x153c2a684df09ae) (w 0x9bc39584290a92 0x9439687230e52 0x18be22e8ac48c37 0x1cd439787330932)) (q (w 0x2a142a4854f0a9a 0x1cb4395861b060e 0x186e394826f004a 0x251410a89e90a69) (w 0x206404380830e36 0x126458e845d158a 0x153c39a87330e5e 0x138419684fd09f2))))) (q (q (q (q (w 0x137c26b806b02ee 0x9bc30d83091532 0x1cb439584290e52 0x140eb461b804a) (w 0x199611882508c8f 0x238204bc577012d 0x52c09e457788c2 0x19b61148225027b)) (q (w 0xe62338c84d0b8d 0x19d449b8537104a 0x260a339c84d15d6 0x1c7c36e8679803e) (w 0x18bc2018a85080a 0x1cd439787330932 0x1c8c2a4854f0a9a 0x18be012872d0e56))) (q (q (w 0x2b12344c29f1555 0xc2c22e868914f6 0x2ccc39787330932 0x15242a7854d0e6a) (w 0x1ca430d82690c5e 0x94396872b0852 0x18be1928a968c37 0x1a3e26c832709bd)) (q (w 0x2b22f5c5eb0c01 0x1b72406c2d1127a 0xaac1694855815a 0x2aec31d8b0090db) (w 0x1c8a43ac72d0e5e 0x29ec20183071566 0xc1c54248b18e3e 0x264c55d48b58612)))) (q (q (q (w 0x252c20e82950a72 0xf441f2862f0e46 0x264e39a8499075e 0x2c2a4f4c8750e69) (w 0xebc1f28a1d9296 0x1242b04a898e6a 0x7c36e4a97815e 0xa6416b85df152e)) (q (w 0x1c7439382910526 0x21142b583130dfa 0x2ab611f85628627 0x1384562853508c6) (w 0x108c26b8ad90c3e 0x130c37e8727083a 0x2ade42686750b8e 0x27a414883131621))) (q (q (w 0x10fc32f8721156e 0x1cbc24c8a890e66 0x15342a7872d0e6a 0xbc41a143138a92) (w 0x1c8c13880170526 0x18ec1d382d308fe 0x238c5808291120a 0x1c8426b841d13d2)) (q (w 0xc4c1ab836b065a 0x126437e87271512 0x1cbc39685490e6a 0xa4416b42938a9e) (w 0x14d4285825085e3 0x11fc08f8ac510ca 0x1cbc24c841d09aa 0x18ec42686750b8e))))))))) (q (q (q (q (q (q (q (q (w 0x94a189c72d1602 0x1a5c06488659296 0x9c41a1836113d3 0x241420d831310fa) (w 0x1c8442688e30b8e 0xbbc19283070646 0x9bc30d8ae70526 0x1cd42a687330e52)) (q (w 0xa4e2a780250a92 0x1cb438f89931161 0x22c600f89768627 0x197a4c9c61b1032) (w 0x22d4189899306d6 0x15242a7872f0526 0x1ca4137861b004a 0xc4e23188e08527))) (q (q (w 0x1a5a32fc3bd1581 0x24e245ac0c9157e 0xfa450e4993803e 0x2c2a50ec529075e) (w 0x14a435d894b077a 0x2af633882549513 0x32455fc69703e2 0x106c3998a891587)) (q (w 0x15343978499143a 0x9439682930a9e 0x188e3118534943b 0xa4414a8aab0e3d) (w 0x21f417788949513 0x2aec566c41d1666 0x211450b85f91512 0x14a4394872115d6)))) (q (q (q (w 0x21ec38f4a898e5e 0x21f2568c291052a 0x21d420e8ab70696 0x1cbc24c843f0e52) (w 0x1cb456887330e5a 0x9a430d854d1512 0x1cb450e83570526 0x2c44224a1d804a)) (q (w 0x95441485168163 0x2a2607584569053 0x2876581854f1439 0x29aa55bc12511c1) (w 0x12645854a6b82ee 0xa6a568c72d0e5e 0x11f2569c47f002e 0x21f438f841d0592))) (q (q (w 0xbbc1a1827105a6 0x1cbc24c8729074e 0xa44566887495ab 0x285c390872915aa) (w 0x1cd442285f915d6 0x27a420d4acd8e5a 0x171c566835706c2 0x9a430d8721109a)) (q (w 0xa4c50e872307a6 0x942a4854f0e66 0x8cc042871a93d3 0x7c455a82510d76) (w 0xa4420e8874959b 0x27a418583a71666 0x1ca42a4854f0e6a 0x1c8c1e98269004a))))) (q (q (q (q (w 0x962a68293143a 0x101438f89930db9 0x21d63918a850806 0x206453d829f0c15) (w 0x2876144835493d3 0xe9c14f894300b6 0x21d41e989e90616 0x9630d8293004a)) (q (w 0x252c149caf30a6d 0x138c1f28735075e 0x9bc1f187350e62 0x2a121f1c0250e52) (w 0xc9419583e3163a 0xf8e394826f07a2 0x2ad230dc5d104a1 0xf8c399487591a2))) (q (q (w 0x126414a856e87c7 0x234633882508adf 0x14da1f1c54d07c5 0x5dc26649e9898e) (w 0x19ce5758673135a 0xd1448dc91b04a9 0x1b741b081f10086 0x2b5606480c50d2e)) (q (w 0x272a56cc3e30835 0x272e27183bd0482 0x1254573c14f0965 0x1aea577c48d15d3) (w 0x1cd456c89cb1586 0x9439887330a92 0x2be6022834495e3 0x5dc36e868b0e31)))) (q (q (q (w 0x133401d8043008a 0x199c484887f068a 0x1cd40f884e30a2a 0x1a5c1ab87330a92) (w 0xdac39082f706fa 0x1cc4394826f15e2 0x1a2e5788419004a 0x51c0c285dd0c85)) (q (w 0x2bc631684648c87 0x2aea57fc2a50755 0x138c20f884112ea 0x2c163388acc92eb) (w 0x25a606389690db9 0x1a5a584c3051639 0xea40358b0512d2 0x2c2e1d28aaa92d3))) (q (q (w 0x19de39684990ced 0x252c58583ab054a 0x1c7c4b482ef15aa 0x2c243908ad91522) (w 0x1cbc2a4873509c6 0x1ccc1f1872904de 0x1a2c39180250e62 0x2c1458149698a9e)) (q (w 0xc8c1be86970752 0x9bc345872312d2 0x1a2e39983e30e52 0x2fa463c0c7118d) (w 0x2b5600f896980b6 0x2b5406289cb0d75 0x1c7c36e85490e6a 0x1c8c5428403080a)))))) (q (q (q (q (q (w 0x1a5c063841a95ab 0x14d434085d1159a 0x20c396894b0932 0x206439a83a90b86) (w 0x2c06045c394f6 0x170c00f82d91616 0x1cbc40c8a7b09c6 0x15242a78b090e6a)) (q (w 0x2fa2e1c73115aa 0x266c05f4acd80b2 0x29ec00f841915ab 0x1a2c2e1836b1032) (w 0xf8c394826f004a 0x127447043e38e66 0x8cc28145c3893e 0x904255468b83e2))) (q (q (w 0xa4403583aa8957 0x2bbe1528aee95b3 0xf8a581c2ef06a1 0x5dc11243e38a9a) (w 0x1c1aa4b0580d6 0xc0646f83009613 0x119246fc295155d 0x1441a84aaf8222)) (q (w 0x2c461778396961f 0x14ca589c4e315e9 0xc441a74b198932 0x61632081849637) (w 0x2c8613f846b08a1 0x2cca596c05106a5 0x109c2464b2f884e 0x145c0d084f29663)))) (q (q (q (w 0x13f418384d689e7 0x13ce2798510966b 0x136259bc05706a5 0xac1814b3989fe) (w 0xaa2181c343068e 0x2abc28a4b3b857a 0x9843168aaf8a22 0xf3a59ec6670c5b)) (q (w 0xbfa1e7c5d30c0e 0x181e26584c90062 0xa8c2464b3f90fe 0x17c50e4b41894e) (w 0x2d1613883529687 0x2d1e15c82b308f9 0xd3a5a4c5630c65 0x232c2094b4b84fe))) (q (q (w 0x2c662718b189197 0x121c0a782630965 0x121e2138b31092a 0x2d3622c828d08a5) (w 0x104a5a7c04b015d 0x184c56f4add95ba 0x2d4e118892896a3 0x14125aac0850449)) (q (w 0xf1c2094b578366 0x2cc415d862696b3 0xa241a94b5b884e 0x89c0d4819296bb) (w 0xa041374b5f8452 0x9a41878a4096c3 0x2d961ab841a96c7 0x13341cc820d0a6d))))) (q (q (q (q (w 0x2bac32c89371232 0x8cc40f4b6791c6 0x2c461488b1096d3 0x14da5b5c2730685) (w 0xef42ba4b6d8a1a 0xb8c2a787248aeb 0x2cae595889c96df 0x164a548cb6f1521)) (q (w 0x7bc12745939296 0x14dc27784ed0b86 0x22d44324b6f8a72 0x138c17b867290cb) (w 0x121c1cf8b2e8ce7 0xa3c20d44878e52 0xd5c1ba8b2a96e3 0x1744432841a9657))) (q (q (w 0x2dd601d8b0296e7 0xeaa5bbc2910755 0x63c0e74b798552 0x11740f8882896f7) (w 0x2dfe0ec825096fb 0xf6e1ef83db04dd 0x123424a82c115cd 0x2e0602d8b5c95cf)) (q (w 0xd4a5c1c05b06a5 0x14ac23e4b858502 0xeac17782910992 0xf1c35d80830752) (w 0x7540d38194970f 0x1640848b8983ae 0x2e36253848c9717 0xdde1bb836d04dd)))) (q (q (q (w 0x123424a84af0275 0x2e4602f8b5c971f 0x88a5c9c30f074d 0x15842f44b958326) (w 0x156c2ca812e8bd3 0x238c32c84c88b2b 0x99413483e2972f 0x2e6e4b98aba9733)) (q (w 0x2daa5cec2331251 0x1ac05d4b6b85ee 0x2dae3468b6a973f 0x2aa5d0c8210c2d) (w 0x63c1124ba38082 0x13ec0c684da974b 0x2ea611d8250974f 0x2b7a591cb230849))) (q (q (w 0x162c2ad4bab831e 0xa841694bad884a 0x21e61488878975f 0x2bbc57382691725) (w 0x2ec614184509727 0x21ea5d9c32310ed 0x7c42a4bb5853e 0x2ee60a7813a976f)) (q (w 0xa725ddc4990971 0x2be214ec9210bca 0x216439245e586be 0x2be61528b9290b3) (w 0xd0a1edc3db0755 0x9e458d427784ee 0xcac5d94b1b84ca 0x2ece26985409727))))))) (q (q (q (q (q (q (w 0x2a4438f88330825 0x2ef639288451192 0xeaa5c6c2a11719 0x2c2e15288771616) (w 0x215a462c8c50a6d 0x21643928bbd12da 0x25b6271853690b3 0x178a41fc83f0825)) (q (w 0x9941f84bbd84c2 0x11840788448977f 0x2f0e03580ac9783 0x3025e2c271088d) (w 0x29bc38d4bc7803e 0x177433084f09793 0x2f2e15d8a4489e3 0x2aea4eac9d504a9))) (q (q (w 0xc7c2784ad395a6 0x13e426b41a38346 0x14e40d18532979b 0x2f3e1a582d28347) (w 0xe0a5e8c2ab10f5 0x27521c1c26304d2 0x13c0e849d594de 0x2f5627084da97a7)) (q (w 0x1c6a52ac2bb14a9 0x352339c67316ce 0x17743304b678b52 0x2f5e0bb84d88cc3) (w 0xed439183af1615 0x2a4438f872510b2 0x2a442ed871e97b3 0x176e39a8bd9085a)))) (q (q (q (w 0x13241778bc30751 0x2aac148847d0a56 0x2bac2b58a17135a 0x176c395841f108a) (w 0x21641da8723075e 0x1cb4548871f0e4a 0x176e398873517b2 0x12125e1c17f1201)) (q (w 0x7c49d4bd9825a 0xea4394830504de 0x1b7404183ab053e 0xebc1e386bb0bb6) (w 0xed43918a910e3e 0x24ee39288590e6a 0x24241a2803b178d 0x152c39984e3167a))) (q (q (w 0x12d438e8727087e 0xbbc49d8721160e 0x1c8c1d780830752 0x176c36e8a910e3e) (w 0xf0c1e386bb0e62 0x1cd442c83b5077e 0x26b45c3493b8e4a 0x1cb420f8aeb142e)) (q (w 0x1aec04183ab054a 0xed439183af078e 0x2a4438f872510b2 0x1cac208893a960f) (w 0x1cc42ed86dd160e 0x176e39288590e6a 0xc2c41cc2851071 0x1c8c2ed8a910e3e))))) (q (q (q (q (w 0x1c9442c8735076a 0x2c1e08488d89277 0x2f2259ec28708ad 0x12c54b871900f2) (w 0x7c5db80050dba 0xec13882d90bbe 0x1c7439383450686 0x20c42a4a978dfa)) (q (w 0x2a5c17783a900d6 0xefc422856b0bf2 0x176c49d87210786 0xf1c35d8a910e3e) (w 0x1c9439a83b50e46 0x1c942088859075e 0xc8c18845db90b2 0x176c2a38b1e90ab))) (q (q (w 0x1144147887c8bb7 0x24ee13e82d890b3 0x2cb254bc2f70689 0xbdc1a14b1f9076) (w 0x2e1e2718502965b 0x176c2a68b2b0e65 0xb4c150842c9657 0x2cb25dbc26310fa)) (q (w 0x130c5db82710d1a 0x1a5c0f888628d1b 0x2cac390868d05f2 0x2a4438f83570b02) (w 0x1ccc271854f0e52 0x19ca2c0c5db0a9a 0x176c2a6873309c6 0xf8c58d872105ee)))) (q (q (q (w 0x160420d83af07d2 0x176c548871f0986 0xdfc55f45818e46 0x176c01287330ce7) (w 0x21ac00189d48d1b 0x19d45b782330e36 0x1c9c16c884d0b8e 0x1ccc39786fd0e3a)) (q (w 0x153c346841b075e 0x1c7c39a85810e62 0x1bf62ed854d1522 0x243420e830d1665) (w 0x20c437e827104f6 0x160439880250d1a 0x1ca4548871f1732 0x176c2a687330a9e))) (q (q (w 0x15343998ac30e6a 0x225439045818bb6 0x2cac2288357062e 0x1cac20d82b5079a) (w 0x116c22e88b51632 0x2b142e386750bf2 0x130c216884d108a 0x244207871d0e4e)) (q (w 0x1cb424c854d0e66 0x1a362ed854f0e5e 0x19ce39986730bb5 0x943398ac30835) (w 0xf5c585868d0e62 0x153439985810716 0x1cd4548871f0bb6 0x1aec4e587228b03)))))) (q (q (q (q (q (w 0x176c2a687330b02 0x19dc39746738e6a 0xf8c13d842a8cef 0xa941e982d315ce) (w 0x138c33986771616 0x153c2a687331296 0x2a4438f85db0986 0x24321f1c5810e6a)) (q (w 0x121c577841d1542 0x1a5c3388592890f 0x1cc4012858106fe 0x176c2a6873307c6) (w 0x106c33888648b27 0x941318b9907ee 0x153439983e30e62 0x19ce2c985810bb6))) (q (q (w 0x2c2a33bc2791009 0x153c1318b99090e 0x19dc390854d0e66 0x176c01285930ce6) (w 0x2a4438f83e30e62 0x150c1d78b7287c7 0x1cd42c983e315a2 0x252c2a687330a9e)) (q (w 0x73a1f1c5810bb6 0x15241f1448782ee 0x13c05f43e38bb6 0x13bc27685c28b03) (w 0x6e15f801a8b27 0x21f22edc0730731 0x24742894673884e 0x5ac08384288d1b)))) (q (q (q (w 0x16c06046fd8272 0x1ca6171873a8e37 0xa141a948658e82 0x2256176874090d7) (w 0x1cf448b83fb1251 0x1d441e382d9050a 0x22543a585470a96 0x22d6063874110ca)) (q (w 0x151c486c2ed0e95 0x1a144eac7511253 0x2a86170873a9523 0x125c24c84910e91) (w 0x153c172874a957f 0x1cec17187411587 0x2c2e08f815c95a3 0x1cea58dc37506a5))) (q (q (w 0xb8c3a04b2b85ca 0x2e6600f8ad096e7 0x207a5dbc5c71391 0xf1c2dc4bc98462) (w 0x2f6e44a874a8b73 0x1d3a5eec2e10e95 0x28ec1a94bdf83e2 0x8a251dc003000e)) (q (w 0x8c41294be18272 0x2f96213849497c7 0x1d42338c6711165 0xb6439d4be78482) (w 0x2fae2a4875097d3 0x2fb61db83bd0e82 0x1d3a5f7c3a505b5 0x9543a881f10a8a))))) (q (q (q (q (w 0xfec4c1873c97e3 0x2fce2078b9913b2 0x1cec2a58983122d 0x103c17682e30e96) (w 0x2e745f84bf59732 0x20406187370d32 0x2fd420986170ba2 0x25c30b4b9d97e6)) (q (w 0x24a43a882410826 0x2fcc0358b9d0d7a 0xed44ea409797ea 0x22d204bc0971253) (w 0x1cdc35e80cf0462 0x25c39f80870106 0x1cda04bc40f1732 0x2b6c04386bd16a6))) (q (q (w 0xb6c3944b9d9732 0x2e7439f839b0522 0x1ac209860d11ae 0x1cf41af83fb0016) (w 0x2fc026869900b6 0x24a45cecb99012e 0x1af41e389d49253 0x2e74494873f15b6)) (q (w 0x170a04bcb99012e 0x260c595492988c6 0x27562a7874b1732 0xd8414389fb0e8d) (w 0x22d434c82d903e2 0x15343a78b99017e 0x101c39d854f0e96 0xa944bc8748916b)))) (q (q (q (w 0x2c0b682db0e32 0x101c39d88b50012 0x209c5cc89d50e7a 0x217410b811f0b96) (w 0x8c403589c90b8e 0x20c35e80870e6e 0x25c3a085490ea2 0x1cdc4e485d10a86)) (q (w 0x1d042a48751010e 0x88426d48b5812e 0xa4417784e1157e 0xe6c1cc85370a72) (w 0x17243a688d71232 0x1ac12989cb0b8e 0x244046824117da 0x15243a8854d0e9e))) (q (q (w 0x25c3a0854f0e96 0x1cda4bcc8b50e7e 0x25e435e808116d2 0x25c3a085490ea2) (w 0x299c4c188fa812f 0x25e5cc88b5012e 0x30400582e317d1 0x2caa45acb99012e)) (q (w 0x1d042a7874b05b2 0x25c060800b116a 0x151c5ee40979732 0x23ee2a58bdc916b) (w 0x25e603a80790ac1 0x14da4e5c1eb1751 0x68611d82510342 0x275611988bf1391)))))))) (q (q (q (q (q (q (q (w 0x2afe03b807b0abd 0x2e661f483e504dd 0x2e7611681e904a1 0x6a611381a90451) (w 0xfa41f38be70d79 0x2ea627184c887cf 0x89a5eec1ef0ac5 0xc8c26b4be7810a)) (q (w 0x8cc4b64be9865a 0x2fc609c822697db 0x5b25f9c42717d1 0x7c428a4bf5801a) (w 0x28fe1958a3e97ef 0x4fe0b5813f02d9 0x1d2a462c4e31189 0x8c16c4bf98a96))) (q (q (w 0x2ff6191830c97f7 0x2ffe24782bd054d 0x204c2244c01892a 0x13ce33084f29027) (w 0x20a2330c74501d1 0x109c5744c0388ba 0x13ec26c4ae99662 0x1c1a944fb831a)) (q (w 0x1bc20280ac980b 0x7542918352980f 0x24741bd86a49813 0x151c37a4c0b83be) (w 0x303e17686ea981b 0x24541d44c118dea 0x304e075815e922b 0x27fa60ac29f05a5)))) (q (q (q (w 0x132a41cc58f1072 0x16cc2644c1782fe 0x27fc142858e8b67 0x21fc3338bf69833) (w 0x20c42648a0506ae 0x152c37c89a9101e 0x163c4b182d3053e 0xbbc60c89ff114e)) (q (w 0x20e4185895f0dee 0x149a60dc58f114e 0x306c42f452789c2 0x306454f4c1b8dd6) (w 0x306660d88a713fe 0x3064375854710bd 0xa0c4178aca9833 0x27fc60c86f11837))) (q (q (w 0x2c8442c4c1d8b1e 0xa7c216837704de 0x1bc414189631402 0xc1418589ff1832) (w 0x163c43d88a70b1e 0x307460c86f113fe 0x306443d86f0983f 0x2d32610c58f13fe)) (q (w 0xa7c216826f0012 0x307c1a98c211402 0x258c60e830b060a 0x30643788283114e) (w 0xd4a60cc58f13fe 0x3ac4e04c1d8012 0x307e228845908b6 0x138c610c5470f99))))) (q (q (q (q (w 0x27ec28a87c71847 0xea2612c8fd0cce 0x21d45194c278656 0x26be4d784c890eb) (w 0xe941694c299082 0x163c1a588a713fe 0x28041d54c2b9072 0x30541bb4c2d914e)) (q (w 0x229c4ff896310b2 0x12d441c858f0696 0xd2c4c289fe982b 0x300a617c8390b1e) (w 0x139c2ef856303e6 0x28143e58c2909ca 0x271441d83770246 0xbac1698291053e))) (q (q (w 0x1efc3b989ff12c6 0xd5c3e482ef0e12 0x284461789f30696 0x10b460a895712be) (w 0x20e41858c1907fe 0x30ac616858f114e 0x7540a881728247 0x4a4260875b044e)) (q (w 0x11f42428497023e 0x196461184c882e7 0x1f2c3e482ef0c72 0x2c844ab895f06ee) (w 0xc144ff829f04de 0x10b409187c712c6 0x20e41858c1907fe 0x7ce500858f114e)))) (q (q (q (w 0x79c0208c250389 0x7cc0b98a0901e6 0x1f2c002895712be 0xddc5028b21051e) (w 0x2844216883b04de 0xa44500829f074a 0xd341ab830b0f92 0x1f1c16c8c2f13e6)) (q (w 0x258c45383050246 0xd2c60c83ff13fe 0xd2c16988390b1e 0x48e2c7883913fe) (w 0x48c2c7883113fd 0x5ce2d281608247 0x27fa0f9c129136d 0x20e4091839f1556))) (q (q (w 0x139e00e8123914e 0x290a2c7cc2704dd 0x304043813f074a 0x268c47982a300b6) (w 0x47c4ea48398246 0x283452189dd02da 0x21c3ad806b0f82 0x139c09188f31346)) (q (w 0x255e45f8252914f 0x5b408f895f8462 0x26de0bf8a9c92c7 0x258c4e2c10313b2) (w 0x1b24453830b13ae 0x1ac04380830eb6 0x48c27389a311e6 0x24060ef8900914f)))))) (q (q (q (q (q (w 0x23cc41c88a70e35 0x1c6a41cc12309ce 0x229e09188f309ce 0x1d6c3648a4312c5) (w 0x229c03580870106 0x1f0441c826f060a 0x48c27389a311e6 0x275c4e2800e9073)) (q (w 0x16c14083550616 0x21c041875b0d92 0x139c4d188f300d6 0x240241cc8390246) (w 0x20e438d48a78462 0x20e609188f309ce 0x20e43ad8087137d 0x22824e2c12309ce))) (q (q (w 0x139c4e289f39306 0x77c4e749c59072 0x280642a835293ff 0x27ce41c84e713e5) (w 0x2453089f5027d 0x2816091805b0016 0x139c41c89c50412 0x135c0d681909413)) (q (w 0x26dc3e48a0d89be 0x298415283a50852 0x41c081800d0e82 0x1ac04186c912c6) (w 0x139c0918a090182 0x27cc4e282091072 0x20e624d853489cf 0x240a4e2c1df1385)))) (q (q (q (w 0x48a481c23103be 0x744f9c8f312d2 0x209c2894a098246 0x1f1c17287869423) (w 0x305618584de9643 0x30660bb817f0f92 0xc2c26b81ad09bd 0x30960a189a69847)) (q (w 0xc2c611819109bd 0xc2c4db89d6984f 0x1d5403589631486 0x30404186c3010e) (w 0x741fd878300b6 0x139c1fe81231346 0x163e551858e936f 0x25c64ed8a2312e1))) (q (q (w 0x89c0bb822b1201 0x40c4b14c2b8452 0x20c05a87550d86 0xff4091806b010e) (w 0x276450489a309ce 0x744564a09936e 0x48c4db89d91412 0x139c1fd83fd0f06)) (q (w 0x282608281d4936f 0x8ac11982250ead 0x30be01189be985b 0x1e9a618c9b70246) (w 0x2a740bb817f09be 0x298415283a50852 0x40c00681070e7a 0xfec49686c512c6))))) (q (q (q (q (w 0x21c041806b09ce 0x48c4db80231862 0x29341d28a6092c7 0x21c5028963050a) (w 0x48c4db80231862 0x2816011898292c7 0x258c3cc8123136e 0x139e27383fb07f2)) (q (w 0x48c02d8625017d 0x4a42aa46259142 0x302c3a045558f8a 0x2934191835292c7) (w 0x7c05e49b7850a 0x7c5664a618246 0x22c43e14a9d8246 0x139c392812301e6))) (q (q (w 0x155254eca9d0e82 0x139c3928aab054a 0x1b24118806b153a 0x1894043875b0106) (w 0x11448145558246 0x15562aa8a609207 0x3cc226861b0c51 0x3064327821494c3)) (q (w 0x28840798a61083a 0xd44138828912c6 0x23cc273872506aa 0x75c4ec464f93b2) (w 0x854392c17702fe 0x2f8c4eb85c710ba 0x1c11883550616 0x2e43ad86c9000a)))) (q (q (q (w 0x48c03580870106 0x16c05d4a9d91e6 0x155447989f3153a 0x84a2aac6250246) (w 0x2a760ae89f3938e 0x12324f0c9e102b9 0x27e2566c4951772 0x125421584570976)) (q (w 0x47c0948a8d0922 0x27841fe84e70e3e 0xc2c4eb8b89012e 0x140038355074a) (w 0x1ac04380b90eaa 0xfec3c186250246 0x15541fe84e70e3e 0x278614784568e3f))) (q (q (w 0xc38f80bb0245 0x2ee614184588e3f 0x1c7e091801f0e3d 0x9c41448a611441) (w 0xc2c6138355083a 0x8c44ec893313ae 0x302e138844c94c3 0x306638f80bf0245)) (q (w 0x24b4094823113a5 0x2f4091806b010e 0x1e8c27387210246 0x23cc31282db054a) (w 0x274e38f855507f6 0x27962aa83fb13c9 0x27944e98adb0d89 0x1894091804d0016))))))) (q (q (q (q (q (q (w 0x1cf42aa83fb0e3e 0x15541fd812300b2 0x9fc13745559832 0x306402d85548c4b) (w 0x3bc4d345558246 0x269e09489d48e3f 0x9d24e9c41f0991 0x13324f2c259177a)) (q (w 0x5fc0e04adb935a 0x10e45d887d0977b 0x21cc0ad4c19886e 0xa6e2f4829a90e7) (w 0x1f022f4c28308ad 0xd4a618c78b07fa 0x193a619c28f051a 0x8540bf89d70616))) (q (q (w 0x8c412985c710ba 0x1b24043875b00d6 0x6e409189a30106 0x152c5118a608c9f) (w 0x260c32780c094c3 0xb3c4eb464f8246 0x268c0758a430616 0x280a167c4e7151e)) (q (w 0x75c0ea817703b2 0x10ac2738acc986b 0x30d40848a430616 0x2a3261bc9a30eb6) (w 0x28841d28c37059e 0x276461a81091486 0x1d6c3c386c90c9e 0x304041808700d6)))) (q (q (q (w 0xb3e4c189a30246 0x2a3c546812912bd 0x10ac2738acd09ce 0x30d40848a430616) (w 0xe944d183fd0eaa 0x1d540358c351486 0xb3c1fe86c3010e 0x260c4d180c10106)) (q (w 0x29844d1464f8246 0x1d544ec84e7151e 0x193c4fc83fd0d86 0x1ac4d180870106) (w 0xb3c1fe81230182 0xff435242cf9306 0x16c167464f8d3e 0xff43c842cf8246))) (q (q (w 0x4a454e43fd8f8e 0x8cc2738a8f12bf 0x2984002872494c3 0x48c2aa82cf016e) (w 0x121447884ce8e4b 0x22142ce8a17135a 0x47c5af48f1883e 0xb3c05a89d911e2)) (q (w 0x139c54781230aaa 0x752478c9a313ae 0x89c115800516fe 0x1c9450d88f1016a) (w 0x133c32e85d113ba 0x48c05b8b0905de 0x288420f82cf0aaa 0x30244ed4a6193ae))))) (q (q (q (q (w 0xd5c5bf852d0a2a 0x1c0ea835303b2 0x47c0b0847f01d6 0x169431d866714c2) (w 0x197432d887f0ba2 0x139c54788f1099e 0x48c05b8b0905de 0x288420f82cf0aaa)) (q (w 0x27744eb87251436 0x23c40bb866c91e3 0x139c4eb87251436 0x48c2aa82cf016a) (w 0xeaa392c47713ba 0x152c15188f195ce 0x167c413897106ee 0x27641ab8a61910a))) (q (q (w 0x1400381d706a6 0x2d40bb8229023e 0x288461884e7151e 0x2a344ee842b13ae) (w 0x2dc584830b0e4a 0x268c16785550246 0xebc2e185389813 0xff432783ab03c6)) (q (w 0xddc2a5837b0546 0x97c21784e909d6 0x13344b881c101ae 0x246441388cf099e) (w 0x22142ce859f135a 0x75c11589d901e6 0x139c54780b5044a 0x275c1778a211862)))) (q (q (q (w 0xc2c3928a8d13ba 0xd5c002811f1812 0x268c584800706a6 0x155409182cf016e) (w 0x2d453089d883c7 0x288461884e7151e 0x2a344ee842b13ae 0x2dc584830b0e4a)) (q (w 0x268c16785550246 0x294c4ed44eb86ae 0x6240ec80e903fa 0xd5c0f184eb03aa) (w 0x4dc002800706a6 0x275c1778c31023e 0xc2c3928a8d13ba 0x155409180b71612))) (q (q (w 0x78e60489a3059e 0x21fc33a89ed0a69 0x275c17784e3099a 0x8ac60489dd0856) (w 0x1c9454681e3044e 0x268c05b8b090616 0x48c2aa82cf016a 0xeac160849289d7)) (q (w 0x55425948858546 0x152c442848f02ab 0x78c11384eb13b6 0x1c94546842b016a) (w 0x48c05b8b090616 0x78e4d182cf0aaa 0x2a3444283771809 0x2d4185842b0e4a)))))) (q (q (q (w 0x2dc4d18b091862 0x13ae2aa8123059e 0x3cc0bf8a231331 0x2e22392c4e7151e) (w 0x138c3924885800a 0x27cc0b0472593b6 0x5fc39284eb023e 0x8cc44289d901e6)) (q (w 0x2a3c4ee81e31436 0x275c1778a2109ce 0x48c05b8b090616 0x78e4d182cf0aaa) (w 0x78a275c3571689 0x7544ec47258a8a 0xe2460180631446 0x14003835306ae))) (q (q (w 0x2884131854707fa 0x48c05b8b09060a 0x268c0f182cf0aaa 0x193a4b8c72513b6) (w 0xd4c58f835716fa 0x2dc5108c31000e 0x276c16785550246 0x151c1fe89710e4a)) (w 0x1e383c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,13624508557),(18,1094498417932353582),(74,12765845008632473411666),(75,12215115830),(88,51679127093270),(106,11289668611578937106450),(109,14905419600110310195234),(122,1324087980348211239),(135,891425031574052344718624047174),(145,15033679967),(151,10994520702001000833034),(152,10994736874783114616842),(158,128655545450667),(159,1053944579131490446),(170,1135039063399170237),(185,238047421874214),(194,14610325769466728251436),(195,11289920815357093109778),(208,1711543788650594357),(209,63140865398124028221031242144504447042),(210,126034796609696959604080660),(212,102816485294234),(241,1035951074027618399),(249,68726657867823),(257,136351858475160),(258,3758481446),(264,7505387856700126030729720984199195),(268,1612380482799722594),(269,423370803921633306),(304,1769969634775760962),(314,179226167328839),(315,846849518089057878094811643982),(329,563013731404709948),(333,222852783929093840212819329034),(334,262473514573395310948597121034),(359,123159731880031),(376,13892698187),(380,1026944424662892697),(383,12470404365078758055954),(384,282280555275775397087943344146),(385,6937420966373282454330931436748870),(393,20106865608529699711243525526577840162),(397,3514715),(414,1855551773537558632),(415,309521584070567438007627341874),(443,1121521666105204940),(449,1117015867454570701),(486,247617025508246573941046919196),(487,307039356319764441765379588124),(493,8412701696994047139994),(497,11677712430),(499,8302030241399103266870),(505,1135030266232520860),(506,1094495120471548054),(518,118478272524987259750563870),(528,194620672491619),(529,194621209362531),(530,194621209395299),(532,15705358563),(533,16242229475),(534,16242262243),(562,1621357445551800360),(563,1621361843598311464),(564,11437373169657520209951),(569,1117020816129196200),(570,1117024664621220008),(579,101167352037427),(592,1288079525166702614),(593,2515288693821595256373964144181282),(597,4612231017759879962649),(600,1135037413930401964),(601,1135039063399170220),(617,136355885244595),(627,15033819231),(629,118207567044679),(632,297140974715023048832253968436),(633,62476231120297846563905720427876024386),(634,13724936103172250435636),(637,1121529913046163637),(641,544999332492312632),(642,1135043461982617780),(659,1121523865061097589),(673,3539038),(681,1751936541212688394),(682,15033696351),(683,1769950939722170378),(684,1787965338231652362),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,1823994135250616330),(688,1842008533760098314),(689,15089887040847405711394),(690,1013429223841513614),(691,1094495120404332698),(692,3022904),(693,3514655),(694,3547451),(695,2535581007247571375893920432644156),(696,3449113),(698,1855551772060540957),(699,20106703344301110340738612848971055138),(700,3383583),(704,824246703410585742),(705,3547423),(706,14499591230488700059682),(707,14647165183078376472610),(708,14794739135668052885538),(709,3187043),(710,3187015),(711,8412701705241055789210),(713,2535600817311215543855833111920674),(714,2028384577127457100133599765872650),(716,3350827),(717,11179569179661150126111),(720,2482270),(722,3547439),(723,3186995),(726,3350835),(727,3219795),(728,118211594469465),(729,1616856045618741330),(730,170977212579878),(732,4612122919274195386397),(734,124828047983311868127567898),(735,423371354281492506),(736,21475287065),(737,2535581007852255610587576606720034),(738,1288077325875011610),(744,3547457),(745,1787984033285242946),(746,91819959640214),(747,3285347),(748,3285353),(749,104575551798932480008347677),(750,1824012830304206914),(751,1837523629186318402),(752,396364600662482975),(754,103366736668787293322403865),(756,1044962121573064870),(757,1562800753046274118),(758,3514703),(760,3187027),(761,122408203798455938494070850),(762,123709488275666),(763,423388948615282714),(764,3514711),(766,29319919527921814285729866),(767,233653805088872),(769,13893157023),(771,916177787583101432530488442964),(772,1040433780585029799),(773,13893189791),(775,544992735422545976),(777,1135043461982617785),(778,15772377295),(780,1040451374918820039),(781,29058629688),(784,103915862737067),(785,1661896989761962044),(786,8523422700980582056135),(787,8707921672962785788108),(790,62476170260689030679343862227705364546),(791,133605831188693),(794,199568944627816),(795,3449191),(797,3481963),(801,277331515939669829996165742653),(803,100617260548239),(808,51682348712006),(810,1860050425496748114),(811,3375164),(812,3449203),(815,856692290065372727563801321501),(816,819754099772031030),(818,175925820325917),(820,37783396497499936804012088),(821,12282306713),(822,1053945129088696474),(824,68725785452600),(825,614091710584585833374241325254),(827,8966104026902922125513),(828,14430101663),(831,15772278989),(833,12765709902292852490266),(834,68725987041368),(835,3579082731499056414746),(836,14698537165),(837,4612231017759880208409),(838,931005871208383140415272714336),(839,133605831123122),(894,8375664079363223412878),(909,118208171557006),(911,17115838850114959986196219847254360074),(916,113261912268854),(1026,1094495120471548102),(1027,13429788191944845393964),(1028,1117005965339533409),(1029,1117024664017289336),(1030,3468343710914586075162),(1031,1026938926232289433),(1032,3383655),(1033,1445712661903589414),(1034,2629919),(1035,1445707159513022486),(1036,963865988372881454),(1037,197365491646502),(1038,9150621011627119288416),(1039,770108),(1040,3547192),(1041,2351160),(1042,102816283074587),(1043,3449209),(1044,66527433523256),(1045,66528238960696),(1046,36574286196933771651768408),(1047,13893157015),(1048,14497276111),(1049,14430101593),(1050,8264979067335235330075),(1051,1094503917638443206),(1052,14020088509751536091181),(1053,1026940026482163865),(1054,3383599),(1055,1697910392141611096),(1056,13872496542763753201752),(1057,2892063),(1058,3506270),(1059,2842718),(1060,2351198),(1061,6308487190),(1062,3383390),(1063,307044495029306091031446962228),(1064,3088695),(1065,1445724207111176252),(1066,133055538471123),(1067,53332622934104),(1068,74962256293719262833090758),(1069,36574286196931022469922886),(1070,3383611),(1071,131951999328286),(1072,3088440),(1073,66528238829624),(1074,123159128227894),(1075,3481959),(1076,1914086473058533414),(1077,118761685901462),(1078,1053962173465329862),(1079,127008761307337),(1080,4464634545523806421080),(1081,176474770718758),(1082,37783101309053561758744605),(1083,1058466873409683663),(1084,13892149319),(1085,127008023109834),(1086,74962256293719262832951494),(1087,3383667),(1088,131957099675745),(1089,1058448728514674830),(1090,1089973376687194255),(1091,1094477526137757846),(1092,101167352111254),(1093,101167352111257),(1094,131956025860186),(1095,508966138500472870),(1096,2482463),(1097,1080949679992578107),(1098,123157517049910),(1099,131953878376506),(1100,131956429242426),(1101,139103254822970),(1102,4612231017210527285304),(1103,108205613165563492789141574),(1104,123159933796447),(1105,1288081176581857311),(1106,1040440377856114857),(1107,2176963526166969524246),(1108,166033436925999),(1109,127558852591791),(1110,968374535870169230),(1111,1396182408629731366),(1112,15503843487),(1113,175930249535544),(1114,1139510767793070134),(1115,14020088512500382261301),(1116,1657391190910009385),(1117,4464621031976212299832),(1118,37783396483988588098945080),(1119,1445688469694529562),(1120,1044962122311065775),(1121,51681073291286),(1122,13023964332520536506428),(1123,1013428124329910414),(1124,3514721),(1125,1445708813008863320),(1126,3481935),(1127,3449143),(1128,6308724792),(1129,3121212),(1130,119861130018911),(1131,3383643),(1132,127008761307302),(1133,3416379),(1134,2580767),(1135,3948026620722459328591),(1136,247613398103490327562007412770),(1137,3440734),(1138,1139536065151606984),(1139,1139531116141191322),(1140,8043496567099238236206),(1141,119861129502799),(1142,3481903),(1143,28521652262),(1144,76171182131347190535766170),(1145,123159665295455),(1146,1008923975952883758),(1147,1135024764445753439),(1148,117661569892447),(1149,1121496369283588150),(1150,3383607),(1151,986391685037965471),(1152,270246217567641622),(1153,3209999211442596978713),(1154,3449175),(1155,2810143),(1156,3383639),(1157,1292563883072307222),(1158,131953609941046),(1159,6308618278),(1160,1117010367546572857),(1161,1040432131183337622),(1162,9335079442422691332250),(1163,9150593984536427307062),(1164,3416445),(1165,2809912),(1166,1117015865104793657),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1170,133606032556210),(1171,16309330098),(1172,20771641885508748347590385332159676450),(1173,986391133402873998),(1174,1008923976758190138),(1175,1062978718233223343),(1176,932341340804694166),(1177,4243016880121228533786),(1178,1094504467595583658),(1179,3416411),(1180,127008023109774),(1181,13893181582),(1182,2744607),(1183,1085494517078286505),(1184,125908443971679),(1185,927837191353917486),(1186,138548934582331),(1187,8389378077),(1188,1035930179346415677),(1189,1135002774078464046),(1190,1117012564959494239),(1191,13208413754460270542886),(1192,1117005967889727583),(1193,1117010365936238687),(1194,51680804855830),(1195,32989308600346),(1196,8633787858466026315806),(1197,8929278060856559296542),(1198,8634085096041432768608),(1199,481918149437308975),(1200,116560246309013),(1201,8265118744350733107257),(1202,16309330130),(1203,423364206046470166),(1204,118208238706830),(1205,3481969),(1206,14020088512500852293692),(1207,9298167939323382202461),(1209,3383659),(1210,309521584070648513799190675530),(1211,15503843470),(1212,15089733922307694649371),(1213,56628607377455),(1214,3375160),(1215,2547768),(1216,3039553),(1217,14430101646),(1218,13893157039),(1219,14430101679),(1220,716158662750707862),(1221,968361341596418201),(1222,7933032294136094572686),(1223,25568968760),(1224,563013731270230072),(1225,127008023109791),(1226,37782916841616125345742908),(1227,8412701704141611303112),(1229,13892771982),(1230,102816753819802),(1231,1445688469694595098),(1232,270248416993755162),(1233,123159933730911),(1234,30226244885679970418049034),(1235,563008781253206042),(1236,9298275992726473170974),(1237,102816283836477),(1238,3416435),(1239,1697920838911410258),(1240,35063091961344752762634262),(1241,1117021357562339383),(1242,4026916906),(1243,118211795869846),(1244,828762947891413043),(1245,13892903054),(1246,13651153631026661179442),(1247,113810125045902),(1248,36573843362457421347078166),(1249,30790016876566),(1250,30239120105494),(1251,2580783),(1252,21475860539),(1253,175930250043445),(1254,113811198918798),(1255,30790016974870),(1256,136349642858551),(1257,13651113095330943262802),(1258,68723436503066),(1259,1089994268951330911),(1261,1117015866715603039),(1262,1135030265225117791),(1263,990912328639144095),(1264,1040450824424702118),(1265,15975398314228903657498),(1266,3689736170494587666503),(1267,13208332681418425950255),(1268,114852565067372739238002739),(1269,113810192195734),(1270,129207784259693),(1271,1058466322848465038),(1272,131956428505167),(1274,1058469072097337439),(1275,21475827767),(1276,131955220553806),(1277,13872496541113814548536),(1278,1139543212648317098),(1279,30239925411862),(1280,8929206034605851328662),(1281,265743167696117786),(1282,118211392954527),(1283,932356184345927835),(1284,1040432681274695830),(1285,13651108582383788974135),(1286,1094498968359354550),(1287,131956429406286),(1288,1896081971361939512),(1289,103915594293390),(1290,96218677321870),(1291,3416427),(1292,1950091627960090666),(1294,127008023134358),(1295,133057014022241),(1298,121510465020114),(1299,247615211861235712817831100434),(1300,247615211787421711076870864906),(1301,8264825944947636494359),(1302,9298086821201158496334),(1303,1058466323049865370),(1304,1693481561116835896),(1305,14020088508102268911676),(1306,13893189799),(1307,113810661957786),(1308,1695911),(1309,1013428124329918607),(1310,1013430326440575130),(1311,8412728729038447386824),(1312,1058469622188753101),(1313,14430126247),(1314,1026942225639637192),(1315,118761685573782),(1316,131953543487656),(1317,1026944424662982860),(1318,118211594543254),(1319,1670901989993283640),(1320,1116994424494465176),(1321,37783396492985340583673906),(1322,1026942225236975816),(1323,1026944424931451080),(1324,13872496542762007986201),(1325,986402131606552718),(1326,1914089222441615402),(1327,28521652266),(1329,125908712800351),(1330,1117012568180719711),(1331,981897980679020598),(1332,981897978665754648),(1333,134156726853683),(1334,131956025802831),(1335,1094477526070509718),(1336,119861130412127),(1337,125908444364895),(1338,1094477526070542490),(1339,3023163),(1340,1053959974374162527),(1341,963883581632667694),(1342,1080981572138434655),(1343,981902378993967162),(1344,3800277004654618165270),(1345,1035947775424774239),(1346,981902378188660782),(1347,981902376712265752),(1348,127558852591655),(1349,1080983771698561119),(1352,819708464603004982),(1353,13208413754460270772294),(1354,1139539913039519898),(1355,103367400751576146292432918),(1356,1094498968963555482),(1357,32989308665882),(1358,270248416591077418),(1359,129207314800838),(1360,927841586380546102),(1361,120410617782426),(1362,1288077324264357913),(1363,1094498968359362743),(1364,2842911),(1365,1695946),(1366,123617277192007761833295906),(1367,113652309244507547402813528),(1368,563003285842837578),(1369,8634067138824709456076),(1370,175930249510941),(1371,17780452892580513592883336991614500898),(1372,71032767710572707816292511),(1373,13356005721448725102666),(1374,770104),(1375,14942272563556993196059),(1376,856686849419560108616812060701),(1377,123707272585270),(1378,62129655578718),(1379,824256049930616982),(1380,123153624793184),(1381,1040449725517127830),(1382,1058470170803519662),(1383,1013413832088191132),(1384,13825916982),(1385,60154260313955814260865013033078472780),(1386,113810192195726),(1387,1099011914909311159),(1388,120960976511003),(1389,1878064824006098994),(1390,29319919527920164951179286),(1391,12349530290),(1392,133604756594739),(1393,102815746965565),(1394,1103484725191131290),(1395,9298240006267967611082),(1396,76171292834334579537576138),(1397,3407966),(1398,563003286044213277),(1399,76171182131347190535807180),(1400,1765472633627656232),(1401,3121246),(1402,563013732344250460),(1403,1026921332435419303),(1404,623994928667413969166757707983),(1405,127558852821191),(1406,15571149026),(1407,1058466873409659034),(1408,3473502),(1409,118761685434451),(1410,103366642786331),(1411,127008761307319),(1412,118211594076303),(1413,20268277807),(1414,4464634545524142039128),(1415,972895731106177177),(1416,12766097270135124099163),(1417,4612231017211466858588),(1418,3547447),(1419,423369154989801494),(1420,114852565094406983399596124),(1421,1013428126947156118),(1422,14497276114),(1424,131956429406304),(1425,34458297019174952104460354),(1426,614085967264501865862003212471),(1427,1044962122311065769),(1428,1058466873409683661),(1429,113261912399926),(1430,103367400751576146292432966),(1431,623996742166823858302160109778),(1432,1094504467595583690),(1433,76171477315282266889027794),(1434,1139544311555875029),(1435,972895730301067417),(1436,1139544311555596466),(1437,130307833053387),(1438,127558852665510),(1439,1022640630961644136171813126228),(1440,1085496717980950733),(1441,127008023134391),(1443,1630361895557636173),(1444,13318999609771288756258),(1445,1040450275608510665),(1446,127008761258150),(1447,1288081176313389087),(1448,9298276040561604878514),(1449,3579091739248066781213),(1450,986391685037965469),(1451,1135043461982617789),(1452,12987070831177568550941),(1453,73450951463264434129682638),(1454,127008090284182),(1455,1089973926376063130),(1456,1026938926769209543),(1457,8929282601297611768013),(1458,123709823385689),(1459,14757656497436332810258),(1460,8389378107),(1461,34760417766588171598618703),(1462,114852565094394337404878905),(1463,63144820480378256494269480944104079394),(1464,1049462423001047200),(1465,123157516771382),(1466,118761684885527),(1467,120960977158219),(1468,8634067138824441004186),(1469,1094477526137757862),(1470,544997684231733273),(1471,21476352060),(1472,127008090284191),(1473,118761685827743),(1474,118761685852310),(1475,4612231017210124402744),(1476,1089973376687325334),(1477,1089998115900416159),(1478,1085496717980852429),(1479,8670987640872774353070),(1480,127008090284215),(1481,1058466323519676623),(1482,8929070911221921120426),(1483,522480785271013458),(1484,1026944424931295389),(1485,15237573616967099367498),(1486,175925820301337),(1487,87971601760283),(1488,2891832),(1489,10551960978765486702617),(1490,1094478076094898330),(1491,1121529911972421813),(1492,13651153631026661310546),(1493,133603213639863),(1494,282282369181081190045405478946),(1495,129206509478086),(1496,1044962122311327951),(1497,76473708738656327737770163),(1498,1040451924875927757),(1499,27649876027),(1500,1040455773166624934),(1501,1657393389933256808),(1502,11437499272096421175334),(1503,8265136760399987286172),(1504,13208413748962376736809),(1505,4243021385370190667798),(1506,1612398074985767010),(1507,113810125045910),(1508,6308716573),(1509,1026942225639629000),(1510,1121529913046376658),(1511,977399330801049802),(1512,8634116677871190270156),(1513,828762948696793241),(1514,133604757094517),(1515,134156727894067),(1516,13355924648406880313355),(1517,131956429209654),(1518,123617129618052973133660194),(1519,1116992766971658265),(1520,1058448728716075162),(1521,21475319837),(1522,1094503917571096746),(1523,986391685037899933),(1524,133605831155925),(1525,123707272953910),(1526,14020088512500852293691),(1527,8080624277618901082254),(1528,1058449279075868826),(1529,1094503917571219669),(1530,109413152407694),(1531,1693419988130136089),(1532,136901412388918),(1533,113812742463647),(1534,119861331804371),(1535,8670987648019868508330),(1536,1058470171877425322),(1537,544997684231733304),(1538,118761685434511),(1539,157236269932573),(1541,1612398074918617126),(1542,139098825031710),(1543,123155906437150),(1544,131956429013022),(1545,20268245039),(1546,1094498968963571890),(1547,13651113095330338922551),(1548,125908511481958),(1549,127008023134415),(1550,118761685827751),(1551,571996609764109550677930729494),(1552,132506184548448),(1553,1094498968963571893),(1554,2028404386888390116774549011972106),(1555,8966135553749580988598),(1556,299616552599090951114170499154),(1557,6899847980170111819798),(1558,7896008188952144691261),(1559,113811198828698),(1560,125909115453535),(1561,128107534688406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff6002800708b1 0x10b2327c4e30a25 0x1c1fe83550616 0xd4413f858e8e4b) (w 0x26bc288497186aa 0x115c1ab841d08b6 0x140038b5d07fa 0xbbc18589d709c6)) (q (w 0x30c405b80b512e2 0x276c0f1854713ba 0x155416789a30a96 0x147c2a849998246) (w 0x1c002899908ae 0xb3c05b81e316ba 0x9ba4ccc5550246 0x1c9454a84571866))) (q (q (w 0xc1400280071332 0x268c61881e312e2 0x48c16780b7016a 0x48c167801f0aaa) (w 0x78e1ab8352816f 0xb3e05b84e711e9 0x1c9604183e10755 0xb5a47ac00b08b1)) (q (w 0x25c605b88f313ea 0x266605b897711e5 0x2b224d1c0590181 0x26be176825503e2) (w 0x2b24270836117ed 0x209c24084970a82 0x26bc2e385cb12e6 0xa4415287c50252)))) (q (q (q (w 0x30c1f087250d4a 0x8c411986c90f9a 0x228447985550246 0x2dc176879b059e) (w 0x5fc19f47258456 0x20f40ae82ce935f 0x1c9639282530b8e 0x4a43e289f51555)) (q (w 0xb3c05b88f30e4a 0x3ac243472585da 0x16942b6815b0426 0x276602c81d493af) (w 0x48c04388f3146e 0x2dc4508725125a 0x2776192830e93b7 0x21c47981cb178d))) (q (q (w 0x27ce05b88a10246 0x26d6115811f1369 0x27cc4fac2250452 0x48c04382cf13b6) (w 0x2dc4508725125a 0x48c00f88f293b7 0x4f411449f3816e 0x30ac352413d810e)) (q (w 0x139c09e821d009a 0xbb44b889db0e82 0x21c4f980c10076 0x22840918725125a) (w 0x26643e14a1b816e 0x89c0bb811f1502 0x30401d8a1b044a 0x21c4ed874113e6))))) (q (q (q (q (w 0x48c1768725125a 0x1c9616780b71142 0x2dc3d283fb0f8d 0x3cc3e147258e4a) (w 0x2dc4cd88f29333 0x48c00f81230182 0xb3a4edc0b711e6 0x21c496806b134e)) (q (w 0x27ce09180b71142 0x2d44f989710f89 0x48c1fd87cd13b6 0x276e39285470aaa) (w 0x48c2aa80b512e1 0x2d44d387a2816b 0x48c0358087125a 0x22842a387ab059e))) (q (q (w 0x2d639280b713b6 0x7ce2a381f30f55 0x70c0bb813d0449 0x244412a85c711fa) (w 0x3044d1803b0e7a 0x7c4b8413d803e 0x152c273813d0aab 0x23cc4508725016a)) (q (w 0x2d605b89db0246 0x24b40f985550f45 0xb3c4798123016a 0x2d605b89db0e4a) (w 0x2de0bc82350425 0x2a1c091c0451389 0x4f646a80b5018e 0x1a8c0bcc04d13d5)))) (q (q (q (w 0x100453888d50246 0x22c446a4123827a 0x48c0798a8314e2 0x4f62a480b48247) (w 0x1cfc4ec801f1375 0x100453888d50246 0x7ce02c88d48247 0x8d63dc84e30f79)) (q (w 0x29c446a81f313d5 0x15340bc820283e7 0x48c53888d5016a 0x153405a41f383e6) (w 0x304c59e8a708407 0x153c5458c031506 0x1eec1b0851708b6 0x172c41e88270406))) (q (q (w 0x31c54382550b8e 0x2d409181d903e6 0x2b52091c40111aa 0x2354475840111d2) (w 0x1ee20f9ca710246 0xd845c3850317aa 0x15343de87bb0482 0xb3e20080b50a92)) (q (w 0x48c474899b14e1 0x139e475840111aa 0x94407585bd0b8d 0x15560ef82311206) (w 0xaac134830d059d 0x340b682210272 0x1b1c0ef855514fe 0x7cc0638a87018a)))))) (q (q (q (q (q (w 0x29c416b82d9016a 0x23a427380c100d6 0x48c54288eb0802 0x8840eb42cf91aa) (w 0xb64006855582da 0xb3c39f808d0182 0x7cc06284e70182 0x23a45388a85016a)) (q (w 0x23ac20088d50246 0x7c41b08c028247 0xb3e20f84ca83e7 0xaf624782bd0929) (w 0x1f1a273c2e50ea9 0x250c1f145bd85c6 0x22864cc87408e4b 0x12c1a248e985c2))) (q (q (w 0x23ce12086c891d7 0x1d02481c2a31479 0x2ea496c74b05c2 0x24b439d49718102) (w 0x266617087e8925b 0x1d9437a806d0da5 0x276e254848e9347 0x1b944f9c2e10dd5)) (q (w 0xb843724a1b8dea 0x89a511c6f51443 0x55615e848f02aa 0x28661198a190a85) (w 0x165e097855f0b2d 0x8a251ec7dd01d1 0x7405f4a61810e 0x140b34a7f809a)))) (q (q (q (w 0xb8c3aa4a8182d2 0x2a1617087549507 0x1bbc07481331501 0x2a2e17286e4950f) (w 0x2a361d083250621 0x28ca547c6ef01d1 0x9041de8a95931e 0x2a2e54586f4963f)) (q (w 0x184a5a2c13301d1 0x5aa309c4d90d1e 0x20fc28a4bd5803a 0x69c0e48200907f) (w 0x109c22c41c9822a 0x3026213845297ef 0x59a615c1af0445 0x1162618c119022a))) (q (q (w 0x2a0c3ad4c3584e2 0x5b409a813e986f 0x30e617687d8826b 0x1fea61dc2e30f2d) (w 0x30fe3ca8c3d85ca 0x1d6a620c4ad091d 0x740604c4385c6 0x4cc5098226988b)) (q (w 0x30ae0d38c2a988f 0x1b4a4fcc2e313f1 0xedc36c4c4985da 0x31c05f4c4b876a) (w 0x313e17087b6989b 0xda43484c518f0a 0xda43514c538dae 0x139c3b24c558f76))))) (q (q (q (q (w 0x158c30f842289cf 0x290c0068a0098af 0xeb455182a898b3 0x316e02d8c448553) (w 0x17ae1cb82710bd5 0x75a62ecc3b0f99 0x27e44f84c5f8206 0x20462d49f1941e)) (q (w 0x318e1da868698c3 0x28060038a011611 0x1332632c087044d 0x1c06044cd90fe) (w 0x31a60c9822498cf 0x1e12633c05b18cd 0x26746344c6b85c6 0x31b6171879498d3))) (q (q (w 0x312c36383c70f79 0x28b651687929897 0x1cea637c2ed0ff5 0x107c3a34c7184e6) (w 0x31d6172869e98e7 0x2fa600c1391801 0xb943694c778012 0x1eb263dc6c318f3)) (q (w 0xb943c24c7d98d6 0x1e2a640c7b718ff 0xfda641c7d905ca 0x25ba642c26304ca) (w 0xb8c3c7496f9896 0x321e24c86f29897 0x3226001800902d5 0x54c06e80e3150d)))) (q (q (q (w 0x322e22e84b8950f 0x23825f3c24b17cd 0x285c23f4c8d856a 0xa541cd4c8f95d6) (w 0x324e04283a89923 0x11d22d9c5b3088d 0x1496292811d051e 0x1ba264ac12908fd)) (q (w 0xa2c41b4c97876a 0x15246074c99851e 0x326e17286f4981f 0x1bd464ec54f0dd5) (w 0xa1c37282e505c6 0x148629081d4993f 0x9ba650c54b02a9 0x2ba2651c4a708d6))) (q (q (w 0x13fc651847504c6 0x3296083813a9947 0x6346524ca789f6 0x14046514ca589b2) (w 0x12245478ca7194a 0x116408b86ef029e 0x53e64f8837084e 0x19ba651c5a70ab5)) (q (w 0x79c2898ca982e6 0x42408386df0dba 0x32ae37c811f01d6 0x1b940b084030b41) (w 0x1bbc235826f171a 0x32ac033869288d7 0xe94374846b10b2 0x116c36e813b044a))))))) (q (q (q (q (q (q (w 0x2cc408f80eb106e 0x6d40d984e1029e 0x1bbc2808b330012 0x32940d681b109fe) (w 0x327c22c80e3194e 0x109c22c8107084e 0xc9c18641ad993e 0x147413782a3183a)) (q (w 0x1364347850508de 0x53c59886ef0c12 0x6b45478529026e 0x20dc2138459022e) (w 0x182422c414f993e 0x151c60786f48367 0x6cc26f814f0df6 0x45c0d68a8f026e))) (q (q (w 0x327c41b842708b2 0x7042ff85b6829f 0x24033869303ce 0x6ac36f845901d6) (w 0x13640bb818b034e 0x1bd442c8a8f09fe 0x151425284ad0df2 0x116408b845b0dde)) (q (w 0x123c24b8c9f106e 0x6420d6c427029e 0x6ce0718105150e 0x3ac41b845b111d) (w 0x123c24b8c9f08b2 0x6cc36e8427029e 0x11d4132850509b2 0x327c41b8459022e)))) (q (q (q (w 0xaf425980e30dea 0x109c0a7848f035a 0x153455886ea8367 0x1ba417784950522) (w 0x9bc27c84d70612 0xaf464f883708de 0x6cc3778427029e 0x20dc25d81ad0df6)) (q (w 0x109c0a7848f193e 0x6b60ef8abc829f 0x6ce20f88691601 0x11ae3a783610d31) (w 0x7402c8103001d 0xd741b086a4801f 0x1acc1af87ca88df 0xda4350446f88de))) (q (q (w 0x11be23787a90f36 0x1e0a252cc6d0f95 0x73a25dc69f06be 0xd7437344f9832a) (w 0x16de02a80688a3b 0x5aa2ffc14f0ded 0x25ba304c11b022e 0x28fa36ec3af0752)) (q (w 0xcc4091486986e2 0x223e1a68bfc8247 0x2a5a475c40911d5 0x17c62f4a3f8802) (w 0x2a5e2018ac0950f 0x197a560c40b0159 0x1014451465f8806 0x2d3e2048b4e9147))))) (q (q (q (q (w 0xc02599c9651665 0x10d4278430184ba 0xa7612d829c89e3 0x165a5b5c40316d5) (w 0xc584459781a6 0x170e21985c2971b 0x164a494c4311251 0x34438f45938866)) (q (w 0x15de21885768e3f 0x1792328c40b0ca1 0x100459645e587f6 0x237e20188de8803) (w 0x13621d1c3a30555 0x2e22596c68f0a0a 0xebc1d44bfd8206 0x20dc2138afa981f))) (q (q (w 0x317e0a388e095f7 0xb5a64fc41f0891 0xb8c3614ca5854a 0x32ae21d8626994f) (w 0x32b62298b4d08e9 0x32be3f7845d1005 0x123a658c04f0175 0x2d242334cb38276)) (q (w 0x2d2608189d888cf 0x12ca65ac0211335 0x1ffa65bc48f057a 0x1fd265cc7eb08ba) (w 0x3a265dc7e708ba 0x138c3d54cbd8fc2 0xa542424cbf8f4e 0x330e02b81d09983)))) (q (q (q (w 0x1322662c18f0c25 0xfa45254cc785ee 0x1f7427187e49993 0x33360748ccb8fc2) (w 0x1e5a667c2e50f25 0x10dc0744cd185ca 0x33560c480e899a7 0x335e3fe84e30ff1)) (q (w 0x334466cc4e3199d 0x31fe1de8c7e99b7 0x5c66ec1430b29 0xca419381b699bf) (w 0xc9e271874e836f 0x144a194c46b0e79 0x24bc3a4446b88ba 0x2a02670c4970932))) (q (q (w 0x844e64ce38272 0x339e18584d699cb 0xeaa674c30b1639 0x32c0344ceb810a) (w 0x89c1238cd48197 0xb645104ced8452 0x33be0c782229443 0x2b7a678c109039d)) (q (w 0x2c0ea4cf399aa 0x3f466a81d099eb 0x4cc0b34cf78012 0x33ee010816c99f3) (w 0x291267ec2e30dd5 0x29161a883550516 0x75267fc0850d6d 0x132a680c0050006)))))) (q (q (q (q (q (w 0x54c2474d03935a 0xa441d64d05996e 0x342608281ce9a0f 0x3352607c2ef181d) (w 0x342e0e881d501fe 0x104a686caf312d9 0x17c0ea48c5918a 0x344613986e49a1f)) (q (w 0x2702689c4ef01b5 0x27060f38361008a 0x30c66158c3119a5 0x34560fc81fd19a5) (w 0x116408e800b1a15 0x2b5a68bc0ff08a6 0x153c05a4ae595ca 0x346e2a786ae9a33))) (q (q (w 0x3a268ec5490d69 0x1e2c0744d1f8faa 0x1e34079873a9a43 0x34962d288a89a47) (w 0x1eb240dc81b0891 0x1a82693c787052a 0x1d22694c04b0082 0x1b92695c7370252)) (q (w 0x1cf2696c403080a 0x34be69486990086 0x22460ae88911145 0x3a2698c7c101d1) (w 0x34942a14d338fa2 0x5ce0b985429a4b 0x3cc3f64d3581e6 0x4a44484d378e9e)))) (q (q (q (w 0x2a8c52283a89123 0xa3c4024d398616 0x2f2c674428d851a 0xc2c1d48567051a) (w 0xa3e205880c851b 0x322a2b3c04b0389 0x204c12745698ad2 0x11242708a6a901b)) (q (w 0x233c31b8513115e 0x63459c4813904e 0x310609b8c4094d7 0x2b5a40dc41d1035) (w 0x33ba69dccc50a36 0x47c0ad4d3d826e 0x5440b34d3f844e 0xc05d4d419862))) (q (q (w 0x77c1284d43817a 0x123c25e8d049a8b 0x351e67b81d4897b 0x13842b1849f0a69) (w 0x107421284d90c3e 0x85400981309a93 0xb0c25941318426 0x297e52f857e8587)) (q (w 0x3252429c8531165 0x78455e4c958932 0x35360c784da9a97 0x32b2528c0e314a1) (w 0x4ec0ad80dd01d6 0x3e40b54d4f823e 0x354e2c188a29aa3 0x35562a78c8b0f49))))) (q (q (q (q (w 0x125c23c848d0f45 0x1e6a23cc291083a 0x35662a68d5785da 0x2c4a6adc54b0f4a) (w 0x162c2ee8425056e 0x17444e5855b01b6 0x32fa589c3630a86 0x144c0bb84e109b2)) (q (w 0x238c58a8827115e 0x357668c85470a86 0x2eb627184ef1759 0x1eac1198ce30ead) (w 0xefc2ee4d5f8a8e 0x34646af881e9ac3 0x1d5a6afc7a30f4a 0x357c25e813916d2))) (q (q (w 0x1eac68c87a3083a 0x32fa6afc7a50a8e 0x144c08f822b19de 0x1cf43ab815b049e) (w 0x19c447685d1104e 0x2c042a188e31aba 0x7bc2a387ab1a32 0x1ea420e80ef08c2)) (q (w 0x19c66af87210f4a 0x36c2ee83c31625 0x1744129823b047e 0x1c143ce876f0a86) (w 0x19c42a387ab1a32 0x1e942a7879b06c6 0x8ec5564b138f52 0x110c0428d3e955b)))) (q (q (q (w 0x2eb434285110f32 0x8ac119823f0eae 0x2c4c57686c504a6 0x238c47685d1104e) (w 0x1c843388b010a86 0x1ea4382879d1abe 0x1eac2a7879b1a32 0x2c8a338c7a50a8e)) (q (w 0x12e427184ed093a 0x1734413896b0a26 0x170a589c24f0b96 0x246429b8535063a) (w 0x7ac1298b238b92 0x1dbc58981ef0a1a 0x34fe3d487050f3a 0x210425c849f1759))) (q (q (w 0x172c2e6882712d6 0x7bc1298d5d88ba 0x1c143ce8d3f0c1e 0x183e33887a908ba) (w 0x12f609c84bd1501 0x34fe29482330eae 0x183e3d1841d0c1e 0xec41cb82f50849)) (q (w 0x19043cc858b0ba6 0x123440382a50c7e 0x125c23c81470f06 0xc6c25c82e705c2) (w 0x1dbc580884512d6 0x2d43d1841d0f3a 0x11e63d585490f36 0x18fe25c82e718bd)))))))) (q (q (q (q (q (q (q (w 0x1eac320c5491aad 0x183e338860f18bf 0x2eb458981eb1645 0x47c0ad80ef1aba) (w 0x125c3d5848f093e 0x25ac05a8c8b0a92 0x171c2e6883d109a 0x1074382879d0ede)) (q (w 0x1ea4338845d0f46 0x2c8e129860f0e42 0x3ac6aec05303a9 0x24440f8815b0d42) (w 0x123c289811f03b2 0x25ac64584970a5a 0x172c2e6883d104e 0x9543d4845d0b8e))) (q (q (w 0x1a415e82f89abf 0x3240298d47026e 0x76448881f10d42 0x15443ab86c51abe) (w 0x11e429482330482 0x1e8c20e879f1646 0x1ea4338845d096a 0x752307c60f0e42)) (q (w 0x19c602785d58baa 0x4dc591c66b19e5 0x23e2679c79f091e 0x32fa6b1c8d515f2) (w 0x1d5a6b2c4e115ae 0x24444e48d679756 0x194c2e8825503b2 0x2d92329c7ab0972)))) (q (q (q (w 0x47c2404b65875e 0x1ea422e86529ad3 0x1e9c6b5c7ab0932 0x215a6b6c60f083e) (w 0x18fc1b188410642 0x207c12a819f03de 0x1744382879d0ede 0x117447188270a86)) (q (w 0x1e6c580896b0f52 0x35b46b7c549016a 0x7645d589109adb 0x151c4e487aa9ae3) (w 0x9540ec89111ace 0x35ce08181669acf 0x34642a185d11acd 0x107c3d38d6d0f4a))) (q (q (w 0x177a307cd5b0c1e 0x144a6adc3c3077e 0x13845eb4d6783de 0x50408f8cb69adb) (w 0x1a82098c1310426 0x7c45048d7580a6 0x1e8445981d91222 0x35de2a687a90c1e)) (q (w 0x4146bcc05903ad 0x130c0bf8d630e7a 0x14a430787a1083a 0x359a6bdc1770a9e) (w 0x13840cb8d4908c6 0x35ec3d384d9165a 0x209c0988177109a 0x17242e5885d1232))))) (q (q (q (q (w 0x1e740ac8d770b8e 0x1e8c294841d0e0a 0x183c210861f0b32 0x15343d4854f0f4a) (w 0x123a098c7570466 0x35262a6854f1a9e 0x14e427682b50bb9 0x24646a484970a6a)) (q (w 0x27242e385c9107a 0x1d5c11981310e42 0x1e8420e879d0ede 0x183c210861d0f46) (w 0x144a098c54d0f52 0x32b422d8d171222 0x4dc0ad80eb08a6 0x10743cf848f023e))) (q (q (w 0x15343d4860f0f42 0x209c2e3883d0a9e 0x2ab429a4d498b96 0x1e746a484971172) (w 0x183c210861f0e0a 0x1c842a687a90f4a 0x153c2948131097a 0x172448c841d0f46)) (q (w 0x2c4a6a4c5cd12d6 0x2eb4229823f08b6 0x5dc0e080ed01d6 0x359426c873d1222) (w 0x1e743b784e1197e 0x1ea430787a10e0a 0x4c425e87210a9a 0x1e9420e87a30a52)))) (q (q (q (w 0x23f46a481c18a9e 0x14c6854b138b8e 0x7ac35085630282 0x7640f7891103e2) (w 0x1e84382879f0f3a 0x1ea430784210c3e 0x7042894bad8a9a 0x57c2cf8827119e)) (q (w 0x42c2318cad01d6 0x93c11d823f0ac6 0x12f43908b13175a 0x1074382879d0262) (w 0x187c3d185290f42 0x153c3d2860f0842 0x2eaa098c54d0f52 0xed43cc41c1998a))) (q (q (w 0x2c4e1e18d608b3f 0x64408f80e3196d 0x38e26c81770426 0x4c40c8c0b51099) (w 0x3b445741318b8e 0x2eb626c873d02ee 0x1a846a4c1091ab9 0x7740f6873d1a9f)) (q (w 0x94c11d823f0ac6 0x1c143ce825503b2 0x187c3d081311abb 0x642098c60f0842) (w 0x34644264d618a9a 0x138c2778c569acf 0x35de22d8afc98af 0x35ee20e84990972)))))) (q (q (q (q (q (w 0x171a46cc10711b1 0x35ec3d24d679ace 0x1e842e6896b1ace 0x1d5a6b3c1310c1e) (w 0x94a6becd671392 0x37468b4d7f9ace 0x282268bc105195a 0x4442334d819912)) (q (w 0x1c143ce82550972 0x35843d286490932 0x9526c1c5070a96 0x1e7c68b8d859222) (w 0x8fc6c187a1083a 0x359c6be8d7f0476 0x315a68bc1310c1e 0x138465f8d65175a))) (q (q (w 0x183c20e87050f3a 0xd41874bad8a52 0x21464984c30142 0x19c430f88d50846) (w 0x7bc35085630192 0x9540ec891103e2 0x1c143ce8533075e 0x213424c85290aa2)) (q (w 0x1c8447e8bad0f4a 0x1b146c187a91a2e 0x359c115823b0482 0x35fc11f860f0262) (w 0x304c22946719afa 0x25ac25c845b175b 0x107441e86710cfa 0x1e9424c860f0f42)))) (q (q (q (w 0x19c668b87210262 0x1e9433886491af5 0x19c630781310f42 0x107446084bf1b01) (w 0x167a33ec60f0f42 0x11ec1138af5010a 0x150c2d2815d023e 0x24446b2867d0e42)) (q (w 0x34643cd825503b2 0x14a420e86710a9e 0x9043628d830f52 0x35fc115823b047e) (w 0x183c0988d671afa 0x46c08e8d808263 0x167e4608105195a 0x151c30787a1083a))) (q (q (w 0x15240c846718a8a 0x4c433ec7ab0323 0x244412a85c71827 0x4c43d585450ce2) (w 0x345e60986568ce3 0x8b42b1846308f1 0x108430f8d17045e 0x1ea430787050f3a)) (q (w 0x151c3d287570a8a 0x1c8469281310f56 0x152405a87570ce2 0x144223cc1310f56) (w 0x18fe31f836309ca 0x116c338c10908a5 0x7ac0f787a70c7e 0x9541298d711222))))) (q (q (q (q (w 0x304c2e386490cce 0x1074382879d0ede 0x15143d4860f0f42 0x1e942a4879b08f2) (w 0x4c609887ab0a8e 0x954117822d17b9 0x1824656447984a6 0x33d422c460f88a6)) (q (w 0x2f762298cad023a 0x1eac05a8d3f103d 0x1482609c54d0a8a 0x1486460810511ea) (w 0xf0c1df82e11451 0x11fc5198017076a 0x17244b989191576 0xf0e11989c9176e))) (q (q (w 0x5c2ca4d178932 0x11fc11d823f08be 0x18ec12984b91576 0x213458085c70c92) (w 0x14843d08d170932 0x1e6c3d58c130f46 0x1dbc2a68545016a 0x56409887050f3a)) (q (w 0x1643098d6288bf 0x5dc07581d7039e 0x204442682130892 0x123c08f813110ba) (w 0x167c3d0845d176e 0x1d5c22f8d3f0f52 0x148625a8529097a 0x194c25c8cbf0c45)))) (q (q (q (w 0x117469f8521092e 0x1ea425a859f0f42 0x1e62290c52908be 0xa441d78595874e) (w 0x2aec58c82ef072a 0x25cc43f891913a6 0x32fc324864b158a 0x12646b584b90f4e)) (q (w 0x4c429485210f46 0x12d42cf87a108ba 0x1eaa1cac45f0f52 0x167c3d083951ade) (w 0xf0a1cac4b508be 0x1e6c098879d0ede 0x15143d584990a9a 0x7740ed8cde8787))) (q (q (w 0x9541298abb08fe 0x213458085c70c76 0x126409887050f3a 0x1eac60987a30786) (w 0x5642a68545016a 0x38c65f43c38e7a 0x2da071c75709c2 0xc742e1848f023e)) (q (w 0x14dc28a8463092e 0x209c07185130a6a 0x17242e5885d1232 0x34fc3ab824f0b8e) (w 0x12d4382876f097a 0x14a41e187a90e7a 0x494276831281c7 0x2d1c29a88b70972))))))) (q (q (q (q (q (q (w 0x25cc48c896b08fe 0x214c2e385c90b9a 0x49624c82331166 0xacc27682cb1451) (w 0x28cc29a8017071e 0x213448c8abb08fe 0x93c2e385c912e6 0x21446a42b38932)) (q (w 0x11fc08f82270102 0x114a165c973109a 0x116c22e87a1020e 0x1b1416586490972) (w 0x1d5c159822b0482 0x38c3d18499024a 0x4c4382879d0ede 0x244462f83c30f52))) (q (q (w 0x1e9a071c3950786 0x2dec0bb83138996 0x3ac0ec852d039e 0x171c0ad825504a6) (w 0x2bac42688ed135a 0x2da43ab81311602 0x125c247811f016a 0x215a1cac54d0e42)) (q (w 0x2c4c2ee81f506ca 0x8fc2c280db0b76 0x94c17381110476 0x25ac2e384b904aa) (w 0x1e743b78b01109a 0x1e6c05a85070e0a 0x6e41ca81f58a9a 0xf0e0178300872b)))) (q (q (q (w 0x1ac04286830f31 0x14a424a8ca10522 0x144a22fc54d0f36 0x117407784958b26) (w 0x172c4138bdd0f42 0x12d4382876f049e 0x75225ec0eb0f52 0x12f40ec81f11aea)) (q (w 0x123c08f815b01d6 0x12f641e87a9092e 0x1e84290c10917b9 0x12d42e6896b1aaa) (w 0x1c8425e82530f52 0x142c29a44bd872a 0x12f625e86568b77 0x1a82290c4b50a41))) (q (q (w 0x357c0ec81f119e6 0x1ea439085210f42 0xe5425e82330eae 0x2040628d428a43) (w 0xc5c2318c8c8c47 0x358c57a8ac5172e 0x1e9c29084970c46 0x1d5c3628d650382)) (q (w 0x8ec1198241047e 0x1c143ce876f097a 0x1ea429484b50262 0x12d41ca8551072a) (w 0x207a1cac52901c6 0xc4a25ec54d016a 0x12e448f852d09f6 0x1e8457e845b08e2))))) (q (q (q (q (w 0x117c07981bb026e 0x169449b89ad02be 0x1cf4098854315d6 0x3584324854d016a) (w 0x95439087a30eae 0x1b141198d610b8e 0x1252189c4bd0482 0x3b43d08afd08b6)) (q (w 0x123c08f815b01e6 0x1c84382876f092e 0x117e2e588270e7a 0x355425c8d770f41) (w 0x117e2e6896b08be 0x23e41eb808515fd 0x188c426849591aa 0x22cc12087570d8a))) (q (q (w 0x117e41e845f049e 0x12f6289852d0971 0x116c22e8afd0f41 0x1924333824f097a) (w 0x24442a8845f0b8e 0x1e8c1ca83130f52 0xc4e29480e3096a 0xe5624c88d30a69)) (q (w 0x8ac12082cb0d89 0x1d5c6b2839508bf 0x14a40988973192a 0x6e424c81f50f52) (w 0x12642dd82b28a43 0x116c33887a08b77 0x148432484b91aaa 0x12d40fa87a90aa2)))) (q (q (q (w 0x126429480e30e42 0x215a290c1b90626 0x2c4c2ee8af5063e 0x76c11f82e701b6) (w 0x171c12a825303ba 0x15346b080b50f36 0x1264382879d0ede 0x1b14165897c8ca7)) (q (w 0xacc3ab822b0482 0x194c3d48911024a 0x4c4382879d0ede 0x148439e83130932) (w 0xc4e585848e8597 0x215a290c2cb0cf9 0x177c3cc83630762 0x1d5c5668479054a))) (q (q (w 0x11e6382879d0ede 0x11e467984ad1645 0x7640f887830d42 0x1e7c12a82e705c2) (w 0x1ea42a4879b016a 0x171c6c285c70a8a 0x1eac2a280e30a42 0x112223cc7a30596)) (q (w 0x19f63d0845d01e6 0xbbc1c882910b29 0x215c264847d075e 0x142c25b863b135a) (w 0x18fc5808aeb0a1e 0x34943ab8d710f4e 0x4c4382879d0ede 0x7bc0f58253016a)))))) (q (q (q (q (q (w 0x1e6c2a287a904aa 0x199c32485c70a92 0xb2c3d584790a42 0x1322071c0e30e42) (w 0x8444142cb85de 0x144c18b89288723 0x209c4b684798a6a 0x93c2e485cb1232)) (q (w 0x5dc0be81cf03b2 0x1e9c65f84c90996 0x1c143b78427020a 0x14863d582330262) (w 0x1e0c5fd8a9f11a9 0x1e845498271059a 0x4c442685210b2b 0x35843d4887f1022))) (q (q (w 0xbbc0bb8ab88a43 0x132426588f914e2 0x4143d38cbf0722 0x23e231fc131084e) (w 0x29bc1c888830172 0x63c2248be101d6 0x18fc3d0842b08ba 0x21fc4088131109a)) (q (w 0x14843ab8d610f52 0x2e639087a30322 0x6463d38cbf182d 0x6441c8c4270b29) (w 0x213405a854d0f52 0x21fc40880e30262 0x21436245218e7a 0x209c23c85368b2b)))) (q (q (q (w 0x93c2e485cb1232 0x5dc0bd82230456 0x1e9c65f84c90996 0x1eac09887050ede) (w 0x1b14311849488f3 0xe4423c44958482 0x21fc4088131109a 0x355c2a687a90272)) (q (w 0x1d5c6ab854d1222 0x190439e80e30a42 0x1e8c07187210172 0xe3418b8a268173) (w 0x14d429b849d071b 0x1e743b785c91232 0x132c01889c90723 0x4c43d38cbf0992))) (q (q (w 0x2d42a687a910fe 0x11e63d58233109a 0x2794288831d0a6d 0x355424e82cd0b26) (w 0x173448c882712d6 0x1e743b785c90b96 0x15343d4845d0e0a 0x3bc4e482cd816a)) (q (w 0x1e8422e8a930892 0x4c41198479084e 0x15343d487ab1022 0x35223cc84d016a) (w 0x7bc2e145219946 0x144c25c831503d6 0xad41c6463f8a22 0x25ac31f84b70a66))))) (q (q (q (q (w 0x172c2e68919104e 0x33c21c6c0310b92 0x125405a44b783b2 0xe3425b824e892b) (w 0x32fc26484cb02ee 0x1e743b787a70856 0x15343d481310e0a 0x1eac3ab8495016a)) (q (w 0x2dec1668b7e871b 0x2a4c22480eb01de 0xe3421387a108ba 0x1ea423c8757092a) (w 0x4c442680b50a9a 0x3be3d5887f1022 0xb3612085951859 0xc424a8391049d))) (q (q (w 0x64426484cb0eae 0x1eac09887a7197e 0x64605a854d0f52 0x24440c884270cf9) (w 0x213405a854d0f52 0x1cf443f88110262 0x2e432080e301de 0x7645d540b98f46)) (q (w 0x117c3ab40ef84aa 0x1e743b781250566 0x1ea424c81310e0a 0x7c46a741259ac2) (w 0x4940c8c1d91222 0x11dc2148d610f52 0x2e662f80e30172 0x2eda092c98f0a69)))) (q (q (q (w 0x2e5a159c7ab0172 0x356c2748857062a 0x1e6c6ae82e70bbe 0x4c43ce876f016a) (w 0x1ea40c88254871b 0x109c3d3838d0a9a 0x1eac05c85c701c6 0x3bc48841918f46)) (q (w 0x6442158d5904aa 0x171c07182b30eae 0x7d20c8c6410172 0x15143d584990ca6) (w 0x47c46a8c8e83eb 0x4c40c78cef059a 0x361411987570456 0x9043ab86c50c46))) (q (q (w 0x126425c85bb0466 0x1e743b787ab0aa2 0x19242e384b50262 0x11dc21680b90cea) (w 0x6440fa87a901c6 0x18ec23f40b98c82 0x6462b08d5a81c7 0x2da20fac93b04dd)) (q (w 0x1e942a387ab1a32 0xc429042b38172 0x272c26581ef047e 0x171c4d6825504a6) (w 0x2e5c4268aeb1a96 0x346409887050f3a 0xb36010813e8263 0x1cf2159c2b30ead))))))))) (q (q (q (q (q (q (q (q (w 0x21346a585c701de 0xacc2a587a91a32 0x1eaa077c0b90f4a 0x1e9c15982090262) (w 0x152c3d480ef197e 0x2e605c87a50a8e 0x3be08281d9090d 0x4c6010810302d5)) (q (w 0x25cc10b8ad90909 0x5c46b942b390ba 0xe4603c8552871b 0x23420c2c5870309) (w 0x174445943ff87fe 0x129c151849088bf 0x23e415288d488f3 0x195c2bc88a2890f))) (q (q (w 0x1ac49844958466 0x13a60118ca4896f 0x148626f868f0619 0x2d322c3c0eb115d) (w 0xc6427a4595884e 0x13d64248ac08633 0x2b322ddc5831581 0x1d41c8463f854a)) (q (w 0x154a1c8c55b00eb 0xc642674641808e 0x162c33184210996 0x22ba18cc55b0ac6) (w 0x3cc48745b58b6a 0x195e69786e68ca7 0x1242331c61303a1 0x84a33ec14902a6)))) (q (q (q (w 0x107c26746838252 0x1c1608e8b268d43 0x1212390c18b1671 0x212620f8aeb142e) (w 0x4a445489c7042d 0x1b5427186d890a7 0x234e0f086bc916f 0x1eea487c35d18d9)) (q (w 0x1452488c803076a 0x14be33382510a5e 0x160c5a7497d8b8e 0x271e55f80da931f) (w 0x104a513c2ed0ff9 0x15cc03f490f921e 0x15e45a7407f8ab2 0x9741a445598b8e))) (q (q (w 0x77412a457384b2 0x12c48585c49453 0x2ae61da85369217 0x1b0a257c4af0921) (w 0x11643674ad98482 0x2c8e1208ca695ff 0x301a593c137095d 0xf1c61d4b7f8b06)) (q (w 0x243e4878bb7994e 0x115a5eecb4f0ea1 0xed46354be188e2 0xed41494c078826) (w 0x304e17087f08527 0x2f7e4e88bdf0d31 0xcc469780450d25 0x30b63428784982f))))) (q (q (q (q (w 0xcde18d83370731 0x2c262fc1011699 0xcde42b8845066e 0x2c42fc83930689) (w 0x1f721c9c84510ae 0x241c5a74c6d92ca 0x323617087fa920f 0x27e259dc4891675)) (q (w 0x325c37d4c8f8a8e 0x1b4c12087fc992f 0xf141e085de9943 0x1dc446f87788783) (w 0xd403343c584ba 0xcde03e8336806b 0x177a651c11f13b5 0x8cc61d4cbf86b2))) (q (q (w 0x13e607f84f899bf 0x33c621a84310a21 0x95407581d903a9 0x7844684cf382be) (w 0x1cfa68bc6f90dbe 0x2692692c7990096 0xadc3214d3f80ee 0xe6a321c5330a6e)) (q (w 0xecc57589370562 0x353e5568d5a8737 0x57a6aac07d0e6d 0x92469e4d579a6e) (w 0x7dc0c58cc29ab3 0x357e52f80ac9abb 0x2c5e0bb803b162d 0x10a26b0c2e10ec9)))) (q (q (q (w 0xd7428b4d638212 0x9cc2264d6583c2 0x1e3c24c87909acf 0x35be17087969ad7) (w 0x1e52469c8d30dad 0x32f26b8c73b03c2 0x1d52330c66103c2 0x1dc44704d739ac2)) (q (w 0x177a470c7af0e0e 0x109c3134d758762 0x35ee17989a49aef 0xa6603d82990739) (w 0x18120a4c14901d1 0x11ac3b44b7f96fe 0x1bea6bec7610eca 0x197a6bfc76b1146))) (q (q (w 0xb943fe465f96fe 0x10c1c94b7f8f2e 0x1f64074439386be 0x1a7c1b487949b07) (w 0x361e20982e31b0b 0x362635a83691005 0x362e20983b51875 0x362c6c383b51b11)) (q (w 0x36366b587969b17 0x14e26c7c4b905c2 0x1ff26c8c7971ad6 0x26643c64d939ade) (w 0x13ce19084f29333 0x2cca6cac00314dd 0x31546034d9797d2 0x1ef2603cd8b0f7a)))))) (q (q (q (q (q (w 0x1f43de4d7f9afe 0x21641a94d998ed6 0x367613483889b37 0x366e1418c191b35) (w 0x367e45b88410d9d 0x36863b581290fed 0x1fea6d1c0091959 0x10fc6cd4da59012)) (q (w 0x369e0068b889b37 0x114227cc0df09f1 0xa0c1a94da98872 0x199c17384f29b57) (w 0x1174426885710e2 0x34f42148cc489e7 0xd4c00681d4998b 0x1fc466b82ce9b5b))) (q (q (w 0x367c3694daf8ff2 0x36c6170878c9b3f 0x114a6d9c2e10f1d 0x3a207fc0ff0236) (w 0xf1c6294db58d9a 0xd7c3d24d899b12 0x28cc3db4db78d5e 0x36ee16c89f89b73)) (q (w 0x17526dec0590ba9 0x4244ec4dbf80ba 0x370e26a84549b83 0x2346e2c30b1719) (w 0xe8e15d83a29b8f 0xa320abc1570585 0x6e460b428d8872 0xa6620282988587)))) (q (q (q (w 0x2b9260bc40b12cd 0x10c42334ae58312 0x33760698cdc88cf 0x61262bc0d718ad) (w 0x102c42541858866 0x13d620584f49b93 0x135a1fdc3fb121d 0x100c648490f884e)) (q (w 0x315e21a8c569923 0x1fa2149c3f90525 0x2de21fcc7fb1b5e 0xaa4187832504d2) (w 0x36be0438d4296f3 0x31626e5c0811a85 0x1e4262cc05d010e 0x12643e24dcd85c6))) (q (q (w 0x374647688a89b9f 0x322a688cd110de1 0x25bc6864dd392d6 0x37563e587c90f9a) (w 0x17726ebc4991915 0x15cc3b742eb85d6 0x376e45487f69bb3 0x32e250fca1f0f91)) (q (w 0x30a2657ccaf09c6 0x4146564c29883e 0x1d5c1ae875a9973 0x60008b669bbb) (w 0x1eaa5b3c4e30d69 0x33726efc7cd06ba 0x144c0868017033e 0x112423e847f0a6a))))) (q (q (q (q (w 0x20444b98919104e 0x12e4324864b0c9a 0x117424c841f09c6 0x1cd439587310e5a) (w 0x5e39787270e66 0x3334289845d1a65 0x107c3fb464b9b06 0x1c9e17687cc8c9b)) (q (w 0xc2c5208a4b1639 0x360e2e184b88e5b 0x2ee46cd81171b45 0xc2c1d34d9b9762) (w 0x378603682149b47 0x1f427a42398472 0x14946e181d69bc7 0x2d2e5a5826e9b87))) (q (q (w 0x1d6c3d68de30f0d 0x32f41ae8d309bc7 0xd743e34cbd923e 0x1da2698c7fb0f4a) (w 0xedc3dd4ddd9bba 0x379e0398c909bcb 0x221a6f4c0330349 0x424537488780be)) (q (w 0x20445e24deb80be 0x9e4473826e978b 0x239e11583fe84f3 0x2b72439c87304a5) (w 0xeb41d582ef075e 0xd741a880b895bb 0xf841d44ded86ae 0x37c61f086d69bdf)))) (q (q (q (w 0x1a826f9c0c31961 0x7bc12a46a185ee 0x37de28682549beb 0x19d42e383b50c86) (w 0x85a6fcc363109a 0x7dc0e8412d825a 0x1bcc64886e49bf7 0x37fe31783ee9bfb)) (q (w 0x35ea700c5471005 0x16ec3024d7b85f6 0x280c3aa45bb9922 0x5dc302c4070d86) (w 0x48c05c4e038172 0x381e06280be9c0b 0x23e05a808d011e 0x75c42e81770d05))) (q (q (w 0x21cc12980eb0b8e 0x10243d146838252 0x126431a47a38de6 0x102c3c24635992a) (w 0x3132439cd2d0dd2 0x2a6c34f81770c8e 0x1d543c6823103e6 0x29f420387950d86)) (q (w 0x80c05a854f0172 0x181405c464780b2 0x75c0ec8e028c0b 0x20c32381091b82) (w 0x1e5a323c05900d6 0x42c2a4855f1a26 0x81c00980710242 0x62c2818605153a))))))) (q (q (q (q (q (q (w 0x29ec1b0823102ee 0x1b0c0ec81d71712 0x3404002801d0d3e 0x2ec06080c7018a) (w 0x1db43aa87030c8e 0x2e420387950f12 0x1c602c8203016a 0x57408f8acf18c9)) (q (w 0x29ec12a85c7107a 0x740ec899d14a2 0x30406380c51a02 0x2d403880870176) (w 0x112a038c0590406 0x11840f785170672 0x4842af871f01b6 0x20444138217024e))) (q (q (w 0x172c0be818310ba 0x8c45f18a9b0b8e 0x5f645f8be2824f 0x1f9c35681f30fe1) (w 0x7cc34841838fea 0x252411886d70da6 0x7cc34d455f8d06 0x1da43b287610c0b)) (q (w 0x313468c81830abe 0x2d406080870172 0x157c49d80248abf 0x27ac0628203194a) (w 0x2d402c8071003e 0x1cac0f986968abf 0x2e22323c72f0e66 0x304043855f1376)))) (q (q (q (w 0x157e02c8071003e 0x4d42a7811902e9 0x2d40818b4902d6 0x16400f80c1010e) (w 0x1a0c458855e8d07 0x7cc35a407180e2 0xacc2e3455f9006 0x1ffc1188be3083e)) (q (w 0x49c35842b38dae 0x1a7434a86a70d22 0x157c1ea82b303e6 0xace09489d5016a) (w 0x1fec36981270ff1 0xacc388877b0fae 0x1da43028764824f 0x4a40be4127824e))) (q (q (w 0x49c3b086cf1292 0x85a093c1830c8e 0x12641198c8b14ee 0x4a405a854911ee) (w 0x2a6434481f482fb 0x1e8c214817d00d6 0x254c4a086f1194a 0x346437a86e10406)) (q (w 0x206405c840911f2 0x18d447b417d80e2 0x107422d87a30a92 0xa1c22c8457029e) (w 0x346437a817d0212 0x1b8440c88f9016a 0x53e03880b90812 0x27bc56682870855))))) (q (q (q (q (w 0x152437d417d854a 0x1bd422e86350307 0x2d4378841f1a32 0x102437b820312a6) (w 0x10b458380710f46 0x1024370814f02fa 0x1c440c88f90172 0x2a741198182829f)) (q (w 0x2a7c3d18129016a 0x5dc05c84090dc2 0x14001800703ae 0x1c447c8819029e) (w 0x5d40058ac6829f 0x4d409f854f13de 0x53c081802102d6 0x53e03888f9016a))) (q (q (w 0x5f619983390b65 0x1bdc4ad89a9161a 0x1bc424c845d0382 0x2e447b84090dea) (w 0x254c05a84290a92 0x53c68c87a30406 0x23e44bb818380e2 0xff40c141f580e2)) (q (w 0x140018a6f085a 0x2c320a7c14f03ea 0x18540a741838932 0x1412038c07111f2) (w 0x308c673836b0a92 0x1c410180b519d2 0xa7c44282d4829f 0x1f94665818283eb)))) (q (q (q (w 0x1f843e887d50fb2 0x85e1ab80b51496 0x10a40a7820303ea 0x1c402f828506a6) (w 0xace08182cc83eb 0xb36377840b0f15 0x2c741a9830516c1 0x1a4a199c0b51496)) (q (w 0x1e5a2d9c6f516fa 0x1e3c3c88a2d0306 0x1e320c1c5b30816 0x60a302c6f10816) (w 0x3458d835306ae 0x254402f80b51712 0x4f40fa86050406 0x7d6214814f00e2))) (q (q (w 0x574400847b099d 0x169422e88bd1176 0x27ec333887f0cde 0x1fcc4de87f688f7) (w 0x27ec333887f08f6 0x335c52783f888f7 0x1fac52987ee8c6b 0xa6a23dc63508f6)) (q (w 0x2a455d812b007a 0x16942c1863b02ba 0x107c267865d0cb6 0x1fd43ff86b30df2) (w 0x1dfc3f688030ff6 0x5dc00b847b0e2a 0x1ac68081d703b2 0xa7c1d582d5146a)))))) (q (q (q (q (q (w 0x80c10b82af07a6 0x824214814f0716 0x2c6c163813d03ea 0xd5c52682ef016a) (w 0x1c402f828506a6 0x5e0388285130a 0x2a6302818312a1 0x1bdc37989a9059d)) (q (w 0xd5c1ba80a88257 0x28b2054c203016a 0x209c09585130816 0x9542e385cb10fe) (w 0x1e42095c95108ba 0x18120c1c6f50816 0x2d12095c1830256 0x7d60b5816d0232))) (q (q (w 0x7540bb81d90255 0x2a41a9800d03ae 0x17c101813d002e 0x5e214814f00e2) (w 0x293400f8bef1159 0x2a6038805f050a 0x745c480871159 0x1592095c05f0206)) (q (w 0x1c402f80b5110a 0x21c51d80c08537 0xa6c52342cf816a 0x17c00b82cf1712) (w 0x5e214814f00e2 0x53e349840b0d3d 0x1b5214dc241170d 0x1b6216ac7671406)))) (q (q (q (w 0xb54529876b1406 0x1cd44a58b8685ab 0x153c00b447b8e62 0x10b422c4017816a) (w 0x4245a182890616 0xcca00bc071002e 0x2d41858a4112ca 0x4ec15284928acb)) (q (w 0x4ee072843b059a 0xccc249c2a3171d 0x5c2b2842b0276 0x2bba09dc07100be) (w 0x2d419982cd0a92 0x33dc11084ae8c6b 0x12be135805f03a2 0x2c9c0eb8221196d))) (q (q (w 0x47c65485168c8f 0xd4c0ec8c2b06ae 0x3f400684af01d2 0x1174593864701d6) (w 0x18140c189511286 0x240c15185491556 0x2d409d863504d6 0x5c2b2842b0406)) (q (w 0xaf209dc07100be 0x40c31a8b890272 0x5c2b2842b0276 0x320a09dc07100be) (w 0x2a6a054c13b0152 0x7c416a44af928a 0xb5625787690d36 0x171c41e815f08f5))))) (q (q (q (q (w 0x814399447b84aa 0x5dc0e881d908f6 0xd4c075835705aa 0xbbc6d38b891636) (w 0x152403580870106 0x2a419989031482 0x80c05a813b0256 0x1c402f80170aca)) (q (w 0x342c0ca40a99a32 0x149406f80dd03a6 0xdc42a7843908ea 0x4245c8828908ae) (w 0x17c00b85650152 0x5e10180b500e2 0xc1c5b040719c0a 0x2d45258b1d06a6))) (q (q (w 0x1ecc20286f08153 0x1ef420286fa8257 0x1edc5be86a28277 0x80c4a685b3080a) (w 0x2d458d80170256 0x17c142835306ae 0xb5600b887300e2 0x11d637784050f61)) (q (w 0x29bc5288b3915ed 0x23c5d5818f0382 0xa1400f8b1b115a 0x17c00b8203016a) (w 0x23c456447b80e2 0x1c402f8017011f 0x1ed445e87bc895f 0x22f43c845658f6e)))) (q (q (q (w 0x1594201878f0f2e 0x1ecc201878c8acb 0xd5c0f885648b67 0x1c58d835314d2) (w 0x7040474635816a 0x1c402f813d0c6a 0xb541018a650852 0x10a423d80170b66)) (q (w 0xc44526408f85aa 0x2214257447b936e 0x144a31ac07100be 0xfe422e82e5145a) (w 0x172c43f88270a92 0x7c412a81770b8e 0x313462c8a6903ae 0x80c53280b5115a))) (q (q (w 0x1c402f847b0b66 0x280416a8635002e 0x1c402f8017011e 0x11ec56b84ae811f) (w 0x23c21e8a63003e 0x17c00b842905aa 0x100c3c8408f80e2 0x340f142d58f6e)) (q (w 0x29a453781f11806 0x17c05a8c4d095e 0x21cc1018a6500e2 0xd5c60141e3802e) (w 0x340400381d906a6 0xb541018a6503c6 0x1c402f80a90cfe 0x2a433f85b3002e)))))))) (q (q (q (q (q (q (w 0x23c038805f002e 0x1bbc00e84ae83c7 0x1ec456b84051966 0x10dc21e80e50876) (w 0x78e047801703c6 0x17344b589ed1915 0x75c0ec822104aa 0x22b42578c5913b2)) (q (w 0x299443985b305aa 0x78c215847b1402 0x17c00b8203011e 0x100c11a408f80e2) (w 0x153c04741e3945a 0x14940e9408f816a 0x74e5dc84d508ae 0x74c4398dc31b81))) (q (q (w 0xc44144810900be 0x5c05a8b9106d6 0x153c038808f1686 0x102c3cb4017816a) (w 0x101437a40718df6 0x223c599408f8f6e 0x1a4a0e9c37306d6 0x93a101c6a3080a)) (q (w 0x17443248667097a 0x1bc211ac6291022 0x15a21fcc7a10812 0x102437a44af8932) (w 0xbbc2d845258f4a 0x2a4c4e9851104e2 0x19ec408887f104e 0x15a622e841f0cea)))) (q (q (q (w 0x16c63da84050de5 0x1f8431ac5691631 0x1f743ea87e51996 0x14ca323c7d10fb2) (w 0x1f7466587e10ad2 0x1e4a32dc7e50932 0x102c3c7467f8816 0x19fc37b46838de6)) (q (w 0x25442718c288cff 0x1a5e05a835706e6 0x1bda31ac4e30c69 0x216a38fc7b9080a) (w 0x332c20f897510f2 0x1a7a395c7dd0faa 0x101c34f472f83e6 0x216e20387949033))) (q (q (w 0x1cbc3ca48798f52 0x27ea447c4070f1a 0x204422e844b09d6 0x13ae2e588270b8e) (w 0x12aa45dc2410a05 0x1e5434f86c309c6 0x2e420387930f2e 0x23e405a80c7018a)) (q (w 0x2e41b0885a8957 0x31c05c88190956 0x1e5a255c0b511f2 0x216240cc7bd0806) (w 0x108c56948599b52 0xbac2e9861d0bce 0x25cc48c8d910796 0x140c2e385c909da))))) (q (q (q (q (w 0xd841208255170e 0x31434f86c303e2 0x29c41c580b5018e 0x29e43b6878914fa) (w 0xbae20387971ad6 0xf2e3aa840b0dc1 0x108e36184030d8d 0x174e3ab84090dc1)) (q (w 0x1cea27cc70509f1 0x102e00b86df0816 0xdc42f3c28910f9 0x1d5e47c80b5059a) (w 0x216e22d80eb08a9 0xb2418b878913c9 0xcc431a869712ea 0x2a4c1668a4b055e))) (q (q (w 0xd5c4fd86671022 0x2d41ba814f03ce 0x1a0c20f840b11f2 0x2c7447c42c98cfe) (w 0x23e413185e68d2f 0x30745a648bf859a 0x9bc4a4c27f1287 0x1d5c34b8305117e)) (q (w 0x23e405a854d059a 0x274c17786968eaf 0xb24289866710fe 0x10b43ab860508ba) (w 0x138c2a781830d06 0x78433f854900e2 0x102c05a854d12a2 0x199c17784cc8593)))) (q (q (q (w 0xd5c52585151482 0xbbc4de44cd816a 0x171c1a8887f0eaf 0x13345e182510076) (w 0x784271817f0466 0x10741778654899b 0x145445f8a410cce 0x23e405a83571496)) (q (w 0x132232ac951059a 0x116420e85c11302 0xa2402a8009029e 0x195434b82ef16ba) (w 0x2d42a6895103c2 0x20aa32ac40b11f2 0xb2432a860508ba 0x1c40c184e303c2))) (q (q (w 0x15344a885490a9e 0xb26205867f016a 0x26ba32ac29f1495 0x5c20486df03c2) (w 0x78407989c2917f 0x366c14f82169297 0x2f3c1d34217885a 0x2d42a6821712eb)) (q (w 0x2d42a482c91a32 0x2a7c1a58876842f 0xb2441882c9042e 0x1b7c204873c842f) (w 0x22fc37b42c9802e 0x174e05c85d30812 0x8ac1208cff0449 0x172c4948a108e7b)))))) (q (q (q (q (q (w 0x494281825106b6 0xcfc0bb817b0e7a 0x1b8c36d86f71352 0x254c20485d303c2) (w 0x153405c852511ee 0xd6e164854f0a92 0x1cfa10bc0b5042e 0x101600b86df080a)) (q (w 0x117424c84e31059 0x174e38f812b011e 0x2aec5a3838f11c1 0x199c40889731782) (w 0x78411d823f0a26 0x18d42b4831d0a6a 0x4ac22e841f0ba6 0x34640478d9b0932))) (q (q (w 0x138c202887311aa 0x85c2d8871f129a 0xa84525438f885a 0x2d443d88310ad3) (w 0x11740f0882a8ba7 0x153c04785d30256 0x11d443988d5016a 0x1c7c4a684e3080a)) (q (w 0x153410b813b071e 0x85e05a8549016a 0x5dc0e1803b1439 0x209c28a84e109b6) (w 0xd5c31e8639162a 0x2d41ba814f03ce 0x153c0c1414f8816 0xa4405a814f1576)))) (q (q (q (w 0x33a410b830b074e 0x9a4599841d0852 0x1a0c4a880711566 0x33a20a7c2170616) (w 0x259405a814f0caa 0x53e10b830b074e 0x9ba1c7caab11f1 0x174e4a088f910de)) (q (w 0x174c132828710f9 0xfe22e9c94111f2 0x2aec20e85d31916 0x171c2e6897312d6) (w 0xe3c148829f04aa 0x23e42a785250932 0x254c05a81e111ee 0x15240a787a30592))) (q (q (w 0xb0c32b414f816a 0x2d42a6814e8587 0x29045258696829f 0x2d4185896510ee) (w 0xe3a164c14f042e 0x53e0a782c9090e 0x115a164c8bd0255 0x145c22d838f800a)) (q (w 0x2aec1418639104e 0x24e442c8291083a 0xb241ab887b0506 0x15242a7813b011e) (w 0xd5c1ba820303ce 0x25342d8840510e6 0x53c46a80b50a9a 0x53c46a88731062))))) (q (q (q (q (w 0x10742a48b328277 0x27ec33388111526 0x79c09582710696 0x15a4101887b05a6) (w 0x10141ab837506d6 0x153c047894d042e 0x21cc23a854d0276 0x20c40a780b511aa)) (q (w 0x23e0a788d510e6 0x2d42a681e112a1 0x216c289412b8816 0x19ec58a8827038a) (w 0xd4c58c803b0d02 0x2d42a7827f0306 0x1a0c205808f075e 0x181209dc07109c6))) (q (q (w 0x25440c1813b0c6a 0x1a0c095854d0a9e 0x1c433f83af085a 0xf4c1378a4b07aa) (w 0xb3405a808f07a2 0xf2c4d5896c8277 0x21fc0bb817f0cea 0x2b9c20e84c91362)) (q (w 0xbbc1cf83a10076 0x102c1d7834f06a6 0x138c1e982cd1496 0x23c05a83d500e2) (w 0x15342a789510502 0x19fc137813b0256 0x23c1e883d3059a 0x1f841374071816a)))) (q (q (q (w 0x20c2095c37306e2 0x23c03880b5082a 0x70c570851280e3 0x18a44088b150cce) (w 0x78422e841d088e 0x153c4a88b330306 0x9c413f86050a9a 0x102c525826f100a)) (q (w 0x291401d83d107aa 0x259404780b507a6 0x9ba09dc0710616 0xc2c4b28a4b0cee) (w 0xf441e980710276 0x1ada038c0b5011e 0x2d41eb86c50812 0x2d209dc071011e))) (q (q (w 0x26520a7c07106b6 0xe7c599841d0482 0xebc13d82d30522 0xf4c4a0826f11f2) (w 0x12640a7813b07a2 0x1c447b8d190a4a 0x4ee04780b507aa 0x2504137827d11f1)) (q (w 0x2d404783d107a6 0xe7c169818380e2 0x1e8c09d84291666 0x23e404783d507a2) (w 0x4ee038814f016a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602537183590800834570),(7,108863933505695),(11,1499231),(13,13624508557),(18,1094498417932353582),(26,7969952807728763314326),(56,120410952941663),(58,14351864159359312584731),(63,222849156487367541195838472202),(71,14765244511),(74,12765845008632473411666),(75,12215115830),(84,8966144558749073981535),(88,51679127093270),(90,1835103),(91,11585118260682304167978),(92,1753174),(101,67707815720608279634845846),(106,11289668611578937106450),(109,14905419600110310195234),(113,1914089222441812010),(119,1040432130981044275),(122,1324087980348211239),(127,1040455771018895529),(135,891425031574052344718624047174),(145,14630510679),(146,563013732343971896),(147,22655974095507974266031357241697412478712150679578),(149,8302012232500166361208),(150,11585037196439035527179),(151,10994520702001000833034),(152,113811735838895),(154,837765749569536142),(157,1117021365146468447),(158,2072671),(159,1053944579131490446),(164,1026919682966642856),(170,76171182131347188388020378),(171,138554573168781),(185,51680200966182),(188,113810192195737),(190,287236849568908836341021352023),(193,120409879199839),(194,277331515939561726010775109666),(195,11289920815357093109778),(200,309515236545922655805312745482),(208,1711543788650594357),(209,63140865398124028221031242144504447042),(210,126034796609696959604080660),(212,102816485294234),(214,6308683801),(217,4243233078744483151910),(219,7859263338288086687922),(224,9298276039463032807607),(228,136351858450599),(233,623995230382314998365729513623),(241,76171255841751290015031391),(249,544997684231725081),(250,68915671633582329186009230),(258,3758481446),(264,7505387856700126030729720984199195),(268,1612380482799722594),(269,423370803921633306),(282,13245325261404917006392),(284,11585118260681968443421),(304,1769969634775760962),(314,179226167328839),(315,846849518089057878094811643982),(316,626466576730762747728709083290),(326,1094502817254269082),(327,355825057190371354),(329,563013731606028348),(332,12765628834200420605963),(333,4612231017210124369949),(334,32040223946947669793529866),(340,1053962723422486682),(345,1053956124741918895),(350,129207784546474),(353,7896026205551489114135),(357,1666447868389384290),(359,8080642281019676999775),(362,1080983771161690207),(373,343044507442793266504194018348349417840727),(376,13892698187),(380,1026944424662892697),(383,12470404365078758055954),(384,34458075595187426402336786),(385,6937420966373282454330931436748870),(393,1360216845610401839),(396,4125806661722910743014263376384913609589063714),(397,3514715),(403,9150404784419448447030),(404,9150548930945954291766),(409,8412701704141141098591),(411,29319919527921814218432543),(414,1855551773537558632),(415,309521584070567438007627341874),(443,1121521666105204940),(449,1117015867454570701),(454,1085468127255675049),(455,127558852591759),(456,2028404386283927211470834052096027),(457,3579091738698243629081),(458,563013732679901244),(461,436900847008981018),(465,128657693171867),(480,15052993577442286780445),(481,34458075595187426402336795),(482,1053962165746786371),(486,247617025508246573941046919196),(487,307039356319764441765379588124),(493,8412701696994047139994),(497,11677712430),(499,8302030241399103266870),(505,1135030266232520860),(506,1094495120471548054),(509,106394770402106484743479383),(510,15503999119),(511,53330340937759),(512,12618090910408166268998),(518,118478272524987259750563870),(528,194620672491619),(529,981897978934190108),(530,194621209395299),(532,15705358563),(533,16242229475),(534,16242262243),(559,238052656504888),(562,1621357445551800360),(563,36271648864090106494255138),(564,11437373169657520209951),(565,13872496542763753201720),(567,1117015867252736089),(569,1117020816129196200),(572,1085496717511073962),(573,1089990971021189270),(585,8670987648569557074094),(586,68725584125983),(592,1288079525166702614),(593,2515288693821595256373964144181282),(594,136354475917432),(597,76171477310770969337667679),(599,4612231016111888195640),(600,1135037413930401964),(601,1135039063399170220),(603,932341340804661275),(605,7896134288640320413774),(606,931042135330241528719900909624),(614,39050697307854257929437856303579357239),(617,136355885244595),(627,131955221282874),(628,1058466322848276639),(629,794822490518586642600475164710),(632,36272091640008665385680948),(633,20605488388512722794080815482464305218),(634,5301854234),(636,8929264587446643253417),(637,1121529913046163637),(641,544999332492312632),(642,1135043461982617780),(654,7895918098815776399390),(656,1094498968896454834),(659,1121523865061097589),(663,124531165899530459224408120),(673,3539038),(681,1751936541212688394),(682,56524034363536096271450254),(683,1769950939722170378),(684,176477455179807),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,76171476905397518609473623),(688,1842008533760098314),(689,15089887040847405711394),(690,41875550224951558840702186236423110712),(691,11437373169657520111647),(692,71032804631086303169601739),(693,3514655),(694,3547451),(695,2535581007247571375893920432644156),(696,3449113),(697,1540282755446235158),(698,1855551772060540957),(699,2454431560583041301546289728946210),(700,3383583),(704,824246703410585742),(705,3547423),(706,14499591230488700059682),(707,1396207701826396210),(708,14794739135668052885538),(709,3187043),(710,3187015),(711,8412701705241055789210),(713,309521584144435491191057088546),(714,1094503917571088550),(715,19949416053143706691321866),(716,3350827),(717,11179569179661150126111),(719,9150666051479267631279),(720,2482270),(722,3547439),(723,3186995),(726,3350835),(727,3219795),(729,1035947774887903327),(730,4464359791308162023462),(731,972895729361354905),(732,4612122919274195386397),(733,3948017612972643049498),(734,131956428636239),(735,423371354281492506),(736,21475287065),(737,309519165997517728723721584674),(738,1288077325875011610),(744,3547457),(746,828762947488833686),(747,3285347),(748,3285353),(749,104575551798932480008347677),(750,1824012830304206914),(751,1837523629186318402),(752,396364600662482975),(754,12618009843415447429145),(755,74962256293719262833074376),(756,1044962121573064870),(757,60147527928094857838059594),(758,3514703),(760,3187027),(761,122408203798455938494070850),(762,123709488275666),(763,423388948615282714),(764,3514711),(766,29319919527921814285729866),(767,1058472916629209118),(769,13893157023),(771,916177787583101432530488442964),(772,128104850071694),(773,13893189791),(775,74962256293718159898493070),(777,9298276039463032791218),(778,15772377295),(780,1040451374918820039),(781,29058629688),(784,103915862737067),(785,123707608785053),(786,8523422700980582056135),(787,8707921672962785788108),(790,62476170260689030679343862227705364546),(791,133605831188693),(795,3449191),(797,3481963),(799,8670987648569691291822),(800,117570471175457090184601610),(801,7707625169460437423101979533148226),(803,5111781311528574073260274955771996),(805,511826555561595491127575758585906794012728),(806,9298212923639857995875),(807,13872514559911175979064),(808,43435675926559),(809,56631157514287),(810,68917073739274662092333259),(812,3449203),(813,5111781311528168159257930807173212),(815,4612167953620597465117),(816,9150404814659709632569),(817,76171477315281164491440278),(818,175925820325917),(820,37783396497499936804012088),(821,12282306713),(822,1053945129088696474),(824,127558852821175),(825,614091710584585833374241325254),(827,8966104026902922125513),(828,14430101663),(830,129206173704365),(834,68725987041368),(835,3579082731499056414746),(836,14698537165),(837,4612231017759880208409),(838,931005871208383140415272714336),(839,133605831123122),(848,111829881547431942942285874),(878,9298167934925336166493),(894,8375664079363223412878),(898,1040455771153162409),(909,118208171557006),(912,1139544311555612853),(914,113261375897646),(915,138553498501233),(916,113261912268854),(917,343045836833097852803872110874496114417752),(918,8966176091094701007063),(919,62265288065349494432784462),(939,13651540942794041221170),(1026,1094495120471548102),(1027,13429788191944845393964),(1028,1117005965339533409),(1029,1117024664017289336),(1030,3837386691973302648870),(1031,1026938926232289433),(1032,3383655),(1033,1042418959786412277014991396902),(1034,2629919),(1035,1445707159513022486),(1036,1135026966690234463),(1037,8375290240453386256422),(1038,9150621011627119288416),(1039,770108),(1040,3547192),(1041,2351160),(1042,102816283074587),(1043,3449209),(1044,66527433523256),(1045,66528238960696),(1047,13893157015),(1048,14497276111),(1049,14430101593),(1050,8264979067335235330075),(1051,1094503917638443206),(1052,14020088509751536091181),(1053,1026940026482163865),(1054,3383599),(1055,36574286124868480227016760),(1056,13872496542763753201752),(1057,2892063),(1058,3506270),(1059,2842718),(1060,4243233078744483184682),(1061,6308487190),(1062,3383390),(1063,307044495029306091031446962228),(1064,3088695),(1065,481918149437284378),(1066,133055538471123),(1067,53332622934104),(1068,9150666051479267909830),(1070,3383611),(1071,131951999328286),(1072,3088440),(1073,66528238829624),(1074,123159128227894),(1075,3481959),(1076,8412728729038447386839),(1077,118761685901462),(1078,1053962173465329862),(1080,4464634545523806421080),(1081,119860593147999),(1082,37783101309053561758744605),(1084,1117010369157464159),(1085,127008023109834),(1086,74962256293719262832951494),(1087,3383667),(1088,131957099675745),(1089,1058448728514674830),(1090,1089973376687194255),(1091,1094492919501881527),(1092,101167352111254),(1093,101167352111257),(1094,131956025860186),(1095,74961887246206008931639383),(1096,481935191867514911),(1097,1080949679992578107),(1098,123157517049910),(1099,131953878376506),(1100,131956429242426),(1101,139103254822970),(1102,4612231017210527285304),(1103,108205613165563492789141574),(1104,8486511180284925698087),(1105,157236270161951),(1106,1040440377856114857),(1107,2176963526166969524246),(1108,166033436925999),(1109,127558852591791),(1110,968374535870169230),(1111,1396182408629731366),(1112,15503843487),(1113,175930249535544),(1114,1139510767793070134),(1115,9298248970029465772060),(1116,1657391190910009385),(1117,4612231017759880183837),(1120,1044962122311065775),(1121,51681073291286),(1122,309521584070576449057588969532),(1123,1013428124329910414),(1124,3514721),(1125,1445708813008863320),(1126,3481935),(1127,3449143),(1128,6308724792),(1129,1116992773615460380),(1130,119861130018911),(1131,3383643),(1132,127008761307311),(1133,3416379),(1134,2580767),(1135,481935743771099215),(1137,3440734),(1138,1139536065151606984),(1139,103910358843423),(1140,69521499588903459315114023),(1141,12617969311018801094687),(1142,3481903),(1143,28521652262),(1144,76171182131347190535766170),(1145,1008892086827352125),(1146,127008760971415),(1148,117661569892447),(1149,1121496369283588150),(1150,3383607),(1151,986391685037965471),(1152,270246217567641622),(1153,1058469622188712090),(1154,3449175),(1155,188572083085343),(1156,3383639),(1157,3209985700644520189978),(1158,131953609941046),(1159,1099011915513651410),(1160,9298276025712023183453),(1161,1040432131183337622),(1162,9335079442422691332250),(1163,9150593984536427307062),(1164,3416445),(1165,2809912),(1166,1117015865104793657),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1170,133606032556210),(1171,16309330098),(1172,2535600816102142132265419658395682),(1173,986391133402873998),(1174,1080987069697146934),(1175,1062978718233223343),(1176,932341340804694166),(1177,4243016880121228533786),(1178,1094504467595583658),(1179,3416411),(1180,127008023109774),(1181,13893181582),(1182,2744607),(1183,1085494517078286505),(1185,8523413694331284431046),(1186,138548934582331),(1187,8389378077),(1188,1040455773233799369),(1189,544992183452033046),(1191,13208413754460270542886),(1194,51680804855830),(1195,32989308600346),(1196,8633787858466026315806),(1197,8929278060856559296542),(1198,8634085096041432768608),(1199,481918149437308975),(1200,116560246309013),(1201,8265118744350733107257),(1202,16309330130),(1203,423364206046470166),(1204,118208238706830),(1205,3481969),(1206,14020088512500852293692),(1207,1135030266030686301),(1208,842261101920100502),(1209,3383659),(1210,8117553800062038565066),(1211,15503843470),(1212,15089733922307694649371),(1213,56628607377455),(1214,15200680133216787169336),(1215,2547768),(1217,14430101646),(1218,13893157039),(1219,14430101679),(1220,716158662750707862),(1221,968361341596418201),(1222,7933032294136094572686),(1223,238050106335263),(1224,563013731270230072),(1225,127008023109791),(1227,8412701704141611303112),(1228,1080990368231374945),(1229,13892771982),(1230,102816753819802),(1231,1445688469694595098),(1232,270248416993755162),(1233,8855274911783164182555),(1234,30226244885679970418049034),(1235,563008781253206042),(1236,9298275992726473170974),(1237,102816283836477),(1238,3416435),(1239,309521584070567438007828676663),(1241,1117021357562339383),(1242,12684976175),(1244,828762947891413043),(1245,13892903054),(1246,13651153631026661179442),(1247,113810125045902),(1248,4464580488031405129753),(1249,30790016876566),(1250,30239120105494),(1251,2028466285401511664810180064043035),(1252,21475860539),(1253,175930250043445),(1254,113811198918798),(1255,30790016974870),(1256,136349642858551),(1259,130873009199294454394380330),(1261,1085496717980573866),(1262,133055739773139),(1263,990912328639144095),(1264,1040450824424702118),(1265,15975398314228903657498),(1267,13208332681418425950255),(1268,114852565067372739238002739),(1269,113810192195734),(1271,1058466322848465038),(1272,16107962574),(1273,1008893185533534238),(1274,102816283836463),(1275,21475827767),(1276,16107815009),(1277,13872496541113814548536),(1278,1139543212648317098),(1279,30239925411862),(1280,1089990971020722319),(1282,118211392954527),(1283,932356184345927835),(1284,1040432681274695830),(1285,13651108582383788974135),(1286,1094498968359354550),(1287,131956429406286),(1289,103915594293390),(1290,96218677321870),(1291,3416427),(1292,563001634427650090),(1293,1080987069696950302),(1295,133057014923378),(1296,7305622300003016646686),(1297,1080977170870575134),(1298,121510465020114),(1299,138554572243041),(1300,21475287081),(1301,8264825944947636494359),(1302,9298248997517256466510),(1303,1058466323049865370),(1304,1693481561116835896),(1305,14020088508102268911676),(1307,113810661957786),(1308,1695911),(1310,1089970077414260850),(1311,12618090910408166268950),(1312,1058469622188753101),(1313,14430126247),(1314,8412710711340798935190),(1315,118761685573782),(1316,131953543487656),(1317,1026944424662982860),(1318,118211594543254),(1320,136351858401432),(1322,1026942225236975816),(1323,1026944424931451080),(1324,13872496542762007986201),(1325,986402131606552718),(1326,1914089222441615402),(1327,19260629034),(1328,986391134678106271),(1329,125908712800351),(1330,1117012568180719711),(1331,981897980679020598),(1332,981897978665754648),(1333,1139544311555645621),(1334,131956025802831),(1335,1094477526070509718),(1336,119861130412127),(1337,125908444364895),(1338,1094477526070542490),(1340,1053959974374162527),(1341,963883581632667694),(1342,1080981572138434655),(1343,96218006151321),(1344,11812593834),(1345,113262180704314),(1346,927843785403801658),(1347,118209782366383),(1348,127558852591655),(1349,131955221053470),(1350,133055739748507),(1351,810742502202261534),(1352,819708464603004982),(1353,13208413754460270772294),(1354,4612194984015327363128),(1355,104576031414278396255133725),(1356,1094498968963555482),(1357,32989308665882),(1359,129207314800838),(1360,927841586380546102),(1361,120410617782426),(1362,1288077324264357913),(1363,1094498968359362743),(1364,2842911),(1365,1695946),(1366,15089999657227509891106),(1367,113652309244507547402813528),(1368,563003285842837578),(1369,8634067138824709456076),(1370,175930249510941),(1371,17780452892580513592883336991614500898),(1372,14020088509750865256508),(1373,13356005721448725102666),(1374,770104),(1375,14942272563556993196059),(1376,157235464626202),(1377,123707272585270),(1378,62129655578718),(1379,824256049930616982),(1380,123153624793184),(1381,1040449725517127830),(1382,1058470170803519662),(1384,13825916982),(1386,113810192195726),(1387,1099011914909311159),(1388,927827293534535741),(1389,1878064824006098994),(1390,542278793642921174728488706070),(1391,12349530290),(1392,133604756594739),(1393,102815746965565),(1394,8966135536155247419546),(1395,9298240006267967611082),(1396,76171292834334579537576138),(1397,3407966),(1398,563003286044213277),(1399,76171182131347190535807180),(1400,1765472633627656232),(1401,3121246),(1402,563013732344250460),(1404,623994928667413969166757707983),(1405,133606435258599),(1406,15571149026),(1407,8338820125312871612444),(1408,3473502),(1409,118761685434451),(1410,103366642786331),(1411,127008761307319),(1412,118211594076303),(1413,20268277807),(1415,972895731106177177),(1416,12766097270135124099163),(1417,14942425704640249831490),(1418,3547447),(1419,806227352735907895),(1421,1013428126947156118),(1422,14497276114),(1423,4612194984015260221469),(1424,131956429406304),(1425,927827293534691389),(1426,614085967264501865862003212471),(1427,1058458625931436205),(1428,1058466873409683661),(1429,113261912399926),(1430,9298276039463032750258),(1431,623996742166823858302160109778),(1432,1094504467595583690),(1433,9298276039463033012434),(1434,1139544311555875029),(1435,972895730301067417),(1436,1139544311555596466),(1437,130305953980587),(1438,127558852665510),(1439,1022640630961644136171813126228),(1440,1085496717980950733),(1441,127008023134391),(1442,8412557569709665771688),(1444,101167352111263),(1445,69823878770938177635631308),(1446,127008761258150),(1447,157236001693727),(1448,9298276040561604878514),(1449,3579091739248066781213),(1450,986391685037965469),(1451,1135043461982617789),(1452,12987070831177568550941),(1453,73450951463264434129682638),(1454,127008090284182),(1455,1089973926376063130),(1457,8929282601297611768013),(1458,123705796304985),(1459,9297843626821280489496),(1460,8389378107),(1461,4243215057748501389391),(1462,114852565094394337404878905),(1463,63144820480378256494269480944104079394),(1464,1049462423001047200),(1465,123157516771382),(1466,118761684885527),(1467,120960977158219),(1468,8929278094399113904282),(1469,1094477526137757862),(1470,544997684231733273),(1471,138554572914812),(1472,127008090284191),(1473,118761685827743),(1474,118761685852310),(1475,4612231017210124402744),(1476,1089973376687325334),(1477,1089998115900416159),(1478,14430126223),(1479,8670987640872774353070),(1480,127008090284215),(1481,1058466323519676623),(1482,8929070911221921120426),(1483,522480785271013458),(1484,1026944424931295389),(1485,15237573616967099367498),(1486,175925820301337),(1487,87971601760283),(1488,2891832),(1489,10551960978765486702617),(1490,1094478076094898330),(1491,1121529911972421813),(1492,13651153631026661310546),(1493,133603213639863),(1494,1360214646318710831),(1495,129206509478086),(1496,1044962122311327951),(1497,76473708738656327737770163),(1498,1040451924875927757),(1499,1135020366264803421),(1500,1040455773166624934),(1501,1657393389933256808),(1502,11437499272096421175334),(1503,8265136760399987286172),(1504,13208413748962376736809),(1506,1860096054491144290),(1507,113810125045910),(1508,6308716573),(1509,1026942225639629000),(1510,1121529913046376658),(1512,8634116677871190270156),(1513,828762948696793241),(1514,96768768655519),(1515,134156727894067),(1516,13355924648406880313355),(1517,131956429209654),(1518,10552672617331841228831),(1519,136351656902713),(1520,1121523314097201318),(1522,1094503917571096746),(1523,1139531114798727325),(1524,133605831155925),(1525,123707272953910),(1526,14020088512500852293691),(1528,1058449279075868826),(1529,1094503917571219669),(1530,109413152407694),(1531,1094503917571063974),(1532,136901412388918),(1533,113812742463647),(1534,1089973376687399062),(1535,8670987648019868508330),(1536,8670987648019868377263),(1537,544997684231733304),(1538,118761685434511),(1539,871585959134110393705593315422),(1540,1094503917638443174),(1541,1612398074918617126),(1542,139098825031710),(1543,120406858768467),(1544,131956429013022),(1545,1080992560543703119),(1546,1094498968963571890),(1547,355810211635912726),(1548,125908511481958),(1549,127008023134415),(1550,118761685827751),(1551,571996609764109550677930729494),(1552,132506184548448),(1554,2028404386888390116774549011972106),(1555,8966135553749580988598),(1557,102816753819818),(1558,8043708226386589843534),(1559,113811198828698),(1560,8375664084311025746090),(1561,128107534688406),(1562,127008760971335),(1563,123159128260666),(1564,16108003425),(1565,138552290541665),(1566,136355548954703),(1567,136355549659256),(1568,1139539913509134509),(1569,123157785206842),(1570,96217939001494),(1571,842269349196808334),(1572,131951865110556),(1573,128656685744225),(1574,1013397337601654926),(1575,1080983763846643791),(1576,1080983771161567322),(1577,9150287705671201398812),(1578,9150566928848098377817),(1579,37783396502000237560561704),(1580,73147945028910507017625755),(1581,118209245339802),(1582,138553499172988),(1583,127008761258153),(1584,968376735967207581),(1585,4612122917624928157722),(1587,118210855952538),(1588,8929070911222122463386),(1589,119860592648282),(1590,15369650290),(1591,136355548954721),(1592,7600878270131204579382),(1593,8486321992267675230262),(1594,113259899133976),(1595,91819959640206),(1596,131951864963100),(1597,131955221037084),(1598,123159933730906),(1599,8043708226387663626269),(1600,131956026753114),(1601,16108003534),(1602,1135028616763613340),(1603,8633787863964255625246),(1604,11812593815),(1605,1657391190910009447),(1606,1117024657037074511),(1607,16980230241),(1608,12765628834750780792858),(1609,990912328639144093),(1611,9298140884736309698590),(1612,1094503917571219657),(1613,131951999180830),(1614,132501755133982),(1615,13208386729564038815782),(1616,1135039057962598461),(1617,1085496717980573739),(1618,129207314800782),(1619,113260167438364),(1620,207261096296486),(1621,8671001163217602461900),(1622,9150666051479267508390),(1623,623996742129907791676014731369),(1624,824246703410593945),(1625,8707921672960638042284),(1626,13892968599),(1627,9298240006267967209642),(1628,74962256293718160435437736),(1629,9150639029324163661929),(1630,74961665921321318558793817),(1631,123314123386405015691821122),(1632,13355924648408021327914),(1633,968375087236792473),(1634,5111781311830436386093232746324141),(1635,13651113095330339184727),(1636,8412728729038313152669),(1637,1135043461781430389),(1638,76171477310752275358351477),(1639,133054732320881),(1640,138552290541681),(1641,124806650757288),(1642,8412557571359201657000),(1643,9298249016208954138736),(1644,8929151941926259171441),(1645,9298248997517256466545),(1646,247606446115881703097323814922),(1647,1135020362305085499),(1648,500184299868763656465291255862),(1649,129205167063215),(1650,13892968618),(1651,1099011914909573335),(1652,133605361385687),(1653,990912328102273181),(1654,68915671624569631903293594),(1655,1094478076094898346),(1656,206716307021912),(1657,1441317919296503855),(1658,109413756493990),(1660,842269899086995622),(1661,113811198918822),(1662,123155906158622),(1664,12349530255),(1665,1878064824006230066),(1666,9298240006267967250602),(1667,120410617364555),(1668,1040432681274720431),(1670,4612231017210527318076),(1671,118209849516198),(1672,8486430102296889712670),(1674,1121521114201645228),(1675,9150404802559846350878),(1676,1974367),(1677,123705259589656),(1678,123705259687960),(1679,1053941280395296874),(1680,927840490828922958),(1681,8486430115490425069607),(1682,8043744286519219970071),(1683,8265123242997524987979),(1684,963853886832238615),(1685,8633913996085943459883),(1687,963870386016215063),(1688,9150666047630171045977),(1689,1035926881885814886),(1690,463922442357039146),(1691,9150620988537844391975),(1692,8966144560948835467414),(1693,9298253512116429856951),(1694,8966176069101918019757),(1695,2028466290842563395867442474606602),(1696,68613513974664914764382374),(1697,10738720922),(1698,175925887426585),(1699,8412557571909225906326),(1700,127005942538393),(1701,8120942647),(1702,1099011913835569335),(1703,309515236545922655807124865058),(1704,96768768680078),(1705,238050374803487),(1706,6863008500583537827867),(1707,11142950439684209049647),(1708,9335147005211651268781),(1709,15053106169082507141186),(1710,1094492919233421465),(1711,423364206314905626),(1712,1080966171660509242),(1713,128658095661223),(1714,13872496536165609562167),(1715,13208332681419566997542),(1716,1630397080600928330),(1717,8855491110951476633678),(1718,133605830336563),(1719,1135020364117450849),(1720,1117005969499996217),(1721,1080977172749623354),(1722,123314123386407214983512130),(1723,73450951463264433928257740),(1724,100617260679327),(1725,284756435391235138336571277322),(1726,931005871798895159290219675704),(1727,10552672637127211860092),(1728,1040432681274704047),(1729,7464236253309627766300575099322402),(1730,9150512885652569923662),(1731,106394622638973019944108124),(1732,76171476923427309207920729),(1733,871585959134056320819559907419),(1734,9298240005716868702286),(1735,911200040096166714914433204321),(1736,940910601039015841510602686524),(1737,1135039061318140001),(1738,1094477526070509711),(1739,9298276039463033053394),(1740,9298140900131283918875),(1741,9150666051479267893455),(1742,9150593986187239162008),(1743,7626810005901695470816845619724316),(1744,9298212957725321977899),(1745,1094495670428688586),(1746,1117024662808625249),(1747,1089980523714371734),(1749,1040450275608486038),(1750,972895729361543318),(1751,120409073909919),(1752,1035941171577012321),(1753,1053955570086527073),(1754,810742502202245148),(1755,8855401009271242760281),(1756,940906973449409311594649436220),(1757,131954684051553),(1758,101167351988383),(1759,968375087236645023),(1760,127005942538399),(1762,133605361377423),(1763,8966085996007778377871),(1764,5301854230),(1765,102815075917981),(1766,131955220676705),(1767,8634085101539662078048),(1768,233653402034223),(1769,1914096369670127719),(1770,5111781311527983705351631355494460),(1771,13577366654731688960103),(1772,1540348726613663766),(1773,11142968456277848973359),(1774,9150593984536695742522),(1775,9298167937122211668057),(1776,11584825526706189361181),(1777,8265123243002826588191),(1778,9150566911255912357917),(1779,104576031414278396255363101),(1780,1032477053826637493076628840473),(1781,1094501717473976503),(1782,945838393240854617),(1783,1139531116342124698),(1784,9335169515515353694236),(1785,824246153520562329),(1786,21475827753),(1787,175929981575257),(1788,20771641883031961390173967773738934338),(1789,824258249557745814),(1790,856725236946700783730016108570),(1791,76171292771278136769462476),(1792,136355616096376),(1795,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e409d8183153d 0x1c605a854d00e2 0x18bc5998a5515cd 0x23c20a80b48277) (w 0x3cc11a8448811f 0x20c20a7c1e108ba 0x1c443988d5011e 0x1b3c14d87ee80e3)) (q (w 0x2cac3a5408f8fd6 0x335c65085028307 0x2d403880c50407 0x1b5c4998768842f) (w 0x78c45d42358ffe 0x31fc29c427b9032 0x9046d7876a8537 0x140a164c071128a))) (q (q (w 0x80c16482cd99b6 0xd6e144845085a7 0xb4e1ab82d318f5 0x20c05d834d1545) (w 0x292a169c07105a6 0xb4e05a82d31906 0x145c047845b06b5 0x9442e5882713f6)) (q (w 0x20c6e38968869b 0xc2c4b2858f010e 0xb4e0388c3f05a6 0x16c144838f017d) (w 0x145c22d838f80e2 0x172c2d983a1904e 0x10641ab82550aca 0x299405a854f0a92)))) (q (q (q (w 0x25c20c89d105a6 0x1c400b85490a9e 0x62169c0b506ea 0x6624882c5029a) (w 0x22dc348868b0d7d 0xe84215414d8db2 0x80c128834d0b96 0xdd41ab814d0592)) (q (w 0xc2c0438083016a 0x1c405a8a411206 0x1ac4f1875e829b 0x350c02d82cf0cde) (w 0x333451e811f0a2a 0x10f40728ce7196e 0x292c073843701c2 0xdd45ef8357029a))) (q (q (w 0x5c04b854f0a92 0x53603880b50832 0x1ac04380830469 0x4ac52089030616) (w 0x5c5ef8097029a 0x2d41b5837500e2 0xe3c2d9412b85a6 0xd5c28b89fb08b6)) (q (w 0x2d41ba8a6903ce 0x2184532801714ce 0x79c2a7841905aa 0x4ac5338a6514d2) (w 0x4ae05a8375002e 0x12640a6c4030f69 0x1e3a0f3c2d51ad6 0x78404b414d829a))))) (q (q (q (q (w 0xb32101c071002e 0x8d610b8cd10482 0x181c20f85e70fd1 0x49415c89210be2) (w 0x1f5c3f88cd712da 0xcc43ec87f90ef6 0x1fca162c42d0716 0x17c424c84210c0e)) (q (w 0x117449081250b16 0x144a166c4310a12 0x1de416642cf99b2 0x14240928499093a) (w 0x246441382c5059e 0x171c2e485cb10fe 0xe2c1988ab50482 0x8d611a836716fe))) (q (q (w 0x126412084e30249 0x1ad435786b1058b 0x1c406382350d5a 0x2cc1d44235816a) (w 0x8d418583f50167 0x106c2a780c518f6 0x4ac1018071016a 0x9046658990846b)) (q (w 0x1f943668ce7059b 0xf5c1378437087a 0x8d41d783d307a2 0x2d42a48203016a) (w 0x2d42a78c3c846b 0x8d611a82cf8f2a 0x21c48189970751 0x1f643fc84cd0eca)))) (q (q (q (w 0x492169c071016a 0xa8c00c412599b6 0x1c405983508033 0x10e41ad864a8167) (w 0x39c21b80e101ca 0x49424b801904de 0x90455a85cb104e 0x2cc18280c50406)) (q (w 0x1c404b82d30836 0x8d405a854f002e 0x21c35f40198256 0x1b5413784cd1206) (w 0x5c04b80190d9a 0x2cc1828071018a 0x4ac11a80b50836 0x21c499876a8033))) (q (q (w 0x1b64137890300d6 0x80c00c87e51002 0x1c40628017012e 0x2d420d80b3060a) (w 0x2cc185812b046a 0x6609580b50836 0x9bc3f282cd0d99 0xf4c1e883d719d2)) (q (w 0x80c05a8019075e 0x6609e82cf0256 0x1ee42e1817b1bd1 0xef423187710e0e) (w 0x9ec29b851306ce 0x172448c824103c6 0x78455a85cb104e 0x2ce40c801714ce)))))) (q (q (q (q (q (w 0x694092c42717ad 0x65c01985b30a0a 0x1c1c289892908ba 0xef41e4852b0ee2) (w 0x170a019c81914ca 0xb543b687030022 0xb9453284ef09da 0x35dc2d9417b85aa)) (q (w 0x144c019845d04d2 0x79c059817b0a6e 0x2464413829b092e 0x90455a85c90b96) (w 0x31c16a842314d2 0x2d420d854f018a 0x5c53381e100e2 0x4ac09e881914ca))) (q (q (w 0x90443a40338032 0x5ee0f189908167 0x5342a780b305a9 0x299400b8a6703c2) (w 0xcc5cc8423075e 0x298c09e8819016a 0x2346a140b38032 0x9bc01282c1125e)) (q (w 0x16cc1838a55029e 0xb5420e8427163a 0x1c42a784170276 0x2064532801714ce) (w 0xcc5cc812b027a 0x2cc05a801914c6 0x2c3c54680ba8167 0x2cc0bd405180a2)))) (q (q (q (w 0xebc5cc84230482 0x78409e88190066 0x645338a6314ca 0x2aca00cc017016a) (w 0xbaa019c2690612 0x1c405a80c70e5e 0x214a059c40714fa 0x20c53d8755128a)) (q (w 0x350c53f806b010e 0x29e4059841b070e 0x29c40388a7314ae 0x2e420380b50a9e) (w 0x29cc52b80330032 0xce00c8a71016a 0x240444784e10249 0x90402283610a06))) (q (q (w 0x31406386c30d3e 0x7842038071016a 0x300c213878c824b 0xa8c0438a7f171e) (w 0x1c413783871206 0xd5c53880b514e6 0x11445387548257 0x136c34f808702ee)) (q (w 0xc241be832d0752 0x29cc52b80710256 0x7842038a71016a 0x1b0c0418d428257) (w 0x101c092841b0256 0x153c05c809714fa 0x295c03880170066 0x6453880b514e6))))) (q (q (q (q (w 0x101c3cb40338a52 0xcc2a4812b8172 0xce00c8879016a 0x31c28183610d3d) (w 0x21c112822b1a86 0x26bc19f875502ee 0x7843c98a2d0f2e 0x152405c8097080e)) (q (w 0x6453888790066 0x660388017016a 0xce4a5803b09d5 0x31c0a6cbdf1569) (w 0x53e0388017016a 0x335c3f98b1f0f71 0x19a20bdc8b709c6 0x1b44367849908ba))) (q (q (w 0x5ec4c882411942 0x6965028070832f 0x1ecc3f78b1f0d9d 0x3cc0198254846b) (w 0xce00b8071012e 0x1edc0cbc3bd032d 0x20aa13dc6d30ffa 0x2f142e3417b82f6)) (q (w 0x1cd420f825517f6 0x1174019817b1002 0x153c13d8071046a 0x1ed2019c0b50a92) (w 0xcc36887f7032e 0xce05a854f0a92 0x1fd436b8b1f0ff5 0xce01987bb1006)))) (q (q (q (w 0x2d400c84191061 0x65e458807082f7 0x65c21481d313d5 0x2d42a480191062) (w 0x1c20e9c17b00e2 0xe8c16b405180a2 0xca05ec071017a 0x106c5cc805113a2)) (q (w 0x5c03880970a92 0x153c00c8d9b02f6 0xce0e9842d016a 0x145428b8caf19ad) (w 0x218405a854f0a92 0x2744216854f1b36 0x2d400b8071012e 0x1fb44bd873280a3))) (q (q (w 0xdd40d289d100a2 0x10b46cd803306ae 0x25c2a7801903a6 0xce05a801700e2) (w 0x146418834b12c9 0x1443238b650e55 0x30643ec8bd110da 0xcc13587e10fca)) (q (w 0x2d42a4854f02f6 0x15a455540338032 0x2d400c80331062 0x306460187d88067) (w 0xdd44e880330fc2 0x153c04b883106ae 0x640388017016a 0x14641880188067))))))) (q (q (q (q (q (q (w 0x199c18e841f167d 0x196c39587dd1996 0x339c68f8bb10c96 0x1f943ec8aef0cc2) (w 0x9ac21c87e11832 0x10dc070843d01ca 0x10342d7801701ce 0x2d420782c70716)) (q (w 0x5ee03880a70662 0x295c028865512e9 0xcc2a4854f02f6 0xeaa019c019016a) (w 0x10a2028c071140e 0x21c506417b9162 0x1c400b83091532 0x48c09f8126834b))) (q (q (w 0x34060806b010e 0x22c400f82d90016 0xa7c137817b034a 0x3140638051054a) (w 0x48c05a8a570a9e 0x1c400c80330172 0x49c00f8ad4824f 0x62093c01900e2)) (q (w 0x7c4df41a5832e 0x1c44b283a503a7 0x1cac20f817c846b 0x117411a87dd1996) (w 0x1f540d287d11556 0x1f843f287d915de 0x48c093843704d6 0xcc2a4854f0172)))) (q (q (q (w 0x2e0a00cc0b50032 0x2d41b8807104fe 0x2a2019c01914e2 0x99c131807100b6) (w 0xa6c00885928153 0x209c3b687030a26 0x17242e582e51232 0x108c5348ab50482)) (q (w 0x1c405a80c5018e 0x2b9c0f3401188ba 0x2a40f1842b0cd2 0x4420d83af054e) (w 0xb5401985b308ba 0x98c2a4854f1032 0x29c41b88a650406 0x20c2008c0b50032))) (q (q (w 0x6405a80b906e2 0x270a008c0110246 0x5c3a787331a6e 0xccc02d80708067) (w 0x64008826704c6 0x346405980b88153 0x25c0928a7c8167 0x21e400b8d190172)) (q (w 0x101c361412380e2 0x48c05941258d8a 0x12ac054812b10f2 0x2a52059c13d0152) (w 0x153c04b8a7d03c2 0xebc1eb81250592 0x4ac43c8017016a 0x4403880a914f2))))) (q (q (q (q (w 0x2a2444741238166 0x101c34f80451386 0x29f41bf828b03c2 0x106c5b880b9012e) (w 0x2d409181278a9e 0x21e400c8071002e 0x1652091c0b30152 0x2a4c4e1878d01d6)) (q (w 0x187419c833b084a 0x127449485dd0a2e 0x204448c88270a72 0x17242e584ed09de) (w 0x130c55a89910b8e 0x1db43c481e108ee 0x25c53e84070e06 0x494164854f0172))) (q (q (w 0x5c05a83af07ae 0x2cc43c801900e2 0x4409180a90256 0x1c400b80b5024e) (w 0x2cc05488790032 0x1e9c20387928167 0x90410189908247 0x2d41d783d7024a)) (q (w 0x2a443c84e30022 0x21c18783a8824b 0x101c0f089af0eaa 0x48c09280b9012e) (w 0x99403880170166 0x4ac43c80110032 0x2ce05a85490152 0x328436281f30d9d)))) (q (q (q (w 0x2d403880c50482 0x1fbc2af87fc8247 0x49e1208a32824b 0x48c4808d6d0a05) (w 0x153c2a4804506c2 0x1c404b80b9016a 0x12bc3554123802e 0x2a409186ad0d5e)) (q (w 0x5ec00b80c717be 0x105c4588051054a 0x2cc05a854f0022 0x31c092412380e2) (w 0xca092c0b500e2 0x1acc022827d17f6 0x6445881250246 0x153c2a480c717be))) (q (q (w 0x5c04b80a90172 0xce03880b3016a 0x85a091c1970165 0x3141b0808f03e6) (w 0x1a42047c0b500e2 0x1ab435886af058a 0x1c406380c5011e 0x2e6c2e3408f816a)) (q (w 0x1fd43fd814f083e 0x23c3ff86d70fda 0xa940198123024a 0x2e420b80510522) (w 0x2cc00885490a9e 0x31c5ef80c50152 0x5e00b80b500e2 0x2cc038801f0179)))))) (q (q (q (q (q (w 0x2cc0088615002e 0x106c14586028023 0x2cc00c8071016a 0x2012008c011002e) (w 0x49c3b540178c4a 0x6635f87630eca 0x42019c1270e95 0x1ed2008c0b50a9a)) (q (w 0x4468b40519b72 0x1c001835280e3 0x2a6008884a811f 0x1ba437288df0de5) (w 0x4403e83988167 0x2f66a587ca816b 0x27e43e241238e82 0x49e17087fc824b))) (q (q (w 0x1d6a095cd930f99 0x10440b413d85c2 0x32aa0a7c0111a8a 0x445b4417b886e) (w 0x98c13283ee82fb 0x6960618a7e832f 0x31720f1c2ef11bd 0x2db20f3c17d0a9e)) (q (w 0x2bac42b83ff1232 0x4469a42038022 0x109c1608dfe842f 0x153c63e423596b6) (w 0xa6e2a78cfc84f7 0x15ba162c9651695 0x32343e542c98022 0xb3e17087ac859b)))) (q (q (q (w 0x2ba2169c1e11165 0xb560088b2f1622 0xbae07384371659 0x7160f280f10389) (w 0x1bd20f2c54d13e1 0xb843c2432d990e 0x24dc16a87f68667 0x443f28aeb11be)) (q (w 0x79c0be8b7e8673 0xcee6e787c683cf 0x215a19fcc4f0f59 0x152c19f434d8022) (w 0xd6e14a8aba867f 0x1fdc21481e31665 0xe1e140880e86cf 0x1cfa1c7c54903cd))) (q (q (w 0x2f7c12a43a19a96 0x10dc21c8afc8747 0xf262a381e6877b 0x1b221e5cde70d91) (w 0x2f221e9c6d305c2 0x2f2436443f98022 0x17521c7c011071e 0x7c402e86a50186)) (q (w 0x174412a81d9123a 0x79c1f587cb0a86 0x2c0c05a44038022 0x2bac05889370076) (w 0xfac20186eb00fa 0x440f383af071e 0xb0459a83f0816b 0x29b21c7cb5b084e))))) (q (q (q (q (w 0x2d40f387850a8e 0x100e1318bbe816b 0x2d60f38c8f0169 0x176a202c05f1709) (w 0x101e00886c9108e 0x2d60f385450169 0x2392204c4271291 0x78c3ea437186e2)) (q (w 0x1e1a0f1c78b12ca 0xdc449b87c50796 0x441d781e315d6 0xebc1a681e7016a) (w 0x16fa0f1c0b506ae 0x8c4177887115c2 0x1f1c20387c300e6 0xd3400887cb0d92))) (q (q (w 0xd5c1d781e3071e 0x2d40f384150792 0x1eb45a986c683c7 0xd5c1d7841503c6) (w 0x2c8205ac011016a 0x79c05a83eb0792 0x2d41e489f8816b 0x78e0088412816b)) (q (w 0x2d60f385450169 0x79e56b818f16a1 0x1b5c3fa8a970df1 0x171c6a588d70f2a) (w 0xebc5ef825507ce 0x153c1f943718022 0x2ccc20e835a871f 0xb2433a82ef12e6)))) (q (q (q (w 0x1afc3b282410032 0x663aa87630ed6 0xf260088bdf11a1 0x1bc36188df0da1) (w 0x2cc57589370732 0x2b643cb406f8022 0xdc61b883c88797 0x10541fb8b811722)) (q (w 0x1ac6a143c987e6 0x4457589370732 0xf9c0e0837087cf 0xf242148b1d05de) (w 0x2d41c7801907ee 0xfcc20a8417075e 0xdd404788c68033 0x445798d9086e3))) (q (q (w 0xd4c2278662871f 0x2c74177806e8793 0xfcc00c837106ea 0xc942fa4019875e) (w 0x661f9801900df 0x1dac00889470d7d 0x291c5374371816a 0x101e2d0815c87cf)) (q (w 0x24bc0128491023e 0xfdc16082bb06e2 0x6464283f300de 0x153c53640198022) (w 0x661f980190f0a 0x9635781df0e95 0x62037c24104a5 0xe2200cc3f30a9a)))))))) (q (q (q (q (q (q (q (w 0x2e040cb832b0a96 0xdc600c854f0186 0x2d721f9c18d1689 0x2d721fbc0cd00aa) (w 0x153c1fb440b9912 0x24fc074437186e2 0x894099818d0512 0x101c1f143f7844e)) (q (w 0x30dc113811f0022 0x2d41fb8c36880f 0xfbc1358099013a 0xdc400c854f0656) (w 0x26404e80b5080e 0x310a04cc0190a9e 0x2d4195c7550a9e 0x1e546a5873a86e3))) (q (q (w 0x48c17183f78022 0xfcc11241238022 0x153c09143f3844e 0x101c0c78a86880f) (w 0xf0a1b8c54b06e2 0x1ac2dd43c386c6 0x1bac091818f13ea 0x29ba206c7870f8a)) (q (w 0x18346c580570792 0x63c42b884d06ae 0xf8c20681230022 0x153c2a580111b96) (w 0x6405a83af0656 0xc0204cc3710132 0xbbc2f5412386c6 0xc06008835106a6)))) (q (q (q (w 0xcae00883a10f75 0x2642a587591bd6 0x237c3b14099816a 0x101a1b8c3af0eaa) (w 0x2ccc17783710382 0x264214862f016a 0x1f0c32987408133 0x152c04c43718022)) (q (w 0xe86040898a8133 0x315a04cc09904f5 0x19d41ad85331172 0x180446b896b0c76) (w 0xa541648397047e 0xb1213dc0110932 0xb161f283e91992 0x1da413d82ef027a))) (q (q (w 0x1d543b1876b0eca 0xb2621f83af0ebe 0x2bac11289370129 0x256008838f0456) (w 0x171c1cc882516dd 0x2bac42689371232 0x1c3c3e987f50fe2 0x25419c88df0ef2)) (q (w 0xfa41f283af09aa 0x2e621adc01105de 0x1f821c7c4151292 0x9ee3ea87d904f6) (w 0xb1621b835b0589 0xfdc19c827b071e 0xbbc1f4843f075e 0x37ac1f282c51666))))) (q (q (q (q (w 0x6404c82c90aa2 0x4f43b2427b816a 0xa54609413d8eaa 0xb2614488aa858b) (w 0x116219cc0fb17c1 0x17021adc289020e 0x1e1c39d869f1196 0xb14168438f8022)) (q (w 0xcec3e642c58022 0x2640f2827a8677 0x180213dc0991902 0xa5424c83971ba6) (w 0x1dac3b287690ec2 0x441d787550ec6 0x25458b83528793 0x1cec6648b990502))) (q (q (w 0x441d7878b1ae2 0x78425e8b6e812b 0x171c324866708ba 0x1f9c3a487f11232) (w 0xf1438787d30fea 0x237c575884d06ce 0xf241d781c1012a 0x10a43178b3305de)) (q (w 0x2d400c809904f6 0x20438d40958022 0x25404c855086cf 0x177c0e28aac812b) (w 0x13b416f803b00a2 0x1cfc1a98919119e 0xa0457588e315ea 0x1c1c3d787710382)))) (q (q (q (w 0x1edc3da87bd0932 0x33245cc80110f76 0x1ecc3d88429075e 0x1e143ac87b7059e) (w 0x26400c80b5012a 0x2644f8854d04f6 0x1d842968c8a80a3 0x199c16a8b6f1afa)) (q (w 0x24dc48c85c70c92 0x1cdc0f08aeb109a 0x1d4c3ae87010ebe 0x443b2876b0ed2) (w 0xfa41f283af0a9e 0x646648b99080a 0x25605a875f00a2 0x1d4c3ae8df910ad))) (q (q (w 0x443b483af0ed6 0x1443ad8477096a 0x1d6c6b08095016a 0x25605a8755012a) (w 0x352a04cc3251449 0x1354600427b8022 0xa0609c8223163a 0x55411484d51639)) (q (w 0x5ec52582810136 0x4e400c83e90a9e 0xaec497409b80a2 0x9ec3a5417b8582) (w 0x1cea140c7fb0453 0xfba167c2e104f6 0x14404d817b0132 0x332420442d5812a)))))) (q (q (q (q (q (w 0x4ee21383bd0276 0x355c0088d4b0305 0xb7e0088b0111da 0x64028854f0276) (w 0x4ee00882d507c6 0x2e6216ac1e11025 0xbac1deccc9080a 0x25400c813b031e)) (q (w 0x7642db8bde8277 0x894115809d049e 0xbbc26a839900d6 0x2bac49b83af163a) (w 0x276008884d0b8e 0xbae3a886850e81 0xbac13d88570f95 0x441d7809d06ae))) (q (q (w 0x16d40bb859a813b 0x274246416182c2 0x2641f782c10576 0x14409d80950032) (w 0x3f46ae8cd2813b 0x17c1f38a6f0712 0xfbc0f382bb164e 0x79e02881970132)) (q (w 0xbae192832f1a99 0x25409d81e70139 0x358204ec54d012b 0x2d43aa875b0a96) (w 0x5ca09dc09d012a 0x1d2a0b9c0111a46 0x1d2a192c7e901e6 0xdc210bc7e9042e)))) (q (q (q (w 0xf8c0b9821705c2 0x152c2488011023e 0xb0404a813b02f6 0x8d404c83ef0576) (w 0x27120b9c09d00a2 0x345444342178082 0xaec246813b164e 0x25404c83ef0582)) (q (w 0x2560b98051013a 0x3cc22e82d511c5 0x102439187b70f66 0x33245cc809b0a9e) (w 0x1d643d880510032 0x2543dd873f016a 0xe24047409b8022 0x27604c83a106ce))) (q (q (w 0x3cc04e81610dd1 0x5ec2488723023e 0x2641f782c10576 0x26c0cb82350f66) (w 0x1d64028801903c2 0x2543dd873f016a 0x2662a680518022 0x26e170854b0f6d)) (q (w 0x2543c28099067d 0x1ec41de405180a2 0x1eb404d81e68133 0x14400c80990f0a) (w 0x6604a80b50eb2 0x1d5462180518a92 0x444aa4095816a 0x6204dc0410133))))) (q (q (q (q (w 0x9ec166409d8a8e 0x27402880b5941e 0x1cec45a8740813b 0x14400c809d0277) (w 0x2f600880bc813b 0xfb429f82a7125d 0x5ce00885f682c3 0x27600c85450139)) (q (w 0x14ec56b8deb0851 0x5ee04e8019012a 0x65e1c4805f07cd 0x357466181fb01d1) (w 0x100c1f8826b032e 0x3564175818f00a2 0x27404a817b0032 0x1c946af8c1080a3))) (q (q (w 0x33bc0358081023e 0xfac1258161174a 0x5ec04a854700a2 0x15140088019013a) (w 0x28b43ca40198032 0x256008883e80a3 0x75c0ec81771341 0x2aa04ec1051412)) (q (w 0x4405740ab8022 0x5860088342815f 0xe62056c0110159 0x441cb417b8022) (w 0x79e0088346832f 0xd1211ac0110691 0x441ce42c18022 0xb4600882d0859b)))) (q (q (q (w 0x259a175c0111185 0x444a3432f8022 0xd0e008889c867f 0x2b121a2c0111099) (w 0x442a143478022 0xd9e00888e28693 0x21121b8c01115d5 0x4458043978022)) (q (w 0x86e008821a8733 0x2c2181c0110605 0x441f140b18022 0x9de0088276873b) (w 0x2bb21d0c0111431 0x440d943bd8022 0xf160088b968367 0x21c20d6c0110359))) (q (q (w 0x445d143c98022 0xf960088af487c7 0x207a1f3c0111a19 0x4442443e98022) (w 0xcde008833687db 0x16e21f7c0110ca5 0x441cd43f18022 0x100e00885728737)) (q (w 0xe4a202c0111b0d 0x4427943938022 0x10260088d5e880f 0x2d62206c0111ba9) (w 0x4460344138022 0x105e0088dd8882b 0x2af2211c0111189 0x4456e444f8022))))))) (q (q (q (q (q (q (w 0x4600885fc88eb 0x79a243c31b072d 0xb0c36f44ab8bf2 0x233416842c39a5e) (w 0x12f60068cf4895f 0x2ba266cd0105b2 0x13be2fd84eb8b06 0x2802279c2730469)) (q (w 0x77c04d45058006 0xd961b285de8a4b 0x21aa29bc5491001 0x76404c453f80be) (w 0x173c46481e28a87 0x159603680ac8abf 0x2ba2b7c08519d9 0xbc4d2457394be))) (q (q (w 0x434612402f862e 0x57c0ae80270026 0x160c2d280af015a 0x152c3ff458f833e) (w 0x4a44e488068b2b 0x12e408884668b37 0x9542c7825288cf 0x1694679458f8ba2)) (q (w 0x19d45b745a18ba2 0x8cc1a483450ba2 0x16c648c83708b5f 0x15242d9c547143d) (w 0x13be27782c08b6b 0x2a7a10dc1290435 0x16940ae45b98516 0x31606289708b77)))) (q (q (q (w 0x11622dfc3b5032d 0x138c52c45d3820a 0x2eac62c81d48bab 0xbdc0b945db80b6) (w 0x17ae17b82cc8bcf 0x1fd22fac9070469 0x2aa416645f7883e 0xa9e15d82a68bfb)) (q (w 0xaee057893d05a1 0x17f603e85fd1145 0x1b220bdc2f702f5 0xd9a300c75b0cca) (w 0x76422746058cb2 0x18764b583988c0f 0x18961b080430581 0xd22314c5f90469))) (q (q (w 0x15ac05646358b1e 0x2b6c1b84639872e 0xb3414c8d3e8c7b 0x237c49b83bb0772) (w 0xf1214cc29506e2 0x12121dcc435085e 0xa621ddc0d301ae 0xbdc32883b904b2)) (q (w 0xa541b88a170776 0xee630d83488533 0x78a1ddca5d0731 0x18ec1cc461b876a) (w 0x192e16180988c8f 0x33ea2aec19b0ab9 0x37c5244651820e 0x161e0bb85868ca7))))) (q (q (q (q (w 0xb321ddc2950775 0x1cec3a482f7052a 0x16c429c46558e7e 0x12ae25583968a73) (w 0xf9229cc2330a71 0xa2c5e543e589c6 0x22222d8c2d705b2 0x2a437a46578c0e)) (q (w 0x195e32b80590076 0x1ba232dc6470909 0x100620081e71a4a 0x1bda334c1e10ed1) (w 0x1d9233dc74d169e 0x1d0233fc7b700fa 0x37441cc4681817a 0x1a2e13d87408d07))) (q (q (w 0x96c12f847d0ef1 0x1c7e6a983488d2f 0x8bc391c3910159 0xfa42c181db03ba) (w 0x19ea392c349089e 0x44c441472b8046 0x22ba397c13902d2 0x27fa399c1e112fe)) (q (w 0x210c0554735808a 0x7dc0c481d08e7b 0x10f421d85408f47 0x17d602585f48fb3) (w 0x59c3eec16f01d1 0x1f0a403c189071a 0x37243c3480f92ba 0x288437a48138dd6)))) (q (q (q (w 0xd3460782c0902f 0x12ea40cc367120a 0x3724035881905b2 0x152c05c88170162) (w 0x14c0e58d010076 0x207e02c800b00be 0x340401d82d91025 0x207c02c800b0396)) (q (w 0x8ec0f689c69027 0xfa422780b1047e 0x1bac35287ad1592 0x207e3df87730e12) (w 0x152c40f80a9102d 0x72c680803b0a0e 0x164409800b00a6 0x36dc3e341cb8a9a))) (q (q (w 0x205e11583e89027 0x1baa40fcca104a5 0x152c4f84825992e 0xdc2416c54d1057) (w 0x1bdc378895b1a06 0x210e09c848e907f 0xcda422c0430151 0x2b436f4337876a)) (q (w 0x4544ce80e8908f 0x212e02281e69093 0xd9a426ca1302e9 0x72c0ea4853920a) (w 0x1b0c1238cc48397 0x75c1f88cd30212 0x2eac02981d903ee 0x1e5c0c781c10cd6)))))) (q (q (q (q (q (w 0x1e1c3c1835d0a8e 0x215e2a587950a9e 0x21453a848b08e9 0x1b9421483930f0a) (w 0xec005805908ae 0x2eac07e811d14de 0xbbc63187848727 0x26746a6806b010a)) (q (w 0x7041c982070362 0x7c41f886c31756 0x1e0c1ae88570d3e 0x151c3cb854f0f0e) (w 0x30b21c9c54b0f2a 0x290c60e830b06ae 0x63c02f81d7001a 0x151c3cb854f0f0e))) (q (q (w 0x2c53743938726 0x20be4178475801a 0x63c4178a3903ad 0x36521c9c393105f) (w 0x7cc3ca4857800a 0x348445281fd0f1a 0x29d45d2899d0296 0x171c2bc8aa500d6)) (q (w 0x1a7c3c186e504aa 0x29bc029805f00b2 0x2eac0ec8475031e 0x206c56b41f38f22) (w 0x6c661581b1023e 0x34ec115841d1019 0x6c46908d59198a 0x1e340ec879508ba)))) (q (q (q (w 0x34f412386c28363 0x30743cb84bb07e2 0x7fc2a287871a42 0x6c42a681f90a46) (w 0x1e445d581d908ea 0x40c1ce80fd01d6 0xe4c41781f30212 0x144c08f8ca881fb)) (q (w 0x14f43ca8cef08ba 0x136469d84e10a36 0xe743c680fd0852 0x7cc07581030212) (w 0x2eac0ec882f0f22 0xe6207ec393031e 0x334c49241b190ce 0x29d40a5884903e7))) (q (q (w 0x2e940d78115031e 0x4560c781d103ae 0x52e010828514b5 0x73a0d7c35d03c5) (w 0xc1448a41cb8396 0x7cc07441cf84ca 0xe4e5d081e283e7 0x135a28dc24b16a9)) (q (w 0x4dc4ed44f789ee 0xe1e13183868a47 0xba0e7c26d039d 0xcc4200402f84ba) (w 0x100612e8d7a8663 0x5a22cdc1450b35 0x99c1c341698272 0x20361bd8ce8870f))))) (q (q (q (q (w 0x354240dc2730be9 0x134622482f8042 0x216e04189889093 0x916124824519a5) (w 0x1d2a124c2871309 0x78436f486b8a8e 0x13ce02584f290db 0x1f02437c5490e81)) (q (w 0x47c20448718a92 0x208e41180aa8813 0x20e2439c3fd1271 0x1cc3644237846e) (w 0x20e65db834c80e7 0x21d635180410e7d 0x21de34d81f10ed1 0x1d5243cc041015d))) (q (q (w 0x221e372878500fa 0x2b1a447c67f05c2 0xcec1dd489d8226 0x228e3d687870f8a) (w 0x1f1c3e5881d0d19 0x21b643686f88d1b 0x1fea334c6690e6d 0x1a7a452c74b03c2)) (q (w 0x1f3243cc73b10f2 0x36145be48a79392 0x1e343c8869f0f2a 0x22de1da8796916b) (w 0x251435f82410ed5 0x22f613d88029177 0x1f7245bc8b70f09 0x9cc0b047dd82e2)))) (q (q (q (w 0xeac4ee83ac917f 0x8c4dd813e9187 0x8c6528c2f010e 0x232e0068882918b) (w 0x31c43a3804b0de1 0x3444160816111d6 0x356c0f148cd82c2 0x1a4c0f886f891a3)) (q (w 0x744661805d11ab 0x8bc4eb48d783b2 0x33a405c41218242 0xf32470c35706ba) (w 0x153c37a48e38572 0x1d244fb87f491ef 0x121e2438c9091f3 0xa54257c4af0731))) (q (q (w 0xfac36688e49203 0x23966aa873e87d7 0xbdc2f38b050c79 0x31c5288d009207) (w 0x241e02c80bb0182 0x249637c83610d25 0xd3465383b718d5 0x24be0f886909253)) (q (w 0xac615882b708f9 0x436088810d0891 0xd42382c7051959 0x250a1b7c30706de) (w 0x9fe213827f1932 0x24ce3b1841f0ec1 0x273249ecc730e91 0x16e413749418046))))))))) (q (q (q (q (q (q (q (q (w 0x130c5af45b99726 0x251658a83489287 0xbd466080131349 0x107c64882b105fa) (w 0xc6c1cc863b11be 0xdfc20d4947872e 0x114428f88589293 0x2fcc64c826e9297)) (q (w 0x254603e82cc929b 0x1814267495385ee 0x256e24c87ee92ab 0x25763be858f0ded) (w 0x1e7232ec8210cb9 0x10bc3d787db198e 0xd740b0479d886a 0x1ef419f86c692cb))) (q (q (w 0x13324b4c5eb12cf 0x375c3f944cd8c0e 0x1fae3f587ff1002 0x33524b8c0031335) (w 0x10e40ea81d7023a 0x33540fb81cc92eb 0x55c246497f8292 0xbb4409401b8036)) (q (w 0x12360be87cc82af 0x205425049818eb6 0x17c52648159166 0x26260c78520930b) (w 0x59a4c5c0571b59 0x2656081813302de 0x15344cbc2ed0d91 0x1b224cdc54b0da6)))) (q (q (q (w 0xb64361499d9892 0x269613d86d69343 0x265a4d7c0571411 0x143414949978a92) (w 0x22ea286c3b9069a 0x1af24d8c22b044e 0x2c7405c49a5934a 0x26ee25f8452936f)) (q (w 0x26fe08383fd02d6 0x151c0e088d310c5 0x1b5c2a786c906ba 0x328c36849c39336) (w 0x36d44e3c95f0742 0x40c0bb818b073a 0x14c0ea866b0cc6 0x140c0ec892f11a6))) (q (q (w 0x1b644e186bf1176 0x153c364835d0a8e 0xe72331c99b0dae 0x7546da8103138e) (w 0x76449780530cd6 0x22ec36c899b0dae 0x6424e1c6bf0a8e 0xb040d78013004e)) (q (w 0x242446482150426 0xd742e385cf10ba 0x234c0c589c28323 0x1afc45d81911166) (w 0x1b6436086b90d96 0x1b5c2a786c90a8e 0xbbc26c81771336 0x64633184e109ae))))) (q (q (q (q (w 0x3ac222827115fd 0x209c45781611aca 0x171c2e588fd1212 0x1b5c2a786c906ba) (w 0x1af446982551336 0x5dc17781910382 0x198c27084d909ae 0x2c720c8c5471336)) (q (w 0x7044d242139b2e 0x14342a3899b1176 0x84c18586c712de 0x151c36c81910172) (w 0x266c36b854f0d92 0x10940d884488323 0x257c0a0855b0b16 0x5dc0c5839d1b6a))) (q (q (w 0x744075810308ba 0x19ac0ea86bf0d9e 0x234c5d58d4900a6 0x76449781eb03de) (w 0x266c36b86b90d96 0x10960c886d30986 0x1162222c1911339 0x135e5ae82890012)) (q (w 0x12e2331c00911e9 0x116c08585130b26 0x1b0435c8453195a 0x209c369899b0dae) (w 0x164e2e6896b0b96 0x3ac08485670d79 0x1a4462686b70b26 0xd5c26b86c506c2)))) (q (q (q (w 0x1b640c8899b0dae 0x23f433183fd0a92 0x28c422844d78b8e 0x159e4cd86d7001a) (w 0x135c2b38a3108a5 0x266c36b85cb104e 0x109621283b889af 0x2eac42b872103e9)) (q (w 0x22ea0fac1030382 0x266c36681f5132e 0x7d621281910da6 0x159e1fe81070c1d) (w 0x164e24c861d1915 0x266c36b88830da2 0x1b1423486b68b9b 0x1364047801d02ee))) (q (q (w 0x3ac27083570b9a 0x233c16a846b0a2e 0x1b3c22e8367104e 0x152436c88bb0ace) (w 0x7d435e88d3088a 0x644369899b0dae 0xb541b3408f884a 0x22ec0e086bd01e6)) (q (w 0x1174047839d084a 0x266c36b81910da6 0x23c2a4899c811f 0x1c140ea408f8322) (w 0x47465641f58212 0x2ce4309411d88a6 0x47408081c90402 0x25840da84d88393)))))) (q (q (q (q (q (w 0x270434880670072 0x9945ae845b0d8a 0x3443e885908a2 0x1af436b86cd01d6) (w 0x1b3c33181f50392 0xe64cd8191011e 0x359436484d704a9 0xa2422d86c510c2)) (q (w 0x234c01c845908a6 0x1b3c33181f50d7a 0x6444cd86d7011e 0x23e17089a08073) (w 0x266c0ec81d511a5 0x218c18e85328323 0x93c55685df09da 0x6d61a286750b8e))) (q (q (w 0x7644978d4911a5 0x6d20e4c99b0dae 0x1b0435c86cb0562 0xe6431d899b0dae) (w 0x19240e488b90932 0x11dc24c8429068a 0xe420e899b0dae 0x266c64586d6836b)) (q (w 0x724296824e8393 0x171c4cd86d708d6 0x7261a286670c92 0x24bc46980530321) (w 0x18dc22480eb0392 0x109c367845d06ce 0x266c36b81b50da2 0x1b620dac039083a)))) (q (q (q (w 0xee20dac1b5132e 0x1ac36e41c99176 0x1afc45d834d1536 0x5dc26a818f1bda) (w 0x151c01c899b0dae 0x6d4369854f0d92 0x80630381d083eb 0x26435b41f583ea)) (q (w 0xec0298059125e 0x7d64cd86d703ea 0x122c08f84830da1 0x25cc1d382230522) (w 0xebc4b785310456 0x145404a85030cce 0x1b2401c841d0dae 0x234c2a386d90a9e))) (q (q (w 0x6d4369899b03ea 0x26da1d3c4db09c2 0x22ea212c35706ba 0x13842128503074e) (w 0x1b242a386d709b6 0x266c0fa88d30a9e 0x722222c1b50da6 0x266c0fa88d30a8e)) (q (w 0x23aa224c1b50da6 0x1a1a228c8210bf6 0x120e36486c712de 0xc2c35b84510d89) (w 0x151c2a78483010e 0x266c0fa88d30d7a 0xbbc03581b50da6 0x1b1c4b781728907))))) (q (q (q (q (w 0x120c1ae80b90616 0x1ac22282ef0892 0x151c2a786c90dae 0x11164cd81b50da6) (w 0x151c1dc89ab0391 0x1b4c4cd81f511a6 0xe4a0e4c445036a 0x7d446985470dba)) (q (w 0xe40e484d51bda 0x6d4369854f0d92 0x22ca222c99b0dae 0x21c35f88bb133e) (w 0x242c35b839312de 0x151c36c844500d6 0x5dc0fa88d30d7a 0xe40e484d51bda))) (q (q (w 0x6d4369854f0d92 0x329a222c99b0dae 0x1b4c2a786c9149a 0x135422280b9036a) (w 0xe4a01cc0390392 0x5dc0e188fd12fa 0x1b642a786c90dae 0x7d446986bd0a8e)) (q (w 0xec0da86d31336 0x174429741c98072 0xe9a1c9c5fb1212 0x8ac45d82250906) (w 0x7240da86d30a8e 0xc2c16086c4874f 0x1b642a7896f0726 0xbbc01c803b0a8e)))) (q (q (q (w 0xe9c28184e109b6 0x266c0fa88d30dae 0x78c0e481b50da6 0xe9c12885cf1192) (w 0x7d4469854f0d92 0x7260da86d31336 0xd7462980550171 0x153c36480390392)) (q (w 0x266c36b81b50da6 0x340c8844e8073 0x314c05c805506a6 0xd5c4cd86d706ba) (w 0x7262a78c78836b 0x7d64cd88d31041 0x7d426681c90d85 0x6d60da86c90692))) (q (q (w 0x7ac0f7850f1b05 0x40c2aa80c08393 0x94602c81f5803a 0xe4e36182e30d91) (w 0x1644cd8bc7120e 0x1b3c5b586c2874f 0x176c6e086c5099a 0xe9c04386c70c0e)) (q (w 0x1b543d1866b1b6a 0xe9e02c81b50072 0x1b642a4854707a5 0x1b544cd86d70686) (w 0x1b0a1e9c1b50072 0xe9c49783d3099a 0x2ff21d3c99b0dae 0xf4e1d380590072))))))) (q (q (q (q (q (q (w 0x111622781d91a01 0x120e02c84498182 0x1b4462689ef0725 0x23410d8005097a) (w 0x24bc0c881d102ee 0x1644cd86d703b2 0x1aec241806b0d7e 0x269422783a707a6)) (q (w 0x14c5fe41919336 0x24bc44588d28727 0x266c36b844f03b2 0x15ac0908722874f) (w 0x1b2c35f83970692 0x64435b86c10d72 0x7bc0f581d90d76 0x4864cd88d30dae))) (q (q (w 0x1b4c2a388d10db1 0x1b041cb88c9011e 0x5042b184bd036a 0x1b3449780531a8e) (w 0x234c0ec83a70242 0x7ac35c86cb03de 0x367a047c99b0dae 0x199c36485490a9e)) (q (w 0x234c6a48345011e 0x1b5c01c81d9125e 0xe622781b51336 0x113c0ec8d0111a5) (w 0x2c7201cc99b0072 0x24e2047c36d060e 0x7d45c541218046 0x5220a0c5d30016)))) (q (q (q (w 0x2d240eb889d034e 0x69e2a688768323 0x1c3a0c8c1630321 0x6d606980d71982) (w 0xdb63e284870f0d 0x13c21d3c1db1165 0x2dc23f83a1098a 0xd242b683990c76)) (q (w 0xad411983950642 0xad455b84990a72 0xd242e888b303ba 0x14e411983950642) (w 0x1f7c3bf87150932 0x17441d387690fea 0xe4205bc7690692 0x34146714391973a))) (q (q (w 0x13d437b43a18272 0x41c3c9816d003a 0x1ac21581390ca2 0x33aa1d3c139044e) (w 0x35d41a643d387c2 0x113a23fc2dd06ca 0x7c42ca448383da 0xbb43fc86b1089e)) (q (w 0x12f62a787c8890f 0x7c4262c54d0ffd 0x113c24387c90d62 0x25740408cb0890f) (w 0x9043b386d50192 0xfa42a488011392 0x1c4c3ff81e10e9a 0xd2424387310fb6))))) (q (q (q (q (w 0x153422783450b8e 0x2c401582cc89af 0x13d61cb831b00ee 0x1f6c3be87130c69) (w 0x13405d450f8e62 0x1d9c36a80810186 0x1bdc24382330482 0x16ca243c3e90a1e)) (q (w 0x121e243880109ae 0x70a26bc2b70945 0x2c5402080b1041a 0xec054450f8692) (w 0x220a299c6f70a5f 0x1d32001c0090006 0x13400786b1035a 0x3e299800b090e))) (q (q (w 0x1592299c1f11165 0x212a11cc23911ba 0x15244f8453986c2 0x7fe0ff81d08aab) (w 0x2ab42b2c1e10771 0x1fcc1d383a08b2b 0x1fe417381a30932 0x19d424387db0efa)) (q (w 0x27243b383e90456 0x10441a285c71002 0x1d32208c5070a96 0xd7413d87a71b5a) (w 0x7641ab84110ffe 0x1fca208c00f089e 0xa445f882271ad2 0xebc2988ceb010a)))) (q (q (q (w 0x1044342834d0f72 0x9044e486d50ece 0xd142e384871002 0xfa411583990c76) (w 0x9ec444874c8823 0x76424385450ffe 0x10460078411089e 0xb6a298c72b090d)) (q (w 0x16ce15282850042 0x7c43a689af0d61 0x17360ec848703c2 0x115a25ec4110979) (w 0x2002089c11b0226 0x176e3b3811b82fa 0x15343ff85cd04a9 0x171c3d384110f92))) (q (q (w 0x16d42ed45cd868a 0x14c62988cce8bb7 0x14c40b4872f1099 0x1ffc4fb85c70af2) (w 0x10443e4874d0a9a 0x176c24387f90b9a 0x4146a08a088a63 0xe8409c800f0a62)) (q (w 0xe9c24385db0b6a 0x121c2ed85b50742 0xe9e20887c90a9e 0x22cc262c1e10989) (w 0x1f243a683450b8e 0x7641dc45318822 0x8cc2988d810bb7 0x8344e74531890e)))))) (q (q (q (q (q (w 0x14da307c0b10772 0x14c620887c90a62 0x160c053867b0b99 0x33e44ba45378692) (w 0x160c33d81051182 0x14c43b3800f0692 0x10b42e68487014e 0x41c243400f874e)) (q (w 0x104426287c88a63 0x121c2988bd4898b 0x1d32007c00f0dee 0x113c0ec84c51b82) (w 0xd1419e8800898b 0x153c3fc8cad0a8a 0x3fc3f984110f92 0x230422d8105001e))) (q (q (w 0x14dc24383a7085a 0x46a007c4c50dee 0xe843f5411b8b6a 0x121c2a6811b0ece) (w 0x16d421584110f92 0x12f43fc83450c92 0x62c3ee400f801e 0x84208dcd091b02)) (q (w 0xf8417783ab0522 0x2d9c1e442119bde 0x111a19ec6b30a92 0x2ccc1cc841d10ce) (w 0xcf40078d1d0a52 0x9c41a586ab08ba 0xd5c1508baf10f6 0x1acc1b586a91496)))) (q (q (q (w 0x1ab2150c69f06e6 0x346c1b986b30b26 0xcf62a486b50d56 0x216420e8abb1a39) (w 0xe6431d854f0d5e 0xa4414186ad06e6 0xcf634f833d10f6 0xcf42a782a10d5d)) (q (w 0xd22150cd1b05ca 0x138c1ca433d88be 0xd4c1428c748697 0x16c150854f0d5e) (w 0xdae1f786aa8543 0x7641ce805f1111 0x1a7434a844f0c6a 0x1acc13d86990d4e))) (q (q (w 0xa8615086930a9a 0x24821d3cbf7001d 0x3a208c3b10766 0x2534674445f982a) (w 0x1abc022874a890f 0x13165158740897b 0xbdc35183610f75 0xc921b0c1e7046a)) (q (w 0x104150453185da 0x14de58480c08543 0x2e2258c4b10981 0xf541d44593969e) (w 0x137e26f800e8b6b 0x96412e85f50dc5 0xa861508d288b9b 0x89a2fac06b0c71))))) (q (q (q (q (w 0x187609c8613902e 0xb8c3fd854f0f95 0x2a233dc79505ca 0x8433d46878096) (w 0x1a466f681e28cf7 0x27a2358c86d089d 0xd1454d81730cea 0x1ade65d87f08d67)) (q (w 0xbdc35cc4e30789 0x1f411982148d77 0x1b2e1218cd28d8b 0x14065978501121d) (w 0x3a367c03b139d 0xc2c00746d1926a 0x65626181948617 0x3a0c5c18b001d))) (q (q (w 0x13fc007418d831a 0x136626c800e89ff 0x3a26dc4db001d 0x109c00744dd89ba) (w 0x10b6261842c884f 0x3a268c4d1001d 0x130c0c944d589aa 0xc4626183108327)) (q (w 0x3a27ec4fd001d 0xc240074307860e 0xc3e261830e8613 0x10aa0c7c18f001d) (w 0x2a9c007442b8986 0x1b7654c800e8dab 0x3a37bcb33001d 0x2cbc007470594de)))) (q (q (q (w 0x1c4e41b800e8e1f 0x3a317c62f001d 0x2cc4007468f8d1e 0x1c8e402800e8e43) (w 0x2d8a395cbab001d 0x19cc00747318986 0x1d365f4800e8ce7 0x2be233bc677001d)) (q (w 0x309c00747678986 0x1e4e2618b888efb 0x3a3d1cae9001d 0x130c44244fb89f6) (w 0x1ee62618c688f4f 0x3a3e4cb2d001d 0x33a400747db95f6 0x1fce673800e8fd7))) (q (q (w 0x3a3fcc4c31999 0x33bc00747ff95ae 0x20165bd800e9003 0x3a41bcd4d001d) (w 0x2834007484b974e 0x2166572800e909b 0x3a42ecd3d001d 0xa3400743f587ea)) (q (w 0x218669c800e851b 0x3a43eca6b001d 0x148400748859a76 0x222e5f2800e8a43) (w 0x3a206c4c30819 0x130c6d348b9921e 0x1cb6396800e91bb 0x11ea282c4c30a09)))))))) (q (q (q (q (q (q (q (w 0x704007447b8986 0x13e626184f88383 0x3a00cc019001d 0xfcc00748eb9b46) (w 0x23d66ac800e87e7 0x3a00bc017001d 0x130c02842d585aa 0x241e2618b7880a3)) (q (w 0x3a487c4c31729 0x302400744f789ee 0x3f607e800e925f 0x3a0f9c1f3001d) (w 0x130c42a4115822a 0x2036406800e90ab 0x3a41fc4c3107d 0x249c007485790ae))) (q (q (w 0x11d623a800e924f 0x230a49acbcd001d 0x238400748c38986 0x9fe13f800e91c3) (w 0x1e7249cc94d001d 0x130c5fe479d8986 0x5062618140929b 0x3a1c9c4c30725)) (q (w 0x84c007436f86de 0x23e047800e8427 0x3a261c989001d 0x46c007495d9b8a) (w 0x121e243800e8237 0x1d92007c501001d 0xbbc0b945019126 0xd341ab8c5106a2)))) (q (q (q (w 0x16c0fa48939146 0x5d44c6889283eb 0x5ac441811f0266 0x152c02d806b02da) (w 0x15142a68c6112de 0x224e62d8087003a 0x257e1a681730f59 0x3460e837b019d)) (q (w 0x2fc630854d1126 0x7ca449c01d00b6 0x10a4099822110fa 0x13620b4c1691502) (w 0x7ce11182450a7a 0xd5c03582ef12bd 0x7402d80bf0832 0x307462d80871486))) (q (q (w 0x54c2a0453d801a 0x63426987d901d2 0x5a40b181f3043e 0x215429e83af12de) (w 0x3e460e8a430832 0x21c6308107001a 0x7402d80bf18b6 0x37943e540f99126)) (q (w 0x10920a9c03904f6 0x32443ca416385de 0xc6c3dd89870fea 0x54c035839704f6) (w 0x54c46383a282a7 0x3e444183450b8e 0x21c63080971126 0x3e60fa801d18b6))))) (q (q (q (q (w 0xaa20a9c41f1981 0x78441441698616 0x7d65ef844e83e7 0x38e1cc841f01c5) (w 0x1eea10fc78d0f1e 0x1cea20cc7ad06ba 0x327a269c7490776 0xebc1a6453d88ba)) (q (w 0x224e0bf89ce8fb3 0x196a463c5b91541 0x98c6ce495f823e 0x158c11e83e892e7) (w 0x1d3c22781ef03d6 0x1bfc3a183c10a8a 0xd5c1a686bd0e72 0xcfc35e423d90de))) (q (q (w 0x8f611e83c18ea2 0x154c03a812d0841 0x127c557412d8b16 0x14d4096862b0ab6) (w 0x8fc1a5412d8466 0x17642c48421155e 0x4b406a85a90bae 0xd044de83c50882)) (q (w 0x19d439c86ff0e86 0xd242b683670cb2 0xd1433385110222 0xd5c1a181eb09c6) (w 0x8cc1ca412d8092 0x324c3a4874b0e6e 0x58439882ef0a9e 0xf9a198c0b90662)))) (q (q (q (w 0xbcc2ef83cd155a 0xcc40968a3f0582 0xbe405c8b99055e 0x1bfc3a1837506fe) (w 0x8f404887450e72 0xe5c2fc86df081e 0xd1433385110222 0x4461ab834309c6)) (q (w 0x138c4b688e30a69 0xd0c0888bde825b 0x2a2088c3570a0e 0x1d3c1b983811a5e) (w 0x4465f586df0222 0x44217cc853147d 0x6ac1124111812e 0x8f404280a1006e))) (q (q (w 0x2f7c1a140a18646 0x2062198c3570e9e 0xdda1a0c0b91a5e 0xdc04f8331057e) (w 0x28412582430ea2 0x1d146758c930646 0xd043ec823d010a 0x214088874106ae)) (q (w 0x205c051409f847a 0xde41ef83db057e 0x8f404287451076 0xc8c187409f813e) (w 0xd5c1a683af1926 0x27c11e81110e82 0x28603d80ac813f 0x1241a684110aa6)))))) (q (q (q (q (q (w 0x1261cb856b05f2 0x1ce437f87430172 0x1b7c088874106ae 0xd5c54840a38e7e) (w 0x27c39f81110e82 0x151c3a8409f8dbe 0xbe60bb84da857f 0xb0a155c2ab1555)) (q (w 0x1d22191c03b1b56 0x1cdc24b84991086 0x18d40be83470e32 0x1b7c39c86ff0e86) (w 0x1d3c3a5809708ba 0x1d443a3842b0a9a 0x1cda1a0c54f0a92 0x153c0c143799206))) (q (q (w 0x1cfc115837886ff 0xebc1eb83e70b5e 0x2a419180c91292 0x1b7c39c86ff0e86) (w 0x44441880b9012e 0x1d3c2a7874b0682 0x15342a48751064e 0x2f7c2ea432386fe)) (q (w 0x2e6420d80c90d32 0x1d3c1a286670646 0x2e42a4854d0ea2 0x4443a2837f1062) (w 0x1d440be87368647 0x92439d43418a92 0x12641a343799586 0x33ea1bfc7510e92)))) (q (q (q (w 0x10741b386370432 0xdfc38c81390742 0x1bfc3a1845d0c6a 0x1c6210cc74b0e72) (w 0x8643a383790c6a 0x1bfc3a18ac30e76 0x1d3c04b86df0e72 0xd042a4854f0a9a)) (q (w 0xd061f585408433 0x2782039c0730f59 0x13843f9428b8516 0x1d1c5498841083a) (w 0x1d14391801704e2 0xf742a3874b118e 0x1834408874507b2 0xebc0f18611104e))) (q (q (w 0x2f7c04a40178e9e 0xddc525874f0e82 0x1fcc27083571076 0xebc55184290e8a) (w 0x1bda1bcc30b0752 0xb8c3a083d50a9a 0x9bc1bc86770e76 0xc2c36e83a91546)) (q (w 0x1bda1bcc7450852 0x1d3418583730a92 0x1b7c5ef882286ff 0x277c035803b09ee) (w 0xd543be83a900aa 0x1cf420943818616 0x1ac36f83810ea2 0x324c1d489df0d7a))))) (q (q (q (q (w 0xd5c18583550076 0x1df4391837f0e82 0x2a8c1bb87ea8703 0x211a1cac7450616) (w 0x78c30680870af2 0xe5403587eb06ae 0xebc3be830b0dee 0xec05543cd8c5e)) (q (w 0xf7430b8a450b06 0xdfc3a083cd03c6 0x21c36f87eb06ae 0xebc3a2877d0616) (w 0x115400b8378879b 0x1fac521800b06ae 0x1d043a28861051a 0x18bc1ca86f707aa))) (q (q (w 0x1ac1e640178616 0xdfc4324017802e 0x5c1c087eb050a 0x103c47d8388802f) (w 0x171c0a68bea851b 0x1d041b980ab0af2 0xd5401d8055051a 0xa8c39d84290512)) (q (w 0x5c1318269053e 0x1fac1d4806b11d6 0x277c36f8c930d7a 0x25dc559414d8616) (w 0x104c3a8428d884e 0x15e43a5860d0a8e 0xa9439d80af05c2 0x5c01d828d0852)))) (q (q (q (w 0x1af41ab895d11d6 0xc2c4ef86df1926 0x1d140a68a4b0e82 0xa3c39d414d8fd6) (w 0x5341aa8a4d04e2 0x23ac14889df0dbe 0x53618583a900d6 0x151c3a88bdf0679)) (q (w 0xddc41d82e10e96 0x10a439682a30e82 0xd5452682890e76 0x23ac00b830b0e8a) (w 0x5e0a687370fd6 0xec02d80b10dbd 0xc2c1d4806b002e 0x53627082f8802f))) (q (q (w 0x5c3a2886916e5 0x25742d8428d8e76 0x1fac14680170e8a 0xa3604b86de802f) (w 0x1d141bb883b0661 0x14ac1658c92851f 0xa441f6847d1a56 0xebc32c8a171556)) (q (w 0x24f41a6836706e2 0x1d0411e83570e8e 0x1a242dc87490222 0x18c455742cb8e8a) (w 0xefc413862c85f3 0xc9c1a68367056a 0x1d0c21f854b0e9e 0x4443a083570e72))))))) (q (q (w 0x2252165c2cb0e96 0xde65fc83318222 0xbce17983210789 0xe063a8833110d5) (w 0xbec2bb823701a9 0xf1426585110332 0x177419383430b56 0x1d1c49e82f3079e)) (q (w 0x24439c86ff0e86 0xd5c1a682b5047a 0x196441381110e82 0x1d3c1b8891906ce) (w 0x1998e92 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425616602537183590800834570),(1,129205167054999),(7,623996741871657937073822146674),(8,3579082731499056414794),(11,986406528108871734),(12,995415378846400626),(13,9298240006267967209613),(18,1080963976328511545),(23,30226576958603992139784202),(25,940906972121243738287561424925),(26,7969952807728763314326),(28,1277980),(36,2332724721747608004249686741631007),(40,9298276019114752237646),(55,21475860509),(56,1116992773749702686),(57,8265123215508995792923),(58,14351864159359312584731),(63,222849156487367541195838472202),(71,136903627808882),(74,4464634536726975152184),(75,12215115830),(76,3758350358),(77,30790016819225),(78,69822218379288214724108314),(79,65591125616120303815909430),(80,157236269932555),(81,65894464019795666386444342),(84,253974),(85,157232243359766),(86,19193389082),(87,19193389078),(88,2080587798),(89,70730204155700334916419614),(90,1117024664017289271),(91,74962034730071763123576887),(92,1753174),(94,136354475016247),(98,1013412731167154326),(101,67707815720608279634845846),(106,11289668611578937106450),(109,14905419600110310195234),(113,517973337956999210),(119,1040432130981044275),(122,1324087980348211239),(124,118210050777247),(126,102816619053134),(127,1040455771018895529),(134,1612345298024603689),(135,891425031574052344718624047174),(136,1013429225384730678),(137,127006882013353),(138,842273745968218226),(141,72846304054465343981478002),(142,9150666051479267647654),(144,1040449725315539103),(145,2454453842597533747583974833225746),(146,1080992568463442026),(147,1135039055814991951),(149,1135039062526771324),(150,517249969361716922252418954640480748929052),(151,10994520702001000833034),(152,113811735838895),(154,837765749569536142),(157,1139533864852963382),(158,1080987069697179706),(159,1053944579131490446),(160,8523413676186657874035),(164,1026919682966642856),(165,986406529787338927),(166,115456573587507),(167,270246216292581401),(169,109412029908202684592807978),(170,76171182131347188388020378),(171,8855446079355061280857),(176,1540279456911474758),(177,66526963769427),(180,8634062633025789968498),(185,50583642456090),(188,113810192195737),(189,12765664863547799822362),(190,1024059),(193,131955221250102),(194,277331515939561726010775109666),(195,11289920815357093109778),(197,100617462112370),(198,102816485367922),(199,102816619585650),(200,68915524023598193443070102),(201,100067639189619),(202,102266662445171),(203,1558296054712647754),(204,5030617007165241157595098740613174),(208,1711543788650594357),(209,63140865398124028221031242144504447042),(210,96217939026073),(211,1013412180940767289),(212,102816485294234),(214,450585),(215,1585333595798208599),(216,359),(217,517972787932479526),(218,1630431714076123171),(219,7859263338288086687922),(224,9298276030114566692978),(226,11437526317883373985814),(228,7464236255727811469451054901829666),(229,136901547188390),(231,1139531116678127770),(233,13892837530),(241,193520556802136),(242,16712073422),(243,1540279456911376406),(249,66527433523255),(250,16644489368),(255,1121496924475826326),(256,12282380438),(257,4612231007314788188191),(258,3758481446),(264,503678055741790088286143465109240276279323),(265,9298276030116445962354),(267,30239120154649),(268,15100985398),(269,481917599077490714),(271,70730646877534465519370282),(276,131953610137712),(282,1540278906820018198),(284,562982392370028573),(286,119309226704950),(290,1139535512979595432),(292,15503843503),(296,102816619552927),(304,1769969634775760962),(314,179226167328839),(315,103375185313602399407587406),(316,626466576730762747728709083290),(317,991287),(319,1058472920455127154),(320,136355549462640),(325,127008157278374),(326,12214255646),(327,65592158732879715766263862),(329,563013731606028348),(332,37783175096029308653264927),(333,132501754994718),(334,32040223946947669793529866),(336,1013393482733314071),(339,121510666289355),(340,1053962723422486682),(341,128657491878092),(344,199018786078797),(345,1053956124741918895),(349,355825057190371350),(350,129207784546474),(351,132503365976118),(352,1540279456911474710),(353,963870386419859479),(354,100954161428872561898938438),(356,127558852731055),(357,4442385031745392020796827175927855),(358,1558295504352788506),(359,927841586917548129),(360,183623744045126),(361,1441220608355950647),(362,127243907139973097386860582),(367,9150666050928169631791),(373,4026785814),(376,13892698187),(380,122115380277620310331408472),(383,12470404365078758055954),(384,65289927034732198289334346),(385,846853145309220565352855535686),(387,118211795902578),(388,120410819158130),(389,120410953375858),(391,117661972979827),(392,119860996235379),(393,1360216845610401839),(396,4125806661722910743014263376384913609589063714),(397,3514715),(401,1013409982253522998),(402,8855473083357954695207),(403,9150404784419448447030),(404,9150548930945954291766),(405,136354073067610),(406,8855491084563197567006),(407,25841073643542),(408,977381182415970358),(409,981897976048525402),(411,4612122917624860860447),(412,1121523314097250473),(413,9298240005718076661856),(414,8389091384),(415,1024029),(416,76473561164706486102229020),(417,563016481593032760),(418,413),(419,7584186472),(420,432),(421,4612231017211802509372),(422,6510313560),(429,127008761372847),(432,846825948315481241548315213846),(434,123314123386405014953541657),(435,420),(437,1035911480870297624),(438,70730425516595134570651674),(439,968391028141899890),(440,416),(443,1121521666105204940),(444,1121515616441622582),(447,8338941751643963318386),(448,977381183019966518),(449,1117015867454570701),(451,14430052505),(454,1085468127255675049),(455,67707446776716303358689358),(456,53171148235782918548197830368667328537),(457,837770147750158451),(459,428),(460,424),(461,53332421484570),(462,1425454),(464,9298240006267967332527),(465,175938504933528),(467,1058472919313989746),(476,491576),(477,486447589735653418),(478,68725987016733),(480,138550680191030),(481,2454453842597533747583974833225755),(482,63779392733266),(484,544999334170386520),(485,1135020366264647741),(487,307039356319764441765379588124),(489,1139531115805499549),(493,8412701696994047139994),(497,1288059732078313497),(498,563016481593196636),(499,563016481593065532),(500,60),(502,517972787932512298),(503,6912663599),(504,563003285641297949),(505,68915708536074926610923634),(506,986407080079573106),(507,136353267761230),(508,483357),(509,106394770402106484743479383),(510,15503999119),(511,53330340937759),(512,34760307054594133097463818),(513,188022327369750),(514,12987624833859011223644),(515,2515318406800869481699318296150082),(516,94011398545434),(517,1040450275608232111),(518,623996741465770981068261556284),(520,14315123814493904920642),(522,106394770402113085169139809),(523,188030850195478),(524,9150593986729276547159),(528,194620672491619),(529,37783396492990289057349692),(530,115456841883737),(531,129208120270962),(532,15705358563),(533,15436898419),(534,15705333875),(546,1499279),(548,100615985512598),(551,56),(552,3247018815224197603359),(559,1017933926738837618),(562,1621357445551800360),(563,7464223873909382567510261274869794),(564,11437373169657520209951),(565,13872496542763753201720),(567,1117015867252736089),(569,1117020816129196200),(570,109413957820530),(572,1085496717511073962),(573,981902930159517811),(575,123314123386406114666496025),(577,335897),(579,71032915325062643820626034),(582,138553498271803),(585,8670987648569557074094),(586,68725584125983),(592,1288079525166702614),(593,2515288693821595256373964144181282),(594,136354475917432),(597,48384350666774),(599,5302206534),(600,76171219020335035855536300),(601,1135039063399170220),(603,932341340804661275),(605,7896134288640320413774),(606,8855256894083166822423),(609,8338910223695779127410),(610,8264961083723387428887),(614,1695927),(616,134705409581170),(617,70729761325728686972256298),(618,124808731189362),(619,307042076882518938999410982946),(620,134155586650226),(621,134154512908402),(622,1099002567986659442),(623,124258908258418),(627,131955221282874),(628,1058466322848276639),(629,29058392086),(631,396364601467592726),(632,36272091640008665385680948),(633,103366957998188231465033759),(634,50032745373715),(636,8523413677836462268531),(637,1121520564580032626),(638,139104664330354),(639,139104664068210),(640,1080966175620202557),(641,544999332492312632),(642,119861197004915),(646,4612231007314788442172),(647,2250768520160596975641),(653,1139531114798792861),(654,7895918098815776399390),(656,1017933376915914866),(657,1085496717980688557),(658,3691241497),(659,1121523865061097589),(663,1237023),(664,8855473083356948062247),(665,1441220608355950617),(667,968389379277144214),(668,12618117929805699014681),(670,108203325485551235583762470),(671,118761685901495),(673,12415393814),(681,1751936541212688394),(682,16980508878),(683,1769950939722170378),(684,176477455179807),(685,14315123789751604543522),(686,2312442301262406305528384630046738),(687,176478126571608),(688,1842008533760098314),(689,15089887040847405711394),(690,8120664119),(691,1117024664487215279),(692,71032804631086303169601739),(693,3514655),(694,3547451),(695,68916852234211894783967389),(696,3449113),(697,25841342078998),(698,1855551772060540957),(699,2454431560583041301546289728946210),(700,3383583),(704,824246703410585742),(705,3547423),(706,14499591230488700059682),(707,1396214301983711287),(710,3187015),(711,15975330764082246860831),(713,157244524519455),(714,123617277286604794686144546),(715,19949416053143706691321866),(716,3350827),(717,110024055992072573796343851),(719,9150666051479267631279),(720,238056549564463),(722,3547439),(723,3186995),(726,3350835),(729,1058466323385409711),(730,1139534415481421978),(731,972895729361354905),(732,8670996655769617293516),(733,29058523178),(734,131956428636239),(735,12765709902292852555850),(736,21475287065),(737,309519165997517728723721584674),(738,1288077325875011610),(742,86867257614391),(744,3547457),(745,1040455772025577647),(749,1515580),(751,1837523629186318402),(752,396364600662482975),(754,12618009843415447429145),(755,517964540790104090),(756,1044962121573064870),(757,12765664862997775466522),(758,3514703),(760,3187027),(761,122408203798455938494070850),(762,1269791),(763,9150638968851158327395),(764,3514711),(766,409872651033993247),(767,1058472916629209118),(768,11806925115755695177784),(769,13893157023),(770,371),(771,185),(772,128104850071694),(773,13893189791),(775,265743168031678486),(777,12550750362),(778,15772377295),(780,1040451374918820039),(781,1585335794821455960),(782,129205167055002),(784,103915862737067),(785,123707608785053),(786,12618117929806504124441),(787,8707921672962785788108),(788,1932092074401251350),(794,450396249775161375),(795,3449191),(796,253978),(797,3481963),(798,63779392602162),(799,8670987648569691291822),(800,117570471175457090184601610),(801,7707625169460437423101979533148226),(803,363),(805,7896026205551489122335),(806,9298212923639857995875),(807,13872514559911175979064),(808,127007485976746),(809,16107610289),(810,7018293144695921571928420030791706),(811,131953677688944),(812,3449203),(813,58830449360938),(814,3039288),(815,4612167953620597465117),(816,9150404814659709632569),(817,15503999127),(818,175925820325917),(820,1116994974383554617),(821,12282306713),(822,1053945129088696474),(824,127558852821175),(825,614090803705735665615608791154),(827,8080646800015688802418),(828,14430101663),(829,136351187067000),(830,129206173704365),(831,8855419042361449373723),(832,136354475720800),(833,7181131823),(834,68725987041368),(835,5838921759),(836,14698537165),(837,123157517115488),(838,931005871798895180185370263648),(839,124259109585010),(840,12987453666284765192284),(843,199027308986435),(848,111829881547431942942285874),(856,136351656951838),(857,37783175028475312430604314),(859,9150666053128802877545),(860,563016481593114706),(861,4612231017210795745367),(866,11585118278274758623263),(869,8375673092609590755485),(871,83016886444082),(872,1062978720179241074),(874,1017928977057505394),(878,1017933926604423282),(894,8375664079363223412878),(898,842273746773524594),(903,623996741871657937073956601970),(905,1058473471284658290),(909,118208171557006),(911,6107389983),(912,1062978720179503218),(913,986407080079966322),(914,3689646084756601061407),(915,138553498501233),(916,113261912268854),(917,102816686727282),(918,8670996659068286460018),(919,1058448728514699406),(921,66524144877606),(922,47832447205401),(939,13651540942794041221170),(947,623994324019996184869802205299),(958,8338914727845095194738),(969,837770147146154099),(974,1666451723256750181),(977,76171182131349938308202610),(979,837770146072354931),(988,6936818046562150334579),(996,9298276030114096889970),(1004,14831853656),(1005,129208187412594),(1006,1085492866602901679),(1013,120411020517490),(1017,1099002568590942322),(1020,76171477031524700146016371),(1023,1099002566443196530),(1024,846779546565165170),(1026,842274297670320242),(1027,596756014607177867081553363110),(1028,1117005965339533409),(1029,1117024664017289336),(1030,1121516718168154226),(1031,8634112177563386011744),(1033,8855446079355061403737),(1034,4612095878432829988886),(1035,189),(1036,8080367511959618904086),(1037,3800421137437027655711),(1038,9150621011627119288416),(1039,1441290435331063920),(1040,3547192),(1042,9298167939323516395550),(1043,3449209),(1044,66527433523256),(1045,16711942350),(1046,2040014),(1047,113811266068649),(1048,14497276111),(1049,14430101593),(1050,8264979067335235330075),(1051,1098993770350174322),(1052,1135020366264803416),(1053,1026940026482163865),(1054,3383599),(1055,70730646661362233630933022),(1056,13872496542763753201752),(1057,1062978719843836079),(1058,5838725145),(1060,96217939001497),(1061,1121511768487010418),(1062,1017928976990388338),(1063,307044495029306091031446962228),(1064,3088695),(1065,343),(1066,119861331779699),(1067,102816619290738),(1068,8338770595064497520754),(1069,986375740105891990),(1070,8670816494190054449266),(1071,131951999328286),(1072,8412701704137785655410),(1073,66528238829624),(1074,123159128227894),(1075,3481959),(1076,8412728729038447386839),(1078,1116992773749678110),(1080,16980418656),(1081,127008761372879),(1082,8043600154838469697559),(1083,1116994972370288697),(1084,10552465451750861160479),(1085,127008023109834),(1086,1139534963089514610),(1087,3383667),(1088,131957099675745),(1089,1058448728514674830),(1090,9298176929482153582706),(1091,8043708259925788049435),(1092,101167352111254),(1093,1058472919582457970),(1094,131956025860186),(1095,594277112915047844008555700251),(1096,481935191867514911),(1097,517946396499173398),(1099,131953878376506),(1100,131956429242426),(1101,139103254822970),(1102,100617193595030),(1103,108205613165563492789141574),(1104,8486511180284925698087),(1105,623994323983093688972834766890),(1106,1117024661197946937),(1107,1441290434256830523),(1108,166033436925999),(1109,127558852591791),(1110,968374535870169230),(1111,1396182408629731366),(1112,15503843487),(1113,175930249535544),(1114,74962256289203563610775630),(1115,9298140911124588765262),(1116,1099007517198532722),(1117,138550948626493),(1118,138555109113911),(1119,12618036865563303231567),(1120,1044962122311065775),(1121,986405979695562867),(1122,120410416210079),(1124,3514721),(1125,1058455326389821582),(1126,846820507706706249576388157522),(1127,3449143),(1128,123323420671525002857349186),(1129,1116992773615460380),(1130,1116979579207491614),(1131,9150553435097082044446),(1132,127008761307311),(1133,3416379),(1134,896318592710262899),(1135,481935743771099215),(1136,986354846498824281),(1138,8043618185727237677083),(1139,103910358843423),(1140,69521499588903459315114023),(1141,990912328974811250),(1142,3481903),(1143,28521652262),(1144,76171182131347190535766170),(1145,1008892086827352125),(1146,9335110950026084720754),(1147,123705662242846),(1148,1441288235905368170),(1150,3383607),(1151,986391685037965471),(1152,58829979639878),(1154,3449175),(1155,8634062632476034154611),(1156,3383639),(1157,3209985700644520189978),(1158,131953609941046),(1159,6936818044912748806259),(1160,9298276025712023183453),(1161,1040432131183337622),(1162,9335079442422691332250),(1163,9150593984536427307062),(1164,3416445),(1165,2809912),(1166,1117015865104793657),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1170,9150296712869919252510),(1171,15369388146),(1172,981897978934206552),(1173,986391133402873998),(1174,1080987069697146934),(1175,1058473471284396146),(1176,932341340804694166),(1177,8634112156672665083962),(1178,1121520566325100658),(1179,3416411),(1180,8671010171516301705330),(1181,13893181582),(1182,8634112154473641828406),(1183,1085494517078286505),(1184,113811198918815),(1185,842273197286178931),(1186,311),(1187,2332742054721878788405404268773410),(1188,1013430875927609497),(1189,1080990919330308294),(1190,837770147750133875),(1191,13208413754460270542886),(1192,12765556771658043711519),(1193,104576326557677776622018591),(1194,63228495937586),(1195,32989308600346),(1196,8633787858466026315806),(1197,9298194903193631940710),(1198,120410952818802),(1199,94015425626186),(1200,116560246309013),(1201,8265118744350733107257),(1202,12618117935304398225478),(1203,138553096110170),(1204,856730677555601912775192428570),(1205,3481969),(1207,1135030266030686301),(1208,1695895),(1209,1117015867454496920),(1210,8597025012095827361942),(1212,15089733922307694649371),(1213,56628607377455),(1215,37886791143605540932545076570524688534),(1216,138553499009120),(1217,14430101646),(1218,118211594543287),(1219,14430101679),(1221,972895729361543321),(1223,238050106335263),(1224,563013731270230072),(1225,127008023109791),(1226,1085470326815842477),(1228,1080990368231374945),(1233,8855274911783164182555),(1235,563008781253206042),(1236,9298275992726473170974),(1238,3416435),(1240,1135000575055970365),(1241,1117021357562339383),(1242,12684976175),(1244,828762947891413043),(1245,1085494518957351078),(1246,13651153631026661179442),(1247,132506655146159),(1250,30239120105494),(1252,21475860539),(1253,175930250043445),(1255,30790016974870),(1256,136349642858551),(1267,13208332681418425950255),(1269,113810192195734),(1272,16107962574),(1273,1008893185533534238),(1275,21475827767),(1278,1139543212648317098),(1279,30239925411862),(1282,118211392954527),(1284,1040432681274695830),(1285,13651108582383788974135),(1287,131956429406286),(1290,96218677321870),(1291,3416427),(1293,1080987069696950302),(1297,1080977170870575134),(1299,138554572243041),(1300,21475287081),(1303,1058466323049865370),(1307,113810661957786),(1312,1058469622188753101),(1313,14430126247),(1314,8412710711340798935190),(1315,118761685573782),(1318,118211594543254),(1320,136351858401432),(1323,1026944424931451080),(1328,986391134678106271),(1343,96218006151321),(1344,11812593834),(1345,113262180704314),(1346,927843785403801658),(1347,118209782366383),(1349,131955221053470),(1351,810742502202261534),(1353,13208413754460270772294),(1357,32989308665882),(1359,129207314800838),(1365,1695946),(1366,15089999657227509891106),(1368,563003285842837578),(1372,14020088509750865256508),(1373,13356005721448725102666),(1375,14942272563556993196059),(1376,157235464626202),(1381,1040449725517127830),(1382,1058470170803519662),(1384,13825916982),(1391,12349530290),(1393,102815746965565),(1400,1765472633627656232),(1406,15571149026),(1411,127008761307319),(1413,20268277807),(1417,14942425704640249831490),(1418,3547447),(1421,1013428126947156118),(1422,14497276114),(1425,927827293534691389),(1426,614085967264501865862003212471),(1428,1058466873409683661),(1435,972895730301067417),(1437,130305953980587),(1438,127558852665510),(1440,1085496717980950733),(1441,127008023134391),(1446,127008761258150),(1447,157236001693727),(1451,1135043461982617789),(1454,127008090284182),(1461,4243215057748501389391),(1466,118761684885527),(1467,120960977158219),(1475,4612231017210124402744),(1478,14430126223),(1480,127008090284215),(1487,87971601760283),(1488,2891832),(1492,13651153631026661310546),(1494,1360214646318710831),(1496,1044962122311327951),(1497,76473708738656327737770163),(1498,1040451924875927757),(1500,1040455773166624934),(1501,1657393389933256808),(1502,11437499272096421175334),(1504,13208413748962376736809),(1507,113810125045910),(1512,8634116677871190270156),(1513,828762948696793241),(1516,13355924648406880313355),(1517,131956429209654),(1518,10552672617331841228831),(1519,136351656902713),(1523,1139531114798727325),(1526,14020088512500852293691),(1530,109413152407694),(1535,8670987648019868508330),(1536,8670987648019868377263),(1537,544997684231733304),(1538,118761685434511),(1541,1612398074918617126),(1542,139098825031710),(1543,120406858768467),(1544,131956429013022),(1547,355810211635912726),(1549,127008023134415),(1550,118761685827751),(1551,571996609764109550677930729494),(1552,132506184548448),(1557,102816753819818),(1560,8375664084311025746090),(1561,128107534688406),(1562,127008760971335),(1563,123159128260666),(1564,16108003425),(1565,138552290541665),(1568,1139539913509134509),(1571,842269349196808334),(1573,128656685744225),(1574,1013397337601654926),(1576,1080983771161567322),(1578,9150566928848098377817),(1582,138553499172988),(1583,127008761258153),(1587,118210855952538),(1589,119860592648282),(1590,15369650290),(1591,136355548954721),(1595,91819959640206),(1604,11812593815),(1605,1657391190910009447),(1606,1117024657037074511),(1608,12765628834750780792858),(1609,990912328639144093),(1611,9298140884736309698590),(1613,131951999180830),(1614,132501755133982),(1618,129207314800782),(1622,9150666051479267508390),(1625,8707921672960638042284),(1626,13892968599),(1628,74962256293718160435437736),(1630,74961665921321318558793817),(1631,123314123386405015691821122),(1632,13355924648408021327914),(1633,968375087236792473),(1641,124806650757288),(1642,8412557571359201657000),(1646,247606446115881703097323814922),(1647,1135020362305085499),(1648,500184299868763656465291255862),(1650,13892968618),(1656,206716307021912),(1661,113811198918822),(1664,12349530255),(1667,120410617364555),(1668,1040432681274720431),(1671,118209849516198),(1681,8486430115490425069607),(1682,8043744286519219970071),(1683,8265123242997524987979),(1688,9150666047630171045977),(1689,1035926881885814886),(1691,9150620988537844391975),(1698,175925887426585),(1703,309515236545922655807124865058),(1704,96768768680078),(1712,1080966171660509242),(1713,128658095661223),(1714,13872496536165609562167),(1715,13208332681419566997542),(1719,1135020364117450849),(1720,1117005969499996217),(1721,1080977172749623354),(1724,100617260679327),(1727,10552672637127211860092),(1728,1040432681274704047),(1732,76171476923427309207920729),(1734,9298240005716868702286),(1735,911200040096166714914433204321),(1740,9298140900131283918875),(1741,9150666051479267893455),(1744,9298212957725321977899),(1746,1117024662808625249),(1752,1035941171577012321),(1753,1053955570086527073),(1757,131954684051553),(1758,101167351988383),(1759,968375087236645023),(1764,5301854230),(1765,102815075917981),(1766,131955220676705),(1773,11142968456277848973359),(1774,9150593984536695742522),(1775,9298167937122211668057),(1776,11584825526706189361181),(1777,8265123243002826588191),(1783,1139531116342124698),(1784,9335169515515353694236),(1785,824246153520562329),(1786,21475827753),(1787,175929981575257),(1789,824258249557745814),(1790,856725236946700783730016108570),(1792,136355616096376),(1795,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe211bc2f704ed 0x1ce43a18b13064e 0xd9c41382f38e9e 0x12d42a38751069a) (w 0x4443a0843f06ae 0xbe4198874a85f3 0x20ec1d142f986f2 0x25c36f80490172)) (q (w 0x1cfc1a283790b8e 0x1ce437f874306ae 0xbee08887410e8a 0xf3c19083170789) (w 0xbe42dc893d051e 0x1ce43a182e30e76 0xe2c11e80910e8a 0x1d041a682b505f6))) (q (q (w 0x662147c3570222 0xb8c39d82f90b72 0xe2c3a2828f0172 0xde4088874105f6) (w 0xcc416587288333 0x1d041ab86850e7e 0xa3e1c087190222 0x28a066c1110199)) (q (w 0x94a051c1990d12 0x151c6fa87511a9e 0x1d2c051837b0e9e 0x171c17182ed0e76) (w 0x1d0c1ab834d068a 0x4443a087390dfe 0xbcc15f40a3819a 0x27e051809e819b)))) (q (q (q (w 0x1cea051c71f0e7d 0xe0c14782e30296 0x4443a083790332 0x1b7c04f87370146) (w 0x1d045028728813f 0x52e088828f013e 0x8f40a581a50709 0x66413482630222)) (q (w 0x3a204fc28f013e 0x220c21641118c12 0x66611783188297 0x8f600e810702d9) (w 0x113a147c4bb0f0d 0xec2d042cb83e2 0xbee17b85e485f3 0x8f218bc9110f95))) (q (q (w 0x10b42b343198272 0xe742a285470632 0xde60f0824e8663 0x23621c0c629072d) (w 0x18f21c2c319085a 0x30d4255439585ee 0x23fc61a8360879b 0xf3419489cf02ee)) (q (w 0x2e41b3890517be 0xca618c842d009a 0x25a41e582950f75 0x20432a88f904f6) (w 0x24dc060806b010e 0xd861a485d106e2 0x2e41b0803b0651 0x205c1f481070632))))) (q (q (q (q (w 0xc66198801d070a 0xc6618c83851059 0xc64082814b0281 0x21c20a0c39d003a) (w 0xadc2bb414b881e 0xca624c80e28633 0xe2198c4610a25 0x248c1f482410c46)) (q (w 0x152407280e701c2 0x8c41a087e486c3 0x10f4133822b0466 0x1d7c1f482678876) (w 0x1aea1b0c3610683 0x15243ea8923083e 0x39407080e71086 0x10dc21e87ff0876))) (q (q (w 0x10ec21b8312870b 0x15243f243138faa 0xc4c1e6c41f0d76 0xe644768385073a) (w 0x1ec421e84370ffe 0x247c699854d0fc2 0xc4e07080e701ca 0xa4424883cd0fa9)) (q (w 0x255c49b811f0bd6 0x99c699843b06e2 0x39448f875f00fa 0x13721c2c0e101ce) (w 0x2a6c1c28177061a 0xc4c3af826700fa 0x1ec4136843d086e 0x15343f08361151e)))) (q (q (q (w 0xc4e07380e101ca 0x7c435483751315 0xd242e8825503b2 0xc4e2a687e10626) (w 0xd8621c84371759 0x10e421b86710625 0x1f8413d87448627 0xc4e18983858a9a)) (q (w 0xf362a6827b0fc1 0x7c435481951985 0x15343f083b903b2 0x99c21b843d0fe6) (w 0x65607383130ebe 0x89417781770c79 0x1b341eb80851926 0x1fe41f4822b0482))) (q (q (w 0x3840ca814b1246 0x1fcc2a680e501ce 0xe1421b8313087a 0x99e136830e832b) (w 0x248a187c3d71925 0x394070814b067e 0x99c18786cd01ce 0x1d1421b843d0ffe)) (q (w 0xd041898195079a 0x6560bb8a9a8297 0x2bf469980f30e65 0x38421c8437073a) (w 0x99e3a280e501ce 0x114377885b0d51 0x25140e184690076 0x198465e83f10d9a)))))) (q (q (q (q (q (w 0x5dc0a587c10a96 0x3943f9891f124e 0x1ffc3a280e101ce 0x1f62187c437087a) (w 0x123c11083a9084a 0x132c177841f0faa 0x10dc1b38659137a 0x248c0a587c10876)) (q (w 0x39407387f90fc2 0x1f42189c17701c2 0x10e421b83130ce2 0x384491830f0a96) (w 0x247a189c0e701ca 0x1aa401d805703ce 0xd0c0ec81f103a2 0x241407280e701c2))) (q (q (w 0x291c0eb434186ce 0x32f41b486a900ae 0x384073834106ae 0x1f840a587c101ca) (w 0xd5c1a98cbc8683 0x764103834300a6 0x39c1a0827115be 0x1f840a580e501c2)) (q (w 0x248c187854b0626 0xc3e07380e501c2 0x3840738661089d 0xc3e2a580e5061e) (w 0x6e4227854b0cc1 0xc4e07280e701c2 0x1aec0818d0f0f3d 0xd060ec854b0fc2)))) (q (q (q (w 0x1fe41a181630789 0x52c3e0854b0fc2 0x39c07080e51246 0x2304699841f0682) (w 0x210c3ea83130e8a 0x248c21d8439086e 0x1ec407380e501c2 0x16941b04163861e)) (q (w 0xc4e1ce87d10692 0x8ec41383190a25 0xf941b38363047e 0x1fe4189834307ce) (w 0x1dd4385854b0fc2 0x1f0418787b1076a 0x39407089230296 0x1a420b1c16301ce))) (q (q (w 0xed41cb80531192 0x19840f886a90622 0x384136854b0fc2 0x1f043d880e501ce) (w 0x248c18781630296 0x58e07380e501c2 0x1f5446f82ab0f15 0x152c3f082671086)) (q (w 0x31b43ff817705de 0x1ec41da8163124e 0x9ac21e8437061e 0x248c0a587c10876) (w 0x58e07380e501c2 0x394070817d1245 0x151c0b1875f01ce 0x39602f894c81c3))))) (q (q (q (q (w 0x30e2073c05f08f5 0x3860a587c101c2 0x1ff20a5cb1b0541 0x377c40141638a8a) (w 0x9ae2a386fa84cf 0x2712136cda102b9 0x14c445042ab81e6 0x9be070826e861f)) (q (w 0x1c3a188c0e11075 0x384074431381c2 0xc66070837681d3 0x24521a0c0e10ce5) (w 0x38466a436181c2 0xdde0708a4486d3 0x1cb21c2c0e110c1 0x3841ed43cd81c2))) (q (q (w 0x9e6070827887ab 0xfca1ecc0e10ad1 0x38452b43db81c2 0xfce070856e87d7) (w 0x201a0a4c0e10291 0x3843ee441381c2 0x10de0708938884b 0x25fa0c8c0e10321)) (q (w 0x384243443981c2 0x3e070800e8877 0x21a208dc0e10235 0x384088443d81c2) (w 0x4462ac837881c3 0x94a220c1bd089d 0x47c094875315c6 0x171c056806b090a)))) (q (q (q (w 0x168c41e8a170ad6 0x115612f825b0b3a 0x22a43a985f50c25 0x115622a815d023e) (w 0x11863b7804b082d 0x121612e825f1751 0x96c1ce81290cb5 0x121e3a9812984be)) (q (w 0x123e12d8259095d 0x25943b744ab8eda 0x2c5445780eb0bd2 0x9641cb83490bf2) (w 0x14b428944bb84ba 0x78425d845b049e 0x285c3bf87730d2e 0x152c2a785c70cce))) (q (q (w 0x12ac23b834506e2 0x1376418876e8977 0x5dc2a384bb0f01 0xc6618c88308977) (w 0x153c11188e70ee5 0x1b8c2a5877f03c2 0x96c12f865b023e 0x14ae558877289ef)) (q (w 0x14c62a787810ee2 0x47c27b854714c2 0x97412f825b0cb6 0xd7426e44bb8976) (w 0x21fc333851506ae 0x1e040f084e3090a 0x153c2a3877f0ee6 0x4fa26ec4ab0a96))))))) (q (q (q (q (q (q (w 0x121c0118477020e 0x93a27bc4ab0976 0x93e23485c5041a 0x1dfc2a289c90f01) (w 0x160c58a824f03c2 0x12c20185fb0ba2 0x12ec3a984f70dc6 0x2ed42fe8770849f)) (q (w 0x20c412e825b0622 0x100c292869c8807 0x12ec3a9824f0ede 0x48437144038956) (w 0x121c127876f0806 0x1db2090c4ab0976 0x1974242424f85c6 0x97c505440383c2))) (q (q (w 0x96c4a8448584ba 0x2d0421d44ab84ba 0x246c0b0443b884e 0x161c26c44bb86ba) (w 0x145422d84e1125e 0x242458a86671aca 0x7841ae81610bf6 0x152c2a7877f0ee6)) (q (w 0x1de4213825d04b2 0x14c227bc76f0242 0x96c27b843b0a8e 0x1374090877904ba) (w 0x97412d85be8243 0x2ac43f5877089bb 0x1dcc12e825b06ae 0x13de2a387810a9e)))) (q (q (q (w 0xc2c0428a2f049d 0x14c419e87528a63 0x97412d8ab10ee2 0x13dc3c083f10d82) (w 0xcf62a3854f0ee6 0x1dc427bc30b0425 0x96c19e84291562 0x153c3b9854b04ba)) (q (w 0x1dba19ec5470f02 0x784201833d0976 0x151c3bf87730f02 0x97412c854b0a9e) (w 0x12dc37141218242 0x97412d84ab059a 0x97c12c89e6867b 0x12ae13d877e8807))) (q (q (w 0x18ec55d87810a8a 0x97c12d84b78732 0x1ae225dc1210ef6 0x2982298c25d04be) (w 0x170434e45599616 0x1db4230883106f6 0x171c1b3848f120a 0x1dc22b4c6e3068a)) (q (w 0x1e043b984dd0ab2 0x133c0bb85450a9a 0xe5c32c85a50636 0x97412f83670692) (w 0x12ae38e84ab0ad2 0x125c368813701d1 0x13ec22d84710972 0x9ec3bf8afd084e))))) (q (q (q (q (w 0x4843bd83450c92 0x100a26ec779084e 0x13742acc7770362 0x12ae38e84bb0956) (w 0x58222ac4550dc5 0xb943b644bb90a6 0x1d4c302848489bb 0x20c22b4c4ab090b)) (q (w 0x109c439456f86e6 0x1db438e85598ab2 0x121c3bc8569091e 0x2e7c16645878956) (w 0x1ddc213863f0ee2 0xe5c433831b0806 0x11434e80c70732 0x161c3b784170076))) (q (q (w 0x121c2b488530ef2 0x12ac38e825d04b6 0x2592166c48f0eda 0x1dea201c25d04b2) (w 0xb343b9812105da 0x1de42ac8460859b 0x1b8c243856910a6 0x12ac247876d059a)) (q (w 0x3ac67d42cd8e3a 0x9641b38637089a 0xb3220bc13904be 0xec19e4461930e) (w 0x9641cb83810636 0x257c4a0433d84ba 0x97c12d84170ef2 0x1dbc3b8833d0ea6)))) (q (q (q (w 0xcf6166877708c2 0x964498803b0701 0xb34230876f04ba 0x11340de8664882f) (w 0xd241c086370ba2 0x21c360875306ce 0x96419e84170106 0x1dbc3bb825d04be)) (q (w 0x11843b785cd08c2 0xcf6090877b09ba 0x194220bc1390ca1 0x105c3bc865b023e) (w 0xb3419e825f04b6 0xb443b64417890a 0x96c12c841708c3 0xb3220bc3970bda))) (q (q (w 0xcf420b842711b2 0x17b412d825908c2 0x12dc3bc42cd872e 0x1dec12f825b059a) (w 0xc2c5a141218242 0x1e041198a9a859b 0x4245a6826f09fa 0xea43a9817700d6)) (q (w 0x22e452086d509be 0xcf60908739084e 0x2d3423a849304dd 0x1ce42138109074e) (w 0xcf418484178242 0xcf41e88416867b 0x19b40438454867b 0x1ce40948753031e)))))) (q (q (q (q (q (w 0xcf43bc871d0242 0x97412c84ba8253 0x1de43238aba867b 0x15343c0859f084e) (w 0x4a42a785490ef6 0x48439c825f04b6 0x1dfc0d88a928253 0x9642a7877b0a9a)) (q (w 0x4a6094877704be 0x1db409084cd0e71 0x4a43b982e10363 0x261412744178ef6) (w 0x4a43b981210e72 0x152c20b424f8616 0x1dbc4298402882f 0x4a60948773049e))) (q (q (w 0x4a609484170efd 0x14aa127c17102d5 0x96c2a387810a9e 0x4a6094877104ba) (w 0x6c2201c4270b3d 0x4a6094877b05ca 0x4a412e825f12a9 0x7fc12ec1770363)) (q (w 0xd7c3bf869d009e 0x48439c833d06ba 0xd7e2d085ee867b 0x1dbc02e825d0401) (w 0x1dcc0908739067a 0xcf61188de08403 0xec10080a90dc5 0xb461af82d0882f)))) (q (q (q (w 0xd9c0bb8637113d 0x9643bb84170362 0x6c6090873904be 0x1ce412d825905a1) (w 0x13343b642598242 0x105c090873904b2 0x342401d854284b3 0x1b8c12e825b9226)) (q (w 0x1c7409087390402 0x21ea090c1b104b2 0x14c43c041b187b2 0x4a42a685490efe) (w 0xc3418941218242 0x252c1a08c1d04ca 0xe9c213854f0a9a 0x3465641298a92))) (q (q (w 0x80621384b301ba 0x4a415e86d10a9e 0x9662a4854d084e 0x4a42a686190625) (w 0xa1c313425d8a92 0x4a4213825d04d2 0x9a42a787a28253 0x96409484890a92)) (q (w 0xf42b0412984ba 0x3ec127403d8242 0x96636583da849f 0x2c212ec8b7071d) (w 0x97e35286eb0082 0x200411585db0e55 0xf54151826e857b 0x2d0c084828b060a))))) (q (q (q (q (w 0x21c38d428b9722 0xc4e1cf837685a3 0x1cbc62381a901d1 0x5f43ac435f8272) (w 0x55c3428a2686ef 0xe3e13d875082af 0x4841d983b1109d 0x247441487ca873f)) (q (w 0xc5c0f9875087ab 0x1cfa008c011076a 0xf5400887bb03e6 0xd0425387210522) (w 0x151c094871308b6 0xbbc185851f0682 0x1c4c1d383550212 0xa2413f8357086e))) (q (q (w 0xb4c3b2401196ba 0x4a63fe874b0ff6 0xa244a584d506a9 0x1d0c2c741f396ba) (w 0x37240af80d10882 0x4841cc88ed0692 0xd062a4875a84ff 0x3e00784ff1171)) (q (w 0x1c32157c2af04dd 0x35e06880d71ace 0x440048289074d 0x460ae839c8013) (w 0x1aba0aec63308c9 0x8d21eac7a5108a 0x420d9c1b3037e 0x107c3f8401182b2)))) (q (q (q (w 0xf662a487fc846b 0x178220bc1ad0e95 0x18d41ce445586ae 0x6741cf44618242) (w 0x183428a81e30c36 0x242c2be8579104e 0x4842f9419d8b8a 0x121e0908560890b)) (q (w 0x24821e7c121079d 0x4842ef44898242 0x9860908260891f 0x155a249c1210aa5) (w 0x4840d144a78242 0x12ae09084f08347 0x2afa259c1210b85 0x4844bc44b78242))) (q (q (w 0x137609085968977 0x1902278c1210aed 0x48403a44fd8242 0x1fe090807e80eb) (w 0x101a27fc1210c85 0x4842c744078242 0xd9609083648a57 0x32fa298c1210e49)) (q (w 0x48446845438242 0x155e09086348aa7 0x7222acc121128d 0x48423f41c98242) (w 0xe46090839088ff 0x353a000c1210001 0x48420845618242 0x4b6090812c8823)))))))) (q (q (q (q (q (q (q (w 0x58a024c1210091 0x5dc0e141218d0a 0x78c275861682c7 0xe141d4803b075e) (w 0x13ae3f583570616 0x1834030809303c5 0xf8c2be85790ae2 0x1860ef8041029e)) (q (w 0x24e0c7805f03ad 0x1abc02a8a4d1b99 0x1ac04286d300c2 0x1fac1ab87c709d6) (w 0xc2c52180930e96 0x18416886f480c3 0xaec3c8406192ba 0xfac1a7867704e2))) (q (q (w 0xeb41d48291087a 0x2c2049c30b00c2 0x24e01d809300d6 0x24e049805b0de9) (w 0xdfc14483cd0851 0x18404983f506aa 0xb2c3fd40618616 0x24e1ba86af06e6)) (q (w 0x24c1a98475082d 0xaee20b86ae829f 0x1b4a0a7c14f0d5d 0xd143fe86f50aea) (w 0x106c2a480c70192 0x24c03087b70032 0x15341404093829e 0x24e04982c701fa)))) (q (q (q (w 0x24c1a9828513e1 0xb4604989f0829f 0xb4416380fd0501 0x1edc0a783570242) (w 0x18604987c700c2 0x182049c9870739 0x5344e7412192e2 0x15342de414d90c6)) (q (w 0x17c14081210f22 0x1c042ab406180c2 0x5f437d41218eba 0x94c1078010829f) (w 0x16941a7c0ad05a3 0xe5c1a4856b0ba2 0x1d8c16987f486e7 0x1bc21bfc7f70e92))) (q (q (w 0xf3636f83ad87de 0x30441f1cb4f17b5 0x1be21f5c3970ad6 0xc2c1d444178a96) (w 0x11f40a284dc8837 0x17f223ec2951982 0x16ec1a444dd85de 0x15a611583b889d7)) (q (w 0x70a2b8c6070e55 0x70e0f08515098e 0xe72263cd990159 0x7bc2ad45758a56) (w 0x272c1f4844f047e 0x124c2bbc3450b8e 0x161e47783988afb 0x95c10a81d91371))))) (q (q (q (q (w 0x75408c80e8842b 0x194c0b541d582d6 0x1114441813503aa 0xe4209ac54f0206) (w 0x1f8c38b80ab03da 0x5f411786fb0d6a 0x160c1f4844f034e 0x2ae1a283490b8e)) (q (w 0x69e35a81f11005 0x14c02c803b0155 0x40c2228883026a 0xa5c5ec40ab8a92) (w 0xfc0d286ae826b 0x156c27e84930dea 0x1f5c3b28501045a 0x303c0f1403f8e22))) (q (q (w 0x173c48488c90582 0x109c42641a58b8e 0x7b603580ac83ab 0x132a12bc273095d) (w 0xf405443918886 0x28437f874308fe 0x124a01ec3970ad6 0x1634244444380ee)) (q (w 0x11fe6c0839c888b 0x3142257c52b0c2d 0xed41f242c5858a 0x926124839c87cb) (w 0x612253c4a70bc5 0xc441fa4145828a 0xd4c42a8354830b 0x5b408c814886ab)))) (q (q (q (w 0x2dc401414982d6 0x68418f84aa816f 0x1a1455c86b30a1a 0x24641cd8233076a) (w 0xc7e1a285c706e2 0x16941a285c705a1 0x2dd40b942d18692 0x58c26d439b8162)) (q (w 0xa7603d829c82c7 0x4e00980150cb5 0x1b1c3de83bd0f59 0x5be0b7839c8957) (w 0xe72099c1330739 0x311c1ce4501932a 0x1626397839c8a1b 0xe7219cc3390739))) (q (q (w 0xd7c1ce45678ace 0x96412383da86bf 0x24140e182c0848f 0x186a0e1c827119e) (w 0x4c05642599742 0x163e0ec82048b17 0x13ba2cbc3091269 0x163420844ef85de)) (q (w 0xe5c1a685f9046e 0x1b945b586e8846f 0x12222c6c6e70de2 0xad41df83030be2) (w 0xc0e1b3834d120a 0x1004056801504ad 0x160c48282b5117e 0xefe1a48367069a)))))) (q (q (q (q (q (w 0x1d02200c2e11a61 0x20d43d6459d8d0e 0x16a648e80988b47 0x2ef227cc4f91971) (w 0x16ae22d851710a2 0x10043f487d7077d 0xd9c31b80d705c2 0x16be5a787468803)) (q (w 0x1be22d8c5310e81 0x1c5c02445b984f6 0x1a122ddc35d0c36 0x37741df45bd86ba) (w 0x1b843aa875d0e02 0x167437545bf8172 0x18dc06b83be8b3b 0x202469840d786ce))) (q (q (w 0x1243db43bf86ba 0x8dc3d945c38e22 0xdde1bb87bc846f 0x2e22e6c2f9015d) (w 0xa6439f45d597ba 0x3440ad42998e92 0x1c7c3d645d781a6 0x6760f0819c8bb3)) (q (w 0x1d1c3a184070e9d 0x113c4d987488bb7 0xbb414045dd8cb6 0x177e02580b08503) (w 0x2b422f0cb4f0e9d 0x6bc3ca45e38096 0x33c43ef45e585c2 0x17ae0f886648bd3)))) (q (q (q (w 0x17be31c82e30b45 0x26fa2f9c669089d 0x9ec39b4605884e 0x184643b844e8c13) (w 0x17ba04ec03b0139 0x3bc36245ef8a9e 0x12842bd88db102a 0x27603e8233013a)) (q (w 0x17bc05388870c71 0x6c60d8883081df 0xed41a688330171 0x1da43b5875b0b76) (w 0xe5c464871f0eba 0x3be2a7854701de 0x1da433483430ed5 0x15ee2a787cc8943))) (q (q (w 0x1e5a2ddc4950fed 0x151c2f78755092a 0x18662138b068bdf 0x186c311c54f0eb5) (w 0xacc1ce852b0c2e 0x1c043ae883106ae 0x151c2f786190ed6 0x377430d462781de)) (q (w 0x185c2a786298eb6 0x46c0ec862d9042 0x1c0431384610ed6 0x189e07785470eba) (w 0x9a414884dd1649 0xa0c5e8887b04c6 0x3bc2f786190a9e 0x36457842638c4e))))) (q (q (q (q (w 0xec41d9839f04c2 0x1f3428a851703c6 0x153c3f1880304ce 0x27441086170cde) (w 0x12d421f811b03b2 0xe7444885ba813b 0x18643138263013a 0x27607785470bde)) (q (w 0x19a4311835704b1 0x19a431640d98ed6 0x78e04e85470ed6 0x99c3e6819d0ea1) (w 0x1f2a0cec8030fc6 0xcdc3a04259866e 0x784025881484c3 0x1f40ce825904c2))) (q (q (w 0xbbc5c6419d8a9e 0x21ec16c82910bfa 0x151c41880d90506 0x78a06cc09d0bde) (w 0x3bc06c80b9033a 0xdda04ec09d0a8e 0x16aa04ec09d0a8e 0x2ee45d8835701d6)) (q (w 0x44405c40d99062 0x67601d891281df 0x1d3a0f1c17d0f2d 0x9663ef87150a62) (w 0x2e2130c5490f2d 0x98e1ab835d1062 0x94c11985490f79 0x2472134c3490ba2)))) (q (q (q (w 0x1524401428385da 0xe7e1b9839c866f 0x20840ec852f1411 0x1c041a485750692) (w 0x10cc25c43b18eba 0x1c7c1d843b38862 0x27604e888d0763 0x1d6404e82690f59)) (q (w 0x1c7c2f9809d8762 0xec613d87ba84d3 0x27604e82690655 0x14bc134c1050f25) (w 0x154a195cc37073e 0x7a42b1836586ca 0x5f41c741e985ba 0xcac1718795071f))) (q (q (w 0x4b226ec547186e 0x26442e4831d1232 0x5fc1698239170e 0x1d0448e823309c6) (w 0x13743df87cb0f9a 0x2741c58c370a8e 0x8e609e812d8656 0xa2c1ea8393073d)) (q (w 0x29c11c806b1346 0xb8431c812d013a 0x1f5c38885308517 0x4b414582e10e96) (w 0xe4c34f428b8472 0x1e5422781f1063b 0x1c0c2ab839d07ee 0x200a145c28b0f12))))))) (q (q (q (q (q (q (w 0x13e41ce432b82fa 0xbbc267841d0aae 0x8343e686c91bde 0x18e4119823100d6) (w 0x171c3df870904a6 0xdc44d685b1068a 0x8e414587090f7e 0x1182106c09d025a)) (q (w 0x834380875d0c0a 0xe7a11cc75b1ac2 0xa2e10682390c0a 0x8e41068403073d) (w 0xbbc22843938516 0xd743a588a503aa 0x274213877d0172 0xa2c1c98c8d05c2))) (q (q (w 0x100c23041d5841a 0xa2c2d887bf0e12 0x8e40ea87090f7e 0xd413741d5841a) (w 0xef43618109169a 0xbac01d8427086e 0x8cc0ec81f10d3e 0xd63ca879706ba)) (q (w 0xbbc15a844504ed 0x242446488b9035e 0x171c2e784e109da 0x8cc21f88b30a06) (w 0xd46b8423986ba 0x10ec3cb80b90472 0x109c04e8b410a8e 0x27c43ca87550f12)))) (q (q (q (w 0xd610681d50f0e 0xd601a86150139 0x4861ce83730241 0x2e20e1c04b0385) (w 0x153c01a41d58d0e 0x8e60be8260841b 0x2a41ce803b04d1 0x9863ae87010aae)) (q (w 0x98401a80ab073d 0x9a612c876884c3 0xe3a13bc2610be5 0x9a401a82770a92) (w 0x784307426184c2 0x32ca145c04b04ef 0xe9c656820101ba 0x109c56682a30212))) (q (q (w 0xd410685490806 0x26206ec261013a 0x9dc10c42018cd2 0x2e42f1820104b2) (w 0x98406e84270efa 0x27430a8035013a 0x1da40d7875a806b 0x806343874e81bb)) (q (w 0x1fea106c5d30739 0xcf212cc1af0bca 0x1da43a786d702fe 0x1e24381855684c3) (w 0xe741b9813c84ef 0x4b401a842d09f2 0x8a61708228867b 0x171c1148d7104a9))))) (q (q (q (q (w 0xcf4405868b068a 0x12c449412d825a 0xd8c2a94229923a 0xcaa19ec2dd091e) (w 0x4b21c9c7690a8e 0xf5601a842d160e 0x20c404f81e101b1 0xd740e180cc81b3)) (q (w 0xd9c25a843f035e 0x2e41a286670c1a 0x1d02066c42d01b2 0x36405c80cd0452) (w 0x10b41c983d50c12 0x2432066c12d006a 0x3661b3835d0386 0x1d0448e817f08d1))) (q (q (w 0xf542f9820101b2 0x366c05c8367119e 0x4b401a842d019a 0x3661598460819b) (w 0x129401a87150fbe 0x337c1ff412d84d2 0x46e08d854703b2 0x46c1ce8373186d)) (q (w 0x123208dc0cd186e 0x46e61b811b0a8e 0xea440c84d50339 0xd3431c83af00d6) (w 0x167c16680b906ba 0x4b4066809d073e 0x196a0cec11b186e 0x1b2410783e116ee)))) (q (q (q (w 0x171c035806d04a6 0x167c20e83450c72 0x1c242ab41c38f8a 0x70c2a842018f7e) (w 0x46c0ce8201073a 0x46e01a809d186e 0x4b45418547071d 0x8cc610419d8236)) (q (w 0x6743ad891d0772 0x70e6b9819d8236 0x24b2107c27b002d 0x70c10780b90516) (w 0x46c09680cd013a 0x1efc2d8419d833a 0x46c0ce875b0e12 0x2c403588188237))) (q (q (w 0x70e266811a833b 0x784565803b0299 0x20c400b830b06ae 0x12c1c78736829b) (w 0x53405c835d033a 0x4b404e80cd0a8e 0x2e2107c1c30236 0x58a0a6c14d0516)) (q (w 0x2b2c28a803b09c2 0x3bc418830b06ae 0x171c2e588fd104e 0x151c3e6823305a6) (w 0x83c3ad8741123a 0x33409681c30236 0xc2c60d40ef813a 0x70c077890c82c7)))))) (q (q (q (q (q (w 0x12c1ae819c81df 0x46c0b180b901de 0x3be04e80cd025a 0x3bc3ad814d0e81) (w 0x33409681c30236 0x3be2a780cd813a 0x3bc21684f90241 0x1524066411b806a)) (q (w 0x53645d8252825b 0x58e1a285c707ae 0x1ac1d484d504b5 0x58c09086390b3e) (w 0x46c066812d0a9e 0xd2c3a8411b813a 0x22ec130819d86f2 0xc8c13d80b68387))) (q (q (w 0x4b4094837f0386 0xd141a485c70ada 0x46c066803501de 0x83e08d85f28387) (w 0xec150837507e9 0x784145860f0172 0x4a41078219016e 0x3bc09683450b8e)) (q (w 0x33401a809d0386 0x78405b40358236 0xe7204ec44f114a 0xdb43d640b791b2) (w 0x3be1a7839c819b 0xeaa08dc27b0ed1 0x4a6035806d1be2 0x844364412d815a)))) (q (q (q (w 0x70e056806b00da 0x223a107c71f0f75 0x17642a38639014e 0x254c1fc83ce8423) (w 0x210455584e50522 0x6bc15a85c3046e 0x39c05c879d06ba 0xc6c1a286670c1a)) (q (w 0xb1c1b38659072e 0x39c13d80a281cf 0x8442ec8035041e 0x28e44d85470a52) (w 0x15ac6d282a50259 0x39e3b487cb072e 0x2e2096c547112d 0x394077420f8802))) (q (q (w 0xe5c2b583450b8e 0xfa077c3490b4a 0x8bc0788ac100f2 0xe741bc860f177a) (w 0x3bc16f874b114a 0x171c3c887e9041e 0x233c1cb856b068a 0xc7203cc03506ce)) (q (w 0x2e410780a90086 0xb8413b404381ca 0xe7402182ce841f 0x28c0738079041e) (w 0x10e01a812d0a8e 0x10c31f80211949 0x10e01a80a30856 0xf841d5829104ad))))) (q (q (q (q (w 0x1e6035806d0d92 0x1f0c07280b9015a 0x1e1c1cb856b0eb6 0x39c100839d0d16) (w 0xd402185470146 0x2e2021c0a30c2a 0x1fa40778d3101ae 0x35e09e87910fae)) (q (w 0x210404884e5079d 0x22415a89990bd2 0x2e4483825906ba 0x35c107839d01ca) (w 0x183429480a71016 0xd402183450cce 0x226051838b0a8e 0x2f0409a822f007d))) (q (q (w 0x1d2c20f860f0772 0x1e443f487f1114a 0xdc450b83670c6e 0xb3c01a82df073a) (w 0x10c044813d1016 0xacc090403f8a8e 0x151c021803f0502 0x1f140e1875a807f)) (q (w 0x285c051803f101e 0xd9c1b8856b0cb2 0xfe01a8043072e 0xed4342836309fd) (w 0x1dac3ac84e30087 0xd1433a875d0ed2 0x200c03e831e8113 0x7bc0a240a38f76)))) (q (q (q (w 0x272c29a84bb12ae 0xb7419e82331166 0x1c1c3d787bd09c6 0x18342e384b50e3e) (w 0x1e5a06bc3450cea 0x28c06b88b717da 0xd1433a84b50112 0x1d5a044c03f1bc6)) (q (w 0x1ac01383a901aa 0x2b341898dc90c72 0x10ac0dc80e500be 0x19a419885948147) (w 0x272c2d680a30e6e 0x1d542df84e3067a 0x1c043b4876b0ec2 0x18342e380a70eba))) (q (q (w 0xd9c32c83450cce 0x78a051c035007e 0x2d0401f80a305c6 0xd421584770112) (w 0x1da2044c03f1302 0x19d402140a38656 0x18543ac4043868a 0x1d743b584e30086)) (q (w 0x15ac26340d788ee 0x18540be80e5872e 0xfc4c080a301ae 0x144a044c089096a) (w 0x192433383630392 0x117427183450792 0x1da43b2876b0ec2 0x16cc31f40d78e02))))))))) (q (q (q (q (q (q (q (q (w 0xb843cb80e50ece 0x35c0be842b0ffa 0x260401f8089006a 0x169c2bb4089807e) (w 0xd8c15884f081af 0xde42508513047e 0x35c06a81b903c2 0x285c4e584cb0062)) (q (w 0xdc42e886670cb2 0x138c1e2834506ce 0x1dac3b089330692 0x1d7438087690ec6) (w 0x11841598c3a81ab 0x200c1c787170fc6 0xd401f808901aa 0xfc04480d502fa))) (q (q (w 0xacc1ce4089806a 0xfc044898081ab 0xfa044c337007f 0x51c26b40d78a9e) (w 0x3960f581ef1916 0xd1432480e7889e 0x1a5407286aa81df 0x3960f886af0d4e)) (q (w 0x1fba01fc549007d 0x1ff438b87e301de 0xd404483e908ee 0x3d2090c0d7007e) (w 0x7bc2c2859104da 0x1f8c1a485a503c2 0x1dac117822d0e2e 0x1fbc3fb853d089e)))) (q (q (q (w 0xfa43fe83670c6e 0x22401a803f0242 0x5f43b4403f81ae 0x26f407589b88113) (w 0xd4413882ef129e 0x121405c8057166e 0x7bc24e849f01b6 0x272c0ec866910ee)) (q (w 0x18dc32c8513068e 0x11741ab85c70cce 0x1d941e4834506ce 0x138c3ae87010ec2) (w 0xd406b808902fa 0x14fc304403f807e 0xd5c6ee82e10eaa 0x103c2a3867f080e))) (q (q (w 0x1d843b4875d1b32 0x36641a08035007e 0xdbc1c382ae80af 0x315405c80530912) (w 0x1edc203835d06c6 0x1c1c6cc80750a8e 0x1ecc13d88e50f5e 0xfa2044c07d0f76)) (q (w 0x15242d140d781ce 0xd46cc80570112 0x9e45424057807e 0xd5c6ee8723039e) (w 0x1da43ae840f080e 0x151c3b283410ed6 0xfc01a876b0ec2 0x39e168839c8113))))) (q (q (q (q (w 0xa9407382b30bc1 0xe5c2b582e10f2a 0x39c2a487ca81cf 0x106c05c85470ff6) (w 0x200c09486d707c2 0x1b22073c06d00d6 0x183a07ac5b51bde 0x48648e87410096)) (q (w 0x106c1d788e10699 0x1e5c15280d88253 0xeac3a882ef117e 0x20641d7804b0752) (w 0x4a405c8267035e 0xd14306806b081e 0x1f8c3f783970bf2 0x39c2a3857b0e2e))) (q (q (w 0xfc02b806b0112 0x19dc3614129806a 0x1b4c1a682e106ae 0x106c6f78361075e) (w 0x176c452412d8616 0x7641a7839d1112 0x12c1e7832110c6 0x17a440c82b50076)) (q (w 0x4b405c835d035e 0x18342e3806d0716 0xe5c2b583450cce 0x22407383490b4a) (w 0xd401f805700d6 0x13343c3412d8252 0xd42a487c300f2 0x3d401f830b0172)))) (q (q (q (w 0x86203cc06b00da 0x2e403c81210516 0x1b409680f50616 0x15c035808901ce) (w 0x25241374079807e 0x32412b8797053e 0xa4405c86250d6a 0xeac20d82ef0612)) (q (w 0x289c3e683d70752 0x4a403c87ef0db2 0x1b407383970bf2 0xfc01a80570112) (w 0x17c1c2405780d6 0x15e02b863880db 0x1eea03cc18b1bf5 0x22602b8769092a))) (q (q (w 0x15f2055c0ab0739 0x1dc03d87010eba 0x39e11f83e880ef 0xe7203bc0770eb1) (w 0x1f41bb40f58262 0x15c294808900ee 0x1de1cb856b015a 0xed434283570735)) (q (w 0x2a7c159857480fb 0x58445f82710eaa 0x3741d783a905de 0x1d84380875d1bba) (w 0xe5c2fc860d0692 0x22605c806b068a 0x54013806f00fd 0x171c1c582570152)))))) (q (q (q (q (q (w 0x22ec1f44015868a 0xa940b183aa804f 0x22400a875501b2 0x14a4035806d0172) (w 0x1d7401f807700ae 0x2b401a87610e02 0x15c0be83970ad6 0x1b62978384802b)) (q (w 0x226035803f00ee 0x8fc01681c50ab9 0xd9c1dc89cf119e 0x22405c804b005b) (w 0x1c043ae803f00ae 0x1cdc01a87610ed2 0x2c4044c0150cd2 0x23ac1ef86be81b3))) (q (q (w 0xc443ad82a307e2 0xfd434d835706ea 0x10a406c803b0082 0x15c01f80350efa) (w 0x54334873700ee 0xd42ef80b8806b 0x5f400a87370112 0xd62a5801580ae)) (q (w 0xfe2d285d70a55 0x314202bc03513e1 0xe0c21b40778c36 0x3665fa82da8113) (w 0x2a206ec29107d9 0x1b40ea41219a4a 0x4a648b85da80db 0x1b631c806b00d9)))) (q (q (q (w 0x12c02384a704e9 0x4c61f78760825b 0x4fa09ac4790309 0x10a011c02318ee) (w 0x18a43b5413f89c6 0x152c48b41458eb2 0x49a0a3c741069a 0x22dc18b835d00ee)) (q (w 0x22dc0d7407784b2 0x1a1418141278f2a 0x3ce079815e82c7 0x61641c8d890809) (w 0x62e35a82fb0f79 0x133c1778d070cb5 0x137a0e1c3670cb2 0x3dc1ce41c582ee))) (q (q (w 0x4e609c839c81ef 0xe72081c1030739 0x41c1ce40218042 0x726455839c820f) (w 0xe7200ec01d0739 0x5ac1ce416782ce 0x5c60b8839c82d7 0xe720b6c16d0739)) (q (w 0x5941ce4105820a 0x3ee07d839c82cb 0x18820e7ca150739 0x24fc1ce41e382b2) (w 0x83e37e839c83d7 0xe72108ca050739 0x2a041ce422994fe 0x95e600839c846f))))) (q (q (q (q (w 0xe7212cc8830739 0x33841ce425b950e 0x99e644839c84c3 0xe72134ccb50739) (w 0x30c41ce426d9aa2 0x9e667d839c84eb 0xe72140ccb90739 0xf6c1ce428b871a)) (q (w 0x5660ac866c8543 0xe72157c35b0739 0xb241ce42b18816 0xad6444839c8567) (w 0xe72164c6570739 0x104c1ce42cd9a12 0xb46424839c859f 0xe72169c82f0739))) (q (q (w 0x10941ce42fb918a 0xc4e465839c8607 0xe7218ec9410739 0xe841ce41918322) (w 0x946128839c863f 0xe72190c9bf0739 0x18741ce40038006 0xcc633d839c8647)) (q (w 0xe7219bcce50739 0x3841ce43418b66 0x8f611e839c81c3 0xe7207cc0f90739) (w 0x91c1ce424f849e 0x5260a4839c848f 0xe721a3c4e90739 0x3641ce40238046)))) (q (q (q (w 0xd2e00a85b881b3 0x27441a7c0c302f1 0x1da41fc86d7089e 0x2d605a834b04f6) (w 0x152413d80a30a8e 0xd6e06382288697 0x9ec3b4834b0655 0x132a1a5c5450657)) (q (w 0x1bd21b0c435085e 0x149a1b6c7110aae 0xbbc225863d08b6 0xec1a9835104e2) (w 0x18dc1a48b15038e 0x1d405841c786ce 0x8bc0e3855b037a 0x1ad42c983e906f6))) (q (q (w 0x113c0ec81df03b6 0x1bec38b87ef1452 0x160c32c836102fa 0xd141a483670b8e) (w 0x22640bf834b0656 0xfa41a788ba80eb 0x113c0be81df0d6a 0x1d644c80750696)) (q (w 0x1d4058c17d0255 0xcac2a688990696 0x1bec1a0859280eb 0x71e0be83490b06) (w 0xd242c1834b1afd 0xd2c0e3834182fa 0x22641a580b11132 0x1b41a041c78262))))))) (q (q (q (q (q (q (w 0x1d41a581c7029e 0x4f203ac32b0a9a 0xd1c095c12b02fa 0x55a0a7c0750696) (w 0x8441fc8039069e 0x22640be87cd0f7a 0x1d60a780750696 0x4aa0a7c1ad0d69)) (q (w 0x1fba03ac34b00ea 0x1d4098817d07de 0x152c195854d0696 0x2345e340758656) (w 0x5f40a7412b92e2 0x77c2878d448263 0xd142e386fb0d6a 0x55e0618228829f))) (q (q (w 0x71e11784a308cd 0xd141f4864905ce 0x76c3fd87df0e2a 0x1da43e5844f03ba) (w 0x14a421f847704f6 0x8462a480750a8e 0xc82114cbff1115 0xd062138567084e)) (q (w 0x28e108827b0145 0x76c0cc42118a8a 0x1c5c22783e91452 0x19640be817f06c2) (w 0x11dc1a283670b8e 0x260444b8507087e 0x152c10880a300ea 0x125c233417f8146)))) (q (q (q (w 0x28c2a6817e8333 0xd64259846682ff 0x8ec11f81dd0c92 0xfa422783450d0a) (w 0x1c043b2876b0eb2 0x28c2a28507087e 0x8b40e3421180ea 0xfa42278a2905ce)) (q (w 0x171c38b87e30ffa 0x8440be83450c92 0x185400480b91302 0x1514283843f08ee) (w 0x1d60bf80750146 0x1514058413d827a 0x153403a80a3027a 0x1d6051854b0146))) (q (q (w 0x1fa2051c23b19b9 0x153400a40b1846a 0x1d40dc809c827b 0x1c1c0a98702813b) (w 0x153408d40d381a6 0x8fc233411b9132 0x1924233417f8932 0xfa41a281db047e)) (q (w 0xd320dcc27b089e 0x77433a85610346 0x113c1f4834505ce 0x20c20e3c49904f6) (w 0x151405a41db86f6 0x4c4061814c8423 0xd142e3811b0046 0x752011c6fb00ea))))) (q (q (q (q (w 0x29c02b814f03b6 0x8c10880b50236 0x8443fe8d6f0422 0x46c246811b02fa) (w 0x16946ed40238422 0x84408d834902fa 0x1bea011c02300ea 0x76c4c986b50a4a)) (q (w 0x2742a4802280af 0x162a011c0230a9a 0x200a03ac3490b06 0x2ab40ae409d93ee) (w 0x8c2a5832a816b 0xbe15c802e8047 0x1b7a08dc1071679 0x4c600a802301aa))) (q (q (w 0x9e20a6c02317b5 0x3d608180f50322 0x5320a7c023012d 0xa3409e814d899a) (w 0x2ac0a6413d8046 0x35409e415d827a 0xd436f40d582ba 0x8c04b802301aa)) (q (w 0x1a1465286e8806b 0x841ae85470df6 0x1be406a80930172 0x35400a8c9d002a) (w 0x152c09880d50a96 0x16407a40d581aa 0xa3201ac03501aa 0xfa206ac0150046)))) (q (q (q (w 0x1bb4378817d01de 0x1bd437c86e10db6 0x5f406b40ef802a 0x1f1c3df87c301af) (w 0x175c1a286490eb6 0x3d63e583490b4a 0x113c1f480e518dd 0x14a4652808d0186)) (q (w 0x2f1c05f855101ea 0x3bc02c83450c92 0x2fe06a803508ee 0x2fc2a48e07004d) (w 0x35423b80ef00b2 0x2fe23b80ef003e 0x8c39b86830e91 0x1bca06ac0bf006a))) (q (q (w 0x5437080e58d06 0x1f9a077c0bf006a 0x1f4c3b187f101ae 0x16942eb83450c92) (w 0x168206bc7f50692 0x16944548611009e 0x35406b80ef0692 0x9aa05fc035017e)) (q (w 0xd142e386e11392 0x53c06ac015017e 0x3be2a388a681af 0x51207ac54f017d) (w 0x19e405f86150a8e 0x4c61cb88c901aa 0x8cc40182cb0d69 0x3409582150186)))))) (q (q (q (q (q (w 0x7c16c86150a8e 0x153c098806b13d6 0x2fc06a8059178e 0xd242b683450b8e) (w 0x151c05f412b81ae 0x20c19f80388263 0x260c09881450ed6 0x1645e3801f01ea)) (q (w 0x35c1cb88c901aa 0x86c1f681c481eb 0x4c43fb87ef1b42 0x10a41ae816105de) (w 0x2aac14883970bf2 0x3410a823304e2 0xd242b680b905b2 0xd142e38bc700d6))) (q (q (w 0x3d402c80350256 0x35c06a801f1306 0x3410a82331c02 0x1645e3806b05b2) (w 0x171c05f80d5003e 0x35c1a4856d068a 0x269c3e2413d81ea 0x4f4098854f0f9a)) (q (w 0x1645e3806b01ea 0x2fc06a80350256 0xadc2cd40bf81ae 0x1084265850b0972) (w 0x158c105861f0c8a 0x19242d286590022 0x8b411781ef0b8e 0x113c1a2834906ce)))) (q (q (q (w 0x17fc606801187d2 0x10fc36d86ed08ee 0x2fc37c86e1006a 0x4447b40d5802a) (w 0x1b6c37684770bfe 0x2fc21f86f90dc2 0x325a008c015006a 0x1bec11984230c2a)) (q (w 0x4437580d504c6 0x1b8437c80bf0bfe 0xd437080e5002a 0x4605f88b1002a) (w 0x67c0bf40358a96 0xecc2eb8556817f 0x153401a814c81ab 0xd64f880118022))) (q (q (w 0x139a06bc2e11169 0x4411c40e58022 0xf64172803501ca 0xd601a80e502fa) (w 0x39602e88dd06a9 0x44372829b0069 0x5601a854b002a 0xd207ac54b0069)) (q (w 0x74060412b8a8e 0x1a92098c8190076 0x1d6c3e587cd0a66 0x171c3068415027b) (w 0x5f415f41458022 0x8e01a80230e6e 0x151c027885b004d 0x53600a8023006a))))) (q (q (q (q (w 0x20c02c87a70181 0x23244c0814d030a 0x4401a8547072e 0x1d6a0a6c0150046) (w 0xd142e3803501de 0x30c3d3858081df 0x151c0a283fb009e 0x8c07280b9006a)) (q (w 0x441cb88c9068a 0x39600a814d01de 0x392077c9bd1875 0x39607a80350a9e) (w 0x1e5a07ac2731201 0x5363c386c3077a 0x11220a7c05d0709 0x53c05c88190076))) (q (q (w 0x4f400a80e50106 0x53c23783450b8e 0x8c0418df301ca 0x9a041c12b002a) (w 0x36fa013c0830256 0xd140a280c30c0e 0x5401380350a8e 0x23463340838046)) (q (w 0x44494835706a6 0x65446b408d80ba 0x1b2430080730462 0x29c041808d0eb6) (w 0x8c1a285c7004e 0x7646de4083802a 0x4ac0a280c3089e 0x540118345004e)))) (q (q (q (w 0x2342a383fa811b 0x441a2860d006a 0x2f4a008c0830172 0x76454d86a502ee) (w 0x180403982310bd6 0x1f2c3ad808d0d92 0x8c1a285c70022 0xd42a78027002a)) (q (w 0xd1430683fa8023 0xd42a58010802b 0x362011c2090023 0x4409c82a50042) (w 0x2eca01ac9f1004f 0x146c1f08def1676 0x44042824b07a6 0x95414188a480e7))) (q (q (w 0x200a041c3450b8e 0x193a046c7ed0652 0x1fd43fb86b71366 0x29e1a286670e92) (w 0x38a046c08d0ff5 0x2f7206cc7c30676 0x2e2071c0b90652 0xca46d840e587c6)) (q (w 0x250c008412b9ade 0x5162a28082827b 0xd242c180e30b5d 0x37446140e38172) (w 0xca437d414f8fd2 0x38c0b0c6f102bb 0x47c0428093029e 0x107c3f7417d8022)))))))) (q (q (q (q (q (q (q (w 0x47c04980e282ff 0x1ff419f86d281c7 0x38e0be80e30323 0x38c0b0c1610de9) (w 0x51408f80351102 0x36606c87c481c7 0x47c01a814501c6 0x5f60c4801081c7)) (q (w 0x420c4c18d0021 0x4dc008418d8486 0x4e609c8010826f 0x42042c0850021) (w 0x8840084087810e 0x2060408010832b 0x420e2c2230021 0x89400841db844e))) (q (q (w 0x61e01181868413 0x42097c023025d 0x4cc008418f831e 0x82e10e80108267) (w 0x42108c7050021 0x83c00842158e56 0x5560aa8010841f 0x4210dc4fb0021)) (q (w 0x95c008421d8f72 0x88e12c80108443 0x42112c50d0021 0x30ac008422797ce) (w 0x8be1b48010845b 0x42118c2610021 0x201400842338ffe 0x8e641b8010846b)))) (q (q (q (w 0x42121c84b0021 0x2174008424b90b2 0x96643e801084af 0x42130c8850021) (w 0x8c03f426384ea 0x7060e0801080ff 0x42135c2a10021 0x56400842759b96)) (q (w 0xa0e487801082b3 0x42146c3f30021 0x3f4008429b8b12 0x916122801081fb) (w 0x42150cc410021 0x45400842a5859e 0xade2918010822b 0x4215cc8570021))) (q (q (w 0xc4c00842bf88ea 0xb3e4ba80108597 0x42000c0230001 0x10e40084313863e) (w 0x9461288010863f 0x42194c4c30021 0xc008432b8a02 0xc8e19180108007)) (q (w 0x421a3c6130021 0x23d400841a98352 0xd3e53080108697 0x4207cc0f90021) (w 0x31400841418282 0x91e1238010818b 0x4215ec2bd0021 0xd7c00843519256))))) (q (q (q (q (w 0xda62b8801086bf 0x11f2008c0610021 0x8c01640618046 0x8e01180a2805b) (w 0x28e07180350249 0x70c0c0807f0159 0x160c1c58091010a 0x207c32d82970692)) (q (w 0x1d2c38887910162 0x5841a285c70256 0xd4051814501b2 0x3a203fc0e3023e) (w 0x24f42674091839e 0xa602380290056 0x4f2015c5f50279 0x89404840a3810a))) (q (q (w 0x1af41e380328123 0x2d3c3a087510e92 0x19d405180930172 0x15141a48583068a) (w 0x304401a808300fe 0xcc0158a1a8067 0x14ec20d402b80fe 0xd242c180e50fe6)) (q (w 0x2e42e281288067 0xcc035819508be 0xd242c185290852 0x263c3f980b88067) (w 0x1fe3a0868d09c2 0x44051c98f0171 0x10a403f80330e96 0x1ac41a286670692)))) (q (q (q (w 0xb2019c0350056 0x1ff445285c50096 0x1c443eb87e90ff6 0xb61a485830e96) (w 0x36ea019c0330aa1 0xb5c14f826f04fa 0x1f1419d848080ff 0x18ec16b807f0522)) (q (w 0x15142cb811f0732 0xd421480330042 0x6540b440338056 0x1a1c358407f88be) (w 0x39605c892d01c7 0x2e2019c03313e1 0x11aa092c09307d6 0x4a63c687951ae2))) (q (q (w 0x199c09482e10d19 0x1fcc2a284e1068a 0x392094c4290022 0xac01a81290a8a) (w 0xb840a640e5824a 0x1fac406835704be 0x13dc0b4806b010a 0xd42148011002e)) (q (w 0xae07281250056 0x2141e085c51445 0x160c05c834700d6 0xac05c859d0692) (w 0xae019812501ca 0xce0fe80f70395 0xac01ac4cd13e1 0x3960b882d28057)))))) (q (q (q (q (q (w 0x1e5207bc91d0771 0xd7437c87ed09e6 0x49605c88cd122e 0x24f43a883270991) (w 0x4ae40b82088253 0x171401c833f0df5 0x5862a3802a829b 0x171c12a80ad10d9)) (q (w 0x1ac1a48583068a 0x9ba0e7c12b0303 0x7f6010893b0d12 0x19c43684551279) (w 0x9c40fa82550bba 0xd142e3826905b2 0x2e40108139023e 0xa440d5821d1306))) (q (q (w 0x8416b81930416 0x70a0c9c1cf032a 0x1fb20d5c7c5101e 0x19343f7421d8bee) (w 0x151c112c21d09c6 0xd9c31e8659099e 0xac0c982a905de 0x73c0ca81770272)) (q (w 0x1f0c40d87868327 0x214c09287410dd6 0xaa403f82ef0172 0x82c0c9826b01ca) (w 0x4e421481cf032a 0x9144fe407f8056 0x624181823681cb 0x1fc0c0813c824b)))) (q (q (q (w 0x73e40b81c48327 0xac03f8193024a 0x1fc2a5802a80ff 0x160c0a683c080ff) (w 0x23cc3e641258692 0xc08181cc829b 0x714072824d045a 0xa3411b816f045e)) (q (w 0x1fa001c1390516 0x3bc0d540e5899a 0x96c0b581770662 0x152c1b386590206) (w 0xaa4177811f0a8e 0x3be00189070006 0x3be077810302cd 0x151c0c7824b0f91))) (q (q (w 0x8bc09541938a96 0x64c077816f02e2 0xac07280030852 0x99c0eb400380fe) (w 0xc11b81950206 0x14c18f40e580fe 0x3be1a2860d030a 0x7120c2c33f0d91)) (q (w 0x6141f480ef0456 0x5c4117816118ba 0x133404280e502de 0xac2a580030206) (w 0x2154521400380fe 0x14140b5800d183a 0x6741bc874a801b 0x6a401080908057))))) (q (q (q (q (w 0x396170878880ff 0x3be08f81391145 0x586035863910bd 0x1d1c39f81530e75) (w 0x4b4315810e82d7 0x1d2c05880a909fa 0xbb438887d70fd2 0x219c163850700f6)) (q (w 0x223421583130732 0x217c1a48583015a 0x1ee0a280830006 0x1fe09c816100fd) (w 0x2c61a485830ba9 0x1d2417384990345 0xed434387430e96 0x246409080b10d0a))) (q (q (w 0x141c04980b906e2 0xb9c48c81a28163 0x1bec1968371069a 0x2c437a86ed104a) (w 0x141c001807b00fe 0x87a03dc1450106 0x1ec4f8407f9b1a 0x6f4605835280f7)) (q (w 0x95405c803b12c6 0x160c4338b4f015e 0x10741a483990ba2 0x1d0404185450626) (w 0x2c603d87c30dd6 0x2e406d84b70b89 0xfa4049823f0476 0x1bac04185450f9a)))) (q (q (q (w 0x160c3d687090f7e 0xc1a485d11452 0xfa2049c07b0e82 0x15143e688a30046) (w 0x160c51480930142 0x20c05883490ba2 0x1eb43df86eb0e82 0x4f203dc00300f6)) (q (w 0x10ac11040938272 0x36e45e87508163 0xec4191806b00f9 0x1f62a380db03aa) (w 0x1a1402185d11bed 0x1d0c3a7873f0692 0x11dc25a80db00fa 0xc03d86b10a8e))) (q (q (w 0x10e03d854b0d02 0x1ea03ec2f10cb5 0x47c03e410f8a8e 0xcc419b821d0fea) (w 0x158a03ec04304f6 0x123c2e889cb1bea 0xba41a4849b06c6 0x1cfc3a883e50d0a)) (q (w 0x1bfc3a187490e9e 0xc021810f00fa 0x2ac418a848e80fb 0xb5c24d82910ac6) (w 0x6841748a290346 0x200c48887f50d0a 0x1f7c38a83310f76 0xd142e8867504f6))))))) (q (q (q (w 0xc021810f0692 0x37d4556407d80fa 0xd8c101848f0ba2 0x1a141da82e90692) (w 0x1b7c3a7873f0ea2 0x43c03e86ff0e86 0x1f603d854b0006 0x1ec03e854b0d01)) (q (w 0xcf45e08aac80fb 0x1ed43de8379083e 0x1eec38387af0f66 0xd242e8873f0f0a) (w 0xe6443383450c1a 0x28417e80608243 0x1e543fa821d11be 0xd242c1827b1222))) (q (w 0x4b609083990c76 0xa4c0a18599025d 0xc9c0b580a1067a 0x1d243a7873b0ea2) (w 0x160c090812d0e86 0x18ec1a2860d0692 0x12d8732 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1992482575181083197450),(1,1035951074295660590),(4,129208120172658),(6,981902928078856238),(7,9150643533480057020530),(8,131955824672880),(9,58830448975883),(10,9298276019117369335895),(11,986406528108871734),(12,995415378846400626),(13,9298240006267967209613),(14,10671480878),(16,13892706350),(17,37782621486516772542939146),(18,1080963976328511545),(19,129207314800686),(20,916146359717950851494646571027),(21,792357796324535974614384074812),(22,5111781310923741994320526026924063),(23,32946918352193784280997898),(25,136901479964718),(26,16107962551),(28,1277980),(30,55009703870686927526289433),(31,238050978684959),(33,8671005665715301892142),(36,284756435760206055206260326431),(40,9298276019114752237646),(43,76171514154720070678315063),(48,896300930824261719804348612618),(54,120404174102559),(55,21475860509),(56,1116992773749702686),(57,9335169514414970069149),(58,58830449008651),(59,7140032177227444083076548151484503),(60,824258247879999602),(61,8855473106452397408302),(62,8486511194034593316910),(63,623994323983120703967422169130),(64,10671595675),(65,136355549806774),(66,14698127515),(67,14698143899),(68,74962071826276326110314610),(70,623996742056120814831286444074),(71,136903627808882),(72,810741401750978606),(73,1058445978325901358),(74,4464634536726975152184),(75,12215115830),(76,3758350358),(77,30790016819225),(78,1441290435867672631),(79,119309226369078),(80,157236269932555),(81,238058629160991),(83,623996742056138889707431813226),(84,253974),(85,129207717257262),(86,19193389082),(87,19193389078),(88,8671005662418377269294),(89,70730204155700334916419614),(90,309518863618569955962345816098),(91,127008761307182),(92,1753174),(94,136354475016247),(95,7464236255425580095622086169927714),(98,123705729720470),(101,67707815720608279634845846),(102,70730425570698803507068954),(105,109415830383344830013825059),(106,1657490696711823391),(107,74962256289203563610906721),(108,623994323983120713863026966570),(109,138555109589116),(110,914293953456300074),(112,1049437680767713326),(113,1116992773749923895),(114,113257281790049),(115,1024045),(116,12081004712),(119,623994323614131779301460934702),(121,166033168457775),(122,481941791085092943),(123,1117015865104793660),(124,14429708334),(125,127004935774254),(126,12281856078),(127,1040455771018895529),(129,12282290222),(130,127005875298350),(131,15503515694),(134,1612345298024603689),(135,9335088452368845750318),(136,544983387694620703),(137,127006882013353),(138,100615649935474),(141,127558852665390),(142,9150666051479267647654),(144,41875712484232015274629128871364796506),(145,2454453842597533747583974833225746),(146,9297978755153683734554),(147,871585959134110393701902245966),(148,7505115550092952816780514607906870),(149,1458330),(150,343045836670828669129761823714220412616735),(152,66194555382124061787873326),(153,11611234350),(154,596758131408097923638817374322),(155,15772000427),(156,15771983918),(157,1139533864852963382),(158,100066967896179),(159,309521584070644009649606238299),(160,1040449172338008110),(163,8892339567504493609014),(164,833264898251276334),(165,68010010345069779467100183),(166,1135030261869445181),(167,4868347823491056700655860959764522),(169,109412029908202684592807978),(170,9298240006267967193242),(171,87421711753262),(172,128654807089199),(174,623969536612966538943433883678),(177,37783138171019262444625990),(178,94019452526638),(179,96768433111086),(180,8634062633025789968498),(182,93469629595694),(183,132503030833198),(184,132503030800430),(185,50583642456090),(188,113810192195737),(189,12765664863547799822362),(190,12282405043),(191,9298194909241348546659),(192,136351656951963),(193,131955221250102),(195,1378164161628233746),(196,12148170866),(197,6937208072120736654353789046415415),(198,12685058205),(199,12282388594),(200,138554572505200),(202,12013887643),(203,1558296054712647754),(204,7464513553994379998260925821190178),(210,97024377391585950889074710),(211,1135043455740772409),(212,12148097178),(214,450585),(215,1585333595798208599),(216,1058472921126330575),(217,6936868843000473018281953585455155),(218,1630431714076123171),(219,7859263338288086687922),(220,4612194984565754224674),(224,1135043460707311730),(225,66194370739048437453832234),(226,12617924778),(227,309519468376650186456838889506),(228,127558852591662),(229,136901547188390),(231,1458346),(233,13892837530),(234,14361747487),(237,12617859226),(241,103915862712367),(242,16712073422),(243,1540279456911376406),(244,58488567363354082089614506812867100697),(245,1085494517078237230),(246,19194404895),(249,8855477605104021061746),(250,16644489368),(254,120410752016430),(255,1121496924475826326),(256,123151745146911),(258,3758481446),(260,12617924762),(261,12685041835),(262,1040455772025577518),(263,1022413883913125934),(264,100616455241842),(265,9298276030116445962354),(266,12349530226),(267,30239120154649),(268,15100985398),(269,136904365744242),(272,1058470171877425198),(273,129203757498414),(274,76171477274750962438660195),(275,139102919147677),(276,71032915316054894205812850),(279,100617327837352),(280,61057469068393686743040046),(281,134155586691186),(282,101167352037490),(283,11812552750),(284,134154512949362),(286,127005002817582),(289,136903292002418),(290,139103456174248),(291,8375578500523533156398),(292,15503843374),(295,1085494515131858990),(296,12282224686),(299,1058449278807416946),(300,139103388999794),(301,118209782366254),(302,5111721883151878844492222063902798),(304,1135031363327942770),(305,1022418831782789166),(307,11812397102),(309,846769099258085422),(310,96768365805614),(311,14228750536),(314,10738720925),(315,113254932537375),(316,113810863341614),(317,991287),(319,100060860112927),(320,74962256293718160435380270),(321,846776797584769139),(326,986388935117963421),(327,8265105228602035347534),(332,4746623644122356301449358861582367),(333,129203958825006),(334,2150183033501095941553142800572443),(336,139103993348269),(338,8892154900677513232430),(339,121510666289355),(340,1053962723422486682),(341,463901001343246358),(343,127008761372718),(344,1040450275608231982),(345,127558852730926),(346,101167351906350),(347,132506923581613),(348,12282093682),(349,131953610391664),(350,12282314866),(351,13356163186),(352,1540279456911474710),(353,963870386419859479),(354,827016490425869025854142144582),(356,131953677172782),(357,129205972090926),(358,1040432681274720302),(359,1049439330035351702),(360,87421510426670),(362,127243907139973097386860582),(367,9150666050928169631791),(373,4026785814),(377,511825889608668849076150633836966855770166),(380,238056548720663),(381,120410416078894),(383,12470404365078758055954),(384,65289927034732198289334346),(385,132503232192558),(387,118211795902578),(388,120410819158130),(389,120410953375858),(391,8855473106452396498983),(392,119311441690777),(393,1135039063265132590),(395,9298276029017134923869),(396,136903627759820),(397,3514715),(398,113810863284270),(400,132506655146030),(402,8855473083357954695207),(403,9150404784419448447030),(404,1017933376915955826),(405,132503433486382),(406,8855491084563197567006),(407,25841073643542),(408,136349039394862),(409,981897976048525402),(411,13892927534),(412,1121523314097201198),(414,123323420671536547930841167),(415,1024029),(416,1117021915707228206),(417,563016481593032760),(418,413),(419,1392794),(420,432),(421,1139539910623338610),(422,6510313560),(423,120408470012063),(424,120407194779790),(426,981902929555538035),(429,123705729687598),(431,129202952192046),(432,203417369485362),(434,123323420671525002857250841),(435,420),(436,1499250),(437,1035911480870297624),(438,1080950779504525359),(444,175929981108279),(448,47834259308566),(450,986406526230118514),(456,111829918476949987696984103),(458,522480784801194034),(459,428),(460,424),(465,175938504933528),(467,1058472919313989746),(470,1035914779405180958),(472,136354072313911),(476,491576),(477,486447589735653418),(478,68725987016733),(479,614090803299830722698792345687),(481,2454453842597533747583974833225755),(482,63779392733266),(485,1135020366264647741),(486,1035927980456927262),(499,563016481593065532),(500,60),(502,517972787932512298),(503,6912663599),(507,136353267761230),(509,106394770402106484743479383),(510,15503999119),(516,94011398545434),(518,623996741465770981068261556284),(520,1747451637511463003),(522,106394770402113085169139809),(523,132501755330590),(524,9150593986729276547159),(525,990912328974418034),(531,129208120270962),(532,15705358563),(533,15436898419),(534,15705333875),(542,1013431426891849943),(544,3691307031),(545,14351976735605900140554),(551,56),(562,1621357445551800360),(567,1117015867252736089),(569,1117020816129196200),(573,981902930159517811),(575,1040432681274703918),(577,335897),(579,224852409729034),(580,213311967363148),(583,224307083640908),(585,213857293451274),(597,9298167939323382153304),(599,1589825647197569055),(600,76171219020335035855536300),(603,1824007879146070043),(606,8855256894083166822423),(610,8264961083723387428887),(614,1695927),(616,134705409581170),(617,70729761325728686972256298),(618,124808731189362),(620,134155586650226),(621,134154512908402),(629,385066),(631,950307905725521942),(634,50032745373715),(654,7895918098815776399390),(656,1017933376915914866),(658,3691241497),(667,968389379277144214),(668,12618117929805699014681),(673,15052993577442018517068),(682,16980508878),(683,54978735783967),(684,284758551601791844287769075746),(687,176478126571608),(688,37782621648672198859489314),(689,15089887040847405711394),(690,8120664119),(691,1117024664487215150),(692,1548344),(693,3514655),(695,136904298913999),(697,25841342078998),(700,3383583),(704,824246703410585742),(705,3547423),(707,385062),(710,569518312424578215683681878046),(711,12415524902),(714,123617277286604794686144546),(722,3547439),(724,9150593966938469425174),(726,3350835),(731,972895729361354905),(734,563016480385097815),(736,21475287065),(738,1288077325875011610),(742,1950215881095503903),(744,3547457),(747,20267261987),(755,517964540790104090),(758,3514703),(760,3187027),(762,1269791),(764,3514711),(767,1058472916629209118),(769,13893157023),(771,185),(773,13893189791),(778,15772377295),(781,1585335794821455960),(797,3481963),(798,63779392602162),(805,7896026205551489122335),(809,16107610289),(812,3449203),(815,4612167953620597465117),(817,15503999127),(821,12282306713),(828,14430101663),(830,129206173704365),(832,136354475720800),(834,68725987041368),(835,5838921759),(839,124259109585010),(848,111829881547431942942285874),(856,136351656951838),(871,83016886444082),(872,1062978720179241074),(878,1017933926604423282),(905,1058473471284658290),(915,138553498501233),(916,113261912268854),(922,47832447205401),(974,1666451723256750181),(1005,129208187412594),(1013,120411020517490),(1028,1117005965339533409),(1030,1121516718168154226),(1031,8634112177563386011744),(1033,8855446079355061403737),(1035,189),(1038,9150621011627119288416),(1039,1441290435331063920),(1040,3547192),(1042,9298167939323516395550),(1045,16711942350),(1048,14497276111),(1055,70730646661362233630933022),(1073,66528238829624),(1074,123159128227894),(1075,3481959),(1078,1116992773749678110),(1081,127008761372879),(1082,8043600154838469697559),(1084,10552465451750861160479),(1102,100617193595030),(1104,8486511180284925698087),(1106,1117024661197946937),(1110,968374535870169230),(1111,1396182408629731366),(1118,138555109113911),(1121,986405979695562867),(1124,3514721),(1129,1116992773615460380),(1130,1116979579207491614),(1135,481935743771099215),(1140,69521499588903459315114023),(1142,3481903),(1144,76171182131347190535766170),(1145,1008892086827352125),(1154,3449175),(1155,8634062632476034154611),(1160,9298276025712023183453),(1163,9150593984536427307062),(1166,1117015865104793657),(1170,9150296712869919252510),(1172,981897978934206552),(1174,1080987069697146934),(1175,1058473471284396146),(1182,8634112154473641828406),(1196,8633787858466026315806),(1197,9298194903193631940710),(1200,116560246309013),(1203,138553096110170),(1205,3481969),(1207,1135030266030686301),(1209,1117015867454496920),(1213,56628607377455),(1217,14430101646),(1225,127008023109791),(1228,1080990368231374945),(1236,9298275992726473170974),(1240,1135000575055970365),(1242,12684976175),(1245,1085494518957351078),(1246,13651153631026661179442),(1250,30239120105494),(1253,175930250043445),(1272,16107962574),(1273,1008893185533534238),(1275,21475827767),(1279,30239925411862),(1287,131956429406286),(1293,1080987069696950302),(1297,1080977170870575134),(1307,113810661957786),(1320,136351858401432),(1349,131955221053470),(1353,13208413754460270772294),(1366,15089999657227509891106),(1368,563003285842837578),(1381,1040449725517127830),(1384,13825916982),(1413,20268277807),(1418,3547447),(1422,14497276114),(1425,927827293534691389),(1428,1058466873409683661),(1435,972895730301067417),(1447,157236001693727),(1451,1135043461982617789),(1461,4243215057748501389391),(1478,14430126223),(1498,1040451924875927757),(1501,1657393389933256808),(1504,13208413748962376736809),(1507,113810125045910),(1519,136351656902713),(1537,544997684231733304),(1538,118761685434511),(1542,139098825031710),(1544,131956429013022),(1547,355810211635912726),(1551,571996609764109550677930729494),(1561,128107534688406),(1565,138552290541665),(1573,128656685744225),(1574,1013397337601654926),(1583,127008761258153),(1589,119860592648282),(1608,12765628834750780792858),(1611,9298140884736309698590),(1613,131951999180830),(1641,124806650757288),(1664,12349530255),(1681,8486430115490425069607),(1683,8265123242997524987979),(1689,1035926881885814886),(1691,9150620988537844391975),(1713,128658095661223),(1720,1117005969499996217),(1724,100617260679327),(1735,911200040096166714914433204321),(1746,1117024662808625249),(1753,1053955570086527073),(1764,5301854230),(1785,824246153520562329),(1790,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x256419e8bc10b29 0x1bc437c86fb0dca 0x4b436f86db0dda 0xe6443383450c1a) (w 0x10c03e8003021e 0x3c40c388ae825b 0x2a455685ad008e 0x1ef41bc833d1396)) (q (w 0x1eec38387af0f66 0xd2458a85d10f0a 0x1222023c3450c1a 0x324446f83150886) (w 0x1fd434280a105ba 0x1c5440189110f2a 0x160c023827b0fbe 0x11e1cb831b0692))) (q (q (w 0x13d4558835d0245 0x1d4414a82dd0d0a 0x1d243a7873f0e76 0xf0a023c0470e86) (w 0x37f41a681af05ba 0x1ba464b86e50166 0x4b402386ed0df2 0xd141cb860d0636)) (q (w 0x10c03e8003021e 0x10e03d854b0d02 0x10ac1108047899a 0x10c09c82bd0006) (w 0x1f619982c880f7 0x122059c05f06a9 0x2cc1708783077e 0x107c0698a9304e2)))) (q (q (q (w 0x3941cc863b10ce 0xb2440489990592 0xb245118db300fa 0x1e0c1ae804880fb) (w 0xbd446f40498e06 0x121c249848f0822 0x6d416e80a109ea 0x312c6358049052a)) (q (w 0x18ec1a485830f3a 0x1261b386590732 0x96c0068171045d 0x14742c6400d8656) (w 0x5b2006c00d0092 0x1fd40a9811f0206 0xcc43f687bb0f2a 0x1f400683990c76))) (q (q (w 0x11c03d80430006 0x13d40508060801b 0x1f144078d270f0e 0x18ec00686eb0f5a) (w 0x11c1a483990b06 0xca2006c00300f6 0x10a4006818f04b6 0xe021800300f6)) (q (w 0x362a2854b0625 0xc2a582ed0591 0x7e40e540478086 0xcc099816501d2) (w 0xfa408680228093 0x3641cc8867089e 0x203c03a87bf0f9a 0x1bac2a587c30f8a))))) (q (q (q (q (w 0x10ac0068545008e 0xe02183690006 0xa006c0870125 0x21c483802385f6) (w 0x3600180f9001a 0x10e00f82cb0c05 0xedc2f340478162 0x1ac04b80b90762)) (q (w 0x2c5e380810072 0xc07c800d0c06 0x1860018097017a 0x151c6d2827b1259) (w 0x1fd409f87f680eb 0x25bc0ab818a80f7 0x1ec14a88df1562 0x12d409082f70252))) (q (q (w 0x2e403a812700ee 0x1e741a2860d120a 0x3e402383670cb2 0x1a8417b81b280eb) (w 0x1eb43e2878704e6 0x196403a87410f86 0x2e40308367120a 0xc07c800d008e)) (q (w 0x11e00e835e801b 0x21c07c82d108dd 0x21c07c80b90262 0xb4435240618006) (w 0x2e41b389050a72 0x1f2c3a0800301f2 0x1f0c3c3827300eb 0x3e405c802300c2)))) (q (q (q (w 0xa030c003010e 0xa9c2a040778086 0x134466984ad0cfa 0x1ee12281c50312) (w 0xcd4433844d0fd9 0x1a140b9839906ba 0x25bc34083b101b6 0x88c14d80eb00f6)) (q (w 0x1dc110841d003a 0x11c0358081046e 0x3e405c80970272 0x11e030800d0006) (w 0x2f1c21481950a41 0xc7430180f90016 0xc0068061008e 0x5dc2b48208801b))) (q (q (w 0xb440608bdf0d9e 0x3409d8077803a 0xd74494407b8006 0x1b5c1db8c9080fb) (w 0x1f43dd87f50f2a 0xc6c03d806b0102 0x18407c80b9072e 0x1ee0018047001a)) (q (w 0x1eb43e280f50f0d 0x3e405c807b0f86 0x11c00680610006 0x18603b8002808f) (w 0x25c030808107f5 0x11c1a2860d0172 0x18600180f9001a 0x9cc479808100e9)))))) (q (q (q (q (q (w 0x1f0c3c380f70f9a 0x2e4006804700c2 0xf12006c00301f2 0xbdc5b584470a12) (w 0xe64194841f10ce 0x9cc3d684290f8a 0xa023c79b0f86 0x20ac006c00d04a2)) (q (w 0x182011c02300c3 0x3203ac00303a6 0x374305400d8a8a 0x2e42f387b30f6a) (w 0x148418e811f01f2 0xc740ca800d12de 0x8c07c80430852 0xc03a808100d6))) (q (q (w 0x54411b400380c2 0xfb44ad814e801b 0x18ec4c180a70902 0xa442a4854f0732) (w 0x8409e82d7023e 0x5fa011c003004e 0x8240bb81c3137a 0x29c046802b0456)) (q (w 0xd9c32c83450b8e 0xaa417785490a9e 0x8c09e811f0272 0xc241d440238006) (w 0x9e00181fd07a2 0xc2c20d843d1639 0x6a4048402b8006 0x1865ab84d88087)))) (q (q (q (w 0x1ac403acb4f0305 0x2e42a783970ad6 0xc01180270056 0x15242a783128047) (w 0x152400140278856 0x1bc40ae86f280ef 0x1f613d821880f7 0xc01380a7011a)) (q (w 0xc2a78077023e 0x8c42694027868e 0xe5c2b58074811b 0x38c10c40758172) (w 0x8416c82850172 0x2343a840218006 0x82c030408d8e7e 0x2a4003814a8123))) (q (q (w 0x234001826704da 0x84c183809104d6 0x84156811f0022 0x9c09c842900ee) (w 0x75404640938046 0x9c04980b9005a 0x841568077023e 0xeea016c1390046)) (q (w 0x1bec37286e9065a 0x3244b0408d8de6 0xdd402a85b700ce 0x9ac10481190746) (w 0x28c10983070122 0x84046802d0432 0x1dc1a283490b8e 0x47c01380230006))))) (q (q (q (q (w 0xc2a781390852 0x1ec37a4021868e 0x860c080208047 0x82013c0610389) (w 0xa010c0030a9a 0x15340fa802106b6 0x2ac00140218006 0x1334010402d8042)) (q (w 0x133c112863c80c3 0xaa412d82ef02ee 0xd9c32c80030a92 0x702015c0210056) (w 0x10a40108077120e 0xae01680610056 0x8402f86070569 0xca4172807e80bf))) (q (q (w 0x10a408f807700be 0x84164802d00c2 0xc2a683470056 0x7b4015c0030a9e) (w 0x15ac08f80770046 0x1dc0e0802d072e 0x153c01684290042 0x17e0e780238006)) (q (w 0xaa030c9a9107d 0x17c0bb80610bea 0x9a02fc02d00ee 0x1dc02f818f0d1e) (w 0x8c01684290042 0x35e2001c0030a9a 0xc0158103032a 0x740b640238042)))) (q (q (q (w 0xc01081030046 0xa010c2490007 0x8e09c842d0ace 0x7cc144811304cd) (w 0x152403a808c804f 0x1354154802713e2 0x8c13582490ace 0xc08f81390416)) (q (w 0x9e09e80238256 0x36011800d03b5 0x3a407d82790aa9 0x9c0958189001a) (w 0x1542006c0230006 0x10c198800d00fa 0x1064255400d8046 0xc15789068047))) (q (q (w 0x1be2013c139085a 0xcfc401402b8d0e 0x1d4414c873a805b 0x1cfc32f86bc8087) (w 0x1b7c3a487510e76 0x34216832080bf 0x18609e81390006 0x1d4448b83bd0e81)) (q (w 0x153c12380390222 0x82411580710a8e 0x1c0f540678172 0xac3a74071849e) (w 0x2e4048807100ce 0x151c15481690612 0x4e4010800d0006 0x3a2015c0610412))))))) (q (q (q (q (q (q (w 0x1594016406780e2 0x19a016c03900be 0x8ac015802d031a 0x3400185470412) (w 0x8601081330272 0xc105807104d5 0x8600680610042 0x6a4181810702cd)) (q (w 0x604001800d0042 0x8609280b8801b 0x5ea015c4bf0391 0x11fa011c02312de) (w 0x414140811d01fe 0x9e405589f0805b 0xb4082842d0272 0x8d2016c003001a))) (q (q (w 0x34082802d0c0e 0x2c167402d8006 0x4cc2168453041a 0xc00681050272) (w 0xb3413189ba80bf 0x17c0b382a502de 0xc006802d020a 0xafc015826680bf)) (q (w 0x414016805f0422 0x1e42006c003001a 0x17b43248d8f058a 0x4e41cb834501de) (w 0x1ef45dd87b68057 0x12c1c082f70f6a 0xd1404686490086 0x9c05c845b04e2)))) (q (q (q (w 0x2dc157845308b2 0xc0068545020e 0x9e09c842d023e 0x151404282af0041) (w 0x9c0358139085a 0xaa013c00d0006 0x114c22c845b04e2 0x10b42a28107016e)) (q (w 0xc2a680270272 0x5441414027801a 0x1c19c81750ca6 0x9c083816d02ce) (w 0x32013c003001a 0xa1c4f8402b83ca 0x4cc016c0e90672 0xcdc001800d0a9a))) (q (q (w 0x205c135402b8056 0x9c015804381be 0xc3430381b680bf 0x147c32982b080c3) (w 0x63404280610566 0xac121805f0312 0x1860138003001a 0x184045830b0041)) (q (w 0xac121805f00d6 0x152c013800d0a8a 0x9e40f24021801a 0x72c0fc81490092) (w 0x840018105001a 0x9c0b780e8804f 0x7e40a4804902ce 0x8408280330396))))) (q (q (q (q (w 0x1032006c003001a 0x8f2010c7cd11e6 0x9e00680030266 0x2c4f88c4d0745) (w 0x7410780e90226 0x9241a285c70ace 0x340018027047a 0x742b3820f0ca6)) (q (w 0x2e0068003047a 0xc00680f90281 0x2c2a6802c8057 0xac02181330006) (w 0xb60068003047a 0x9c070811b13e1 0x74001800b0a9a 0x741078653001a))) (q (q (w 0x21c07c81950a42 0x8f4006802d0056 0x19a005c00d0006 0x8f400580030266) (w 0x247200ec003001a 0x232411583b907f6 0x6342a781d3072e 0x3e405c80df04d6)) (q (w 0xac2a3854b003a 0x33200ec00b001a 0x153c4b78249002a 0x7403580870102) (w 0xac2a3854b0682 0x3e400180b90016 0xe0068251001a 0xe64476830f02b5)))) (q (q (q (w 0x361f787ec8017 0x5637880f30dbd 0x23b41a2864901a9 0x1d0c2ab401d8732) (w 0x7400a40278dfe 0xdb200ac39911da 0xc00ac0150fae 0xa015c547003b)) (q (w 0x2d4289402d87de 0x138c0f083790216 0x1f3c3f687ef1a66 0x171c333802d0e1a) (w 0xadc01584b5068a 0x1b7a019c42b003a 0x10e37f87430aae 0xbfa019c0030066))) (q (q (w 0x18ac31885f1096e 0x144c31e831508ca 0x3b40de81bf0686 0x57c27183450cce) (w 0x2a45a780ad0052 0xe6447683970ad6 0x1fbc38683670cb2 0x12d4001802d0fda)) (q (w 0x14d2014c003075a 0x40cd83e7005e 0x15ac05680130062 0x19642658675072e) (w 0xc9c3a4834506ce 0x4a43a8893d0e9e 0xa437f87430dbe 0x7401983670cb2)))))) (q (q (q (q (q (w 0x600e854b0056 0x40d4811f09d5 0xe5c2b581ed0006 0xa000c003079a) (w 0xd842ab40138b0e 0xd9c32c8013037e 0x2a41a485a50bae 0x11040af40138006)) (q (w 0x4c2a286b0803b 0x72009c0030086 0xc1a480a90b4a 0x1ac42a58a8b003b) (w 0xd5c180401d803a 0xc5c3e58295069a 0x152c35840298f76 0x133c0df815e8057))) (q (q (w 0x21cc565841d05de 0x196401d804b0172 0xd241b380a90b4a 0xb6000801d0006) (w 0x72017c1b11821 0x6ec1ca40318c2a 0x94c227852d02be 0xd242d285d10372)) (q (w 0xbc37380310dd2 0x7421f80030dea 0x400986fb0db6 0x21b404a402f805a) (w 0x20941ab89a90df2 0x6c4418854b0dd6 0xb400e80130002 0x105a00ec031005e)))) (q (q (q (w 0x4c37d86eb0b7a 0x1ba400e86e7005e 0xbc2a7802d0062 0x1bd419681b8803b) (w 0x7400086db087e 0xac009802d0df6 0xae568801d805a 0x179c1ac829d032d)) (q (w 0xed434282f705ce 0x1d0c36f86150e7e 0x2e41cb831b058e 0x1d4404f802b1062) (w 0xb623b8013003a 0x7401682190e81 0x118c2b081ae805b 0x9541f484b9017e))) (q (q (w 0xd242e883971192 0x1d0424c83450c92 0x1d2c3a186ff087e 0x1d4404f88310172) (w 0x1d2c01682190e92 0x74000802b0026 0x245c17981ae805b 0x153c3a780b90e82)) (q (w 0x152c1a2860d0cce 0xac418802d096a 0x4c00e809f0ea2 0x89a000c001087e) (w 0xbe46e4401380e6 0x3ac2c7401d8692 0xb655683648057 0x2fa017c5830b99))))) (q (q (q (q (w 0xd1422783e90c92 0x400e82768063 0xce545801d8006 0xb740f4802d0771) (w 0xca016c3971192 0x151c01940438a96 0x158c19e86ea8093 0x113c11f81ef0a9e)) (q (w 0x12437d89cb07d2 0xe5c1a488c90ba2 0x1b9437686db0066 0x7600e80430df2) (w 0xbe001802f0691 0x10c421984b90fad 0x4266801c8067 0xd3c4da82088003))) (q (q (w 0xf2c170814c803b 0x4f2021c19107d2 0xb6c22c842d0916 0x41438a37003e) (w 0x47c005401f93e2 0x2e00f8003027a 0x259a00fc05b08f5 0x2e42a2896f0bce)) (q (w 0x20403589f1003e 0x1334000800b010e 0x2e01a808313e2 0x16940018b0b0279) (w 0x151c005401f8692 0x18f41718050806b 0x2e340eb82ef02ee 0x1744568547000a)))) (q (q (q (w 0x7c00580010a96 0x11b414683fa8093 0xff422b80b90916 0x144202ec005000e) (w 0x1e0c0bb835d0722 0x743ca80510f1a 0x196402e82e302be 0xd9c46485a50cce)) (q (w 0xd41cb8349068a 0x12402c88c30182 0x2c000854b0006 0x37cc1fd401d803e) (w 0x4fc3d54049882a 0x151c02487990f52 0xd9c46486590f3a 0x3040038355072e))) (q (q (w 0x11dc25a801d00b2 0x7c00580010a96 0x7c46f986a4803b 0x1f3419f844f0d92) (w 0x152c00e87cb006a 0x7600f800b0002 0x2944619889d0961 0x152c4b98389040e)) (q (w 0xc140be8d0100c6 0x56406080bb180a 0xd402c82a9120e 0x7c00580010006) (w 0x11c3e54051803a 0x25bc2ac40478f0e 0x37cc3c187990f42 0x232420a80491896)))))))) (q (q (q (q (q (q (q (w 0xd242d285d7072e 0x11c1b386590f3a 0x1c1aa854b07fa 0x1442a380590182) (w 0xc00f801d085a 0x2003c00b0002 0x30ea003c00703a6 0x151c01083e91646)) (q (w 0x1c04380810a96 0x8a00ec0010016 0x1ac005854b006a 0x2e41cb831b0102) (w 0x7433c80008017 0x1c043800a803b 0x57a003c01d0002 0x2e1a485a5061e))) (q (q (w 0x1a00ec549000d 0x47c4d840218a9a 0x3142a483e909d6 0x4003801f00b2) (w 0xb94452401f8006 0x113c19f81a68047 0x8400e80810072 0x86201ac001003e)) (q (w 0x94c4698241117a 0x11e1a485d1089e 0x1940e6837d12c1 0x14023860700d2) (w 0x8400e804d189a 0xd4063801f0102 0x113a000c0070002 0x452002c3f70046)))) (q (q (q (w 0x2bc056803b00d6 0x66436840078002 0x47c0a1819f12d6 0x15cc175857f01a2) (w 0x10fc00080af182e 0x77c39d401d8006 0x74012401f8d3e 0xb0c2ff864b003e)) (q (w 0x141c2a580010012 0x3a423687da8043 0x13bc21382b7001e 0x845ef864a801f) (w 0x8600080090bfe 0x15e443c88e90409 0x8450d82550b8e 0x8e00080110006))) (q (q (w 0x7c012c27f0005 0x1a4c0ef86de806b 0x8e0118035008f 0xc01ac04106d5) (w 0x5c01e88748083 0x402087410d32 0x348c10b40178132 0xc00b869f0e76)) (q (w 0x1b7c4bd86f0802f 0x2f7a00bc003002e 0x8401180170a96 0x1b7c15586f0802f) (w 0x8e00180990d26 0x8c00f8dc9008d 0x5e01080170586 0x5c227854d17bd))))) (q (q (q (q (w 0x109c1308214802f 0x410a40218002 0xf600083688047 0xb9407e4017802e) (w 0x1cec00f809a8083 0x1b7a00fc0250d3e 0x7c012c693035a 0x3f44f98c0c803f)) (q (w 0xe5c2b580070002 0x39c0164047803e 0x1bac24180470df6 0x1c36d86ed0d26) (w 0x407e83970ad6 0x1040084007803e 0x1c00f80010a9e 0x1e2a68006805b))) (q (q (w 0x842020c02f003d 0xbbc160803b1ac6 0x13842fc84db0466 0x23544928863072e) (w 0x10437380070df2 0x5c00f818f005a 0x400440078002 0x21c02d83848013)) (q (w 0x7e0408042802f 0x78c067801b0149 0x62401b8155026e 0x2ec29b812b09aa) (w 0x640018545011e 0x7c0008007002e 0x5e003854500b6 0x4dc1378c5f01d1)))) (q (q (q (w 0x55410d86dd0546 0x66000842711e2 0x1d0200dc3251389 0x5dc17086a50e6a) (w 0x7e04380b90256 0x1d2c35784bd0035 0x1c05c8003003e 0x1140d285c08037)) (q (w 0x1e1c34f873b051e 0x2e404380190036 0x6e00380170a8a 0x4dc07484710fb5) (w 0x109c11484270436 0x1d0445089c4803f 0xb600182e10d4a 0xaec01682e10989))) (q (q (w 0x1e1c147825c805b 0x151400d801f005a 0x5e00080170172 0x1f0c3e5881d05a9) (w 0x400187411142 0x9542e5800901ae 0x5c5ef80010022 0x14840ca82288037)) (q (w 0xff433183510182 0xa00fc001084e 0x5c003801f05be 0xb9400840178036) (w 0x1f32008ca0f0002 0x6e38487c50062 0x1c0c3cb80310f1d 0xb200dc01b05c2)))))) (q (q (q (q (q (w 0x151415d801b087e 0x4405c80170a0e 0x1e5c0e3878e8023 0x443c487030f0e) (w 0x42a282bb012e 0x152c0fa8017000e 0x142a6801183ea 0x742008c0110a9e)) (q (w 0x63c02c82110056 0x4400380010006 0xb1c07e81f4800f 0x151400080070023) (w 0x1924019803e802f 0x186a00dc3450692 0x1a54351801f895e 0x15c29286a50d4e))) (q (q (w 0xc645da856f0006 0x1d42015c83106ae 0x1d0c39f8741003e 0x3f4001802b0dfe) (w 0xc645da856f058e 0xae41883570002 0x2094375855f0b81 0xd5c01586930dbe)) (q (w 0x15bc18c8831176a 0x400382c701fa 0x2a40124017802e 0xb1c07e80170586) (w 0x9a00bc001000e 0x3f40548003006a 0x5c0038001058e 0x1c16380fd004a)))) (q (q (q (w 0x45c07440178002 0x148438983a70312 0x5c0fa4025850e 0x400382c701fa) (w 0x136428c892e802f 0x27fc4e2817701d6 0x1eda015c001084e 0x204c3e387fd0d0a)) (q (w 0xae022802a805b 0x12740ee8aad0a85 0x6e422783e90d0a 0x1a5435a86a50d46) (w 0x1854016802b0d4e 0x2e42a58545087e 0x1abc01886ac8057 0xac0d686950d6a))) (q (q (w 0x15342a28507087e 0x5c04b89930a96 0x400382c701fa 0x5c0008010802f) (w 0x3f40054011800e 0x440018001058e 0x7d42a5854d000e 0x400382c701fa)) (q (w 0x2e691832e800f 0x4637588a1065d 0x305a005c2e10015 0x1bd43c883250096) (w 0x203400340178006 0x43f5402b8002 0x78469b8c16805b 0xc02580991ae2))))) (q (q (q (q (w 0xd7460140318172 0x1bac37886f50df2 0x743cb403390da 0x171c12a881f00de) (w 0xe402585c50af2 0x640358085125a 0x151428380010bfe 0x4200cc02b0172)) (q (w 0xc02580170016 0x64015892d0172 0x474065400b9436 0x96407486630202) (w 0x109c00480890542 0x154400980070002 0xc441ee8b288023 0x1c000830b005a))) (q (q (w 0x24b401880328027 0x154400880130172 0x1e52005c6150016 0x79a008c04b1b92) (w 0x307c41082710bf6 0x4402581e106ba 0x16a400084270a96 0x2e400085ff0096)) (q (w 0x46005854b0012 0x2e4000800f0bfd 0x460088864801f 0xe1409a806b0811) (w 0xc003800100aa 0x1d4413981628027 0x1d0439d8747122e 0x4c05c81d50e86)))) (q (q (q (w 0x152c00885470002 0x2c2a586b10016 0x14c0ff400b8c2a 0x46000818f000e) (w 0x85433581f701d1 0x400885510696 0x11cc2604011800e 0xe9411c8b5704ca)) (q (w 0x12a412b849102a2 0x7dc08a8cd3026e 0x854029866b0382 0x442a3854b0042) (w 0x2e00380010016 0x2405c86870bfd 0x17fc00180270002 0x6c00140118002))) (q (q (w 0xc00880148027 0x9ec00680028023 0xb1c0178a1a801b 0x46000801101fa) (w 0xd7400740158a96 0x12c6e487870f2a 0x5400880090172 0x2413f873a8013)) (q (w 0x21cc01240098006 0x421382b70012 0x9a004c0110016 0x540048003001a) (w 0xaf2004c0150d62 0x7dc1308cd3026e 0x151c003802303f6 0x2600480110002))))))) (q (q (q (q (w 0x24005c54f0025 0x1b7c2ff83ac801b 0x360008003001a 0x242a7802f1935) (w 0x26000800d01fa 0x1bea006c54b0025 0x1b6c37a8545038e 0x1bac36f80010dda)) (q (w 0x152c004800d0de6 0x3e2a38012801b 0xc013800100d9 0x1fd401487948023) (w 0x34054803b04f6 0x26004800f0022 0xd342e389f71221 0x20c41ab8201068a))) (q (q (w 0x4400680030012 0x7a004c1d5001e 0x1bfc394883106ae 0x51c001873f0e86) (w 0x1d043a8873f076a 0x4c00780110012 0xe01e800d0d62 0x153435840098016)) (q (w 0xe01e80030012 0x261f482410e4d 0xc003817913e1 0x30c00480388017) (w 0xc2a280070016 0x2e06182748013 0x241a285c7103e 0x20c00180070a8a)))) (q (q (w 0x2e00580068013 0x1d42006c5470011 0x113c4698241013a 0xd242e882530016) (w 0x24001800d0a96 0x153c002854d0013 0x2406381790012 0x95a002c0070006)) (q (w 0x2cdc19484290ad2 0xafc084858100c6 0x7640fd80e90572 0x4540e88079010e) (w 0x140c7804f0422 0x380010006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h67 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4166,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R Z1442 u96 96),(R u63 Z2394 63),Z3738⟩,⟨Z647,(R u67 Z1781 67),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u67 Z953 67),Z2088,Z3001,Z3985⟩,⟨Z1251,Z2268,Z3465,Z4101⟩⟩,⟨⟨(R u67 Z345 67),Z1490,Z2511,Z3784⟩,⟨Z720,Z1881,Z2776,Z3929⟩,⟨Z1025,(R u34 Z2134 34),(R u128 Z3115 128),Z4023⟩,⟨(R u18 Z1303 18),Z2309,Z3540,Z4118⟩⟩,⟨⟨Z518,(R u32 Z1516 32),Z2597,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1948 98),(R (R Z2908 u104 104) u119 119),Z3947⟩,⟨Z1076,Z2185,(R Z3228 u125 125),Z4041⟩,⟨(R (R Z1363 u31 31) u59 59),Z2342,Z3593,Z4134⟩⟩,⟨⟨(R Z588 u16 16),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2656,Z3848⟩,⟨(R u82 Z909 82),(R u40 Z2019 40),Z2965,Z3965⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2233,Z3327,Z4059⟩,⟨(R u32 Z1401 32),Z2365,Z3642,Z4150⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1447,(R u63 Z2401 63),Z3752⟩,⟨(R (R Z665 u69 69) u73 73),(R u67 Z1792 67),Z2736,Z3883⟩,⟨(R u67 Z963 67),Z2096,Z3085,Z3999⟩,⟨Z1262,Z2275,Z3491,Z4106⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3792⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R Z1901 u69 69) u97 97),Z2783,Z3933⟩,⟨Z1038,(R u98 Z2152 98),Z3177,Z4027⟩,⟨(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3559,Z4122⟩⟩,⟨⟨Z525,Z1535,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z816,(R u40 Z1959 40),(R (R Z2933 u59 59) u61 61),Z3952⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),(R u128 (R u127 Z3293 127) 128),Z4045⟩,⟨Z1369,Z2348,Z3615,Z4138⟩⟩,⟨⟨(R Z616 u68 68),(R u98 Z1739 98),(R Z2673 u36 36),Z3859⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u8 Z2026 8) 40),Z2971,Z3971⟩,⟨(R (R Z1179 u95 95) u119 119),Z2242,Z3335,Z4063⟩,⟨(R u32 Z1406 32),Z2370,Z3670,Z4154⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z1464,(R u40 Z2446 40),Z3760⟩,⟨Z671,Z1852,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u18 Z985 18),(R (R Z2115 u73 73) u97 97),(R (R Z3092 u59 59) u64 64),Z4009⟩,⟨(R (R Z1282 u73 73) u81 81),Z2281,Z3500,Z4110⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R (R Z750 u7 7) u31 31),(R u40 (R u34 Z1906 34) 40),Z2804,Z3937⟩,⟨Z1046,Z2170,Z3197,Z4031⟩,⟨(R u82 Z1329 82),Z2330,Z3572,Z4126⟩⟩,⟨⟨Z545,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1984 u7 7) u55 55),Z2947,Z3956⟩,⟨(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),(R u128 (R Z3316 u96 96) 128),Z4049⟩,⟨(R (R Z1390 u95 95) u123 123),Z2356,Z3619,Z4142⟩⟩,⟨⟨Z624,Z1746,Z2682,Z3866⟩,⟨Z926,Z2065,Z2989,Z3975⟩,⟨Z1215,Z2254,Z3434,Z4083⟩,⟨(R u32 Z1413 32),Z2377,Z3697,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z1472 u61 61),(R u128 Z2480 128),Z3765⟩,⟨Z701,Z1872,Z2755,Z3923⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),(R u128 Z3108 128),Z4017⟩,⟨(R u18 Z1290 18),(R Z2299 u61 61),Z3525,Z4114⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1510,(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨Z761,(R u34 Z1922 34),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3941⟩,⟨Z1064,Z2175,(R (R Z3201 u61 61) u64 64),Z4036⟩,⟨Z1341,Z2335,Z3579,Z4130⟩⟩,⟨⟨(R u67 Z555 67),(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u18 Z891 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z1129,Z2224,Z3321,Z4055⟩,⟨Z1394,Z2361,Z3635,Z4146⟩⟩,⟨⟨Z632,Z1777,Z2706,Z3875⟩,⟨(R u67 Z949 67),Z2077,Z2994,Z3979⟩,⟨Z1236,Z2258,Z3460,Z4093⟩,⟨Z1424,(R u63 Z2385 63),Z3722,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4167,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R Z1443 u96 96),(R u63 Z2396 63),Z3739⟩,⟨Z648,Z1789,(R Z2725 u61 61),Z3880⟩,⟨(R u67 Z960 67),Z2089,Z3015,Z3993⟩,⟨Z1254,Z2270,Z3467,Z4103⟩⟩,⟨⟨Z346,(R (R Z1495 u95 95) u125 125),Z2512,Z3786⟩,⟨Z721,Z1886,Z2778,Z3930⟩,⟨Z1027,(R u98 Z2145 98),(R u128 Z3116 128),Z4024⟩,⟨(R u18 Z1306 18),Z2311,Z3542,Z4119⟩⟩,⟨⟨Z519,Z1532,Z2598,Z3816⟩,⟨Z804,(R u98 Z1950 98),Z2912,Z3949⟩,⟨(R u18 Z1081 18),(R Z2191 u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4042⟩,⟨(R (R Z1364 u31 31) u59 59),Z2343,Z3596,Z4135⟩⟩,⟨⟨Z610,(R u98 Z1735 98),Z2665,Z3849⟩,⟨(R u82 Z910 82),(R u40 (R u8 Z2020 8) 40),Z2966,Z3967⟩,⟨Z1156,Z2235,Z3328,Z4060⟩,⟨Z1402,Z2367,Z3644,Z4151⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1452,(R u63 Z2402 63),Z3756⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1827 98),Z2745,Z3884⟩,⟨Z970,Z2102,Z3086,Z4002⟩,⟨Z1265,Z2276,Z3493,Z4107⟩⟩,⟨⟨(R u1 Z421 1),Z1500,(R (R Z2538 u81 81) u97 97),Z3793⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1903 u69 69) u97 97),Z2787,Z3934⟩,⟨Z1039,(R u98 Z2154 98),Z3194,Z4028⟩,⟨(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3560,Z4123⟩⟩,⟨⟨Z531,Z1536,(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨(R (R Z827 u72 72) u96 96),(R u40 Z1960 40),(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨(R u82 Z1107 82),Z2198,(R u128 (R u127 Z3295 127) 128),Z4046⟩,⟨Z1370,Z2349,Z3616,Z4139⟩⟩,⟨⟨Z618,(R u98 Z1740 98),Z2679,Z3860⟩,⟨Z917,(R u40 (R u8 Z2027 8) 40),Z2972,Z3972⟩,⟨(R (R Z1180 u95 95) u119 119),Z2250,Z3337,Z4064⟩,⟨(R u32 Z1407 32),Z2371,Z3684,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3762⟩,⟨Z690,Z1860,(R Z2751 u125 125),Z3919⟩,⟨(R u82 Z997 82),Z2117,(R (R Z3093 u59 59) u64 64),Z4011⟩,⟨(R (R Z1285 u73 73) u81 81),Z2283,Z3506,Z4111⟩⟩,⟨⟨Z471,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z751,(R u34 Z1910 34),Z2805,Z3938⟩,⟨Z1051,Z2171,(R (R Z3198 u61 61) u64 64),Z4032⟩,⟨(R u82 Z1332 82),Z2331,Z3574,Z4127⟩⟩,⟨⟨(R u67 Z546 67),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2948,Z3957⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3317,Z4051⟩,⟨(R Z1391 u123 123),Z2357,Z3620,Z4143⟩⟩,⟨⟨Z628,Z1763,Z2697,Z3868⟩,⟨Z935,Z2067,Z2990,Z3976⟩,⟨(R (R Z1229 u72 72) u96 96),Z2255,Z3445,Z4085⟩,⟨Z1414,Z2378,Z3699,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z1473 u31 31) u61 61),(R (R Z2483 u104 104) u111 111),Z3771⟩,⟨Z707,Z1874,Z2762,Z3924⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),(R u128 Z3110 128),Z4018⟩,⟨(R u18 Z1293 18),(R Z2300 u61 61),Z3536,Z4115⟩⟩,⟨⟨Z512,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1936 98),(R u128 Z2896 128),Z3943⟩,⟨(R (R Z1070 u69 69) u81 81),Z2177,(R u128 Z3215 128),Z4038⟩,⟨Z1343,Z2337,Z3582,Z4131⟩⟩,⟨⟨(R u67 Z556 67),(R u34 (R u1 Z1666 1) 34),Z2647,Z3839⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2226,Z3323,Z4056⟩,⟨(R u32 Z1395 32),Z2362,Z3637,Z4147⟩⟩,⟨⟨Z633,Z1778,Z2707,Z3876⟩,⟨Z950,Z2080,Z2995,Z3980⟩,⟨Z1239,Z2259,Z3462,Z4095⟩,⟨Z1428,(R u63 Z2388 63),Z3724,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1445 u96 96),(R u63 Z2398 63),Z3741⟩,⟨Z654,(R u67 Z1790 67),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z961,Z2091,Z3017,Z3995⟩,⟨Z1256,Z2271,Z3488,Z4104⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1496 u95 95) u125 125),Z2513,Z3787⟩,⟨Z722,Z1892,Z2781,Z3931⟩,⟨Z1032,(R u98 Z2148 98),Z3117,Z4025⟩,⟨Z1311,Z2320,Z3543,Z4120⟩⟩,⟨⟨Z522,Z1533,Z2604,Z3817⟩,⟨Z807,(R Z1955 u104 104),Z2921,Z3950⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),(R u128 (R u127 Z3291 127) 128),Z4043⟩,⟨(R (R Z1366 u31 31) u59 59),Z2344,Z3613,Z4136⟩⟩,⟨⟨(R Z612 u68 68),(R u98 Z1736 98),(R Z2670 u36 36),Z3854⟩,⟨(R u82 Z912 82),(R u40 (R u8 Z2021 8) 40),Z2968,Z3969⟩,⟨Z1167,Z2236,Z3331,Z4061⟩,⟨Z1403,Z2368,Z3661,Z4152⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1453,Z2404,Z3758⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u18 Z972 18),(R (R Z2112 u73 73) u97 97),Z3087,Z4005⟩,⟨Z1268,Z2277,Z3495,Z4108⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1501 32),(R (R Z2539 u81 81) u97 97),Z3794⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R (R Z1904 u69 69) u97 97),Z2788,Z3935⟩,⟨Z1043,(R u98 Z2157 98),Z3195,Z4029⟩,⟨(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3561,Z4124⟩⟩,⟨⟨(R u67 Z543 67),(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R (R Z828 u72 72) u96 96),(R u40 Z1963 40),(R (R Z2935 u59 59) u61 61),Z3954⟩,⟨(R u82 Z1108 82),Z2200,(R u128 (R u127 Z3296 127) 128),Z4047⟩,⟨(R Z1388 u95 95),Z2351,Z3617,Z4140⟩⟩,⟨⟨Z621,(R u98 Z1742 98),Z2680,Z3861⟩,⟨Z922,(R u40 (R u8 Z2031 8) 40),Z2977,Z3973⟩,⟨(R (R Z1181 u95 95) u119 119),Z2252,Z3339,Z4079⟩,⟨(R u32 Z1411 32),Z2375,Z3686,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1470 u31 31) u61 61),(R u128 Z2473 128),Z3763⟩,⟨(R Z694 u16 16),Z1866,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64),Z4013⟩,⟨(R (R Z1286 u73 73) u81 81),Z2287,Z3517,Z4112⟩⟩,⟨⟨Z498,Z1507,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z752,(R u40 (R u34 Z1916 34) 40),Z2859,Z3939⟩,⟨Z1053,Z2172,(R (R Z3199 u61 61) u64 64),Z4033⟩,⟨(R u82 Z1334 82),Z2332,Z3575,Z4128⟩⟩,⟨⟨(R u67 Z547 67),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R Z2644 u123 123),Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2006 u104 104) u111 111),Z2958,Z3958⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3318,Z4053⟩,⟨(R (R Z1392 u95 95) u123 123),Z2358,Z3632,Z4144⟩⟩,⟨⟨Z630,(R (R Z1768 u3 3) u36 36),Z2699,Z3873⟩,⟨(R Z938 u3 3),Z2070,Z2991,Z3977⟩,⟨(R (R Z1234 u72 72) u96 96),Z2256,Z3451,Z4088⟩,⟨Z1418,Z2379,Z3716,Z4160⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z1478,Z2488,Z3773⟩,⟨Z713,Z1875,Z2767,Z3926⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3111,Z4020⟩,⟨(R u18 Z1297 18),(R Z2302 u61 61),Z3538,Z4116⟩⟩,⟨⟨Z513,(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1937 98),(R u128 Z2900 128),Z3944⟩,⟨(R (R Z1072 u69 69) u81 81),Z2179,(R u128 Z3216 128),Z4039⟩,⟨Z1349,Z2339,Z3589,Z4132⟩⟩,⟨⟨Z557,(R u34 (R u1 Z1668 1) 34),Z2652,Z3841⟩,⟨(R u82 Z906 82),(R u40 Z2013 40),(R Z2963 u125 125),Z3963⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2229,Z3324,Z4057⟩,⟨(R u32 Z1399 32),Z2363,Z3639,Z4148⟩⟩,⟨⟨Z634,(R u67 Z1779 67),(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨(R u67 Z951 67),Z2083,Z2997,Z3981⟩,⟨Z1242,Z2262,Z3463,Z4097⟩,⟨Z1429,(R u63 Z2390 63),Z3733,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1446 u96 96),(R u63 Z2399 63),Z3745⟩,⟨Z660,(R u67 Z1791 67),Z2732,Z3882⟩,⟨(R u67 Z962 67),Z2093,Z3071,Z3997⟩,⟨Z1260,Z2273,Z3489,Z4105⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),Z2525,Z3789⟩,⟨Z724,(R (R Z1900 u69 69) u97 97),Z2782,Z3932⟩,⟨Z1037,(R u98 Z2151 98),(R Z3121 u123 123),Z4026⟩,⟨(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3553,Z4121⟩⟩,⟨⟨Z524,Z1534,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z810,Z1958,Z2922,Z3951⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),(R u128 (R u127 Z3292 127) 128),Z4044⟩,⟨(R (R Z1367 u31 31) u59 59),Z2345,Z3614,Z4137⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1737 98),(R Z2671 u36 36),Z3858⟩,⟨(R u82 Z914 82),(R u40 Z2025 40),Z2969,Z3970⟩,⟨(R (R Z1177 u95 95) u119 119),Z2239,Z3333,Z4062⟩,⟨Z1404,Z2369,Z3665,Z4153⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z1455,Z2435,Z3759⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R u18 Z974 18),(R (R Z2114 u73 73) u97 97),Z3091,Z4007⟩,⟨Z1274,Z2278,Z3496,Z4109⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3797⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1905,Z2789,Z3936⟩,⟨Z1044,(R u98 Z2160 98),Z3196,Z4030⟩,⟨(R u82 Z1325 82),Z2329,Z3564,Z4125⟩⟩,⟨⟨Z544,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2636,Z3829⟩,⟨(R (R Z829 u72 72) u96 96),Z1969,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128),Z4048⟩,⟨(R (R Z1389 u95 95) u123 123),Z2354,Z3618,Z4141⟩⟩,⟨⟨Z622,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3864⟩,⟨Z924,Z2064,Z2978,Z3974⟩,⟨Z1212,Z2253,Z3341,Z4081⟩,⟨(R u32 Z1412 32),Z2376,Z3688,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1471 u31 31) u61 61),(R u128 Z2477 128),Z3764⟩,⟨(R (R Z695 u6 6) u16 16),Z1868,Z2753,Z3922⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨Z1288,(R Z2297 u61 61),Z3524,Z4113⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1509,(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z755,(R u40 (R u34 Z1917 34) 40),(R u40 Z2871 40),Z3940⟩,⟨Z1058,Z2174,(R (R Z3200 u61 61) u64 64),Z4034⟩,⟨Z1337,Z2333,Z3577,Z4129⟩⟩,⟨⟨Z548,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R u82 Z1121 82),Z2223,Z3319,Z4054⟩,⟨(R (R Z1393 u95 95) u123 123),Z2359,Z3633,Z4145⟩⟩,⟨⟨Z631,(R (R Z1769 u3 3) u36 36),Z2700,Z3874⟩,⟨Z948,Z2076,Z2992,Z3978⟩,⟨Z1235,Z2257,Z3458,Z4091⟩,⟨Z1423,Z2380,Z3719,Z4161⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z1479,Z2499,Z3774⟩,⟨Z719,Z1880,Z2768,Z3928⟩,⟨Z1023,(R u34 Z2131 34),(R u128 Z3114 128),Z4022⟩,⟨(R u18 Z1299 18),Z2307,Z3539,Z4117⟩⟩,⟨⟨Z515,(R u32 Z1515 32),Z2594,Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1938 98),(R u128 Z2903 128),Z3945⟩,⟨(R (R Z1074 u69 69) u81 81),Z2183,(R u128 Z3217 128),Z4040⟩,⟨Z1355,Z2341,Z3591,Z4133⟩⟩,⟨⟨(R u67 Z558 67),(R u34 (R u1 Z1669 1) 34),Z2654,Z3847⟩,⟨(R u82 Z907 82),(R u40 Z2014 40),(R (R Z2964 u123 123) u125 125),Z3964⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2230,Z3325,Z4058⟩,⟨(R u32 Z1400 32),Z2364,Z3641,Z4149⟩⟩,⟨⟨Z643,Z1780,(R (R Z2722 u55 55) u61 61),Z3878⟩,⟨Z952,Z2086,Z2998,Z3983⟩,⟨Z1248,Z2267,Z3464,Z4099⟩,⟨Z1430,(R u63 Z2392 63),Z3735,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
