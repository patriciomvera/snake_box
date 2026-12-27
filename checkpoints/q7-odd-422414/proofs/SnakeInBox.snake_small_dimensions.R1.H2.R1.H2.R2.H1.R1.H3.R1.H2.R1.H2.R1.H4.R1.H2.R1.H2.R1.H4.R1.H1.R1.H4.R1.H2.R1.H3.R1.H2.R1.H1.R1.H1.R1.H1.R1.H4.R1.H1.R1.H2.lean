import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443220149) (lf 6241820701) (lf 3228021)) (node (lf 7674638256168252850316) (lf 11806208974138999439392) (lf 1080992019110232232) (lf 126457662455886)) (node (lf 123708011454621) (lf 7315529805) (lf 136905574121688) (lf 123708011454621)) (node (lf 15906349229) (lf 117661972979858) (lf 3522875) (lf 15906349229))) (node (node (lf 13355901063) (lf 1515577) (lf 1843297) (lf 3441023)) (node (lf 116558702747794) (lf 1745097) (lf 131957301805228) (lf 116558702747794)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 8658034801) (lf 56628540203047)) (node (lf 26941189333009) (lf 9003002018649834406036) (lf 3408207) (lf 26941189333009))) (node (node (lf 11476885643) (lf 106115288719529) (lf 1013430876934635680) (lf 113260167282716)) (node (lf 5973155861) (lf 127008023060679) (lf 132506990739664) (lf 5973155861)) (node (lf 1035927981128999046) (lf 62128917192777) (lf 3383707) (lf 1035927981128999046)) (node (lf 132504104607917) (lf 53332287348809) (lf 3539291) (lf 132504104607917))) (node (node (lf 113811198713999) (lf 4362575917) (lf 62129454243913) (lf 131953073193006)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 16712114357) (lf 8117414157133615939724)) (node (lf 385067) (lf 123709085524113) (lf 3408175) (lf 385067)) (node (lf 100617462112403) (lf 136904298930389) (lf 3441003) (lf 100617462112403)))) (node (node (node (lf 9799024774) (lf 30239992635415) (lf 15101305037) (lf 3252619)) (node (lf 10134659219) (lf 11806492703664302850080) (lf 199018853187658) (lf 136353804124246)) (node (lf 123158188531856) (lf 15906480331) (lf 1121530463204868280) (lf 123158188531856)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3440961) (lf 1360113478899417102))) (node (node (lf 109962438189190) (lf 4362543159) (lf 106389051217826615441096736) (lf 85771570872336)) (node (lf 5838659603) (lf 47834058006599) (lf 62129722695729) (lf 5838659603)) (node (lf 10847144912192706764806) (lf 114363102478478) (lf 8657969217) (lf 10847144912192706764806)) (node (lf 62126769446957) (lf 12617996333166656897046) (lf 3539279) (lf 62126769446957))) (node (node (lf 24740957921293) (lf 136902151184553) (lf 1612345848116297798) (lf 1425454)) (node (lf 1946378259) (lf 963883583378350214) (lf 1085497268139327664) (lf 1946378259)) (node (lf 7046832169) (lf 132505178595533) (lf 3375385) (lf 7046832169)) (node (lf 132503030800529) (lf 8120901719) (lf 3514795) (lf 132503030800529))) (node (node (lf 927820697673220230) (lf 11658630518499183001628) (lf 66528037642313) (lf 117659958689846)) (node (lf 2214830097) (lf 1663051) (lf 66528306077753) (lf 2214830097)) (node (lf 11544125578) (lf 8265082710607389065360) (lf 3522863) (lf 11544125578)) (node (lf 4094074931) (lf 1117012018962530504) (lf 3178861) (lf 4094074931)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 14832738461) (lf 3473785)) (node (lf 12013723795) (lf 106115288670369) (lf 1941613) (lf 131956831289446)) (node (lf 1482921) (lf 14027432077) (lf 1941725) (lf 1482921)) (node (lf 97318524477583) (lf 14564368595) (lf 3547567) (lf 97318524477583))) (node (node (lf 2885902347) (lf 4362543157) (lf 123709890961617) (lf 113259361976336)) (node (lf 47832446984199) (lf 47834057990151) (lf 13577380161132188991536) (lf 47832446984199)) (node (lf 127005875314855) (lf 53331750412365) (lf 3195139) (lf 127005875314855)) (node (lf 97318524526737) (lf 119311441649815) (lf 3473751) (lf 97318524526737))) (node (node (lf 918828891648401546) (lf 4094058539) (lf 128108608413863) (lf 1753174)) (node (lf 10470252690) (lf 5436416071) (lf 203417436438578) (lf 10470252690)) (node (lf 12416524455) (lf 114912858284177) (lf 3195173) (lf 12416524455)) (node (lf 8855301943827497320592) (lf 6510288969) (lf 3424615) (lf 8855301943827497320592))) (node (node (lf 97316511015053) (lf 12953559213) (lf 136905372803303) (lf 136351656640566)) (node (lf 53328528777233) (lf 614411) (lf 13872528070710125199416) (lf 53328528777233)) (node (lf 7315365933) (lf 5839167571) (lf 3424567) (lf 7315365933)) (node (lf 7852236853) (lf 1558297154291384394) (lf 3375473) (lf 7852236853)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 6510338127) (lf 3416479)) (node (lf 1220629) (lf 106115489988768) (lf 16175177933) (lf 1220629)) (node (lf 30239724216359) (lf 1695823) (lf 15906611389) (lf 30239724216359)) (node (lf 96218677297294) (lf 14832836821) (lf 3293509) (lf 96218677297294))) (node (node (lf 13624254603) (lf 8120705081) (lf 123709823844560) (lf 136349106503696)) (node (lf 117657878806662) (lf 12027736550504451858438) (lf 132507057856721) (lf 117657878806662)) (node (lf 127005875298439) (lf 62128917192783) (lf 3449251) (lf 127005875298439)) (node (lf 106114751783057) (lf 972895731106496662) (lf 3391835) (lf 106114751783057))) (node (node (lf 9961593089371192508422) (lf 172627352436762) (lf 127558852591782) (lf 2031736)) (node (lf 51131384569877) (lf 7047094345) (lf 8121131061) (lf 51131384569877)) (node (lf 15637881001) (lf 132506252353741) (lf 3162407) (lf 15637881001)) (node (lf 434227) (lf 136903762043093) (lf 3309929) (lf 434227))) (node (node (lf 114910844559503) (lf 1581121) (lf 136904835915945) (lf 126456722931776)) (node (lf 6510092321) (lf 5436448843) (lf 136905641238745) (lf 6510092321)) (node (lf 12685025453) (lf 5839151123) (lf 3359035) (lf 12685025453)) (node (lf 16443154611) (lf 1810525) (lf 3391859) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 6241755165) (lf 3277173)) (node (lf 1812127763) (lf 11806492703664571351088) (lf 1117020816129196200) (lf 136353267253326)) (node (lf 123708011454609) (lf 7315628109) (lf 136905574121656) (lf 123708011454609)) (node (lf 1433647) (lf 14228807826) (lf 3309885) (lf 1433647))) (node (node (lf 13356032135) (lf 35737953558581) (lf 53332555800657) (lf 3473791)) (node (lf 116560313360530) (lf 1745101) (lf 1974385) (lf 116560313360530)) (node (lf 56628003266567) (lf 114912858267791) (lf 8658034785) (lf 56628003266567)) (node (lf 35737416622097) (lf 1761367) (lf 3440975) (lf 35737416622097))) (node (node (lf 13624369291) (lf 136902151184567) (lf 843875) (lf 123155772080156)) (node (lf 5973155873) (lf 127008023109831) (lf 132506990739632) (lf 5973155873)) (node (lf 1384489) (lf 62127843385361) (lf 3211535) (lf 1384489)) (node (lf 132503030833297) (lf 66526963769431) (lf 3318163) (lf 132503030833297))) (node (node (lf 113811198697611) (lf 4362575901) (lf 62129454243881) (lf 136351119769646)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 16443416757) (lf 8117414155484147122316)) (node (lf 352267) (lf 132505178546321) (lf 3440943) (lf 352267)) (node (lf 12081062034) (lf 136904298930377) (lf 3457387) (lf 12081062034)))) (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 123709890863261) (lf 3375481)) (node (lf 10403094675) (lf 106115557171377) (lf 199018853187626) (lf 126458870415456)) (node (lf 368681) (lf 13758980237) (lf 2007277) (lf 368681)) (node (lf 1360113478899384334) (lf 7852433491) (lf 3473729) (lf 1360113478899384334))) (node (node (lf 1138699) (lf 66524816023607) (lf 106390194929471084095537184) (lf 1179664)) (node (lf 5838659591) (lf 56630151028807) (lf 70926084153393) (lf 5838659591)) (node (lf 100617059377319) (lf 114363102445710) (lf 8657838145) (lf 100617059377319)) (node (lf 62126769446953) (lf 12617996333166656798742) (lf 3359063) (lf 62126769446953))) (node (node (lf 42333143965709) (lf 864792845495992488) (lf 1612345848116297766) (lf 1490998)) (node (lf 237595) (lf 1035941177416278150) (lf 6644457523) (lf 237595)) (node (lf 7046897705) (lf 114912858316945) (lf 3490073) (lf 7046897705)) (node (lf 132504104607889) (lf 6510288981) (lf 3539297) (lf 132504104607889))) (node (node (lf 1187857) (lf 106115557138589) (lf 66528037642281) (lf 123157516910646)) (node (lf 4362346525) (lf 630859) (lf 70926621024313) (lf 4362346525)) (node (lf 1417261) (lf 8855378520966094717072) (lf 3391797) (lf 1417261)) (node (lf 7852171315) (lf 6241804363) (lf 3244397) (lf 7852171315)))) (node (node (node (lf 4764917767) (lf 101717107859607) (lf 1008927826794610844) (lf 3539321)) (node (lf 14161207443) (lf 869298094524989600) (lf 7584194637) (lf 136354877866086)) (node (lf 1482925) (lf 15906611405) (lf 1941693) (lf 1482925)) (node (lf 96768768688294) (lf 14832804051) (lf 3178821) (lf 96768768688294))) (node (node (lf 9597722763) (lf 66524816023605) (lf 123709890961569) (lf 117657408552976)) (node (lf 118209782145171) (lf 56630151012359) (lf 13577312604388730732592) (lf 118209782145171)) (node (lf 100617059360903) (lf 44535523155985) (lf 3293443) (lf 100617059360903)) (node (lf 132503030849709) (lf 118211661586583) (lf 3490135) (lf 132503030849709))) (node (node (lf 1171471) (lf 3422904347) (lf 15571148998) (lf 1835104)) (node (lf 10470252682) (lf 5973286983) (lf 203416228479026) (lf 10470252682)) (node (lf 15637749927) (lf 132506252353743) (lf 3260709) (lf 15637749927)) (node (lf 8855301943827497287824) (lf 8120967257) (lf 3457383) (lf 8855301943827497287824))) (node (node (lf 88520417992841) (lf 12953559197) (lf 132506789404873) (lf 113262583201856)) (node (lf 53330676293661) (lf 113813212455051) (lf 13872528070710125068344) (lf 53330676293661)) (node (lf 11879686315) (lf 696403) (lf 3473719) (lf 11879686315)) (node (lf 93091568025198314593337364) (lf 1558297154291384346) (lf 3457393) (lf 93091568025198314593337364)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 778327) (lf 3359103)) (node (lf 1946329107) (lf 106115221553312) (lf 16175177901) (lf 1946329107)) (node (lf 56628003282983) (lf 12322848423588720623686) (lf 134156258083004) (lf 56628003282983)) (node (lf 1450033) (lf 16443449557) (lf 3342661) (lf 1450033))) (node (node (lf 10403045515) (lf 8120639529) (lf 123709823844512) (lf 1277980)) (node (lf 117659959222418) (lf 118211393167559) (lf 132507057856689) (lf 117659959222418)) (node (lf 819750800968704134) (lf 62127843434513) (lf 3482023) (lf 819750800968704134)) (node (lf 132504104607919) (lf 118761685827734) (lf 3440987) (lf 132504104607919))) (node (node (lf 96216999387275) (lf 172626681348122) (lf 15503769766) (lf 105564793733166)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 7852433461) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 123709085556881) (lf 3211559) (lf 1400875)) (node (lf 3557187603) (lf 123709622509769) (lf 3342697) (lf 3557187603))) (node (node (lf 97317584773261) (lf 35738222010417) (lf 136905372803273) (lf 131954281152576)) (node (lf 53330676293649) (lf 6241755211) (lf 136905641238713) (lf 53330676293649)) (node (lf 11879686285) (lf 679955) (lf 3391803) (lf 11879686285)) (node (lf 12685090997) (lf 6510321749) (lf 3424627) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 15101305045) (lf 3309941)) (node (lf 5570256915) (lf 11806492703664571351072) (lf 1117024664621220008) (lf 123159664394326)) (node (lf 105563922071696) (lf 14027432139) (lf 136905573990584) (lf 105563922071696)) (node (lf 26941189349415) (lf 1744981) (lf 3350935) (lf 26941189349415))) (node (node (lf 2751602697) (lf 3825655861) (lf 70925010313297) (lf 3506559)) (node (lf 1237015) (lf 14228750536) (lf 70926084186217) (lf 1237015)) (node (lf 56628540137479) (lf 113813078204559) (lf 8658034753) (lf 56628540137479)) (node (lf 62126769446959) (lf 47834326425623) (lf 3457359) (lf 62126769446959))) (node (node (lf 13624500363) (lf 136901614297257) (lf 1892455) (lf 126454307012636)) (node (lf 10330428900450144256008) (lf 118211393151111) (lf 132506990543024) (lf 10330428900450144256008)) (node (lf 3288670247) (lf 62128917192721) (lf 3490065) (lf 3288670247)) (node (lf 106114751733905) (lf 6510288983) (lf 3375457) (lf 106114751733905))) (node (node (lf 113811198697607) (lf 4094074909) (lf 66527500755017) (lf 105565330604086)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 136355885252788) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 132506252353681) (lf 3457327) (lf 96218878664843)) (node (lf 1482805) (lf 9150593986187843240136) (lf 3506539) (lf 1482805)))) (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 15101304989) (lf 3424633)) (node (lf 14161191059) (lf 106115557171361) (lf 199018852991018) (lf 131956428636256)) (node (lf 160532187676712) (lf 14832771277) (lf 2007261) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 6241853525) (lf 3506497) (lf 1360112928808026126))) (node (node (lf 1812062219) (lf 3825655849) (lf 106390194929471084095471648) (lf 95667175669776)) (node (lf 5838921751) (lf 56630687899719) (lf 62129454063665) (lf 5838921751)) (node (lf 127005338443943) (lf 113813011087502) (lf 3162371) (lf 127005338443943)) (node (lf 62126769446929) (lf 12617996332616565440534) (lf 3408215) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 1612345848116068390) (lf 1572928)) (node (lf 221203) (lf 1035945575462789254) (lf 203417436569682) (lf 221203)) (node (lf 89464347826477860678582280) (lf 123709085573321) (lf 3522845) (lf 89464347826477860678582280)) (node (lf 7084346957107568115856) (lf 8120901717) (lf 3359079) (lf 7084346957107568115856))) (node (node (lf 82209907429036952849072140) (lf 12953559221) (lf 13282196222757367775272) (lf 126456051843126)) (node (lf 6509830173) (lf 647243) (lf 66527500640313) (lf 6509830173)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 3359031) (lf 4094042157)) (node (lf 4094107701) (lf 6241804315) (lf 3342701) (lf 4094107701)))) (node (node (node (lf 4765048839) (lf 100617327796375) (lf 794719) (lf 3187075)) (node (lf 14161240211) (lf 106115490054320) (lf 7584194605) (lf 136355548954736)) (node (lf 12081004712) (lf 15906480269) (lf 16443613405) (lf 12081004712)) (node (lf 96768768688270) (lf 16443416787) (lf 3195205) (lf 96768768688270))) (node (node (lf 10403029131) (lf 8120639541) (lf 123709890896033) (lf 123154966773776)) (node (lf 118209782145159) (lf 12027664488512367419398) (lf 13577380161132188794928) (lf 118209782145159)) (node (lf 127005875364007) (lf 53331750412361) (lf 3326211) (lf 127005875364007)) (node (lf 106114751783081) (lf 118761685926086) (lf 3539287) (lf 106114751783081))) (node (node (lf 25839664226315) (lf 172627352502314) (lf 15571148966) (lf 1884262)) (node (lf 10403070090) (lf 7047028807) (lf 2007157) (lf 10403070090)) (node (lf 12416589993) (lf 123709085573265) (lf 3309861) (lf 12416589993)) (node (lf 8855301943827363070096) (lf 8120901705) (lf 3506535) (lf 8855301943827363070096))) (node (node (lf 97317584773263) (lf 12685058205) (lf 132506789404841) (lf 117660629778496)) (node (lf 4362346513) (lf 13691871370) (lf 13872496542763149099064) (lf 4362346513)) (node (lf 12684992683) (lf 5704933395) (lf 3506487) (lf 12684992683)) (node (lf 12416622771) (lf 1558297154291318810) (lf 3482023) (lf 12416622771)))) (node (node (node (lf 13355835527) (lf 101167352037526) (lf 778319) (lf 3383707)) (node (lf 3557007381) (lf 178126521466952) (lf 132507057627309) (lf 3557007381)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 1056863) (lf 56628540153895)) (node (lf 26941189365777) (lf 14564368533) (lf 3162439) (lf 26941189365777))) (node (node (lf 11476787339) (lf 106115288719541) (lf 123709823778976) (lf 100066027552796)) (node (lf 117659959222406) (lf 127007486189767) (lf 132507057660081) (lf 117659959222406)) (node (lf 1035927981531660455) (lf 62128917192781) (lf 3514795) (lf 1035927981531660455)) (node (lf 132503030849681) (lf 118211594469526) (lf 3473755) (lf 132503030849681))) (node (node (lf 113809185431691) (lf 1548349) (lf 1908841) (lf 113261375242286)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 1675405039931916340) (lf 8117288054694580748428)) (node (lf 3154485291) (lf 132505178579089) (lf 3522857) (lf 3154485291)) (node (lf 450611) (lf 136904298930391) (lf 3359083) (lf 450611))) (node (node (lf 114910844690577) (lf 35738222010401) (lf 136905372803241) (lf 136352327729216)) (node (lf 106113677893777) (lf 7315497035) (lf 136905641107641) (lf 106113677893777)) (node (lf 15906250925) (lf 118211795902611) (lf 3440955) (lf 15906250925)) (node (lf 12416622741) (lf 6510321741) (lf 3506547) (lf 12416622741))))) (node (node (node (node (lf 1204363) (lf 31339772796967) (lf 123709890928797) (lf 3342709)) (node (lf 82814444134824463330082835) (lf 11806492703664571285536) (lf 6644391979) (lf 126458199326806)) (node (lf 123156108116112) (lf 14832738507) (lf 136904768684216) (lf 123156108116112)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3375425) (lf 1360113478899417126))) (node (node (lf 92368641532038) (lf 35737953558569) (lf 106390194929471084095537232) (lf 3539327)) (node (lf 3691175955) (lf 1630279) (lf 62129722695761) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 114363102478534) (lf 8657969249) (lf 10847144907794660253702)) (node (lf 62125695688721) (lf 12617996333166656897094) (lf 3490127) (lf 62125695688721))) (node (node (lf 15944059559947) (lf 136902151184565) (lf 57731273252903) (lf 136349911810076)) (node (lf 10330573028833030750228) (lf 127007486173319) (lf 132506722107568) (lf 10330573028833030750228)) (node (lf 3825541159) (lf 123709085573325) (lf 3391763) (lf 3825541159)) (node (lf 132504104607913) (lf 5973401673) (lf 3490145) (lf 132504104607913))) (node (node (lf 783705509597364358) (lf 4094009373) (lf 66527500754985) (lf 113261912113206)) (node (lf 1318945) (lf 8560262142083443769480) (lf 2039929) (lf 1318945)) (node (lf 11678351531) (lf 8855446076609906966728) (lf 3506479) (lf 11678351531)) (node (lf 3825639475) (lf 1008925627905638600) (lf 3539307) (lf 3825639475)))) (node (node (node (lf 4764852231) (lf 1396146674501730326) (lf 14832803997) (lf 3449251)) (node (lf 10403111059) (lf 106115557105825) (lf 199018181902378) (lf 136354475212896)) (node (lf 1417385) (lf 15906513101) (lf 2007229) (lf 1417385)) (node (lf 97318524510351) (lf 7852499029) (lf 3522881) (lf 97318524510351))) (node (node (lf 5033287691) (lf 8120639543) (lf 106390194929471083827036192) (lf 105562780467216)) (node (lf 47832446984211) (lf 56630687948871) (lf 13577380161132188991568) (lf 47832446984211)) (node (lf 100616656707719) (lf 1712209) (lf 3187075) (lf 100616656707719)) (node (lf 106114751783085) (lf 119311441748119) (lf 3424599) (lf 106114751783085))) (node (node (lf 112711552966797) (lf 1116998273120764072) (lf 1612345298024710182) (lf 1687630)) (node (lf 221195) (lf 1646665) (lf 203417436569650) (lf 221195)) (node (lf 11879653543) (lf 132505178595529) (lf 3178789) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 66526963769417) (lf 3408231) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849072136) (lf 106115557073053) (lf 13282196226605859799080) (lf 131953610063926)) (node (lf 35736342732817) (lf 5302214667) (lf 13872528070710125199448) (lf 35736342732817)) (node (lf 7315267629) (lf 1728595) (lf 3408183) (lf 7315267629)) (node (lf 7852204085) (lf 6241738779) (lf 3285391) (lf 7852204085)))) (node (node (node (lf 9597689991) (lf 828762948696850582) (lf 6510338135) (lf 3219847)) (node (lf 14161436819) (lf 106115490054304) (lf 1639371844329504812) (lf 14161436819)) (node (lf 1368103) (lf 8707854109071898132620) (lf 16443613373) (lf 1368103)) (node (lf 96768768655502) (lf 14295916693) (lf 3227973) (lf 96768768655502))) (node (node (lf 11476770955) (lf 66524816023593) (lf 123709622460577) (lf 131951059927056)) (node (lf 100065692762246) (lf 12027736546106405347334) (lf 13577380161131920359472) (lf 100065692762246)) (node (lf 127005338427527) (lf 44535523123217) (lf 3350935) (lf 127005338427527)) (node (lf 132503030849705) (lf 118761685926038) (lf 3359067) (lf 132503030849705))) (node (node (lf 43433863553039) (lf 172627352502298) (lf 127558852591782) (lf 1966192)) (node (lf 33537319477275) (lf 4899528713) (lf 8121131093) (lf 33537319477275)) (node (lf 15637815465) (lf 132505178595473) (lf 3326245) (lf 15637815465)) (node (lf 1466419) (lf 123709622509781) (lf 3539303) (lf 1466419))) (node (node (lf 114909770817679) (lf 12684992669) (lf 136904835915977) (lf 123158187999296)) (node (lf 6509830161) (lf 1679437) (lf 13872528070709319761976) (lf 6509830161)) (node (lf 15906218155) (lf 712787) (lf 3522871) (lf 15906218155)) (node (lf 12685058227) (lf 1558297153620230170) (lf 3539313) (lf 12685058227)))) (node (node (node (lf 11208417415) (lf 100617260679318) (lf 6376054863) (lf 3408255)) (node (lf 117110136348821) (lf 1679561) (lf 15906480301) (lf 117110136348821)) (node (lf 30239724199943) (lf 12322848423588720590862) (lf 25636634718) (lf 30239724199943)) (node (lf 62125695688749) (lf 16443416725) (lf 3211591) (lf 62125695688749))) (node (node (lf 13624270987) (lf 136901614297269) (lf 123709555343520) (lf 105563585773596)) (node (lf 5972959255) (lf 113812943986823) (lf 132506789224625) (lf 5972959255)) (node (lf 1035923583082487942) (lf 62127843418129) (lf 3547567) (lf 1035923583082487942)) (node (lf 106114751766673) (lf 1777753) (lf 3490139) (lf 106114751766673))) (node (node (lf 113809185431687) (lf 4362575925) (lf 66528037642343) (lf 123156980039726)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 16712114389) (lf 8117414157133615939732)) (node (lf 368683) (lf 132506252353737) (lf 3359023) (lf 368683)) (node (lf 417811) (lf 136903762043081) (lf 3391851) (lf 417811))) (node (node (lf 7674638247921714299016) (lf 35737953509409) (lf 132506789159081) (lf 123159127523406)) (node (lf 123705863938193) (lf 6241787981) (lf 136904835801273) (lf 123705863938193)) (node (lf 12684992653) (lf 14363033811) (lf 3473723) (lf 12684992653)) (node (lf 16443187381) (lf 6510321693) (lf 3539315) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5e31a81a70cbd 0x1a660d381ad0cb5 0x1a6431681a50c5d 0x1a6617082a48c5b) (w 0x1a6e19682db0651 0x158a34ec61d0b99 0x1a862e8869f8c1e 0x1a8e345845f0d1d)) (q (w 0x1a32352c61d0b0d 0x163a353c69507a6 0xf4c345458f8a7e 0x183c30646a98d26) (w 0x157a2c4c5890c1b 0x117c277455f8c3a 0x150430d851e8d57 0x1ab630e860a8a83))) (q (q (w 0x1714357c61d0c35 0x1ace21786b18a3e 0x112435ac69d0c15 0x15e235bc45f0d56) (w 0xd1431545798c3a 0x14ec2e946b98cae 0x182a35ec44f0d77 0x1afe28f86af8d5e)) (q (w 0x1ab42b646c18d56 0x1b0e0a984848d5b 0x1a62362c0190655 0x1b2619586c7860a) (w 0x186c365c61d0be1 0xa92366c51f096e 0x15121a5c34b06a2 0x4840c343518b92)))) (q (q (q (w 0x1b3e312851e8a8b 0x10ba368c0a50435 0xcb2369c34501ee 0x105432946c98d92) (w 0x1b5e0b081888dab 0x13b425b46d98c92 0x17142f88289085e 0x8ac10544ed8b0e)) (q (w 0x1b7617983268db7 0x1b7e263830f0985 0x173625786cb0b99 0x1b1a370c4710985) (w 0x4d422a46e38722 0x199433c84710dcb 0x196e33e867b0cb6 0x171a373c2730c99))) (q (q (w 0x16362c685c78b92 0xa6a374c5f50b49 0xd7c21f46eb838e 0x194c295864c8ddb) (w 0x1bc62e485a68ddf 0x14e42b846f38ace 0x171430e85b68a73 0x1bd630c857a8b6f)) (q (w 0x155c14e85370b35 0x10141a682a48def 0x1be621d843f0812 0x147a37dc2c3064d) (w 0x101415246218c42 0x77432546fd8812 0x1c0629d85648dff 0x346069800701a1))))) (q (q (q (q (w 0xa92069c20f0cc9 0x107c3284703868e 0x18742b647058c9e 0x1c1e29e85748adb) (w 0x16aa2d7c60f0b5d 0x14fc2fb45ab8c3a 0x17d431145f7896e 0x15a22b2c51f0aca)) (q (w 0x16bc2d147098a7e 0x1c360b281948e17 0x9c4387c1af0531 0x1c4e09a821e8e23) (w 0x1a3a2d5c5ab0b89 0x1c5633586770456 0xa7238bc1af0229 0x14dc2ab47198b26))) (q (q (w 0x6d438b4537821a 0x1c5e2c682868aaf 0x1bf238dc6f50add 0x18642dc471d86be) (w 0x195a390c5ad0e3f 0x149432c47238e3a 0xd6421c47258c9a 0x137c23d86fd054a)) (q (w 0xcaa393c5050a0e 0x149434447298586 0x1484294867c8e57 0x1cbe18f864e8e5b) (w 0x1cc632985230cb1 0x1cce29085270d1d 0x1cd633b85230cf9 0x1cd429585250d1d)))) (q (q (q (w 0x19ac29186708e6b 0x1ce635d85b08e6f 0xa622b8c69f0ae1 0x1cba34fc2710382) (w 0x14f62b3853d0b4e 0xcac193803f00cd 0x1cbe30785a28b4f 0x66239dc41b0ca1)) (q (w 0xca41668045026a 0x186a39ec0630656 0x186e28f82870d4a 0x1a4a352c45f0899) (w 0x38a39fc68b0a46 0x120a3a0c41104ee 0x1d0e26284c305c6 0x18923a2c1f903c5))) (q (q (w 0x148c34a46258b92 0x131a399c7330d1a 0xdb23a3c2e105ca 0xcac19682e1060a) (w 0x1d2629d85f286db 0x96230ec61d0bb9 0x44c126474b82c2 0x68c144474d821e)) (q (w 0x1d4630785fa8e9f 0xc1417a47538afa 0x17723aac32b065a 0x124426145dd8d96) (w 0x17fe29f85fe8d97 0x4f23abc1550399 0x18642b7413d82a2 0x1d6e30584f68eb3)))))) (q (q (q (q (q (w 0x14b23aec32f0655 0x42a7875f8c2a 0x135c2794761821a 0x1d9630c85f88ec7) (w 0x23b3c1610319 0xb32296c52f0a5a 0x84195452f85b6 0xcb429783288ed3)) (q (w 0x1dae0b981688a5f 0x15ec3b6c6190ac1 0x198e0b086628edf 0x16023b8c34f0549) (w 0x484227453f8a7e 0x1dce29d85728b03 0x1d6a3bac22b0511 0x117c27b475b88be))) (q (q (w 0x17cc29d858a8eef 0x162e38d820a8a77 0x13922f9c22b0c99 0x1db42fc471b8736) (w 0x1de62fa85e28bf3 0x5e40ca477b8afe 0x53c0ca477d82ea 0x82c3b985d28eff)) (q (w 0x58424645d3889e 0x1dee3bd82588ee7 0x15bc3c0c6190bbd 0x1e1625e84a08f07) (w 0x17ee2fd860f0bc1 0x123a3c3c4cd0912 0x14fc12a47898bf6 0x1e3623984c08f17)))) (q (q (q (w 0x10e22efc76d0bbd 0x66c0cb476d86a6 0x19840d186368f1f 0x14743bb46618c5a) (w 0x1e46117867c8eef 0xef41db82dd0595 0xf6c15d83ba8f27 0x1e5e0ff851a8f2b)) (q (w 0x17423ccc01b0655 0x54410d460f8c1e 0xb0c196479b827e 0x1e7e1cc82a48f3b) (w 0x17fe2bb85ff09a5 0xeea0eac11303a9 0x55c24146e38dc6 0xa923d0c4c1098a))) (q (q (w 0xf6c15247a38736 0xb141de47a587ae 0x1ea61f182a48f4f 0x87a2dcc7590b71) (w 0x1ad4225475983ae 0x1e3c25b46b58eee 0x74c08781d08f1f 0x74e221867883a3)) (q (w 0x140428281590901 0x1eb63bc848c8f57 0x15a23d7c34d0e05 0x1e6c10f45698bee) (w 0xa6c0fd82988bef 0x43af85928f37 0xd7c1524593853a 0x10fc186843a8ebf))))) (q (q (q (q (w 0x1ec614f82a307d2 0x4323d9c45d0a05 0x5e414b46f78dee 0xb8421d47b58536) (w 0x15e42f847b7887a 0x1eee16e82c88f73 0x10ba38bc7170855 0x56428247bd868a)) (q (w 0xd6c21e47bf8a02 0x1abc27947c18206 0x1ac421544f38a3e 0x1f0e38f861e8d5f) (w 0x7741f985b90419 0xf741db45b986ee 0x10ec07f836a8f8b 0x1f1e15182a10872))) (q (q (w 0x1f26247825309a5 0x131a3e5c1c70985 0x117426347cd88e2 0xa2427b819b0f9f) (w 0xf843d447d18472 0x1d7e1ac875e8f53 0xfc42f185f50b79 0x4522f1c2ed091e)) (q (w 0x4dc096800902ca 0x130c24e82a4826f 0xb0c1de47d38e8e 0x1dfe3bf81988fab) (w 0x1f5e195801b0b4d 0x1f661f985b70855 0x834383c7070b65 0x1f7619c84ae8fb7)))) (q (q (q (w 0x4fa3efc3ff0d5d 0x9cc14b47e1829e 0x147c31285b28fc7 0x187e30f851e8c4b) (w 0x11222cdc59b0539 0x12e428045cd8b9a 0x16ce2e485b28fcb 0x147c12d853f0c4d)) (q (w 0x15de2c885768fcf 0x1fa628f820d0c4e 0xeda3f5c0ad045e 0x1aba3f6c3b50042) (w 0x7419347ef81f2 0x88414d47f18652 0x188e311851e8fe7 0xd4c3f845f58bea))) (q (q (w 0x1fde0e382948feb 0x1fe63f682cb0769 0x1fee19387f10599 0x1ff601180210439) (w 0x10e23ffc3dd0f55 0x7c09f480187ba 0x10e2401c2190436 0x117c22448058fca)) (q (w 0x2026049821a900f 0x11e422a81510a0d 0x203609884549017 0x165c14e480f88f2) (w 0x115401182c88b2f 0xb1c22d481188a6 0x114c361845a858f 0x15ec30c861e8d87))))))) (q (q (q (q (q (q (w 0x1402409c2590af7 0x54c240481588e2 0x16662cc829c902f 0x95a2dfc5c90b7d) (w 0x1cbc2e8457b8af6 0x1ac6358842c8ba3 0xfca2d2c5f50b49 0x10fa2fac51f0f86)) (q (w 0xc6a397c43d0732 0xb0c1da47c3855e 0x206e23884c09033 0x141240ec2290511) (w 0x9e4330481f8486 0x1aae29086aa8cc3 0x1b4a3a0c04f0e81 0x148435b46d38a4e))) (q (q (w 0x1ef629387bc8d6f 0x1c5a3e3c4070f8d 0x10543ec47178a56 0x13b629284ec8fb3) (w 0x2299c5330001 0x14c400045358a6a 0x21e2a380868003 0x432298c54f0219)) (q (w 0x154c08645478aa2 0x4362aa810c8a9f 0x7ca0a6c55d0299 0x165414e41f38ad6) (w 0x147e313851e853b 0x7ca043c619010d 0x17242a541f38c32 0x15362c8854c8a97)))) (q (q (q (w 0x16720a6c5910299 0x18542ac45518c2a 0x630b80008aa7 0xa722a3c6170a8d) (w 0x1824300429d8c2e 0x156630485968aab 0x14ca2a7c5ef0a9d 0x170c2cc45338b86)) (q (w 0x14d62c285348abb 0x1cf22b5c30f0f09 0x106c2dc45858006 0x165610181148b23) (w 0x16822cbc2ed0f85 0x98c14245998e3e 0x119423386f68b3b 0x1404985f688cb))) (q (q (w 0x170e2a085868b73 0xfda2e4c4990f41 0xfc17a45ef8e42 0x180619583270bef) (w 0xa62304c7790c45 0x170c144461584de 0xe0604983808c2f 0x10f22d2c5a50639)) (q (w 0x102c1ad861981fe 0xa242c484f68c4f 0x1314260819b08ba 0x1cf608b84588b13) (w 0xfc23c2c14f0431 0x16fc2ea45998b32 0xbb4157844907e2 0x91c12481148f87))))) (q (q (q (q (w 0xc166832a9043 0x209617a8823807e 0x2b41d448278ff6 0x20ae26a84cc9053) (w 0x16c2416c55d0bb1 0x110c1d384890ef2 0x20be1bb82ed055e 0x452418c03f0011)) (q (w 0x5e40e7483384d6 0x12da41ac29b052e 0x141a29dc2890a76 0x25c2dc48378486) (w 0x20e63a885ba8b73 0x394070808b0145 0x20ee22e84c08147 0xae238bc0f30e2d))) (q (q (w 0x104415242b9801e 0x14dc2f6483d881e 0x210607c8284907f 0x210e153836f0769) (w 0xeec1da80930705 0x211e2398452908b 0x1302424c1cb0531 0x130a425c2df05b6)) (q (w 0xc6a426c4c505c6 0xeea15cc31d0572 0xbec244484f854e 0xb7c22a42fb8606) (w 0x20ec224430388b6 0x1c5e13187169077 0x10f2428c5870511 0xabc1d348538ebe)))) (q (q (q (w 0x214c1eb843a90ab 0xa8416d884490af 0xa84160884490b3 0x1b2e0cd86ca8583) (w 0x4ea42dc2430529 0x217622a84530046 0x87c10e81f503c5 0x8841df850490bf)) (q (w 0x218e23d82a490c3 0x21961ef83d90549 0x2042433c47708a5 0x1a62434c45305ba) (w 0x140a34cc399061a 0x2da435c4e1047e 0x1d44266486d803e 0xc1c400486f8c42))) (q (q (w 0xddc42a4871860a 0x1882312c62510ab 0x70c26448738ea2 0x21de15183e690eb) (w 0x120243cc003016d 0xb0c229487b82ae 0xc9c16e87fa90fb 0x2206221844890ff)) (q (w 0x1b141dd4883854e 0x137c3d546c5858a 0x7ac26e48858542 0xa920f5c4cd09a6) (w 0xf14414488789be 0xe9c00982b69053 0xaec42242b78752 0xa742cf48898542)))))) (q (q (q (q (q (w 0x222e1368114853b 0x6ac29b488d84e2 0x47422541a98352 0x6c09d411d88ce) (w 0x223e07e829688cf 0x1e7a448c243052d 0xb7c1934893860e 0x225e05983b6912b)) (q (w 0x131a3b8c3490ee1 0x17dc195489982aa 0xf922fbc2c30df6 0x13da1f2c29f0546) (w 0x11c443e46bf8d7e 0x22760b1848e9137 0xe0a09cc139058d 0x24c40c42c78722))) (q (q (w 0x1f5244fc2c30776 0x1b0a04ac095011e 0x17f2450c45305ca 0xaf443345fd8b66) (w 0x228e0a7813a90cf 0x1282452c30f0549 0x12b414448a78546 0x18342c3842f09ee)) (q (w 0x1b3c31085410b8e 0x22a61bb83a8895b 0x12da455c377074d 0x15043ad48ad88be) (w 0x22be16e86008eb7 0x22ba458c1d70431 0x32c1f948b3853e 0x22de28a8500916b)))) (q (q (q (w 0xa5245cc88d052d 0x144c41085030976 0x141245dc50b0936 0x145c14a48bd89c2) (w 0x10a62db8428917f 0x10fc21e83e30df9 0xbb42cc85969183 0x230e37885e48b33)) (q (w 0x231615283130981 0x114a463c0ad0b21 0xd1c3d448c988e2 0x181629986049197) (w 0x140a466c4f90981 0xc2c02848cf8402 0x7c04980088617 0x234e16283ba91a3))) (q (q (w 0x153414280c101b5 0x30613185cb0b1e 0x1b2206dc2390ce1 0x1e9c16283bb0722) (w 0x102c20382a48a9b 0xa1246bc43911ab 0x228a118c25f0462 0x1f62451c01b0322)) (q (w 0x6cc0ca47d987fe 0x236e031832c91b3 0x23763bf81410331 0x1dae0cb876b0331) (w 0xe0246fc1690325 0x17bc42a43818722 0x1c841d345ef86ee 0xd5421e48e187ee))))) (q (q (q (q (w 0x18560df861491c7 0x20ca472c26b052d 0x22c072483384de 0x54c0a0408b81c2) (w 0x17c02e800891cf 0x23ae0bc84c491d3 0x20ea078c0f10c75 0x183c225483b8d76)) (q (w 0x19400448ed8bc2 0x23c632488ef80c6 0x23461da88d10775 0x123a479c1dd0419) (w 0x6cc3a1477b8ef6 0x12fc0ca48f5821e 0x23e6384818891ef 0x23b22b4c5690315))) (q (q (w 0x24400448ed822e 0x1b8e371832a91f7 0x237247ec1350439 0xcac19482c3008a) (w 0x116c0a9813a91bb 0x5840c3413b88a6 0x1dbe3b7825891ff 0xb143d383910775)) (q (w 0x1a341ab8634858b 0x95a480c1a50346 0x177c246458b8b16 0x240e161845a8bbf) (w 0x134a09dc2c30275 0x78c10d490586de 0x217c09f811102a2 0x48c08d8760920f)))) (q (q (q (w 0x24260ee84d08247 0x134214ec29d0569 0x1c240c3490b8eca 0x243e0ee820a921b) (w 0x1f5240ec1a51039 0x1b8e161879d0dc6 0xeea488c2c308b1 0x62a489c2e505be)) (q (w 0xa34125491580ae 0x245e28287bf03f6 0x116a427c3bf109d 0x22c248cc01b003a) (w 0x14fc0c38255022e 0x11c422a48b18e12 0x247608b81869237 0x122a3e7c32f0f9d))) (q (q (w 0x24860b0891f8886 0x248e37c88cb1181 0x1d62492c2bd0df9 0xc1c17a4759822e) (w 0x24a616f82cc924f 0x1d82495c2dd0599 0x133a024c0470092 0x11ec260492d8886)) (q (w 0x24c622d8480925f 0x193c499c0570c55 0x1b541ee8704926b 0x24de157831e8e0b) (w 0x63249cc33b096d 0x1f6c414493b8aca 0x24fe0aa8502927b 0x147a3eec5270fb9)))))))) (q (q (q (q (q (q (q (w 0xc0c164478b8f16 0x5540a881928593 0x250e153845a9283 0x191a47ac49b11e9) (w 0x244c241494587a6 0x251e3af84c69227 0xc6a4a4c2910495 0xc44072494b85da)) (q (w 0x87a188c40b087a 0x4cc0cc494d8266 0x2546221866c929f 0x2da4a9c2490535) (w 0xa9205bc3b70fda 0x4524aac35b06c2 0x25660db89578366 0x140c28282e5102d))) (q (q (w 0x2576151836892b7 0x5a24afc3390859 0x43c4a08197007a 0x12c24a0c15502a2) (w 0x72408a496188be 0x1c2c18d49638386 0xbb42d24965874e 0x1d4426945a5883a)) (q (w 0x1fba4b3c52b0c42 0x1fbe21086d50a56 0x131c28a81550a11 0x1c8c1f1847d0982) (w 0x2262284c4a30dfa 0x226634c872388fa 0x10e24b4c52b0d65 0x21cc267496b8ebe)))) (q (q (q (w 0x192c32a81dd0886 0x141c0a8824508aa 0x22fa439c4d508fa 0x19343e581c70492) (w 0x1b5423e88730a56 0x62a439c7bf0842 0x137c3df453d8a7a 0x25aa284c50912d6)) (q (w 0x142432948bf89be 0x1384280450990e6 0x1bf4402851a90e7 0x77448283a0900b) (w 0x188422182a50ea2 0x95a482c51b0932 0xa142c3857903ba 0x20f431d82630196))) (q (q (w 0x194c29580f9120a 0x193432588050daa 0x7ec0fe8247047e 0x138440a86550442) (w 0x1384439850508f6 0x1dea284c509022a 0x192418b816105d2 0x41406581bd00f6)) (q (w 0x9b442984c50c76 0x146c221825d04ea 0xf8437e83590932 0x3cc357407b8f52) (w 0x19341ff85798a56 0x146c13a826d0c76 0x75c1bb89668ef7 0x110c14a82030c9a))))) (q (q (q (q (w 0xa94328839d0a26 0x1dec24c84bb10ca 0x194c36a84ff077e 0x195427c847b00f6) (w 0x41c14b477b88e2 0x66c38b864d0396 0x194c36a83bf098a 0x15e432647178c76)) (q (w 0xa9424c871704da 0x20f434c83990c76 0x1b54329877b07f2 0x13fc08a865500f6) (w 0x11f423d847109f2 0x194a03dc509077e 0xefc24c87a90fde 0x140c123864d07f2))) (q (q (w 0x15e634c84c109c2 0x45444c850d0a05 0x15e603d85090af2 0x1304263850b127d) (w 0x194c07d89688e2f 0x137c3b8875f0e0a 0x554315864d0a06 0xcbc1df8963038e)) (q (w 0x3e435947058e2e 0x140c124864d0a56 0xa9436a865309be 0x1c1426184990f52) (w 0x1c5c170832f077e 0x1c1603d8509022a 0x138428d81fb0a05 0x2b40ee893c8e2f)))) (q (q (q (w 0x140c325822106ee 0x194c36a84e110d6 0x126443287a90ca2 0x1ec2bc87050e2e) (w 0xd5c083407b8a12 0x15e617683f48a13 0x1422382c3630549 0x1eba284c4c506a6)) (q (w 0x14165477b872a 0x1212439c383108a 0x226627f815905ca 0x18ea482c1610915) (w 0x11e422a493d81da 0x258e379818a927f 0xca24b3c4770549 0x141c32c496980c2))) (q (q (w 0xb34183860092db 0x9dc28d496f8ff6 0x90c10c4971907a 0x14ac114861692e7) (w 0x1af4311497581f2 0x8c46846bd8886 0xb8c24248d18006 0xf241e2868e92ef)) (q (w 0x25ee1e9868492f3 0x6d44bec2410535 0xb8c47b848092ff 0xa84151836a91ef) (w 0x25e44bd86889303 0x25e60fc82188d13 0x1fe24c1c0b30011 0xa524c2c3b505be)))))) (q (q (q (q (q (w 0x26260d7898784e2 0x78a4c5c03d0325 0x263610e82190122 0x10144c7c4a10a35) (w 0x210c1fb49918546 0x237603188dc9087 0x4524c5c98b032d 0x24d24c9c1c70382)) (q (w 0x4524cac35306ca 0x17f42694997848e 0xcaa2fec3771152 0x1a6a47bc92911ee) (w 0x194a4ccc29f05ea 0x4524cdc62b01f6 0x1eba4cec1bf038a 0x10fa4cfc43d07ae))) (q (q (w 0x5f42b549a18f4a 0xe061d783808ad7 0x1932185c0390615 0xf244bd49a39336) (w 0x26961a7892e92f7 0x25324d3c41b1151 0x10742cb494d816a 0x216617088588b2f)) (q (w 0x22ca42ac41d10a9 0x149c4af48b385c2 0x2106295884092bf 0x2372312c41d0c49) (w 0x148436048dd8006 0x178e20e85e28d83 0x23822f7c41d0bdd 0x107c4b248e18836)))) (q (q (q (w 0x1f0e20f87c292cb 0x1f422c4c5250b11 0x1405e47d18a4a 0x105c41440bb8176) (w 0x105e20d88aa817b 0x257a414c3df1111 0x14a440e44198832 0x166620f8598903b)) (q (w 0x23da417c41f105d 0x32c060477f8efe 0x22ae131861a8183 0x217a250c1770941) (w 0x110c22548f78266 0x26a624986f692bf 0x26ae11e826d0529 0x5dc0b449ad822a))) (q (q (w 0x26ba4d8c045135f 0xa524d7c1931316 0x8f408a49b3847a 0x65a4dbc241136b) (w 0x4fa4dcc053022e 0x26ee4c681e3000a 0x144c26149bd83ee 0x2706191845a937f)) (q (w 0x1d0a165c2cb0775 0x8724e1c1350256 0x1dc08349c58032 0x272609a895a938f) (w 0x14ba4e5c9990599 0x4c44ad49cd808a 0x272410e49cf8a1e 0x274e076863e93a3))))) (q (q (q (q (w 0x121622a83030909 0x275632981030c55 0x10e24ebc3390676 0xa84151839306d6) (w 0x276e26b859a93b3 0x140a4eec14f1319 0x78410c49df88e2 0x278e419829693c3)) (q (w 0x116a4f2c1b50229 0x269c34242c98592 0x27a6176848e93cf 0x65c4c5801900d1) (w 0x1fe030807e93d7 0x2e24f6c1531319 0x4d424249ef8042 0x9240da8294890b))) (q (q (w 0x1204171889493e3 0x27ce22f84f0912b 0x166a4fac2410229 0xf7405c49f78352) (w 0x27ee1d880b893f3 0xedc1de82dd0f3d 0x27f621c86528f3f 0x27124a6c94d1305)) (q (w 0x1d9426749c58036 0x69e0d3862a93ff 0x86a3e1c3770f85 0x1141944a018166) (w 0x117c2254a03807a 0xd4c2634a058886 0x2826157864e940f 0x282e11f82450229)))) (q (q (q (w 0x283634081210ccd 0x41a3e1c4430f85 0x140c23d883d0396 0xa5c28d85050866) (w 0x177c36b4a0f852a 0x12ec28145df82c2 0x133a507c295141e 0x77422189050bf6)) (q (w 0x2846238885c8bf7 0x17e626785f9030d 0x1fdc50784e10229 0x22343fbc2950382) (w 0x140c28b87ca941f 0x145e50787f708fa 0x140a3fbc2ed0cfd 0x1bf421d4a0f8a1e))) (q (q (w 0x130c23d84ff1427 0x285628b828b051a 0x13ec23d84ff1009 0x146c21884c0942f) (w 0xa4421d4a198a02 0x286427e850d0986 0x285628b8a15142e 0x140426f851512d5)) (q (w 0x145650a84990f52 0x201437e828d0881 0x145427d847b0972 0x145c50a84990f52) (w 0x145624d81148883 0x48448287830415 0x20b23c1c1dd0886 0x52423782fd0716))))))) (q (q (q (q (q (q (w 0x123c26984cf05aa 0x1e0c0c3844b089e 0x1aec380844302c2 0x15bc3b285730ef2) (w 0x15be09081dd0416 0x65a402c8210a2d 0x140a08971138e 0x240a0898a905b)) (q (w 0x16cc05e8642938f 0x23cc2c885750196 0x194405ec0ad06ee 0xf1421483f2942b) (w 0x19a433583770196 0x1fb436a8a150c7a 0x271c4b882a50726 0xc341fc832f109a))) (q (q (w 0xa64073882d098a 0x11c427f851b0c92 0x130c42684c509f6 0x145c12482430442) (w 0x201413881c10882 0x15bc34344299176 0xddc2cc40bd817a 0x2f433686690cce)) (q (w 0xd5c20983930ff2 0xcbc1fc84a301fa 0x13fc4b88107061a 0x2134262829908e2) (w 0x884273850d0986 0x70422085170486 0x10a445d880504e2 0x146c27d84c2817b)))) (q (q (q (w 0x20140e08271017a 0x45205ec5171176 0x146c0e0830d83fe 0x1a4a209c7cb0986) (w 0x2174214c6710ade 0x8842518115047a 0x241439b86088883 0x166622186d50f06)) (q (w 0x1a2c354873f0d5d 0x88442e85990daa 0x1912304c9b50c92 0x1a1e1ff86698b32) (w 0x1a1c33587830d15 0x88408a823d10ba 0x3a432146878c92 0x3b433447378c6a))) (q (q (w 0x1cdc08a823d10ba 0x192411086870c12 0x37c01a805081db 0x7f408a405181ca) (w 0x15ac21e80ed00a2 0x55414881cb0376 0x148c35940ed8922 0x1a2a334c3d30c13)) (q (w 0x217433485998b32 0x8842208115047a 0x19a636a864901ce 0x1aa41e9856f0ce1) (w 0x1a1c30484288d0f 0x9040a884550b32 0x88425186490cd2 0x1962214c6d501ce))))) (q (q (q (q (w 0x19a636a80e70c12 0x21f4153894b0d05 0x23440a0468788a6 0x243c2b986e90d0e) (w 0xefc34483d30ce2 0x45c36a82210cd2 0x19fc3fb831a8cd3 0x1a1e229887d054e)) (q (w 0xefc34488d10282 0x1b5434347378daa 0x6c0b481948d0f 0x105c342473f8006) (w 0x5042298687054e 0x1ba42d987370e7e 0x19ac48785730aea 0x25044d781170cd2))) (q (q (w 0x12441108429136e 0x15ce065863a8853 0x193a334c41d0c9d 0x193a343c6691296) (w 0x19a41fb873785da 0x1a1c2d0871f0ae6 0xa940fe83a106de 0x114c0a882a7049a)) (q (w 0x1cfc0a0468788aa 0x195209ec151027a 0x26bc324864b0f06 0x12441108687027a) (w 0x26dc1af8353065e 0xcbc2148101086e 0x142c07684c70532 0x2f4209849b0932)))) (q (q (q (w 0x4f614589be81db 0x104e1e98523084d 0x144426181c1136d 0x168a213c13d01da) (w 0x171c20944298a72 0x192422085230d9e 0x243a209c4210daa 0x110609081870ae2)) (q (w 0x15c6335868b02c2 0x2174209871d0cbe 0x6ec0e0832f084e 0x1f2c26184c10336) (w 0x4f407683f90a22 0x15c2076c0bd0442 0xa5209ec5990d96 0x112a209c0ed137e))) (q (q (w 0x1c04307862309d6 0x4f40c384278ac6 0x1b5434584430242 0x21740b0868f0cd6) (w 0x1e0a09ec6490306 0xd4c260822f0922 0x195433486590c96 0x6ec324885d017a)) (q (w 0xa5a275c413038e 0x109c47f457184da 0x15cc12d44278242 0x158414b86f50202) (w 0x4540ee818704da 0x48422184270cc6 0x109c1178692884f 0x5842208654884f)))))) (q (q (q (q (q (w 0x624379831c8883 0x192421384408b33 0x66c0e381c10376 0x192c05e80ed0826) (w 0x2f442e813d09d6 0x104c0dd81c70336 0x1244174848c827b 0x265449a84c10652)) (q (w 0x1c043bc86d700a6 0x5842b9825b0afe 0x6ec32481cb0336 0x26f414b81010826) (w 0x71c0dd880303ae 0x96a213c0ed0826 0x158437a844182c2 0x45c080857311fe))) (q (q (w 0x66c0dd864908aa 0x222c14b44eb8826 0x104c0e381c109d6 0x70444544eb81da) (w 0x14f232fc413038e 0xd4c4ca853d8cd2 0xe742ca4663865e 0x10e416e83b107d2)) (q (w 0x198c26085110a16 0x13ac0eb821b0cbe 0x11542298117054e 0x7040cd80bd084e) (w 0x104c0e381bb0c92 0x4f609e865301da 0x134a213c90d0a3d 0x75c09187e7010a)))) (q (q (q (w 0x2414458821902e2 0x195409084430c96 0x45c4c9845503ca 0x58436b818700aa) (w 0x1e0431087510336 0x1b5428f87090c3e 0x148c0e5862b0842 0x6ec09e86490cb2)) (q (w 0x21605e80ed0826 0x1cd209ec357098d 0xddc484441389c2 0x14a4292869489d7) (w 0x185e11586168b2b 0xa6232fc1b90531 0x8e44204663837e 0x11a6234859a8d0f))) (q (q (w 0x61c0c4800d0251 0x4600881268253 0x4a2365c68909e5 0x122a094c5310aa6) (w 0x18c0ca47838ef2 0xb2648c82c88f97 0x24fa032c0650ed5 0x15dc48747ed825a)) (q (w 0x20161aa843e8fef 0x1412416c1ad1271 0xcf44fb4841848e 0x22ee00d88e69117) (w 0x22d2468c7af0871 0xe2c26e48e787fe 0x14c62a9853089bb 0x154e42983e10875))))) (q (q (q (q (w 0x392365c6d50d95 0x7742bd4853873a 0x10f42b5851a9213 0x26d61ff86b0927f) (w 0x11ba420c4e11081 0x11be225844f05aa 0x13143a383130549 0x4f60e5813c8627)) (q (w 0x1e2a4dbc22f041d 0x1ea421f478b82c2 0x26f6203840b0f5e 0x10f421f840b0f51) (w 0x285626f8770938f 0x137626784dd09a5 0x12d425882d908d9 0x1862236c16d02e2))) (q (q (w 0x40c471461986ca 0xc4e1cc8312942f 0x4a250cc479141d 0x12744314a1b82c2) (w 0x1c1224ec4c5098e 0x218e24e870586ba 0x134a50ec16104a9 0x262c46f4a1f8886)) (q (w 0xfe412e851a91bf 0x120417285049443 0x2032511c86b09c2 0x20fc24b480d82b2) (w 0x289617e8496907f 0x289e2398363098d 0x14dc17e85ed092d 0x28ae30384dc9453)))) (q (q (q (w 0x28b6091853703be 0x123a366c45f0d99 0x28be221861f0f02 0x28c60fb81fb0431) (w 0x220a519c47f0549 0xbb43b9488388ba 0x28d6095898c8ee7 0x24760b0891d08a9)) (q (w 0x1bf251bc7a90875 0x1d7c4e34a3986c2 0x1dbc36b4a3b880e 0x15c0c4476f82c2) (w 0x1dd60d18774947b 0x6060c081790dc1 0x140c1cc82e507cd 0x7242634a3f8a0a))) (q (q (w 0x36a520c35708fa 0x8a43c840db8452 0x290e0d2861a8f23 0x172a522c14f10b9) (w 0x18ba2e5c117121a 0x19e2317c67300ae 0x17a2486c6730b2e 0x14ac33a4a478a5a)) (q (w 0x32c32046858d0a 0x2926098898c8c83 0xfd2525c4710a0d 0x187c358871f05f2) (w 0x137c28242f987fa 0x14940d28616949b 0x290e2948a42949f 0x29460ee837709a5))))))))) (q (q (q (q (q (q (q (q (w 0x22ae29580f31155 0x294e06680cf0a65 0x164a4a1c1171285 0x1d4c12d437186e2) (w 0xffc31f459389a6 0x295624c881a8ea7 0x257a0b9c1730229 0x69c32b4a578242)) (q (w 0x44408981ce834f 0x3c6078862a94b3 0xa5252dc3ff0c75 0x3e433d4a5d8382) (w 0x298619c86b294bf 0x254a531c23f1179 0x18aa4a9c1c501fa 0x9043754a6581ee))) (q (q (w 0x299e518898c8dd7 0x116a447c273111d 0x1312534c2130766 0x29ae2fb86fb0612) (w 0x26ca30ac0fd0c29 0x20d40e7810704d6 0x1144263426b8226 0x228416086c294db)) (q (w 0x8c48342c18586 0x2922537c5b910be 0x29c61208a498222 0x2112539c4511089) (w 0x29d61618819072a 0x297253bc2c30775 0x12ec0424a5d84e2 0x26cc0fc851b14f3)))) (q (q (q (w 0x53c14a4a7b84da 0x1b2210cc2191006 0x9b44c74a7d8586 0x140f1498f8226) (w 0x26340a9813f1006 0x29fe41b850509c2 0x20ca540c0fd01bd 0x18ac07e889112a6)) (q (w 0x240a419c93d01ee 0x24d436c47d78fae 0x2a160c181a71507 0x9ac36985cb1319) (w 0x10840c181a70c56 0x1f7c31d426b8cae 0x145c419826b111e 0x172e1218a4902c2))) (q (q (w 0x138426f8a731319 0xf1441b85050ca2 0x172e12185cb077e 0x18ac369c88f14b5) (w 0xefc35986af068a 0x20cc32b85cb14fe 0xd160c182430a2e 0x145e07387e31279)) (q (w 0x24f407b86150c55 0x12ec26a851a81ef 0x117413689b309de 0x172e52e8085022a) (w 0xfe42e586d304d5 0x182c0b083d30d5e 0x29241a286590a82 0x11ac32b426b8a2e))))) (q (q (q (q (w 0x157428d810d0936 0x1abc16c83f905fe 0x5ac36785c7085e 0x135426c827101ee) (w 0x1d8c35f84f3022a 0x9ac110823d0482 0x19641e985410c16 0x29ec40140f7868a)) (q (w 0x1312135ca5d022a 0x2414248826b038e 0x9ae32a81830886 0x5740cf82671161) (w 0x1574447810d0c76 0x135c26c862b0476 0x1b043de83410d7e 0xbfc135865708be))) (q (q (w 0x1824357832f07f2 0x15042e2851f07a6 0x3dc32a861f0f02 0x57628b83450cb2) (w 0x117422f80ed0cad 0x19540ae82210d7e 0xd1432c83d301ee 0x841d887ba81db)) (q (w 0x5760be81ce81ef 0x216a0cfc5b3134d 0x4fa135ca590402 0x26ec40140238046) (w 0xd1623e880285b3 0x145e0b088b10a3d 0x172e31c80570d05 0x252a20fc41f126d)))) (q (q (q (w 0x14a441646d3883a 0x105620a88e68ec7 0x27623ddc52112c1 0x42c23647df8722) (w 0x107620e85788217 0x17f2236c5250ee9 0x149430b45798836 0x185e0e188628bfb)) (q (w 0x4523bac2a112b9 0x32c3ec47e382ee 0x20b624d84c48fb3 0x26ca419c45d0109) (w 0x25f2431c26d14b2 0x8f42b848b1838a 0x44412089ec8ae3 0x432473c0851226))) (q (q (w 0x8ec26b855d092a 0x13bc19f8343046a 0x183425884b70d7e 0x12c631187490c42) (w 0x66c197845d0991 0xabc36b841f0892 0x3b432944ef80ae 0x24de1e486509227)) (q (w 0x1b3a4a5ca090ca9 0x13bc327495d833e 0x18ac0cd81a70a12 0x21bc15689da89df) (w 0x15429a8377082e 0x124417e84ef0312 0x18ac2218a2f120a 0x16cc37886510792)))))) (q (q (q (q (q (w 0x1aec28f87090d9e 0xab60b086230ef2 0xb5c0d0823b0299 0x166c086845d022e) (w 0x114c22d85330a6a 0xbac200826704ca 0x204c153865505e2 0x58415683f7116a)) (q (w 0x2ac1bb8573082e 0x16cc2df895d0152 0x40431d86cf0a3e 0x194c1e481030c56) (w 0x2ae328865901da 0x263408b8161084d 0x60c0818863034e 0x244c05580bd0486))) (q (q (w 0x5360d385168157 0xab621f872f07d1 0xb5e20388530875 0xa6a175c9350dad) (w 0x454055857113ba 0x2ac2b8829704e2 0x11ac22f8a1a880f 0x188c35f84d90e02)) (q (w 0x454344816b0d96 0x24fa277c68f0d1a 0x22ba284c43b0e36 0x101437e86f90f5e) (w 0x1c043d882eb0a2f 0x142408a81bf0c46 0x3b4110819b09de 0x101c1208299040a)))) (q (q (q (w 0x90444680ab0ae2 0x1a7c08a42eb880e 0x15c4277c6eb080f 0x15c427782ea8a67) (w 0x53c08a42eb8156 0x224414d8271131a 0x2ac2b882eb0486 0x10fc45782ac8157)) (q (w 0x1a8c35f42ad8f62 0x32c32242eb92f6 0x1b2e04980b889df 0x18aa397c3430ab9) (w 0x17162a085c50f7a 0x237a137c26f0e1d 0x5414e415382a6 0x281432a470f8896))) (q (q (w 0x53c16c47b18cae 0x45c3d84853931a 0x124c08d86f6915f 0x43419f872e92bb) (w 0x1cbe4a28642867f 0x28d24a2ca5910a5 0x244c32449618222 0x239611e88e49227)) (q (w 0x14c4ca87291269 0xb0c1a987d68e53 0x25ee12089608faf 0x194a48cc91900d1) (w 0xa444a2897d8206 0x145a4a2c64901da 0x4540df8a830812 0x147c38486530a12))))) (q (q (q (q (w 0x15c442982410516 0x1924076819b128a 0x112c26c895c8a2f 0x13c41e683d5120a) (w 0x5ac351875b0886 0x454346868b0d1e 0x183c306861f0f02 0x124c14e44f18c42)) (q (w 0x201c00683cd07aa 0x69c3ad86d9120a 0x195c32c84430f62 0x1e0428f87090c92) (w 0x1954310860f0c3e 0x40c54283a30632 0x90428f870909e2 0x3b414a89b30442))) (q (q (w 0xa7628b86490156 0x1a3434586a312bd 0xf34081814c879b 0x299c31081170c1e) (w 0x3b414e825d051a 0x9c44fa414d8c92 0x53414c85710536 0x1e14401414d8a2e)) (q (w 0x18ec074862a853b 0x135c24a833e81d3 0x1b043dd823b096e 0x1a3c17586350d46) (w 0x188c3a485c50d16 0xa540cd86570d12 0x4540f2810704e6 0x534073898912c2)))) (q (q (q (w 0x9b40dc8294820f 0x26244b08115020e 0xd0c37b4107829a 0xcfe2d988a885d7) (w 0xcfc05288af0439 0x135c24a82ea867f 0x195c11d833f0c66 0x1eec25b830103de)) (q (w 0x195422f81030336 0x1834355875b0cae 0x223414a86210c1e 0x188c3a4865712c2) (w 0x196449b86cf0caa 0x1952083c14d020e 0x24dc32b86590eb6 0x41e08382210cb2))) (q (q (w 0x15c40f7c97b0229 0x53408382eb8e22 0x1c444bf8114820f 0x1d6c11089888603) (w 0x1bda19fc68b022a 0x13cc23584d909ae 0x5ac4c482210d7e 0x1acc17f8341022a)) (q (w 0x191a19fc33f0d5e 0x1ef431c80fd07fe 0x171c073868f0d5e 0x1a8c25843438d9e) (w 0x6e40cd85c50c6a 0x25ec1a1833f1356 0xbac32b814d01ce 0xcfe32983d3029a))))))) (q (q (q (q (q (q (w 0xa9c2698759089d 0xd0e1db83bb06de 0x45219fc33f0cb1 0x127c28d43cd9312) (w 0x113e22f888087ab 0x146c15384331089 0x66c3dd8491089e 0x45413689ab1322)) (q (w 0x1d2411084d51312 0x188c3ad86c10c1e 0xcfc32a897b0c42 0x113e32c814d020e) (w 0x23bc19680450331 0x2d405982a70012 0x110c1a18117100e 0x183c30f87650f62))) (q (q (w 0x210c40343438c42 0x110c327857305da 0x18842df860f0686 0xefc19f81010d9e) (w 0x19640a68107089e 0x195c0a682eb0caa 0x5362b88406820f 0xd4c04288830b4d)) (q (w 0x2740f942eb8206 0x13640ec8265046a 0x241424782fd107e 0x110c0ce81a102c2) (w 0x24d436c863b0c56 0x40432484a305d6 0x195432c87810206 0x188405a87090c1e)))) (q (q (q (w 0x2ac473851f0c3e 0x14cc48981070c92 0x26ac0f7409d820e 0x41c04e81bb11ea) (w 0x19242b28a84813b 0x40c04e82c1020f 0x7be32480ab1226 0x103413985090531)) (q (w 0x8d6138866283e7 0x29c41608115020e 0x7bc32480ab0ae2 0x25ec2424107813a) (w 0x1dca083c09d020e 0x6740ec8781107e 0x1f9c30f83330342 0x32c2d2851f11f2))) (q (q (w 0x58431d864f0c56 0x40c39487d70946 0x192405589130202 0x29c40a6809d020e) (w 0x1a2055c09d020e 0x20b400e80770646 0x116c4c581970d3e 0x6ec09a89ab022a)) (q (w 0x2740838a710156 0x27619c841e80ef 0x217a055c0f90c99 0x1eea083c21f012e) (w 0x6a429b861b02e2 0x8dc119838f0b36 0x15042f8875b0d82 0x1abc19e83410caa))))) (q (q (q (q (w 0x1dc32683d30c12 0x1934079863a829b 0x68603b80aa82e3 0x984232414d829a) (w 0x8e434382310d7e 0xbfc1fd85410b0e 0x108435386af0c12 0x53434880770cf6)) (q (w 0x196403b814d14be 0xe1c0f389f6829b 0x1abc17c857b0682 0x32c4da8415050a) (w 0x161c13183ff1156 0x79e36785bf0a82 0xb2a0f7c5c30e9d 0x8ce1c182a10722))) (q (q (w 0x19e211bc377143d 0x1f4432642cb8d7a 0x15042c386210c1a 0x53403b8609065e) (w 0x1c483414d87a6 0x8ce119879285d7 0x1e8217cc5c90549 0x1804193829f0612)) (q (w 0xa8c1a482f88667 0x7e40fb851a867b 0x4ac0c9433f83c6 0x25c4044343836e) (w 0xe4613a851a870f 0x532203c41d0c9d 0x110c4f4414d8342 0xdc61bc83708343)))) (q (q (q (w 0x23da032c13300c9 0xe0c3d34133800a 0x2d433482c5000a 0x8e429d42c58e76) (w 0x155c386811486f3 0x69c2b9876e889f 0x1bf421c44658c92 0x222226bc6d50963)) (q (w 0x1ebc26b44f187b6 0x1ad2284c6d5110a 0x41c10d81170442 0x117c1c08383012e) (w 0x25e36a83d7077e 0xb1436e89830779 0x19221c0c6690e76 0x56c147819502c2))) (q (q (w 0xc24192848f0a36 0xf32192c66905d2 0x784033851792c2 0xbaa299c21b0012) (w 0xc94194853300c6 0x88411c864d142e 0x1a743c0860b0eee 0x1adc40384d50b9e)) (q (w 0x10f41c082a70762 0x19a416287a50f5e 0x25c36a83d7077e 0x25e39d86550886) (w 0x175c29f85730e95 0x86408b825d0896 0x192432a8443131a 0x12242ee84ae85d7)))))) (q (q (q (q (q (w 0x65417543258a3a 0x4040f1828d051e 0x1982175c6d5131e 0x8e429d819b032a) (w 0x124428d82eb0c9a 0xba401f8045064a 0xd54197845f0a3a 0x110c21d80e7068e)) (q (w 0x1ebc1da83950caa 0x2436a86690872 0x25c1dd82c50166 0x2412175c73b0cae) (w 0x124425785f10c3a 0x1474232825d0a36 0xde2192c6490cae 0xc94080864d0c5a))) (q (q (w 0xbac46d832d00a6 0xed405983950012 0x117c39d851d0776 0x10e43d78355065e) (w 0x10ec07382c50cd2 0x110c36a8657012e 0x7ec08a42eb8caa 0x4ac3be821b064b)) (q (w 0x29bc083833f0a36 0x1cec1be83b3072a 0x138c1c8810486f3 0x4ac0b281151356) (w 0x69c324898b032a 0xde41db80b30012 0x12442f884b70336 0xc8c40385cd0d3a)))) (q (q (q (w 0x147422182eb054e 0xcbc32a845f0e76 0x19a421c87af06aa 0x195c04b843b058a) (w 0x19a427886fd0daa 0x142204bc6d50e76 0x19641ee866909e2 0x25e39d86d5012e)) (q (w 0xbe2175c50d0a01 0xd4c1ee83d707b6 0xde444484d686f3 0x1cec04b86d506a6) (w 0x227c00440978cd2 0x29ac03a87d68703 0x1b0c42b8903026a 0xe041ee83db1126))) (q (q (w 0x1bec161832b007e 0x1cec04b82c50daa 0xd4c33442c58cd2 0x1412232c2c50daa) (w 0x12be40c82c114d2 0xb0c3d283bb14ea 0x19a41a38465012e 0x25e39d86d5058a)) (q (w 0x192a162c80d1491 0x135e1178465812e 0x17dc18488a30989 0x14ce37d890314fa) (w 0x227c481886d0775 0xf7433480970586 0xb0229dc73b0daa 0xde436a45338a66))))) (q (q (q (q (w 0x4540f285468acb 0xad40d781b50b3e 0x12dc14482d10c9a 0x12540ad81930336) (w 0xc9c1748489091e 0x48409282a70c92 0x112c403811d022e 0x163c34e861d0e92)) (q (w 0x117c309860b0c22 0x110c2b286570eee 0x39c26b85330caa 0x10e421e83bf07ae) (w 0x1cec20d80970a3a 0x1b5423286690632 0x1cec36a88010cb2 0x17c43c78648812f))) (q (q (w 0x174c34e81170242 0x14741538323100e 0x195c22f832f08ca 0x49633486d506a6) (w 0x2941b785ff0419 0x77409283bb076a 0xd1c3d284d708ca 0x110c33486d50e76)) (q (w 0x196439d82c10caa 0x19a436a809706a6 0x49429d8508824b 0xd4c1a683470f4a) (w 0x1b54334873b012e 0x4960568650812f 0x1b5415ac4f10df9 0x25e334873b012e)))) (q (q (q (w 0x18a220dc2bb0df9 0xbd2232c0eb01ea 0x11c443444d78006 0x14263f2851a89e3) (w 0x150228ec2db0769 0x1e443324533812e 0x7400c83ba8a77 0x150604b86ce803b)) (q (w 0x299432945658b8e 0x19cc07d86308af7 0xce432b40fb8cfe 0x169604b86ae8b3f) (w 0x170e04b81211275 0x10fa2e2c8490af5 0x25c35845c986c2 0x19cc29286828b9b))) (q (q (w 0x1cb42ca867a8ba7 0x5c60b886528b2b 0x193a055c0ab0ca5 0x14ac33d459f8b3e) (w 0x148432b45d78a4e 0x40c2e445dd8cb2 0x148419d86388b93 0x39c32f857a8bef)) (q (w 0x18462b982568bff 0xa2230ec3db0df9 0x3ac31d462981b6 0x25c31046338c9a) (w 0x17f604b85fc8c43 0xe9a2fac0970be9 0x25c21743a7812e 0x10ae04b842a885f)))))))) (q (q (q (q (q (q (q (w 0xfca1fac09707e9 0x25c1f843f3812e 0x10b604b842c87e3 0xeb21d5c0970755) (w 0x25c1d443ad812e 0xfde04b83f68753 0xc72276c09709d9 0x25c18f431d812e)) (q (w 0xc6e04b831a863f 0x1ef2190c0970641 0x25c3f44661812e 0x19a604b87ea8cc7) (w 0x147a279c09709e5 0x25c30f451f812e 0x188e04b86228c3f 0x1f9a15cc0970571))) (q (q (w 0x25c15b4683812e 0x1a1e04b86b2856f 0x1af234ec0971169 0x25c43746a3812e) (w 0x1aae04b89748d4f 0x18222ccc0970b31 0x25c3c54609812e 0x186e04b861a8d5f)) (q (w 0x28ba358c0971369 0x25c21346b3812e 0x1ad604b8812884f 0x293a35bc0971155) (w 0x25c52146bd812e 0x1b0e04b89088d83 0x1d6a076c09701d9 0x25c35f46cf812e)))) (q (q (q (w 0x1de04b80768d7f 0x7ba0a6c0970299 0x25c16541ef812e 0x1b5604b8a608597) (w 0x1b32256c0970959 0x25c0f346cd812e 0x79e00c894e812f 0x13143fd83091049)) (q (w 0x16cc1d546dd86a6 0x1954090864a8e1b 0x496092864a8e53 0x2b4396c7db0751) (w 0x1d2e0dd86488e77 0x15123acc7fd0655 0xc493475b82c2 0x5023bbc96f0ff6))) (q (q (w 0x1a40cb47858036 0x6523c5c1411316 0x3123c7c1931176 0xe02062c22d004a) (w 0xf442cd401d803a 0x7fc125422d8796 0xbb40b085988703 0x16362c6842e8797)) (q (w 0x14123d3c35914a9 0xcaa3d8c23f12f2 0xc4c21f405d80ba 0x7860f08a008f77) (w 0x10b23dec0b511a5 0x2e2198c33107fa 0x61a3ebc003000e 0x126c47547db828e))))) (q (q (q (q (w 0x1f9e26f88148fcb 0x1fa640d817d0f99 0x4a22c6c58d0e9d 0x20dc03b41298fb6) (w 0x1fae2c7851e8fb7 0x1a0a3fec4910a35 0xe6c281480382c2 0x11544338151054a)) (q (w 0x79c05c480988f2 0x134c41c83f683cf 0x107c3858854901b 0x204e09a845a8e17) (w 0x17d2421c3530fd1 0xddc1fb45f586ee 0x21b603d865890a7 0x1922437ca47092d))) (q (q (w 0x143418b48838316 0xad43b6488985e6 0x45244fc735056b 0x22a624d85010826) (w 0x1bba455c9a508f6 0x20c419348af856a 0xeec04986c50656 0x14a433b4831876a)) (q (w 0x20c22ebc5d70d1a 0x10e420d85d70f5e 0x106e45785d70f5e 0x92c48b81131321) (w 0x137c28287bf095e 0x221453b85d70df2 0x15bc33244af8b2a 0x22bc25748318cf2)))) (q (q (q (w 0x15bc335441b8836 0x14ac41848af8d16 0x262c3248831915e 0x1b1411f80090282) (w 0x126c25d84b9022a 0x128c1be83930a36 0x1efc28082b509ce 0x1f9c26f85050442)) (q (w 0x194a15ac4af113e 0xcfc10d437d8a56 0x19341ee837c895f 0x1f940e647bf8836) (w 0x22be0c8845a913f 0x44c3f2871b0a35 0x130423a88af039a 0xb0c53e8499098a))) (q (q (w 0xf6c17c86fd054a 0x1cd42ca835307ae 0xcca0e6c41b0f7e 0xd4c37e884b0f1a) (w 0x144439a85950eda 0xbe62ca87350eda 0x5a220dc4df0a01 0x18c4e6478d9406)) (q (w 0x1efe0b381690006 0x22be345852b0cf1 0x22d624d81750a35 0x192245dc9250c01) (w 0x112c0b081170326 0x16f429f86bb04b2 0x110c06584150b82 0x105633b863f06ee)))))) (q (q (q (q (q (w 0x209a2dec3530ddd 0x1f34263849908f6 0x1f941924827898a 0x13ec3bb851a864b) (w 0x209c23d84710976 0x234c45484c091a7 0x16f439181cd064a 0x11ec45b48a985f2)) (q (w 0x22a43b686fd134a 0x247c45748a985f2 0x12ec28348b782c2 0x88c41f85fa91b7) (w 0x17ee295866b044e 0x1994221878914a1 0xb6441881610bf6 0x4540b581b30c92))) (q (q (w 0x22bc28284d509c2 0xbdc18384390d0a 0x11f4174882305ea 0x269440d84c10ff6) (w 0x16f441388a911b6 0xbe427381cd0946 0xc1e082843e85f3 0x193417c85290cad)) (q (w 0x1cd4391832485f3 0x16f645982f8864b 0xf843fd87a70549 0x64422a45fb86a6) (w 0xa941cd89df0eae 0x11c440d87e90932 0x1c943fd8329104e 0x1c8e0e682f90b7a)))) (q (q (q (w 0x60c335852b0cb5 0x128c11f8a11121e 0x196e110844509ce 0x45424d81810a35) (w 0x45c2da85770cb6 0xa9c4048455082e 0xefc23889df1192 0xd2434c81cd0d0a)) (q (w 0x196e17c87710736 0x11741bec37d0829 0x25c412e81790986 0x16f424d88b50a36) (w 0xbe41cd81cd0d0a 0x4c3024415915e 0x9d43df837c8027 0x12fc08a851b04ba))) (q (q (w 0x140c22e847d0972 0x26fa1bec8af0d0a 0x18160fd811502aa 0x45400d823f0281) (w 0x6e4a089af032a 0x6c3248a0b1061 0x181428d84bd0f7e 0x10541be822109fe)) (q (w 0xe6c34c84e70946 0x17ec391865b0ee2 0x1c940e682f90b7a 0x195c294864c8037) (w 0x146a00dc01b097b 0x130427c847d113e 0x7341a48499104e 0x13e41c845fb85f2))))) (q (q (q (q (w 0x6dc2608115020a 0xcf441243918366 0x73439a859506a6 0x17ea2cac01b0b7a) (w 0x224c0e688270722 0x1ea418488c10b7a 0x195c00d859505f2 0xf84381864d0a52)) (q (w 0xe462ca85bd05f2 0x105c0f580a90025 0xddc2d78751134e 0xdf427f86048027) (w 0x178424484910a36 0xac20a84430026 0xd241c2839b05ea 0x149417483bf0d8e))) (q (q (w 0x73434285d70b2a 0xbe400d8893115e 0x4e1c8864d0b7a 0x4c411887705e9) (w 0x16f417c81cd0722 0x15cc47040138036 0x277c19280e306ee 0x10c1cd839d054e)) (q (w 0xc2c17a82a50c02 0x206c3f488930932 0x1cd42eb86850cb6 0x16f417c83bf039a) (w 0x6e009801b05d2 0x6c17c83e10e49 0xbe40e683e88057 0x412015c02b0b7a)))) (q (q (q (w 0x32c47041cd84ee 0x1e9c25e430b86ee 0x4c17c837d8f52 0x10e2009c01b0056) (w 0xd542eb401b86fa 0xcaa015c01306ae 0xbe6262884b00ea 0x1bf21bec72b0ce9)) (q (w 0x20c217cc80505f2 0x206c282823f0442 0xbe439a811509ce 0x55c0e181bd0c92) (w 0x144428684c50982 0x12f4251802b0026 0x1414192851a85f3 0x13140e181150826))) (q (q (w 0xbe421c87351482 0xc9625e80130056 0x234c0fe82b50741 0x45415285010a0a) (w 0x126c24c85130a16 0x1cd452088ab064a 0xac00982f90872 0x1de445b42b5897a)) (q (w 0x16c4324886b10ba 0x209c20b81bd0976 0x180443282a70d0a 0x124424d8499022a) (w 0x290415a83bf0056 0xbe625e80130e6a 0x219449584d710fd 0xa9c36443258c02))))))) (q (q (q (q (q (q (w 0x183c36b844900a6 0xe462f385e10e12 0xba418b80710651 0xc941518391091e) (w 0x22bc324844302c2 0x206c0cd81bd08ba 0x1cd417c84c50982 0xad425e802b0026)) (q (w 0xbd403d833c80e3 0x1b7443f81c31046 0x12f415a88b306f2 0xbe600980710056) (w 0x1c417c801b0e49 0x1ec39a401b8056 0x6c18986fd0386 0xac25e82b51166))) (q (q (w 0x14ac33f40138026 0x16c200dc0130ce6 0x20bc42a84911076 0x18d2015c443055e) (w 0xe242128559066e 0x1374129841d07ee 0x6cc2aa811503ca 0x125c32485eb037a)) (q (w 0x1b4c4f4815f02c2 0x1bc42df87810eca 0x139c22485d50b9e 0xbb42eb84a30e6a) (w 0x2032038c4430036 0x21ba129c37b03be 0x10720afc16302be 0x16fc15ac2591442)))) (q (q (q (w 0x27a42f385e50a7e 0xbe6176825302be 0x178c3a8838f0999 0x1c644f483730bc2) (w 0x33c066852d02be 0x1c415582b305f2 0x110c00d85d70946 0x7ac1c7878680e3)) (q (w 0x12242f0875107da 0x33c0b182b482bf 0x7ae066825282c7 0xdcc1fb815f07e1) (w 0x7ac29a86070b36 0x112400a82ab02c6 0x14fc30785bf0896 0x12242f385e10bca))) (q (q (w 0x117427c847d00e2 0xbdc24c84c50982 0x110c015868510ca 0x1cd427385d7077e) (w 0x56457801b05da 0x206c24c886510d1 0x1cd4009801508e2 0x7742fc40158bae)) (q (w 0x14ac31a40718242 0x6c00980570c5e 0xcbc1e5801a82bf 0x22ba0b1c0150336) (w 0x175c39a86e10e16 0x1dca0f5c32f0036 0xbb418e85a10f02 0x7ac248832f0036))))) (q (q (q (q (w 0x1cd438283d90d0a 0x542eb83bf02c6 0x146c27c86de83d7 0xc74461848e84a7) (w 0x6c22182ed02c2 0xda418786e1115e 0x1cd4009816303d6 0x54170832f0bae)) (q (w 0xabc46488ae82c7 0xefc1bb8965054e 0x1cd41ec8685065e 0x175c00a870505da) (w 0x58c0af81eb8036 0x1fb438b895682bf 0x175c39a84710dc2 0xace38b811482c7))) (q (q (w 0x1cd425f81b3036e 0x174422542b58bae 0x64c0298117063a 0xc4e45a877d05f3) (w 0x262a17cc2f90329 0x56c0b489e911da 0x110c176831305f2 0x94c261845d09f2)) (q (w 0xc3c0b188af056a 0x57c32481eb06d2 0x54197869905c2 0x4c39a85d70036) (w 0x112c4dc831c802b 0x17842f2860f0de2 0x6e176844313d2 0x5400987a90ba5)))) (q (q (q (w 0x6c0ad82f882bf 0x1a4a00dc2ed0886 0x5433c85250f52 0x57c197801a82c7) (w 0x1cea00dc01506b2 0x36c33881eb83ba 0x14ec0f542538a4a 0x116c4e182530cca)) (q (w 0x19441bb8965054e 0x58c23882ed0f4a 0x130c22e815f0036 0x541ac832f077e) (w 0x259415781628037 0x19441bb82ed10d2 0xefc00985d30f4a 0xacc00a8359065e))) (q (q (w 0x6c25f81b3036e 0x1ea200dc0150862 0x21a20f5c01506b2 0x6c3d284b90026) (w 0xdf2129c01506b2 0x1e941298163105e 0x6c248815f03d6 0x6e00a8359077e)) (q (w 0x172c0d189630639 0x6320f5c5250c72 0x7ac317831d0de6 0x58c22d811702c2) (w 0xddc4b282a7055e 0xf840af82ed06fa 0xcbc1df801307ae 0x6c324836506b2)))))) (q (q (q (q (q (w 0x1d7c00a401b802a 0x36c29d401b8036 0x543d4872481b7 0x19b4114828082bf) (w 0x1b444d341638cf2 0x16ec2c785af02c6 0x7dc27783f70b82 0x4541bb82ed04ea)) (q (w 0x58e12e80130d02 0x2942258739134d 0x7dc518821b022e 0x94e0ee872c83d7) (w 0x7ac33380ad0452 0xac33983770886 0x1f940b181150026 0x55c27c84ff0a36))) (q (q (w 0x1304073819b08ba 0x102424c88c1098a 0xf74328815f09e2 0x541df80130e4a) (w 0x162a009c4bd0036 0x3fc21d401583ba 0x1b94324401b881a 0x57e28585008057)) (q (w 0x14020b1c4fb1319 0x1bb450941eb930a 0xace439837e8503 0x131215ac75f1035) (w 0x126c49742f98a22 0x25c426f86168627 0x70c08243378936 0x1bb44b584c7081a)))) (q (q (q (w 0x4c150847b06be 0x41625e87250dde 0x12f41b281cd0875 0x73600986ef0872) (w 0x4c0e688bf0a35 0x12f424d86ef0e4a 0x4e37781050dfa 0x1ea082c7e70569)) (q (w 0x4e39284bd0026 0x1d3c2c3855f1239 0x3ec0cd81b30cba 0x185c08286e10c62) (w 0x4c33981150936 0x138440584710fce 0x3ee5258221102a 0x3ec3b887e90229))) (q (q (w 0x20543f3880b09c2 0x416299885081f7 0x14520afc15f0981 0x4520e6c15f08fa) (w 0x41215ac15f08fa 0x13ec28d86fd1346 0xcf623d80130442 0xd6626f88890549)) (q (w 0x66c1ac833d0a09 0x24262817b0386 0x11ec0e682b50fca 0xa9c2d3433d82be) (w 0x110c310860f0892 0x1174009833d0cf2 0xad40d981c302be 0x234a19ec1cd098a))))) (q (q (q (q (w 0x1f844c685b9112e 0x11f41254359898a 0x110c0ee866c8497 0xdbc26684d106bf) (w 0x1adc3264369876e 0x2243a0863b0ca6 0xcac4948369011e 0x1c9c26a84df054a)) (q (w 0x1d4423d824b0a0a 0x1c0436b80530c42 0xcf41ac86490c46 0xad43f2815f0366) (w 0x4c0e684c50336 0x19e4355866c811f 0x1db415388810d16 0x1b5c02987770656))) (q (q (w 0x1884311860f0e02 0x11ec22e80130c92 0x13140d9819b02be 0x73415a808f0d8a) (w 0x1f94469829c8497 0x78c26286c50366 0xad404780050496 0x1ea047c15f039a)) (q (w 0xeb2047c08f0226 0x3ec047415f86ee 0x4c2e68676811f 0x1fac14240fb9346) (w 0x268c00980fb039b 0xd5c1a9832f04ba 0x29343b840fb811e 0x3ee04780fb0442)))) (q (q (q (w 0x4c33b859d0c85 0x1fac11085cd03c7 0x4c3b884df0a0a 0xd5c1a989a3065e) (w 0x20f426f85088497 0x3ec125834f0ee2 0x9dc52d40fb811e 0xd4c273886d0ca6)) (q (w 0x3ec1fc8a150a12 0x266c33b408f811e 0x3d40f740f181e2 0x133c3a8862081f7) (w 0xad6047864e8497 0xcf625b85330be1 0xb6e40882db08a5 0x187a1acc1a50209))) (q (q (w 0x4c30d43699216 0xdee374862286e7 0x131a1bec7ad0c45 0x7ec467437f88ea) (w 0x14041c085068713 0xe3e3bc86228703 0x64e0ca87850325 0x115a1c8c3ff07e9)) (q (w 0xe860cb84c70646 0x1bf42028473128d 0x81e103846e875b 0xcaa209c22f09e5) (w 0x1d3452e44159146 0xdf2212c0bd083b 0xbb41fb437d85da 0x188a22bc64f06ee)))))))))) (q (w 0xdec2cb446f8e02 0x161c30587d088e7 0x5ce0aa817288fb 0xf1421785ab134d) (w 0x97b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(8,10847144907794660253719),(9,1572993),(10,270246767659106330),(13,123709554925713),(14,8523368657784717566090),(17,1035937327380496551),(21,127558852468782),(36,15717511525130361974661126),(40,544755279439118145865691332752),(46,936862535235281035),(50,932345739924816007),(56,35062649239486433507794986),(59,136352395354240),(61,16712081580),(63,62871780364736984255660168),(66,16175136961),(67,126033542186047456325828627),(69,8117414157133615882380),(71,9187564034978701901902),(74,1040449725315375251),(75,4722875442958214365213),(78,100949475365906288218857486),(81,66498742345067554189582476),(85,15033958433),(91,972895731106365586),(93,14362787991),(94,16712081601),(96,106692426361853992660893725),(98,84626836699537328664903697),(104,1278107),(105,93698835389548385819475990),(109,136352328237113),(116,10470162465),(118,869295341987176495),(120,1008911880117420065),(123,119310837670039),(125,576496490189807633),(130,576496490189815840),(131,116010759012502),(133,911232676960712175905661231149),(134,222104838832168),(142,13208413748962376736809),(145,31131758528153741401669642),(146,14362787863),(148,6125540257300004097690147737665578),(153,100617059221639),(155,8523206506205483950226),(156,127007486042247),(157,8523364149785366216838),(158,1085495067438227601),(166,9150620989088137683041),(169,1049435481946030249),(174,8855504605810728960144),(175,188022327394326),(177,9187582058721449509030),(184,123158188490785),(185,101716906614955),(192,1121528813870096557),(201,8486322025807343861928),(207,235851150450710),(208,199018517487658),(211,131951059410991),(212,1842034374364004401),(230,576496490458316832),(232,1080969475564880016),(233,126456722907200),(234,8855301946026721869968),(240,968375087236817043),(241,96722330575292252660629536),(243,7896030718498174066834),(245,75264635318065312367788238),(247,4722659247634904252433),(249,9150598476591048949917),(259,59822521210098784730594229708680224808),(268,69520355917831526730317998),(278,224306882355276),(280,1441222253865246752),(281,8486470661086043586694),(282,106114483224721),(283,203416564064306),(293,70376529608754),(297,3247018815224197603350),(309,616568195125877223662843969680),(311,869290946961080477),(320,132506252411040),(334,8486331036855090684078),(342,9150598488137800474784),(345,8486475167988299972808),(346,1121528812863488078),(347,846849518089030855946956030024),(348,827042477460455760500823244872),(352,1117024664487125199),(354,15503646889),(355,14564352146),(356,1040449175492542607),(357,8486367035408291201062),(363,8301994203254759858316),(364,8486331036855224877224),(365,1044962121505972430),(373,136904768725208),(380,132505983910064),(381,199018182058061),(384,869295345477476512),(385,15503794342),(387,8302007725050905723024),(389,396364600931041309),(390,134702590951592),(392,8301958174457740894356),(393,1121528812326690989),(397,1504246261309063238),(398,1504246261309063182),(399,1504246261309030414),(400,1504245711217672206),(402,9187514495932623872204),(408,12987084341975443939360),(409,9150670554527931424966),(411,9187564026180326891665),(414,576522881690370096),(415,129757137494162),(417,1085468127255675049),(418,616566985941969825737838313646),(421,116562259992721),(424,3514641),(428,4722875425365424463904),(431,126456051818547),(436,70376529477682),(438,72543814295617704243101838),(440,3210107309380807507974),(441,864726866609963040),(444,8892366595151921602767),(445,2744448),(446,70375992582186),(447,1085494517749383337),(448,9187523502581048852648),(451,116010826260627),(452,136904768463029),(455,2973824),(456,1558298802350432282),(464,72846340961476934196650150),(467,1540279456911474758),(468,1540279456911474710),(469,1540279456911376406),(470,1085494518890602672),(485,360331404120547342),(486,869295895233290408),(490,1098999269116313773),(498,1117015867454570701),(504,190221686292554),(505,190221686292506),(506,190221686226970),(507,190221015138330),(515,190229336784922),(521,576527280542253111),(522,7674777888649905578151),(523,188022394642502),(524,12987016787981905813536),(525,136904768684245),(526,1117025211692531885),(527,12322888959833724805134),(530,132504104648877),(531,576487143736950822),(532,2744631),(533,12987084341976316444704),(534,12987084341976316379168),(535,12987084341976047943712),(544,172626681389082),(551,7121253956603356496011),(555,190229336743962),(562,85771571175457),(563,819750800968704143),(564,15053088161831360036940),(566,96718529974000387191210001),(567,2482304),(569,576517382991380559),(574,124528251687765581851271200),(578,9150666051476381884584),(590,9187564032779745624237),(592,131957301805227),(598,316949224232501751111798423584),(599,8707854095876281778322),(600,123709555343560),(606,4722803379867624931350),(622,13726043988679308247090),(629,203417436479543),(630,1020099166546597742856454406176),(631,126454307012635),(633,576527280542253112),(650,132507057422504),(651,869295895434657967),(654,972895731106586825),(655,3539072),(662,213856219643910),(663,8486466158039661658246),(664,162181455118376),(665,3383424),(666,224851335921670),(667,224853617901608),(668,3449143),(670,62262631504483561375055886),(671,3547451),(672,3506304),(674,11142297321521979711530),(675,216057524879400),(677,3514649),(678,968387729405624455),(679,220455571390504),(680,3187015),(681,1121528813467697312),(683,106114953126063),(684,218258695880776),(686,222656742391880),(690,2891904),(692,316946806048744545341571121166),(693,15906513073),(694,3383607),(695,4427723037477165260847),(696,106115154485408),(697,1277979),(699,3547447),(700,441401147832811542),(701,15033565217),(704,13208332681418425950255),(706,64685206127272410331078795),(708,596758433233301074223644999712),(709,2213861520664204460058),(710,2596388616234354981376979225542673),(711,3547457),(712,3394592753520155508758),(713,441397846814834714),(715,1504258906229702735),(716,24181431311148993462222862),(717,224306009833544),(718,11806492703664302719005),(719,131955220553809),(722,576514084792107040),(723,7674777888649368436870),(725,2892119),(727,3449175),(729,3514711),(731,2892123),(735,3514715),(737,4722830383870988599310),(738,8892339555960024727585),(739,3514721),(740,1013428676904624273),(742,576514084792041504),(750,16644964481),(751,486429444907851790),(759,3800425643785434251290),(761,105561236906039),(762,70374918905882),(763,9150233649832362909775),(766,544971292731113504),(767,1008912432020971553),(768,114363102494918),(772,544988887132012576),(774,3449209),(775,3449191),(776,172633795035186),(778,106114483200145),(780,1085491220019650705),(781,576496490458251296),(782,123709890961623),(783,3408000),(784,3440768),(785,3473536),(786,576517383058546767),(787,123708816728209),(788,96723215973956399202172960),(790,864786795631353905),(791,7600923328665922953231),(793,12886179873),(800,113260167282715),(815,869298093920878737),(816,12987016787981636993041),(817,576491542320398358),(820,576527278595825714),(833,70372099964954),(835,576514084523606048),(836,136354475982937),(843,8264925050529462878257),(844,14832836817),(845,113813011112078),(846,190221686292509),(847,132504104575136),(848,2941231),(849,70375656964134),(850,13208413754460270542886),(851,70376529608786),(852,1117019166458298457),(853,53330676473904),(854,3088695),(855,70372771119151),(856,576514083986341917),(857,70375656996906),(858,70372771053594),(860,131951059804241),(861,3481959),(862,4464621008333423632416),(863,576527279736946744),(864,508942496047685664),(865,70372771160090),(868,977397681265098894),(869,117661905379462),(870,4722911480553876881456),(871,4722911480553876947000),(873,183623811194950),(874,4722875442959758254112),(875,166029477404686),(876,166037933129742),(877,11437526296992653131814),(880,1121528814205984944),(881,1040449725315334286),(882,127558852468911),(883,12684861504),(884,3481935),(885,1085473625350676640),(888,3514703),(890,3416379),(891,3099395317540793450536),(892,123709555335328),(893,1040449725382910154),(894,15101305032),(895,1490995),(896,3481903),(898,132505379938449),(899,2810167),(900,3547439),(902,1932092624492609558),(903,59485062437019035034756677438475403335),(904,106114617548960),(905,1040432131183337622),(906,9150593972441799458873),(907,1121526065158389941),(908,213310893555784),(909,136355885293748),(910,132506252452049),(911,3416411),(912,2842967),(915,1121528813467664568),(916,126456051392551),(919,1117015863359905820),(920,16644833409),(921,136355549806721),(923,1687627),(926,127558852591655),(927,792729753228730503),(929,9150670557827942449320),(930,16443138194),(931,132505715417264),(932,3481969),(933,132504104607790),(936,3449203),(937,864776896872423488),(938,113812742193290),(940,7674777880953391005831),(941,1360143716006101039),(942,113812742193233),(943,132506252378321),(944,1918659564040838266886),(945,13577312602188029632529),(946,3416435),(947,166029410222094),(948,936862532081139847),(949,96218408665226),(950,1085491220020134095),(951,270242369075625998),(952,132505379938511),(953,199018853031983),(954,1008923428546789520),(956,3481963),(957,1103505617925578959),(958,103915594293390),(959,576949579437753854169768378502),(960,3416427),(961,233653469462570),(965,569514684466392652439331405958),(966,114363102232747),(967,8597218666330316988586),(968,136352327213111),(969,8486470663288824971398),(970,1013428127551529110),(971,1062970470956474549),(972,936862535235461255),(973,106115020226720),(974,1040449725315760270),(975,995413729243398294),(976,9150670557827942711496),(977,134704738697416),(978,123709622509772),(980,136904298930380),(981,9187577558973267247304),(983,123709286916303),(984,1121515066753458342),(985,136905573728361),(986,106115221528736),(987,123709823721632),(988,3023163),(989,8892344074954157195424),(990,972895730905047175),(992,1013430876196315281),(993,468430992270090319),(994,1121520016703504534),(995,8855450584058294812829),(996,13652220971491749609499),(997,932341891634380939),(998,1121528813870252208),(999,132502963167313),(1001,8892375597952793968813),(1002,1040449725517127830),(1003,14362534027),(1004,4722803380417514962973),(1005,1044953873759264896),(1006,13577312604388730871887),(1007,8855450582408893153424),(1008,1035925232752582790),(1009,130304208887976),(1011,1121528813870317781),(1012,1121528813870252205),(1015,53332488683585),(1016,114363102478471),(1017,106114684551225),(1018,1085491219147604103),(1019,238048025960486),(1020,8486475169637500305608),(1021,8486466158589753508040),(1022,134155184078957),(1023,75264635363109005894017224),(1024,1121520017039089872),(1025,70372100005914),(1026,1013428677307007121),(1027,13208413754460270772294),(1031,136904701305001),(1033,127006882062511),(1034,1121530463808970968),(1035,1080992019110232231),(1036,1040450275608510671),(1038,11806425149669825175584),(1039,1121530462130938039),(1040,136902151184556),(1041,69521130771167260804972683),(1043,9187564033879257505968),(1044,136903627759817),(1045,203426093613138),(1046,132505111232685),(1049,16174817385),(1050,72542670448848202592682128),(1051,1121523865061171383),(1052,3039579),(1054,14832697501),(1055,4132561606655254822952),(1056,136903694753973),(1057,9187564043226247192749),(1058,118761685942470),(1059,132506654941382),(1060,1085473625686147217),(1061,132506990485703),(1062,132506990485680),(1063,118207567044679),(1065,190221350682650),(1067,1085491220020125856),(1068,14430118089),(1069,1121502422705299632),(1070,1044962119358202024),(1071,100616455241874),(1072,136905572950073),(1073,8855306450726129352848),(1074,136903762043084),(1075,136904701501641),(1077,136904768413877),(1078,16174645368),(1080,1121520016703463627),(1082,8892393620597372199057),(1084,100065692762251),(1085,1080992019110232241),(1086,127558852731087),(1088,196819561537606),(1089,1360182748199043086),(1090,1121528264047395029),(1091,136905641001160),(1093,279803768429039432424491483185),(1094,12953559208),(1095,106115221397649),(1096,1121502422705299616),(1097,121510599155912),(1098,8855486620551492485288),(1100,131957033476281),(1101,1121528813870309583),(1102,199018181902347),(1104,1117024664487141574),(1105,100067437764751),(1106,130306356682952),(1107,131957301878956),(1110,111225898316026437949849648),(1112,869295344739156113),(1113,14564319433),(1116,106115221487776),(1117,8523409193479966417100),(1118,136903694680245),(1120,136904298856608),(1122,8892375600151817486536),(1123,414378998232440858),(1125,1121520016837714127),(1126,9187582063123053093072),(1128,1013430876934668495),(1130,123709890822301),(1131,1013428677374443677),(1132,1085463729074946190),(1134,7933036814229268979851),(1135,96768768704678),(1137,1013430876330262673),(1138,869295345544462493),(1140,113809252556943),(1143,113811198722191),(1144,113809252540462),(1145,170428060852246),(1146,1117025214175502509),(1148,1950085030084952078),(1149,98416425255046),(1150,1040432681274695830),(1151,166029477404710),(1152,67707557569739948162424879),(1153,127008023109798),(1154,199018853187631),(1158,100953792367942524675424320),(1159,170428060852262),(1160,1044962121573064870),(1162,11142189231282564939793),(1164,1040444773285093514),(1165,136905372786854),(1168,199018853228591),(1169,136904298848416),(1173,1035947225669755014),(1174,203417436610610),(1175,1121528814205796553),(1176,8855486604058213810342),(1177,79170139185167),(1178,113259361722383),(1180,111225898279992691517685777),(1182,10469777441),(1183,9003024538845316522144),(1184,12416573609),(1185,15502729255),(1187,1085495068646342832),(1188,6826115061372641673377),(1189,126457662332999),(1190,7932924208295196156042),(1192,126456051818550),(1193,1121502421430018193),(1194,123709286916241),(1196,132503232192687),(1197,9187577558973266985127),(1199,196819561537574),(1200,101167352111273),(1203,1121524415823773900),(1204,936862535503962257),(1205,1085491220020134100),(1206,127557845844088),(1208,1099008064873668765),(1209,1121502422369714342),(1211,1117024664621293736),(1213,106115154436265),(1214,106113677795424),(1215,869295345141883040),(1216,1080981022584717456),(1219,106115221553325),(1220,106115221545133),(1221,96768768655499),(1222,101167352152230),(1224,9003092095590183960748),(1225,132504104632497),(1226,1085491219280551951),(1227,1121502422503882920),(1228,113812943519882),(1230,106114953126033),(1231,8302025744398761451680),(1232,1013428127618662560),(1233,123158188392481),(1235,188022394642454),(1236,34156176172663297475444776),(1237,106115154485424),(1238,869295345209016488),(1239,130303940485286),(1240,15906463915),(1243,1396182408629633046),(1246,9187491980133442781341),(1248,1040446426780582031),(1249,74962293209700666021634215),(1250,101167351849095),(1251,1121520016233332893),(1252,75264635363083714307678375),(1253,69521130766659259036942470),(1255,75264487559447543635320999),(1256,75264635363083714307678358),(1257,864776896872185889),(1258,106113677393936),(1259,869283246352506959),(1262,828762948831158441),(1263,1121530463808970936),(1264,828762948898177171),(1265,869295894427861149),(1266,869293696008708268),(1267,12618581870388051640342),(1268,199018181943338),(1269,7600851288121161212048),(1271,117661100073106),(1272,1121502422705234089),(1273,113643749955257346237980728),(1276,9187491977930661314694),(1277,977390530680995974),(1278,120960776274016),(1279,229255959822386),(1281,114363102224523),(1283,1085495068646301872),(1286,8486430115490425069607),(1287,136904768463032),(1288,9187564043223361241256),(1289,123709555277984),(1290,1121531013564604623),(1291,1013430876330533009),(1292,1121523313493344425),(1294,172627352502319),(1297,75264487744095128357609640),(1298,1639371844329496620),(1299,1085494517279621265),(1300,4132561606105499009064),(1301,15054209561986395963442),(1302,61479228949250066016293922292340416522),(1304,103916131229862),(1305,1085495617529675945),(1307,1121520017038999712),(1308,123709890896017),(1309,9187564039927443488925),(1310,11142189231282564972561),(1311,9187577550176570228920),(1314,8560329681782592356519),(1318,136903694917816),(1320,203416228519991),(1321,27179311110),(1323,1612345848115945519),(1329,136903694672053),(1331,103916198355110),(1334,8892371089404491858087),(1336,127006546518185),(1338,1103508916796055759),(1339,1040450275608486038),(1340,132507057529009),(1342,8523373161384681005198),(1344,66498041368780108440174737),(1346,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad21c8c0cb0721 0xdca26bc0cb04c6 0x3be13c80ef04c6 0xabc1b9c70d0a81) (w 0xcac16e889289e3 0x1ed400942dd8652 0x94e1bb82528a13 0x5440398017004d)) (q (w 0x141c17384590656 0xf8c23b82bd087e 0x9e009861e802f 0x1932039c38f091d) (w 0x62a0a8c013020a 0x93414a42e788de 0x43c24d8742849b 0x88414a8714871f))) (q (q (w 0x14960ee868288df 0x23ca294c1a5030d 0xf2405683ab0e0e 0x15560b084268a77) (w 0xd9a0aac1550619 0x110c125430d8f8e 0xd9e29386528497 0x24e4315455f8cae)) (q (w 0x110c34545958cae 0x189c07f8a368b63 0x232c44245b991aa 0x102417a45bb8f5e) (w 0xcac21b836c8b7b 0x14141ca838286db 0x1b0432b42c7858e 0x173e1f08a4c8b97)))) (q (q (q (w 0x9a2e8c9f90a09 0x174e32a844313fe 0xa6a2eac33b063d 0x2b41d545d78372) (w 0x17863d485068757 0xf322f1c9fb06d9 0x86c4e8812b03f2 0xf3603b8243043a)) (q (w 0x179608a812b11bd 0xa54533850f1391 0x178a2f3c0770486 0x27ba2f1c36d0042) (w 0xb94240845b1206 0x263404887b110d6 0x17e603b824312e6 0x17e44e484e10aad))) (q (q (w 0x179c0da80770486 0xcaa1e6c3cd0c9e 0xdb2182c32d060a 0x90c40f850308a2) (w 0xdcc328455780ee 0xe6c1b68a7d054e 0x195a1b6c0a5077e 0xdce29985f1096e)) (q (w 0x1174228832b065e 0x22442ab836d0fb6 0x53c08a8179037e 0x1dc121819b053a) (w 0x261c08a429d842a 0x1dc121829d0262 0x143e287895a86db 0x90c14e829506da))))) (q (q (q (q (w 0x155c41a429d80ee 0x44403b824304d6 0xcac197833c84d7 0xe240cd845d08a2) (w 0x25f403b88910f36 0xb74402436d81da 0x1a340818355142e 0x44409f826b06da)) (q (w 0x7c32480ed053a 0x90c287821884d7 0x1dec40c4215842a 0x27e42e887d70df6) (w 0x19c003803f0ca6 0x3b410a801f0486 0x1d444842158c92 0x3b44ea421990b6))) (q (q (w 0x10f4329429d80d6 0x1e6c03c83271126 0x207c1728451053a 0x44409f82010712) (w 0x86400f864901da 0x1e603b826b042a 0xa6c100c1790229 0x1e414e88b106db)) (q (w 0x90c13582150432 0x224203cc64900ee 0x194a10ac8b106da 0x84364421981da) (w 0x207c2e883e1138a 0x24412182190e8a 0x192403c807712e6 0x158437a8a1c80f3)))) (q (q (q (w 0x2242048c1a711fe 0x155210cc10104e6 0x24412e885b0336 0x86c0eb81170c92) (w 0x1dc1218079043a 0x2462b8811480f3 0x9ae08188b1046a 0x45c2aa407980f2)) (q (w 0x22c40fb8200853b 0x7de12188910536 0x192407680790ca5 0x85203cc3cd0c9e) (w 0x282100c2430ae2 0x22f4101839d0112 0x452044c4e104da 0x267414a8271139e))) (q (q (w 0x25cc10d888f0112 0x9ac39940898486 0x9c40df885a8143 0x195c29389d48407) (w 0x1ac050808903ee 0x143c14a408980f2 0x2634120814f0262 0x1e42ee82410222)) (q (w 0x40447281f28263 0x10c430e82ac829f 0x1be42b8871b127e 0x177403c41f38532) (w 0x240c0c781e683ef 0xb944f084810bc6 0x26ac45e89d11392 0x218c2b884e110d6)))))) (q (q (q (q (q (w 0x1a64193418f8486 0x79e27c851b1126 0x143426f88d10ca5 0x263422881e7103e) (w 0x79e433824310c6 0x96c32884cb074d 0x16bc0b0848f0ae6 0x158c17486f50f02)) (q (w 0x232c47f83170ac2 0xa941f383bf0432 0x114c28684df054e 0x79c281883710fa) (w 0x216c0cd815d02f6 0x45c433811504e2 0x218c324898d05b2 0x4c4044864f0486))) (q (q (w 0x1e432b852703ee 0xb9407b893080f3 0x21ac45e89d11392 0x262408a81e789c2) (w 0x63c4c642158486 0x4520c7c243026a 0x262410a818f1446 0x90c098808900f2)) (q (w 0xec42d3407983ee 0x8c3cc40898172 0x1cc403b4023827e 0x4fe03c80bd0263) (w 0x8f41a985150989 0xa2c0f9418f8482 0x63e05e818f0522 0x1be421e88b30df9)))) (q (q (q (w 0x2d404441f386a6 0x7e41f4821b03c2 0x12ec28d839b0e36 0x22605e828f010a) (w 0x22414a85130989 0x63c1a986fd0eda 0x1b62044c1f30206 0x17041f941f78e12)) (q (w 0x19441bb81f70ae6 0x11020fcc05303ef 0x15cc1fa85c10a7e 0x75c0fc832905d2) (w 0xd4c32480b9042e 0x1c03389988173 0x131c3f0819b0172 0xb7c15e82bf0576))) (q (q (w 0x22cc3b683f90c02 0x7cc0818089053e 0x4fc1a9814f031e 0x19e3278079017a) (w 0x20b409a89c1032d 0x90c1208115071e 0x26b2044c1bb047a 0x2260dd80891312)) (q (w 0x224088810f0bc9 0x1e4033864f0376 0x1e6228881680cf 0x22633c82370ce9) (w 0x2e6009824b0cf1 0x25aa09fca33128d 0x10aa0a7c2a50e8e 0x2194047418f8786))))) (q (q (q (q (w 0x4bc01141f98632 0x856232864c825f 0x5a10bc0bd0569 0x2840094017869a) (w 0x536291814c8143 0x1fea10cc3e10835 0x8bc29d421b9046 0x92e29086cc847b)) (q (w 0x12b2145c2a10619 0x3cc04b42918a56 0x9e40098286812f 0x536273814c850f) (w 0xb2a156c5210d9d 0x8fc51142bd8026 0xb2e29386d4857f 0x25a145c2a30515))) (q (q (w 0x17cc32540978a56 0x1a6c4528328861b 0xc9e080843a862f 0x195a1b6c47f0991) (w 0x148431b43898bee 0x8ec27a439b8c72 0x177c1338613107e 0x15c0b0876f11f2)) (q (w 0x146c32481e509aa 0x66c14781bb1326 0xa9417b8499098a 0x1964251842113aa) (w 0x32c03382ed08ba 0x10dc1df81010c76 0x796098808505ca 0x4d432480570ecd)))) (q (q (q (w 0xa9c384845b022e 0x17bc18585c10caa 0x7941eb865108ae 0x10844ea8319077e) (w 0x18ec065806705da 0x27a20f2c1310202 0x1e0412d83f70996 0x16a42d0853f0e3e)) (q (w 0xbb402b8161063a 0x262c48c81968477 0x19244bd89c30e86 0xcbc25c84bf0476) (w 0x21406581e50872 0x275408180670632 0x4c4080863b0842 0x212c42281f683cb))) (q (q (w 0x6ec32480570a22 0x275408080670336 0x1bf421983f90842 0x7de09881e5080a) (w 0x1014288813f0e85 0x7940fb83ad0812 0x177403b413f8262 0x10042ae413f827e)) (q (w 0x5fc08a41e58806 0x72c42480810f36 0x4c405088b106ca 0x1bac0484081827e) (w 0x23643244091827e 0x4fc34f80908263 0x15c418086488123 0x204048839b00ae))))))) (q (q (q (q (q (q (w 0x206029813f00ce 0x5fe0d7877d0531 0xf2a040c08100ed 0xa6c0cd80a10712) (w 0x192403380810482 0x1dc048813f12fe 0x19240cd83ca83ef 0x45413887110532)) (q (w 0x2841c4857103ee 0x4fc040809100ee 0x262416c407780ce 0x90c089810f0103) (w 0x19a048c44500ee 0xafc08a40a193ae 0x277209fc44500ee 0x7de08880770486))) (q (q (w 0x1dc11dc2431319 0x1924255818a8483 0x90408b812b089a 0x1c24307813f0222) (w 0x28420f85a90b46 0x452050c067055e 0x4fe14d857103ee 0x24403b82430142)) (q (w 0x28609586488123 0x4ae08a8a710ca9 0x28fc1f388a70a35 0x99e03b82430206) (w 0x272407bc0f708b5 0x11dc133886313a2 0x21ac45e826d057e 0xc64095811109c2)))) (q (q (q (w 0xe8c03b824300ce 0x24403b8243027e 0x76426d84d08123 0x12c29a80490b36) (w 0x77c0434049808e 0x12405480c90136 0x94025804706e2 0x1bc03682b10552)) (q (w 0x1bc44eb89d5063e 0x15842b3876506a2 0x66c4c681170316 0x9c44c482950c92) (w 0x39c089852700ce 0x1dc12180910a12 0x211416f8078804b 0xf742838a63131a))) (q (q (w 0x194403b82430b9e 0x8ea012c367004a 0x1922023c0771356 0x19c4c482031266) (w 0x282024c0770486 0xc640818047126a 0x1922025c1f700ce 0x12c49a811503ce)) (q (w 0x90c03383190206 0x126024865300ee 0x142403b8243027d 0x1dc12180490097) (w 0x145a012c0250a4e 0x195a024c0770486 0x90c0254025804a 0x40431d404b80ee))))) (q (q (q (q (w 0x149c329804b004a 0x44c4c640258cae 0xafa025c0770486 0xc6408888bd01ee) (w 0x1dc121821d00ce 0x216c287804680db 0x452023c0770486 0x90c0fb82bf0102)) (q (w 0x11e023806f80ee 0xc64081893505cd 0x19c324819b004a 0x1e4100883480f3) (w 0x7dc03b8243022e 0x12c13581ce80f3 0x452025c1f700f2 0x1b64c4813500da))) (q (q (w 0x1dc12181f70096 0x29c408a404b808e 0x12c42d89ab04e2 0x2452023c077008e) (w 0x1c044be86350d2e 0x3b408b868d0c46 0xa6c01286490482 0x1dc12189ab008e)) (q (w 0x11e4d5804900ce 0x7dc03b824300d9 0x218a024c04700de 0x1924076857112fa) (w 0x902025c0250092 0x124324804b053a 0x2f4023819b004a 0xddc1b4404780ee)))) (q (q (q (w 0x12e1e2842e8093 0x392033c0470c95 0xd606a80d1006a 0x1a201dc03b01a9) (w 0x18aa036c005000e 0x1934037c657035a 0xcc01d80e280ef 0xd601a80de8067)) (q (w 0x19b201dc3531405 0x1a644624079815a 0x8e432c40818732 0x18ec1318610810f) (w 0x4941e484f08123 0xd842dc409b8ca2 0xd9414540a1938e 0x1edc3d140a992aa))) (q (q (w 0x2a2064c40d0036 0x189c4d087a506aa 0x346466851a8153 0x101a06ac5110981) (w 0x12fc24040df8ae6 0x8840a840ed85c6 0x3de0cd80ed0a0e 0x3dc09a81630dc9)) (q (w 0x44c15184e5021e 0x11741b940f783a2 0x43c0cd80f70702 0xa8c27280e7065e) (w 0x3de03e80130226 0x188c08286e91219 0x3dc21d412b8ca2 0x5e40be84390a36)))))) (q (q (q (q (q (w 0x24d41e5864e81ef 0xd1c07b81af0c92 0x10ec03e832f0336 0x221c4bb40f78872) (w 0x34a09fc10f05c6 0x4c06d8629024a 0x4c28f858f0aee 0x217440c8117035e)) (q (w 0x39c087819b08aa 0x3dc09f8219072a 0x10ec03e89810a36 0x34e0bc817d0872) (w 0x195c32c824b0ca9 0x864197819b01a6 0x10e428d80f7027e 0x1782069c17902fa))) (q (q (w 0x44c06984e51292 0x3dc09f843b021e 0x5e40be851b0872 0x2164110812a81a7) (w 0x139415287af0bc2 0x4ae009832f0226 0x19ec33c89f30cf9 0x4c299860b020a)) (q (w 0x19e4456867c82c7 0x26a20d6c0130cf6 0x12dc25a846308c2 0x7de11c869483cf) (w 0x1a4c29b849308d1 0x12dc25a81e70296 0x6b430d81ed03ee 0x864311874902c6)))) (q (q (q (w 0x744372812b070a 0x4fc06980470026 0x13540b5819b01ee 0x1f4073832f0a36) (w 0x5e40be84390876 0x1b5c314862e81a7 0x163c384824f05b2 0x39c08781130a3e)) (q (w 0x14f207bc6490026 0x11541538117126a 0x86432480f708a6 0x12fc0d981c106a6) (w 0xcbc0cd80d312d6 0x1f621c843b00fa 0x1f4204840512cd 0x17d4300864081a7))) (q (q (w 0x58437f859281ef 0x940d786490ae6 0x961bb80f70026 0x9422186010d01) (w 0x1f4204840d07f2 0x943e18654804b 0xb7c23d80ed08ba 0x43c1fc80d30dfa)) (q (w 0x2114328402580fa 0x101437e82df004a 0x9603e82eb00fa 0x8da03ec3c908f9) (w 0x57a069c4571072 0x1de424440ed9296 0x3de00982ed0c46 0x1122095c3c90cb1))))) (q (q (q (q (w 0x1c8434e413f8e1e 0x112a0afc377134e 0x274a0a3c14b028e 0x3e43a9414b8fde) (w 0x3ac321414b8296 0x2aa0a5c14b0cee 0x11c3264163808e 0x26f4465843a82fb)) (q (w 0x8dc32a41ad938e 0x19600180648383 0x4c08281a50cad 0x1d620e8c649008e) (w 0x11c0098687065e 0x194c32883c5138a 0x79c11081d083cf 0x16ea0f3c06502fa))) (q (q (w 0x8419581f786a6 0xd12010c1390032 0xa24260833f0442 0x1ea4449819b0932) (w 0xd4c047882707c6 0x11c00983190fea 0x194002817d0272 0x224c18484ae8403)) (q (w 0x80e00283e30f52 0x80c21c840d0c75 0x16ec11082630fe2 0x163c10081d10b96) (w 0x4e402380130a3e 0x84032864902fa 0x39c0d686328043 0x860238021035b)))) (q (q (q (w 0x8601083dd0f79 0x217a0e8c0190ed1 0x1409c82450046 0x872011c1d100ca) (w 0x4e40e88023025e 0x21943de402380ca 0x18d2097c0230692 0x4c2b2413983de)) (q (w 0x4c09c804b008e 0x8c1ab832f008e 0x194324865102fa 0x12e010812f02c6) (w 0x11c18c83bf0569 0x146c25c8502825f 0x190c12e883d142a 0x18d448080ef0c36))) (q (q (w 0x4bc343834f06ae 0x19240b1804b0442 0x8c197817d00ca 0x8e01080470026) (w 0x11c00986870d72 0x840f387bd077e 0x2d42a6404b8046 0x8402581e700be)) (q (w 0x58c01086530046 0x4440ea40218042 0x240c25f84148047 0x1532025c2c310fa) (w 0x240c09d8467003e 0x17e28e87f8803f 0x1e3a077c5b707e1 0x2a2097c1750302)))))))) (q (q (q (q (q (q (q (w 0x1344c840a981fe 0x189c4aa80c905ae 0x1ea2064c40d087a 0x21209cc43b0f82) (w 0x21ac08a413b82b2 0xfec19a859a82b3 0xcc411685a50d0e 0x16320bac5410b8e)) (q (w 0x74607c823907a6 0xa420eac7bb0879 0x6dc1d041e787a6 0xeaa096c475025a) (w 0xb7421f41b78792 0x54e08781528403 0x1ac20fac1f50e25 0x1143aa40f381e6))) (q (q (w 0xc8c2294203865a 0x76c1ba84d28433 0x17a42f5852d0ab2 0x5242548497107e) (w 0xb54017800f02de 0x1c244af818d084e 0x1d9431186bb0a3e 0x110c03982fd0c3e)) (q (w 0x5be1bd86d2805f 0x18cc0edc40d0875 0xe0c05b421d81ce 0xfec1fe8718816f) (w 0x8ee0d2875a845b 0x215a120c0ad13cd 0x352121c2810c3a 0x15b42a4424b85ca)))) (q (q (q (w 0x15143508a56849f 0x146a135c7b304cf 0x4a145c4090932 0xd4c194428f80ce) (w 0x1804288884a853b 0x1c7432784090dfa 0xabe04280128553 0x11c1bc8475003d)) (q (w 0x196200fc76d0026 0x1804153864b047a 0xa8c00980bd008e 0xb9400f865107d2) (w 0xabc32783530eda 0x4c05e81830552 0x2f4023841c803f 0xaa605e8730847b))) (q (q (w 0xabe00985130529 0x7c154c2a90025 0xb7c1a78332803f 0x11c12642b18906) (w 0x94c325424d8026 0x4c0238651024a 0x10e41df87a5056b 0x144415784b90442)) (q (w 0x12641548013010a 0x2122157c01314f2 0x1e5a16ac0130206 0xa5414c824d086a) (w 0x4c05e8085097e 0x37a16bc2a9055e 0x24d40c485610e3e 0xfe400f831902c2))))) (q (q (q (q (w 0x66c16a82a9081a 0xabc16b82a9098a 0x196411784f485b3 0x6242b1860d051e) (w 0x10e426a83bf126a 0x11740cd82d90a36 0xb5416b8085098a 0x4c05e8161055e)) (q (w 0x2234154801f0632 0x1d7c1b641898026 0xaa420285190dfa 0xabe0098189038e) (w 0x15c4ca89d50879 0x96202bc4210026 0x9662b086f50ae6 0x15c12c87290319))) (q (q (w 0x584023808508ea 0x9740c482a9003e 0x7e157801304e6 0x4c0e3813b0529) (w 0x24d200fc01f0312 0x135413540579246 0x12942b780710442 0x99c2b087810916)) (q (w 0x1c627385450886 0x4ee34585270d21 0x157a0c4ca4508a9 0x10cc28d41c7803e) (w 0x9427f84f9052e 0x62423c815d039e 0x19520aec013008e 0x5740cd816100e2)))) (q (q (q (w 0x5760c1801f038e 0x6fc0e28997052d 0x4c0e3815d0206 0x96c3dc84b282bb) (w 0x10e40658491065e 0x58432b86fd0a36 0x217422e81dd003e 0x69c00980470306)) (q (w 0x11dc27f84fb0c76 0x7c0c1804710ba 0x1c20c4c0130492 0x7c0b08655034e) (w 0x40c14a8189037f 0x4c0ae82990202 0x28e409c415d838e 0x192a09cc1031182))) (q (q (w 0x576009804702ba 0x15c32782ed0b31 0x248c460832f034e 0x6fa02bc01f02c2) (w 0x9c414681151432 0xa3c009815d04da 0x1543b0405780ae 0x674112800b014e)) (q (w 0x61c4878211031a 0x58423c8455022e 0x28a202ac14303ba 0x123c245819d044a) (w 0x4ec22180710ade 0x7c0b0863700aa 0x4ea053c14309ce 0x1a5c31a807100aa)))))) (q (q (q (q (q (w 0x5840c180a70a4e 0x1c043bc8539003e 0x77412a857f0afa 0x9740b08057022a) (w 0x4c0ae826d04e2 0x4e40094055851e 0x7c2ee81c700aa 0x72c1b281d4803f)) (q (w 0xa544a0824c80ab 0x15e009801f0c92 0x15d43288125033d 0xefc325890f0f4a) (w 0xa2c04284b90872 0x146c4d781170bba 0x884023805703fe 0x4c00f8649052a))) (q (q (w 0x10d417c40578e62 0x1cc402b80130532 0x6ec2ee40578bba 0x4c00f864900ae) (w 0x143426f88d080af 0x16f444a850080e3 0x102421984351176 0x27c40b287e30a36)) (q (w 0x19240098057017a 0x2f42af40a7803e 0x194209dc01300ae 0x1e2c0698005016e) (w 0x7c32480470caa 0x10a436940058026 0x114c08b82a7121e 0x193c197800508aa)))) (q (q (q (w 0x13ec28680710872 0x6bc02b89f109be 0x192c0ee82210206 0x4044c48573008e) (w 0x4c00f86490e22 0x31408640718276 0xf1c2a581e501b2 0xad42ba82650b22)) (q (w 0x243c2c58651024a 0x65408b87cb003a 0x127c0bb89af06d6 0x11dc37e851b0872) (w 0x39c0d7816b017a 0x10844ea82210206 0x11c32581dd0c76 0x1c4408089890ae6))) (q (q (w 0x4ec009801f0c92 0x7602b80710a02 0x64c44280a70009 0x2f44f88071003a) (w 0x40c0d7811300ae 0x15cc023864b03ba 0x7c32487110202 0xf52002c13b0026)) (q (w 0x143d484fd0866 0x192400987111312 0x1609d8057003e 0x1c7c12d848710a5) (w 0x15e42da85ad0a7e 0x194409281dd134e 0x4041df83dd0ae6 0x192c08a82971082))))) (q (q (q (q (w 0x4ec4f880471042 0x4c00f864900ae 0x27943244005800a 0x141368271003e) (w 0x2234002401d8026 0x54c50740578026 0x7402b8249000a 0x16009801f0c92)) (q (w 0x7c32481530109 0x1774009801d00ae 0x4e28f8005800a 0x76326806f02a1) (w 0x142a0401f81b6 0x1be002833c80af 0x1962038c0f50c55 0x1414440a787a6))) (q (q (w 0x3160028282816f 0x12d2069c00509ed 0x1421640d9800a 0x40e002828481eb) (w 0x169209dc005096d 0x143314143800a 0x61e002866882bb 0x13ca0c4c0050a65)) (q (w 0x14310418d800a 0x67e002861e833b 0x18920dfc0050c45 0x1406041c5800a) (w 0x71e00282308183 0x1a8a0e5c0050d0d 0x1435341cf800a 0x7fe00285cc83cb)))) (q (q (q (w 0x186a112c0050d5d 0x143584231800a 0x42e002810a849b 0x109a12cc0050d65) (w 0x14361425b800a 0x99e00287d884cb 0x7ba135c0050d7d 0x142e141ef800a)) (q (w 0xa1600285688507 0x412144c0050be9 0x1407d4105800a 0xa2e002852481f7) (w 0x12f2146c0050b39 0x14039428f800a 0xa56002837c80e7 0x63a154c00508e5))) (q (q (w 0x142ca418f800a 0xad60028368855f 0x73216ac00509ad 0x1404d41cd800a) (w 0xb5e00288028137 0x74216cc0050825 0x141ac41d1800a 0x126002804885bb)) (q (w 0x3ca0bac00502e9 0x1401740f3800a 0x16002816e805f 0xe0a0b7c62d1105) (w 0xa5433342df8fbe 0x15ac46e42e38f3a 0x50414a81970cce 0xc248811105c6))))))) (q (q (q (q (q (q (w 0xa741ff866a8283 0x194414a86670512 0x124431e80cb0282 0x6fc22187828283) (w 0xa5615987f88513 0x1152159c7090025 0x38a171c9af0976 0x1cdc24642e7813e)) (q (w 0x56c24881bf0ef2 0xbde0e5865285d7 0x3d217cc1890b0d 0x191c1ff82670182) (w 0x105a060c68f0cfa 0xffc1e1818f0b56 0x32c131801484cf 0x99c23786770cd6))) (q (q (w 0x1b6c3838416802b 0x190c31f81dd0786 0xddc06080150c7a 0x5043fb85b4802b) (w 0x277c1df8221082e 0xb9c0788015042e 0x1e7409a81370ca2 0x1444289831902b6)) (q (w 0xdc02080070a16 0xd5c19783170076 0x26c401e832d054e 0x262c08b84b9010a) (w 0x5a41758a030ad6 0x190a00ac17702ce 0x73c32240c185aa 0x30615e80c101e6)))) (q (q (q (w 0x1aa4107824f018d 0x36c05281cf0cda 0xe741cb80e7076e 0x38c07085e50132) (w 0x14bc0fc80c105ce 0x2144c58117002a 0xcbc25c856b054e 0x280c01d832d062e)) (q (w 0xc0208037007a 0x12640b481671362 0x5dc0ad85130a22 0xc3c3c6400385d6) (w 0x5dc17580030942 0x194c35c80d88007 0x248432a40158cae 0xee0ab8152806f))) (q (q (w 0xa9c1d283bd0ca1 0x28aa01ec0a506de 0x10605b81c70352 0x146a042c111057d) (w 0x16cc02b40998d32 0x116c15384170183 0x1202063c651077e 0x12201dc2e50076)) (q (w 0x13844c681e506be 0x1d7206cc37709aa 0x38636b806f00a6 0x2544071c1dd0381) (w 0x3ce328819d0ea2 0x96424a82f10245 0x77c0ec895f120a 0x134c337866d02c2))))) (q (q (q (q (w 0x183c1bb80f314a2 0x6743a881bf0ef2 0x1924088898d0ca2 0x1174172803b0902) (w 0x194406380d90a06 0x16cc05683a8818f 0x19441df837700ae 0x75c0e040d98c96)) (q (w 0xddc1d480a5043e 0x6742d9875101b2 0x115432883bf00ae 0x222a063c0c71132) (w 0x71c06cc3fb0682 0x3e43f786ab0396 0x78a079c0130b1e 0x3e6009858f0296))) (q (q (w 0x19aa091c49f12e1 0x250412286490476 0x3940738040826f 0x1c5c335831503ba) (w 0x45415f81fb03fa 0x3e441e8123026e 0x139c34685b1054a 0x163c0ce87510442)) (q (w 0x10613c80130e12 0x12444d789210c91 0x66c12e83f90a36 0x4140e681430ef2) (w 0xf7c1df8041037e 0x13f444c822107b2 0x31c1ee82790156 0x50c12f80d88083)))) (q (q (q (w 0x36608281cd0396 0x2ac02086910d16 0x8841ee83bf04f2 0x185431d4041818e) (w 0x50c1ff81150d72 0x92412386530396 0xf7402083bf0c9a 0x8d44104041818e)) (q (w 0x10407380ab0af6 0x283a020c0c707ba 0x3e614b829b10f6 0x2e633281dd0171) (w 0x2aa091ca570cc9 0xf741ef80e701f2 0xfac0a1865281f3 0x19b209bc4d503ca))) (q (q (w 0x2632079c69101e6 0x7742e94141810a 0xd04253813e82a7 0x19bc09b84890596) (w 0x2e4079815312a2 0x72c0a182ff07f6 0xe8c1df84d50ca6 0x183c06380f907ba)) (q (w 0x5040df8779033a 0x48c33c41378082 0x4fe3078a568247 0x3cc3454153833a) (w 0xa9c0708a0c81e7 0x22044af82cb034a 0x3cc0a9866f0cd6 0x117401d86490246)))))) (q (q (q (q (q (w 0x183c38481370a06 0xf741df819d0026 0x1040a080c701f2 0x18ec44786b88077) (w 0x194c0e5814307fe 0x3e401d83bf01c3 0xee06383dd0082 0x10607080e71171)) (q (w 0x2ac329859f0395 0x240c23c88990082 0x31c1ee803b08aa 0x77416b403b877e) (w 0x31e20483e48083 0x269a070c1c70351 0xe7c27240f38182 0x4de0cd86d681f3))) (q (q (w 0x506080899f064d 0x2354205834d1341 0x21120a0c1010282 0x21d20a9c651054e) (w 0x2b4129415786c6 0x39c14086510d12 0xd740e184c482cf 0x1394152897101e2)) (q (w 0x39c34f849b0226 0x19f4075864682ef 0xb8406a851a8353 0x126c4b8827705ca) (w 0xa9206ac1130e36 0x1a641cc80c70496 0x130c22e826a818f 0x6a4063851b02f2)))) (q (q (q (w 0x59c1df871b01aa 0x39c34f849b0226 0xf4c0758676818f 0x9dc0d4814b0e5e) (w 0x59e073824304e2 0x5e606380e70485 0x103c41e884b1089 0x146c07c80e48353)) (q (w 0x5ec07880d50352 0x126c07381130386 0x134045803481cb 0xe7c53a877502e2) (w 0x39c089851b0e36 0xd42078170806b 0x20b4426838f02ee 0x5e434f849b01ca))) (q (q (w 0xd607380c702ce 0xd4073869f0f21 0x52c05f88f2806b 0x2302026c0130aee) (w 0x22e07385530e3a 0x2f40a580c30099 0x11ec0ab404d806a 0x1344d1849b066e)) (q (w 0xd40458035017a 0x1d7c068896a806b 0x126c206851b09be 0x1d6c345404d84ee) (w 0x217400981cb0e12 0xcbc0cd81b30c92 0xefc27c80d10fa6 0x137c01a810f040a))))) (q (q (q (q (w 0xa52045c49b0a36 0x77402440bf90b2 0xc6405f8651018f 0x1b840d98a10817f) (w 0x13ac32840d1821e 0x6744978751052a 0x85c18c80d1017e 0x146c26a84df0116)) (q (w 0x13413b849b040a 0x22c189883c8117 0x142cb8152817f 0x6fc0ff86e90d16) (w 0x39610b840f07f2 0xcbc072850d1029 0x22c0268035017e 0x50c2d78240817f))) (q (q (w 0xefc4328651033a 0x22c1fc8411017e 0x354026c035009a 0x20f442588468117) (w 0x1e440ae40bf8936 0x3561db80a503ba 0x2fc28d84d5018d 0x1942063c49b04ee)) (q (w 0x22c11e80c701aa 0x13408984e5072a 0x126c13b80bf0a36 0x2fe3ad86928117) (w 0x2fc2fe875b0cf1 0x19240cd80130e12 0x8f404588f5071e 0x6fa026c04d006a)))) (q (q (q (w 0x814212408b8d76 0x734131863a817f 0x81406d8035009a 0xd605f864d017e) (w 0x13ba05fc1650f95 0x6fc14587790342 0x85c27c8098818f 0x64c097815b018e)) (q (w 0xd4068804d021e 0x126c26184c5040a 0x67409f84ee8133 0x117404c86490082) (w 0xd4068804d0986 0x96a04cc2050936 0x1040b084ef0242 0x2640cd81b30c92))) (q (q (w 0x126c01a80d1009a 0x81c26e4035840a 0x153c29b86030bb6 0x82a026c223044e) (w 0x1312008c20d0022 0x1e5a04cc4990692 0x13144ac89e11462 0x4d440982e30646)) (q (w 0xf0c4fe40c791de 0xc3425f8589077e 0x6ec32884550c9a 0x162a025c04b0322) (w 0x9d41368573061a 0x45c271851b04ba 0x12c26288df0ee2 0x21b4096811503ba))))))))) (q (q (q (q (q (q (q (q (w 0x862025c64b006a 0x29b430040d18972 0x126417188a301a2 0x39c0f9857a81a3) (w 0x18406380d10096 0x31e49e86528097 0x39c06382730b89 0xdbc3cf40d18156)) (q (w 0x704221865109a6 0x45c05283030caa 0x15dc3a8820b02ba 0x4c0ce82a503ba) (w 0x192c07382970442 0x9cc208840f008e 0x18cc06ac40d0156 0x231c061815e81cb))) (q (q (w 0x268432880cb015a 0x1bf4074863b06c2 0x3541fc80e70812 0x31c07280470c96) (w 0xddc15b40c381aa 0x35611581028197 0x4ca072c2211319 0x88416340b5816a)) (q (w 0x11c326862b01f6 0x23bc0a686590c92 0x6436540f18126 0x195c22e828481f3) (w 0x240c44d887d022e 0x1bec19781d10cb2 0x6407c8009007e 0x11c32681a301e2)))) (q (q (q (w 0x24c47786490c56 0x84095403f80a6 0x3041d440f18012 0xdbc05287d701e2) (w 0x2112060c6510126 0x3c606083af0766 0x3e611085d1010d 0x1dc07c804702a1)) (q (w 0x1db421c835500e2 0x193407883950726 0x3041d787bd008e 0x84c48140f18126) (w 0x79a07cc7ab0a0a 0x195c07c8659010e 0x11c05586530c9a 0xebc07882a1072a))) (q (q (w 0x3bc07a40f98182 0xcbc06e863b07fe 0xcac17480390086 0xdbc01f8109065a) (w 0xebc3de80090766 0x3c405586530126 0x3041c98397008e 0xe41ab805c8073)) (q (w 0xebc3de80090766 0xe0c07c80930182 0xfe05d80398126 0x24c00480190ea9) (w 0xe443c803f0766 0x2b44db40198126 0xa6c4a081148073 0x5fc0b4403f8f36))))) (q (q (q (q (w 0x116432a4043832a 0x45c153844708ba 0x8bc01c81b704d6 0x15c2d980130aee) (w 0x1944092828e8073 0x1944095803880bb 0x9bc01f403989ce 0x206400c8a768177)) (q (w 0x37642587a08183 0x2182077c3dd0181 0xad40ae80f309aa 0xa9c1b783b881e3) (w 0x50a079c44909a6 0x3d61fc80a70186 0xa3207cc0710c99 0x7c402440eb81d6))) (q (q (w 0xb4c002404983d2 0x263207dc423045a 0x97412a410393c2 0x44e2eb8648821f) (w 0x4b64d084090879 0x154a097c0bd03f1 0x1cfc46f41339476 0x1e0038032827f)) (q (w 0xce156884f0d49 0x28f20a5c76b0c91 0x22c4af41518346 0x54e100843c8117) (w 0x2272076c0ed0ca1 0xc412b415785de 0x9f412a403184aa 0x4c29c853f11e6)))) (q (q (q (w 0x25b20adc1dd033a 0x13b411083bf08ba 0x62408282cb00de 0x59605381ca82bf) (w 0xdfa0b3c1f511f9 0x12443b941718392 0xb643bc84d50a36 0x30c2ff8649037e)) (q (w 0x24f421082790dce 0x196405380470c96 0x1b9c54040c38c9e 0x1f5404a808d01ea) (w 0x4f432b82ad0caa 0x15ec13c826b08ba 0x196411780a70842 0x11c32580c3127a))) (q (q (w 0x117409e8656811b 0x195404ac26b055a 0x15ec04688e90dc6 0x196411780a70842) (w 0x236023864b0186 0x195410781171221 0x9ac04a857708ba 0x15ec04680a50026)) (q (w 0x196411780a70842 0x236023864b0186 0x2562bd86151041 0x24f404a895313c5) (w 0x1084073808d0af6 0xd843d28a12811b 0x256073812d06b6 0x7f4188840d00a1)))))) (q (q (q (q (q (w 0xa6414b81b5022a 0x25407486e704de 0x234329827901ce 0x2a4046865280a3) (w 0x1e9437e87c0811b 0x172437e409587b6 0x39c04ac0950876 0x2682046c08d018e)) (q (w 0x39c46a840b10b2 0x30e046857b01d2 0x62c153873d0ca9 0x69c32785d5055a) (w 0x1bc4384862b0cae 0x9ac02b801308ba 0xf7432c822f126a 0x30c21d8857077e))) (q (q (w 0x234074857b0282 0x192c07380510c92 0x2a407c4051808e 0x14602880ab0c66) (w 0x2360cb81730331 0xed2061c3bf0181 0x663ca82bb0032 0x1922063c0610c91)) (q (w 0x10432440e9837a 0x72c3e7826a827b 0x3400781ce8283 0x3e0d98648801b) (w 0x8b2094c2610251 0x105c16880cb0aa2 0x15c0a181cb0b66 0x19540e2864e8197)))) (q (q (q (w 0xb1424241738ca2 0x34c356890e82ef 0xa4432b40d388ba 0x5e6326865901b6) (w 0x23f20bdc3410395 0x14c4008417f811a 0x4d40b3817e8023 0x3ae11c80ea82cf)) (q (w 0x217a0bfc0a90ca1 0x30c328406d80da 0x45c02987668187 0x34a029c45b0656) (w 0x240c43e83bf022e 0x30432840d38182 0xa440c5c3bf0786 0x103407f88e28327))) (q (q (w 0x4d40368166832f 0x5de0bb864880db 0x98412f81ab0021 0x69e40986488343) (w 0x3520d4c3b3020d 0x40c00441a18342 0xca0dac1350367 0x41c1c381170442)) (q (w 0xce05a87930466 0x66632482030331 0x17f411586bd0341 0x161c348866d03ba) (w 0x6860ce85390312 0x9442458a2500e5 0x14dc2f6860709ba 0x6743a8825f04c2))))) (q (q (q (q (w 0x5240a2808a836f 0x110c0e68105036e 0xd9400380688117 0xc2638a07032a) (w 0x53c150809f0906 0xe24c8111081a 0x1922003c0ff0191 0x9fc09d406580ca)) (q (w 0x10f41df832f055a 0x117c073840d03b6 0x6f44358a1080d3 0x1fa43e68171022a) (w 0xf643f3409f88e2 0x11c404f870505b6 0x298c09a808c813f 0xb24046898c8193))) (q (q (w 0x2da088ca63026a 0x78209dc2270356 0x6a422d4149847e 0x5c61228960829f) (w 0x1fe43d5836f1055 0x2ee08080ba832b 0x66c0c2810f0525 0x5ee1e7817a821f)) (q (w 0x150a0c2c2730cbd 0x2c02cc0590002 0x1840dc80428017 0xb4041800a8087) (w 0x2c3f9820e8017 0x4843ad82830336 0x15cc0c2864902c2 0x4c2bb87090caa)))) (q (q (q (w 0x43a041c31900d6 0x4c29f815d0442 0x1244818650821f 0x294c50e816d021a) (w 0x51408b811f0412 0xc6400586d90ece 0x1924009853f0e12 0x1d9c0ee810e8017)) (q (w 0x192400987090db2 0x47c0ee8210821f 0x1924005810f00b2 0x15cc06680cf030a) (w 0x1ac00985770106 0x7ec227400b8632 0x184021865f1282 0x2c02086490226))) (q (q (w 0x50c0c780c28017 0x592021c0570b8e 0x6ec0d786b91042 0x192412e8299052e) (w 0x196202cc04104ca 0x3d43fe40618072 0x6ec4108155002a 0x9cc14c82970336)) (q (w 0x56324826f0ca6 0x110c090802f0b01 0x6743078655006e 0xbe0b0819f0f02) (w 0xad424684d50ff9 0x1e041fc83ed07de 0x2f432c4037833e 0xdc0ff80430d72))))))) (q (q (q (q (q (q (w 0x287412e8161005e 0x54009853f03ba 0x6242f880590ae6 0x11c325800b0ca6) (w 0x136424a85368017 0x133c1c687dd0b36 0x117c0bd811d05f6 0x77422182cb0832)) (q (w 0x193c32a86570cb2 0x6242f880570b8e 0x1e040ce87510c1e 0xde0058015833e) (w 0x2741e0800d06e1 0x13541b781eb0ca2 0x55c17d84cf09a6 0xb2c20c8443077e))) (q (q (w 0x193c32a865703ba 0x1d4402b85c70de2 0x360cf8781033a 0x5201bc00b006e) (w 0xdc3294015801a 0x3ec2a882b8806f 0x10e02b86f105da 0x106402182d30da5)) (q (w 0x193c32b859f0596 0x111402b85c70de2 0x1ae1e282ca80b3 0x2c327865700b2) (w 0xfa01bc653006e 0x166324803f8376 0x212414c8935026d 0xfc3248a1d04ba)))) (q (q (q (w 0x4c01a87090a7e 0x2e01b800b03ba 0x193c32c809b0ca9 0x19a01bc0bd008e) (w 0xb0432a400b8016 0x8bc0c382ad0ca2 0x77432b8659014e 0xcbc1748968807f)) (q (w 0x15cc1268391027a 0x15c2df80fd0c76 0x195426a892c80cf 0x1d4441480c10f56) (w 0xefc02e8083833a 0x19c31586b90cc2 0x171c0ee8657008e 0x2c329803f00ae))) (q (q (w 0xf141e880428017 0x195c1658015088a 0x194c2cf81ff0c9e 0x13a4487400b8016) (w 0x6ec46f811712be 0x110c0ee8649099e 0x4c2bb8655005e 0x21b40ce87510c1e)) (q (w 0x20cc1354015806a 0x21b411780bd014e 0x2e329800b006a 0x77447980a501e5) (w 0x183c00985770886 0x1944017c19d0ea2 0x8bc15683bf0256 0x195c32a865908be))))) (q (q (q (q (w 0x221437e88d0807f 0x294200cc3dd0032 0x195400c86510886 0xb7a00cc19d0ea2) (w 0xf741dd83b50126 0xaa43698651054e 0x18ac00c864f0676 0x1bc432b86550272)) (q (w 0x2c01f801980ae 0x1ebc0964015802a 0x10e37c803907ae 0x1415388a11089) (w 0x4b404a832f1302 0x7740c3405d8c9e 0x10c02e806080cf 0xb0401c40438cb2))) (q (q (w 0x22841da405d8cb2 0xfdc01c82a706de 0x193c17689d70636 0x10c080857300ba) (w 0x196402b86f10b7e 0x4d4324405d8cae 0x2560c886488127 0x1922031c0630c91)) (q (w 0x6c4324405b80b6 0x2760c185a68137 0x1922060c5850c91 0x262c32440c391ea) (w 0x33e4e18648819b 0x192203fc07f0c91 0x1dfc32440f39392 0x3ee09f864881eb)))) (q (q (q (w 0x192207ec94d0c91 0x60c3f0410f8686 0x4b62f286488227 0x192209ac18302dd) (w 0x2fc324404b8096 0x4de1718648817f 0x192209ec8df0c91 0xc324408d811a)) (q (w 0x1b603686488007 0x192209fc1710c91 0x32432441118222 0xce01986488193) (w 0x192205dc0bb0c91 0x59c324415593d6 0x5960da864882af 0x194205ac0b50c91))) (q (q (w 0x144030416780a2 0xddc07840618016 0xb5c06b822481e3 0x77405680f081af) (w 0x192c030800b02ce 0x494078400b808e 0xe2030c0ef0ca2 0x18432c822f01a6)) (q (w 0x2c00a804703ba 0x7cc021803e80c3 0x184073800b1246 0x10c01b803e8087) (w 0x2a00ac01500a2 0xc8201bc01500ba 0xbb449987671286 0x15c378805500b2)))))) (q (q (q (q (q (w 0x5400580130e12 0x10c3278037006a 0x45c3a5813c802b 0x8bc2b9890f0082) (w 0x15dc32c80150202 0xdc01a800b0026 0x10c1598a84802b 0x2ec2b983f6806f)) (q (w 0xabc108819b007a 0x114c22d845d022e 0x142df8577054e 0xbb402b80130be2) (w 0xcec01b818903ba 0x10c32786570c56 0x2c09c80190016 0x192c00a80bd002a))) (q (q (w 0x6c31d4005808e 0xab400e8263077e 0x2e3268657039a 0xa9200ac0050c99) (w 0x664148865110a 0x1ea407c86270c65 0x161c40e401b843a 0x3fc05040378312)) (q (w 0xfe00280aa807b 0x5e2021c0a10c65 0x11e32c86530786 0x4202ac1790ca5) (w 0x243c130825f028a 0x4c2bb81cd020a 0x984018401183ba 0x49c2ad80010a8e)))) (q (q (q (w 0x2bc23584d9121e 0x63437a85770162 0x9c009815d04d6 0x872000c1dd000a) (w 0xc340b38001077e 0x6002864d040a 0xc6058811f0421 0xba02cc0050359)) (q (w 0x195c32883bf08be 0x195406d804700aa 0xbe10280050cb2 0x36017800d0ca5) (w 0x20c1df822901b1 0x193432b81c10ca2 0x77401780050ca6 0x2ac006819d0ea2))) (q (q (w 0x684349400d800a 0x461148010805f 0x1ffa023c4430ca9 0x8dc26a86511052) (w 0x65c0484055899e 0x1541028005003e 0x14fc00a80110886 0x340ce87510026)) (q (w 0xf740f5401f83ba 0x136415586f680ab 0x15433e8807023a 0x1254249836f0716) (w 0x3dc04484d309aa 0x19ec33981d30172 0x77430782050cf2 0x2a02ec19d0ea2))))) (q (q (q (q (w 0x814002865901b6 0x7740e086508017 0xba030c19d0ea2 0x182005c2050016) (w 0xdbc26a800b00aa 0x77402384d3099e 0x7c02e819d0ea2 0x1a005c005001a)) (q (w 0x35432c400784ba 0x59a006c1890b0e 0x2c0ce875101c6 0x1d6c25489048017) (w 0x19e433d81d30246 0x9ec487401f840a 0x77411281210eb6 0x43408f8a52805f))) (q (q (w 0xbc348813b0a52 0x104112825f04c2 0x140ee801f02c2 0x15dc38481890b0e) (w 0x1e040ce860f0026 0x7a023c00b033e 0x183c0098709000a 0x2c0cf8781033a)) (q (w 0xbc03c815a803f 0x814023816702c2 0x2c00985770e12 0x1114008400b803e) (w 0x7e00580150023 0x432c402f807e 0x14017801b0cae 0x600f800b088a)))) (q (q (q (w 0x400a80370cad 0x176408582688037 0x19c52980490b06 0x10411280d70062) (w 0x1114002867b03ba 0x15dc0c485f10016 0x6c0b380010026 0x2bc08c87608017)) (q (w 0x56c294825f04c2 0x10411286d7005a 0xc438481a502c2 0x59c009857703ba) (w 0x6c000800b0cae 0x45c0cd813c8003 0x22a005c6db0bfa 0x2c3498443009a))) (q (q (w 0xd4251800d04c2 0x183c0098577002a 0x6743a8819f0f02 0x54008800103ba) (w 0x2c02880388017 0xf4c0a0400b8cb2 0x36c082819b0cb2 0x540028001040a)) (q (w 0x36000865301a2 0x18ec008c40d0c31 0x11b4146801b8c56 0xb540a8801a803f) (w 0x7c07381f30c9e 0x4c2c38709001a 0x36c32c81610312 0x540008005040a)))))))) (q (q (q (q (q (q (w 0xd403d400b8016 0x1c9a000c0010016 0x3c24e400b87ba 0xd9407481d4801b) (w 0x6e0a68652801f 0x7e000864b0cb2 0x193432980870325 0x7c00286570cb2)) (q (w 0xbe000864a805b 0x4241a5809b00fd 0xa8c41e804f0146 0x1441480190052) (w 0x9dc042813f0042 0x16fc3e488528033 0x1e040ce875100ae 0x72014c377033e))) (q (q (w 0x225406385030442 0x135401482e90a5e 0x643288377099a 0x45422180970c76) (w 0x5432b86550ca6 0x84002819d0ea2 0xbc0168085027e 0xc605f812c8033)) (q (w 0x88406480c70039 0x1401d8a63131a 0x640178093005a 0x55c3eb814a8033) (w 0x62016c0931206 0x21c00e4019807e 0x45c1538199018e 0x110c307895f0892)))) (q (q (q (w 0x195432b819d08be 0xd600286590c9a 0x1ea417a80250061 0xa7c43882cc804b) (w 0x4541958329004a 0x19400c808503ee 0x7dc2584025827e 0x3ca018c3dd1052)) (q (w 0x884266810309aa 0x195400e88f10886 0x19441bb819d0ea2 0x31c00c80050062) (w 0x960178035004a 0x85201ac9cb0ea9 0xde32b864d00d2 0xdc1aa80c702a5))) (q (q (w 0x196432a81890be2 0x1401280e7035a 0x5dc01740258032 0xc1a01cc025006f) (w 0xc8c0b284ff11ae 0x69c01580c700c6 0xbc0328005005a 0x9400c8039002e)) (q (w 0x122424880dc802f 0xd4c14e832b05d2 0x94427485d28033 0x124414380b70512) (w 0x281c26084490336 0x43c19982b1054e 0x193432c80c302d2 0x183c0c4858706a6))))) (q (q (q (q (w 0x1e0400c8063033a 0x7c32a8443033e 0x660028017005e 0x11409880f502b1) (w 0x5c032852f006a 0xbcc0a48008804b 0xd240068329022a 0x5c012812f07b2)) (q (w 0xcbc17b400980ca 0x1404783bf064a 0x3600c8319002e 0x130404a84ff0365) (w 0x126404c8349004b 0x1940048063001a 0x14047802f027e 0x3618c8019002e))) (q (q (w 0x209c10d84990049 0xd4c01883250012 0x1404788b3001a 0x4fc00b80650632) (w 0x1a22004c02f0032 0x4dc02585890dfa 0xc0c481817d002e 0x69c19186590126)) (q (w 0x5941108009005e 0xbc04980650296 0x12fc060400d8012 0x240c181800d019a) (w 0x2404980170056 0x24c00b891b005e 0x1c2004c02f0012 0x39c3268163001e)))) (q (q (q (w 0x4004864b002e 0x6b40554009800a 0x21c16e400d800a 0x3e00286570c9a) (w 0x1a431940178012 0x1964326865502c6 0x5c0c485f10cae 0x18aa00bc005005e)) (q (w 0x21c0f7807d02fe 0x624002864d0cb2 0x64075863a8033 0x193432c800906a6) (w 0x6600281890b0e 0x58a00fc017003e 0x192c073801703e6 0x4a200bc001003e))) (q (q (w 0x1b0416e870904be 0x195c00fc1a50026 0x14a012c161088a 0xc64065402d8586) (w 0xcbc0168651088a 0x2400986090e12 0x4e32c80170316 0x9400980190ca5)) (q (w 0x193400080170012 0x65c3194013800a 0x1400980ab01f2 0x5e222801e8027) (w 0x46c3b282f11459 0x9c03981ed04c2 0x584082823104b6 0x195c32a8443034a)))))) (q (q (q (q (q (w 0x4c2738005002a 0x193400080170012 0x240b08657000a 0x4c02c803f002f) (w 0x299c28d4017802e 0x44c26084ff09f2 0xcbc19280990932 0x840a181cb07f2)) (q (w 0x23c1df8009005e 0xc640098017000a 0x60450a851a8033 0x203c08a849b0fd2) (w 0x23c43588b30102 0x194a012c4710632 0x4c00280250032 0x27200cc017005e))) (q (q (w 0x1ea4495830500ea 0x23c0f98031104e 0x2401083530632 0xbc00c8017000a) (w 0x210c03d40098026 0x5c00980190012 0x57a004c013001a 0x5dc0a6400d834a)) (q (w 0x3842cd40138cb2 0x110c17d8195059e 0x6242c386570caa 0x3f200bc38d077e) (w 0x33400cc3b711f6 0x66c00b8093029e 0x57c3c08765077e 0x1401382cb03fe)))) (q (q (q (w 0x195c004864f0672 0x5432980b50026 0x1ac3284013805e 0x194c32b864f0026) (w 0x53c00c40138012 0x4a00bc093016a 0x195c3298339001a 0x3600480150c9e)) (q (w 0xcc328812b02e5 0x196401781bf0d76 0x4e32b80090caa 0x3b407580a90c75) (w 0x1d8c3158013014a 0x117c2c385f10b66 0x193c32b818900ae 0x3432a86590c9a))) (q (q (w 0x73a009c0050012 0xeec08382a7022e 0x4c01783dd0f8a 0x103406f4019801a) (w 0xe0c02f880107f2 0x16fc00c80b3110a 0xf74004802f00ae 0x6632a800d0026)) (q (w 0x21411081171319 0x1400e894b039e 0x15cc22b401d8012 0x16fc328800d007a) (w 0x4c004801900ae 0x64328802f003a 0xab2009c6550026 0x6632c80870256))))) (q (w 0x1752007c00f0025 0x18ac1578135088e 0x98c31d803d126a 0x193c32b81a50d82) (w 0x1c0437480150caa 0x1400781bf0e92 0x360098009001a 0xf806e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,55),(1,337600155786444572838870147504863146197038),(2,193),(3,1080987616164323389),(4,207),(5,1121528813467656376),(6,16108011552),(7,136355548348448),(8,132506251927697),(11,8523368657783106912302),(12,1116954836907778113),(13,126458871079033),(15,34155917832667976681472032),(17,1080969475833340048),(19,3408064),(20,6577381450),(21,127558852468782),(23,182),(27,136355549863982),(29,136905305563302),(33,9187491964187369938977),(45,79724190720046),(54,8523323604192432619566),(55,62129386946608),(59,131954281414705),(61,16712081580),(67,16643530809),(69,109412214398161418080157728),(70,833264898251276334),(73,127005875298350),(79,1121528813870235793),(83,16643792985),(85,15033958433),(91,1441187618644951072),(98,1441187618913452080),(103,74962293209700666021568558),(114,100617394896953),(124,12886081569),(125,96768567074862),(130,35737886392352),(136,75264155639667901020430382),(150,824257699667869742),(153,1121528813467205789),(158,96768567328814),(160,72844274430684240670031904),(163,1612345298024603689),(166,126456119107681),(170,7600851283172352196654),(179,704545),(186,224306882273312),(190,1499200),(196,413),(223,424),(227,175926222954528),(230,35738154893344),(247,292764765259038737),(380,321),(455,1117025214175510701),(485,360331404120547342),(667,224853617901608),(780,1085491220019650705),(793,12886179873),(861,3481959),(896,3481903),(960,3416427),(984,1121515066753458342),(1012,1121528813870252205),(1054,14832697501),(1178,113259361722383),(1222,101167352152230),(1299,1085494517279621265),(1346,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x263400b805b0119 0x2401d87b10222 0x412009c00d0126 0x5540cd802301ca) (w 0x24c004800500da 0x4c006802f02fa 0x7a007c00f005e 0x4326844502c2)) (q (w 0x195c006800f000a 0x3e00280ab001b 0x1954326801902cd 0x312009c00d000a) (w 0x19343198087000e 0x1400681890b0e 0x19340078037034a 0xaa003c013000a))) (q (q (w 0x1bc380845d150a 0x1dc315833b037e 0x243278013000e 0x195c00280010c96) (w 0x14021800e800f 0x1e006800701ce 0x1c006800501f1 0x196400d8011000f)) (q (w 0x502006c0010c96 0x20f430c8653014e 0x1964082819b144e 0x1934003800d010e) (w 0xc329400d800a 0x4f4096814d019e 0x66c12e838f01f6 0x1c0438105039a)))) (q (q (q (w 0x1934000864b0cb2 0x21c0f74003800a 0x18ac3268003001f 0x1b2001c005001a) (w 0x2405b819b02aa 0x192c04980050c9a 0x193404382f90002 0x3c0028003001a)) (q (w 0x14326800d0c56 0x98c04381cc8007 0xc31d80050c9a 0x3e400886328007) (w 0x1400180070156 0x22c0a385368007 0x5d403d844302d6 0x6fc35d84e70946))) (q (q (w 0x1e040c48587038e 0x193c002864d004e 0xc00386550012 0x2c110808a801b) (w 0x193400384e70946 0x1e0400686530caa 0x2e0018005004e 0x193c22182ed0051)) (q (w 0x2400586510caa 0x4015864a8017 0xf2a000c00708e2 0x18ac49a832f0346) (w 0x1c03d809f0fd2 0x2432780050c9a 0x6001800b0002 0x39c31981330155))))) (q (w 0x1c00280030002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h76 h79 h95 h97 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1332 82),(R u45 Z2336 45),Z3845⟩,⟨Z403,(R Z1627 u31 31),(R Z2696 u114 114),Z4108⟩,⟨Z819,(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z819⟩,⟨(R u82 Z1120 82),(R (R Z2112 u97 97) u109 109),Z3596,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2435,Z3883⟩,⟨(R (R Z507 u66 66) u76 76),(R u98 Z1736 98),(R (R Z2802 u114 114) u117 117),(R (R Z507 u66 66) u76 76)⟩,⟨Z935,(R Z1984 u55 55),(R u63 Z3269 63),Z935⟩,⟨Z1188,Z2166,Z3682,Z1188⟩⟩,⟨⟨(R u65 Z237 65),Z1425,(R Z2487 u128 128),Z3949⟩,⟨(R u12 Z581 12),Z1780,(R (R Z2906 u119 119) u128 128),(R u12 Z581 12)⟩,⟨(R Z967 u81 81),Z2028,Z3341,(R Z967 u81 81)⟩,⟨Z1223,Z2228,Z3741,Z1223⟩⟩,⟨⟨Z336,(R u29 Z1502 29),Z2653,Z4030⟩,⟨Z721,(R u98 Z1836 98),(R u126 Z3004 126),Z721⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2055,Z3538,(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1264,Z2261,Z3805,Z1264⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1355,(R u126 Z2369 126),Z3854⟩,⟨(R u65 Z434 65),(R Z1631 u31 31),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4122⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1937 98),(R Z3123 u128 128),(R (R Z828 u76 76) u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3616,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u12 Z1400 12),Z2457,Z3896⟩,⟨(R u12 Z516 12),Z1751,Z2872,(R u12 Z516 12)⟩,⟨(R Z941 u17 17),(R (R Z2008 u111 111) u119 119),(R u63 Z3273 63),(R Z941 u17 17)⟩,⟨Z1197,(R Z2193 u59 59),Z3688,Z1197⟩⟩,⟨⟨Z261,Z1438,(R (R Z2615 u55 55) u59 59),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u29 Z624 29),(R Z1794 u97 97),(R Z2911 u128 128),(R u29 Z624 29)⟩,⟨(R u18 Z983 18),Z2040,Z3432,(R u18 Z983 18)⟩,⟨Z1227,(R u12 Z2233 12),Z3763,Z1227⟩⟩,⟨⟨(R Z348 u79 79),(R Z1526 u62 62),Z2664,Z4039⟩,⟨(R u12 Z788 12),Z1852,Z3086,(R u12 Z788 12)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2059,Z3543,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u18 Z1293 18),(R Z2273 u76 76),Z3810,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),(R u126 Z2375 126),Z3862⟩,⟨(R u65 Z446 65),Z1649,Z2753,Z4154⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R u126 (R u125 Z3211 125) 126),(R u82 Z907 82)⟩,⟨Z1161,(R u98 Z2145 98),Z3620,Z1161⟩⟩,⟨⟨(R u1 Z211 1),(R u12 Z1406 12),Z2472,Z3906⟩,⟨Z532,Z1764,(R Z2881 u55 55),Z532⟩,⟨Z952,Z2013,Z3319,Z952⟩,⟨Z1211,Z2205,Z3721,Z1211⟩⟩,⟨⟨(R Z296 u66 66),(R u29 Z1452 29),Z2630,(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 Z1800 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z998 82),Z2044,Z3489,(R u82 Z998 82)⟩,⟨Z1232,(R u12 Z2241 12),Z3787,Z1232⟩⟩,⟨⟨Z382,(R u126 Z1541 126),Z2678,Z4048⟩,⟨Z792,(R u53 (R u45 Z1872 45) 53),(R Z3093 u59 59),Z792⟩,⟨(R u18 Z1094 18),(R u57 Z2067 57),Z3575,(R u18 Z1094 18)⟩,⟨(R u18 Z1306 18),(R (R u45 Z2297 45) u61 61),Z3826,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),(R u63 Z2390 63),Z3875⟩,⟨Z459,(R (R Z1656 u95 95) u128 128),(R u126 Z2793 126),Z459⟩,⟨Z922,Z1958,(R u126 Z3223 126),Z922⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3639,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u12 Z1413 12),(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1770 u33 33),Z2897,(R (R Z560 u76 76) u79 79)⟩,⟨Z963,Z2019,Z3333,Z963⟩,⟨Z1216,(R Z2220 u123 123),Z3735,Z1216⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2645 u119 119) u123 123),(R (R Z3979 u15 15) u79 79)⟩,⟨Z690,(R u34 Z1811 34),(R u57 Z2969 57),Z690⟩,⟨(R u82 Z1011 82),Z2051,Z3498,(R u82 Z1011 82)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2252,Z3799,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z389,Z1606,Z2682,Z4073⟩,⟨(R u12 Z796 12),(R u34 Z1906 34),Z3111,(R u12 Z796 12)⟩,⟨(R u82 Z1113 82),(R u57 Z2080 57),Z3589,(R u82 Z1113 82)⟩,⟨(R u82 Z1323 82),Z2329,Z3835,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,(R u45 Z2338 45),Z3847⟩,⟨(R u1 Z417 1),(R Z1628 u31 31),(R Z2697 u114 114),Z4112⟩,⟨Z823,(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z823⟩,⟨Z1129,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3603,Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2446,Z3884⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1739 98),Z2859,(R (R Z509 u66 66) u76 76)⟩,⟨Z936,Z1991,(R u63 Z3270 63),Z936⟩,⟨Z1190,Z2170,Z3683,Z1190⟩⟩,⟨⟨(R u65 Z238 65),Z1427,(R u57 (R u53 Z2499 53) 57),Z3952⟩,⟨(R u12 Z584 12),Z1789,(R (R Z2907 u119 119) u128 128),(R u12 Z584 12)⟩,⟨Z970,Z2030,Z3384,Z970⟩,⟨Z1224,Z2229,Z3756,Z1224⟩⟩,⟨⟨Z342,(R u29 Z1503 29),Z2654,Z4032⟩,⟨Z722,(R u98 Z1837 98),(R u126 Z3010 126),Z722⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2056,Z3539,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2266,Z3806,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),Z2370,Z3858⟩,⟨(R u65 Z437 65),Z1643,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4135⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R u126 (R u125 Z3208 125) 126),(R u18 Z890 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3617,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1401,Z2458,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u12 Z521 12),Z1752,Z2877,(R u12 Z521 12)⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),(R u63 Z3274 63),Z948⟩,⟨Z1200,(R Z2195 u59 59),Z3716,Z1200⟩⟩,⟨⟨Z262,(R Z1441 u76 76),(R (R Z2616 u55 55) u59 59),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z1795 u97 97),(R u57 Z2932 57),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z985 18),Z2041,Z3437,(R u18 Z985 18)⟩,⟨Z1228,(R u12 Z2236 12),Z3764,Z1228⟩⟩,⟨⟨Z353,Z1538,Z2665,Z4041⟩,⟨(R u12 Z789 12),(R u53 (R u45 Z1860 45) 53),Z3089,(R u12 Z789 12)⟩,⟨Z1076,Z2060,Z3564,Z1076⟩,⟨(R u18 Z1297 18),(R u45 Z2281 45),Z3813,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1375,(R Z2377 u109 109),Z3864⟩,⟨(R u65 Z447 65),(R Z1653 u95 95),(R u53 Z2756 53),Z4156⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u126 (R u125 Z3212 125) 126),(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3632,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1407,Z2474,Z3907⟩,⟨Z554,Z1765,(R Z2882 u55 55),Z554⟩,⟨Z960,Z2015,Z3325,Z960⟩,⟨Z1212,Z2211,Z3722,Z1212⟩⟩,⟨⟨Z300,(R u29 Z1464 29),(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 Z1801 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1000 82),Z2045,Z3493,(R u82 Z1000 82)⟩,⟨Z1233,(R u12 Z2242 12),Z3789,Z1233⟩⟩,⟨⟨Z384,(R u126 Z1542 126),Z2679,Z4067⟩,⟨Z793,Z1882,(R Z3094 u59 59),Z793⟩,⟨(R u82 Z1103 82),(R u57 (R u45 Z2070 45) 57),Z3577,(R u82 Z1103 82)⟩,⟨Z1311,(R (R u45 Z2299 45) u61 61),Z3829,Z1311⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R u63 (R u45 Z2394 45) 63),Z3880⟩,⟨(R u12 Z460 12),(R (R Z1657 u95 95) u128 128),(R u126 Z2794 126),(R u12 Z460 12)⟩,⟨Z924,(R Z1979 u55 55),(R (R u126 Z3229 126) u128 128),Z924⟩,⟨Z1182,(R u98 Z2157 98),Z3641,Z1182⟩⟩,⟨⟨(R u65 Z231 65),(R u12 Z1414 12),(R (R Z2484 u111 111) u128 128),(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R Z561 u76 76) u79 79),Z1777,Z2898,(R (R Z561 u76 76) u79 79)⟩,⟨(R Z964 u81 81),Z2021,Z3335,(R Z964 u81 81)⟩,⟨Z1217,(R (R Z2221 u111 111) u123 123),Z3737,Z1217⟩⟩,⟨⟨Z329,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4019⟩,⟨Z694,(R u98 Z1826 98),(R u57 Z2975 57),Z694⟩,⟨Z1023,Z2052,Z3500,Z1023⟩,⟨(R u57 Z1245 57),Z2254,Z3800,(R u57 Z1245 57)⟩⟩,⟨⟨Z393,Z1617,Z2690,Z4075⟩,⟨Z797,(R u34 Z1910 34),Z3112,Z797⟩,⟨(R u82 Z1114 82),(R u57 (R u45 Z2083 45) 57),Z3591,(R u82 Z1114 82)⟩,⟨(R u82 Z1325 82),(R u45 Z2330 45),Z3837,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R u126 Z2367 126),Z3848⟩,⟨(R u1 Z424 1),(R Z1629 u31 31),(R Z2699 u114 114),Z4115⟩,⟨(R (R Z824 u76 76) u79 79),(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128),(R (R Z824 u76 76) u79 79)⟩,⟨Z1130,Z2117,Z3613,Z1130⟩⟩,⟨⟨(R u12 Z158 12),(R u12 Z1397 12),Z2449,Z3885⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2870,Z512⟩,⟨Z937,Z1997,(R u63 Z3271 63),Z937⟩,⟨Z1191,Z2185,Z3684,Z1191⟩⟩,⟨⟨(R u65 Z239 65),Z1429,Z2594,Z3955⟩,⟨(R u12 Z586 12),Z1790,(R (R Z2909 u119 119) u128 128),(R u12 Z586 12)⟩,⟨(R u18 Z971 18),Z2031,Z3397,(R u18 Z971 18)⟩,⟨Z1225,(R u12 Z2230 12),Z3758,Z1225⟩⟩,⟨⟨Z345,(R u29 Z1506 29),Z2655,Z4035⟩,⟨Z723,(R u98 Z1839 98),(R (R Z3015 u114 114) u121 121),Z723⟩,⟨Z1052,Z2057,Z3540,Z1052⟩,⟨Z1288,Z2270,Z3808,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),(R u126 Z2371 126),Z3860⟩,⟨(R u65 Z441 65),Z1644,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4137⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1942 98),(R u126 (R u125 Z3209 125) 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3618,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u12 Z1402 12),Z2459,Z3900⟩,⟨(R u12 Z522 12),Z1754,Z2878,(R u12 Z522 12)⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z3317,Z950⟩,⟨Z1202,(R Z2196 u59 59),Z3718,Z1202⟩⟩,⟨⟨Z287,(R Z1444 u76 76),(R (R Z2619 u55 55) u59 59),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z1796 u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u45 (R u29 Z637 29) 45)⟩,⟨Z995,Z2042,Z3458,Z995⟩,⟨Z1229,(R u12 Z2239 12),Z3784,Z1229⟩⟩,⟨⟨Z377,(R u126 Z1539 126),(R Z2671 u50 50),Z4044⟩,⟨(R u12 Z790 12),(R u53 (R u45 Z1866 45) 53),Z3091,(R u12 Z790 12)⟩,⟨(R u18 Z1087 18),Z2063,Z3572,(R u18 Z1087 18)⟩,⟨(R u18 Z1299 18),(R u45 Z2283 45),Z3817,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1381,(R u63 (R u45 Z2385 45) 63),Z3866⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),(R u53 Z2757 53),Z4163⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1950 98),(R u126 Z3220 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3633,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u12 Z1410 12),Z2476,Z3909⟩,⟨Z558,(R Z1768 u33 33),(R Z2883 u55 55),Z558⟩,⟨Z961,Z2016,Z3327,Z961⟩,⟨Z1213,(R (R Z2217 u111 111) u123 123),Z3724,Z1213⟩⟩,⟨⟨Z303,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u34 Z1802 34),Z2965,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1007 82),Z2046,Z3495,(R u82 Z1007 82)⟩,⟨Z1234,(R u12 Z2243 12),Z3791,Z1234⟩⟩,⟨⟨Z387,(R u126 Z1545 126),Z2680,Z4068⟩,⟨(R u12 Z794 12),(R (R (R Z1903 u97 97) u109 109) u117 117),(R Z3095 u59 59),(R u12 Z794 12)⟩,⟨(R u82 Z1107 82),(R u57 Z2074 57),Z3578,(R u82 Z1107 82)⟩,⟨(R u82 Z1316 82),(R (R u45 Z2300 45) u61 61),Z3830,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R u63 (R u45 Z2396 45) 63),Z3881⟩,⟨(R u12 Z471 12),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2795,(R u12 Z471 12)⟩,⟨Z926,(R Z1982 u55 55),(R u63 Z3235 63),Z926⟩,⟨Z1185,(R u98 Z2158 98),Z3642,Z1185⟩⟩,⟨⟨(R u65 Z232 65),Z1421,(R (R Z2485 u111 111) u128 128),Z3944⟩,⟨(R (R Z563 u76 76) u79 79),Z1778,Z2901,(R (R Z563 u76 76) u79 79)⟩,⟨(R Z965 u81 81),Z2025,Z3337,(R Z965 u81 81)⟩,⟨Z1218,(R (R Z2222 u111 111) u123 123),Z3738,Z1218⟩⟩,⟨⟨Z330,Z1500,Z2647,Z4022⟩,⟨Z719,(R u98 Z1827 98),(R (R Z2991 u50 50) u62 62),Z719⟩,⟨(R u29 Z1025 29),Z2053,Z3515,(R u29 Z1025 29)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2255,Z3801,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z399,Z1618,Z2691,Z4077⟩,⟨Z817,(R u34 Z1911 34),Z3113,Z817⟩,⟨(R u82 Z1115 82),Z2094,Z3593,(R u82 Z1115 82)⟩,⟨(R u82 Z1328 82),(R u45 Z2331 45),Z3840,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1343,Z2368,Z3849⟩,⟨Z429,(R Z1630 u31 31),(R u53 Z2719 53),Z4118⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),(R (R Z825 u76 76) u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3614,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1399,Z2456,Z3886⟩,⟨(R u12 Z515 12),Z1746,Z2871,(R u12 Z515 12)⟩,⟨(R Z940 u17 17),(R (R Z2005 u111 111) u119 119),(R u63 Z3272 63),(R Z940 u17 17)⟩,⟨Z1192,(R Z2191 u59 59),Z3686,Z1192⟩⟩,⟨⟨Z249,Z1433,Z2604,Z3959⟩,⟨(R u12 Z588 12),Z1791,(R (R Z2910 u119 119) u128 128),(R u12 Z588 12)⟩,⟨(R u18 Z972 18),Z2039,Z3403,(R u18 Z972 18)⟩,⟨Z1226,(R u12 Z2232 12),Z3762,Z1226⟩⟩,⟨⟨(R Z347 u79 79),(R u29 Z1508 29),Z2656,Z4038⟩,⟨Z777,Z1850,Z3071,Z777⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2058,Z3542,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨(R u18 Z1290 18),(R Z2271 u76 76),Z3809,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1366 u31 31) u59 59),(R u126 Z2374 126),Z3861⟩,⟨(R u65 Z443 65),Z1646,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4139⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R u126 (R u125 Z3210 125) 126),(R u82 Z906 82)⟩,⟨Z1158,(R u34 Z2134 34),Z3619,Z1158⟩⟩,⟨⟨(R u1 Z207 1),(R u12 Z1404 12),Z2460,Z3903⟩,⟨Z528,Z1763,(R Z2880 u55 55),Z528⟩,⟨Z951,Z2011,Z3318,Z951⟩,⟨Z1210,Z2200,Z3719,Z1210⟩⟩,⟨⟨Z293,(R Z1446 u76 76),(R (R Z2620 u55 55) u59 59),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u45 (R u29 Z638 29) 45),Z1799,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u82 Z997 82),Z2043,Z3488,(R u82 Z997 82)⟩,⟨Z1231,Z2240,Z3786,Z1231⟩⟩,⟨⟨Z378,Z1540,(R Z2673 u50 50),Z4046⟩,⟨Z791,(R u53 Z1868 53),(R Z3092 u59 59),Z791⟩,⟨(R u18 Z1089 18),Z2064,Z3574,(R u18 Z1089 18)⟩,⟨(R u18 Z1303 18),(R u45 Z2285 45),Z3823,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1388 u95 95),(R u63 Z2388 63),Z3868⟩,⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),(R (R Z2779 u50 50) u62 62),(R u65 Z452 65)⟩,⟨Z917,Z1955,(R u126 Z3221 126),Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3635,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1412,Z2479,Z3914⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1769 u33 33),(R Z2884 u55 55),(R (R Z559 u76 76) u79 79)⟩,⟨Z962,Z2018,Z3328,Z962⟩,⟨Z1215,(R (R Z2219 u111 111) u123 123),Z3733,Z1215⟩⟩,⟨⟨Z310,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2643 u113 113) u119 119),(R (R Z3977 u15 15) u79 79)⟩,⟨Z674,(R u34 Z1803 34),(R u57 Z2968 57),Z674⟩,⟨(R u82 Z1009 82),Z2047,Z3496,(R u82 Z1009 82)⟩,⟨Z1235,Z2250,Z3792,Z1235⟩⟩,⟨⟨Z388,(R u126 Z1546 126),Z2681,Z4070⟩,⟨(R u12 Z795 12),Z1905,(R Z3096 u59 59),(R u12 Z795 12)⟩,⟨(R u82 Z1109 82),(R u57 (R u45 Z2076 45) 57),Z3579,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),(R (R u45 Z2302 45) u61 61),Z3832,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3882⟩,⟨Z504,(R u98 Z1735 98),(R u126 Z2799 126),Z504⟩,⟨Z934,(R Z1983 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z934⟩,⟨Z1186,(R u98 Z2163 98),Z3644,Z1186⟩⟩,⟨⟨(R u65 Z233 65),Z1424,(R (R Z2486 u111 111) u128 128),Z3946⟩,⟨(R u12 Z572 12),Z1779,Z2904,(R u12 Z572 12)⟩,⟨(R Z966 u81 81),Z2027,Z3339,(R Z966 u81 81)⟩,⟨Z1222,Z2223,Z3739,Z1222⟩⟩,⟨⟨Z333,(R u29 Z1501 29),Z2652,Z4025⟩,⟨Z720,(R u98 Z1828 98),(R u126 Z3003 126),Z720⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2054,Z3536,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2257,Z3803,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨Z402,Z1623,Z2692,Z4105⟩,⟨Z818,(R u34 Z1916 34),Z3117,Z818⟩,⟨(R u82 Z1119 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3594,(R u82 Z1119 82)⟩,⟨(R u82 Z1329 82),(R u45 Z2333 45),Z3841,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
