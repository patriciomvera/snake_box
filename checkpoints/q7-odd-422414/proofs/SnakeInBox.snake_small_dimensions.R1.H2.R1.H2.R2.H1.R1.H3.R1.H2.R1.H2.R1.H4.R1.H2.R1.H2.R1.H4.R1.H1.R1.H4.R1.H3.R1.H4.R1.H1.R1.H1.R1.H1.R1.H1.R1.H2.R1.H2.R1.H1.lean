import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1753174) (lf 141838208024582) (lf 141838208024582)) (lf 133603213598867) (lf 63228026200147) (lf 13577380161132188991568)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 136902151184537) (lf 8120901719) (lf 136905574121688)) (node (lf 51131384569883) (lf 35738222010417) (lf 778331) (lf 3326247)) (node (lf 102815948431499) (lf 129206509478091) (lf 132506789404841) (lf 3440987))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 12685090997) (lf 120410953375891) (lf 63228563054643)) (node (node (lf 10256632912558071889926) (lf 133055537627226) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 102816351084699) (lf 1117012018962530504) (lf 139104664395965)) (node (lf 1286297) (lf 1630279) (lf 1585337443887579216) (lf 3506487)) (node (lf 15906218155) (lf 7315497035) (lf 1630361895557480490) (lf 3457383))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 100617327796375) (lf 14832804051) (lf 66528306159701)) (node (node (lf 118209782145159) (lf 138554706460786) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311917) (lf 121510733373595) (lf 1056893)) (node (lf 6912532487) (lf 127007486173319) (lf 1612345848116297798) (lf 3506497)) (node (lf 1450033) (lf 44535523106831) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 5301723147) (lf 128655343566906) (lf 5301723147) (lf 5301723147)) (lf 66524816023593) (lf 122610110882003) (lf 1135043461982863540)) (node (lf 10537361547) (lf 139101174472877) (lf 6241820701) (lf 3514795)) (node (lf 12416524455) (lf 13490512009) (lf 1044962122311188646) (lf 3457359)) (node (lf 63225610018867) (lf 8781650092016033906830) (lf 139104127393965) (lf 3375485)))) (node (node (node (node (lf 9799024774) (lf 1966192) (lf 9799024774) (lf 9799024774)) (lf 3825639475) (lf 63227757748243) (lf 132507192107241)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 9150449853405299277976) (lf 5973385241) (lf 136904768684216)) (node (lf 14832345243) (lf 11806492703664705568816) (lf 6376087631) (lf 3408175)) (node (lf 128655344107691) (lf 129206375243915) (lf 136905372803241) (lf 3375457))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759956) (lf 1089988771796639890) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 846779546229620890) (lf 1117012018828214424) (lf 139104597278908)) (node (lf 12886179992) (lf 47834057990151) (lf 63229100089443) (lf 3326265)) (node (lf 12684992653) (lf 7315628109) (lf 130307900334251) (lf 3359083))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 101167352037526) (lf 14564368533) (lf 13724918087124272185396)) (node (lf 12416393367) (lf 95509714816837451367415836) (lf 999920078253867162) (lf 8658034753)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 131407277777123) (lf 3195205)) (node (lf 7583703081) (lf 12322848423588720590862) (lf 13429734148749316948012) (lf 3391859))) (node (node (node (lf 13892706439) (lf 138550948364346) (lf 13892706439) (lf 13892706439)) (lf 106115288719541) (lf 119311441649815) (lf 2039929)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 139103053766869) (lf 3162391)) (node (lf 11879653513) (lf 14564270217) (lf 66528037642343) (lf 3162451)) (node (lf 63225878470707) (lf 7583965263) (lf 1135039063399170220) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 3825639445) (lf 12470512453668838203410) (lf 1085498367919587536)) (node (node (lf 954862087250813074) (lf 128657222615126) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439015923739) (lf 103972048106303450790821912) (lf 68727329366077)) (node (lf 121508719730837) (lf 12953526449) (lf 1827035) (lf 3522863)) (node (lf 4094009387) (lf 129207314768011) (lf 1117024664621220008) (lf 3490145))) (node (node (node (lf 92369178402950) (lf 113260167282716) (lf 92369178402950) (lf 92369178402950)) (lf 31339772796951) (lf 5973385299) (lf 133605898215603)) (node (node (lf 100615582834823) (lf 131957099724906) (lf 100615582834823) (lf 100615582834823)) (lf 35738222026797) (lf 50033349713947) (lf 1056863)) (node (lf 1482921) (lf 12027736550504451858438) (lf 133606435250403) (lf 3506491)) (node (lf 3288686631) (lf 13758980237) (lf 131407411765419) (lf 3178861))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 31339772813337) (lf 1761367) (lf 136905641320661)) (node (lf 32437539397651) (lf 139101174472891) (lf 1810525) (lf 3162371)) (node (lf 126456052375686) (lf 5973286983) (lf 128108608413863) (lf 3342661)) (node (lf 132504104607917) (lf 122609573945543) (lf 132507057873101) (lf 3309941))) (node (node (node (lf 3422740499) (lf 126456722931776) (lf 3422740499) (lf 3422740499)) (lf 106115288719513) (lf 8191327264458147414166) (lf 13872528070710125199448)) (node (lf 14698111123) (lf 9298023808193998979228) (lf 139103053717661) (lf 3522845)) (node (lf 8560118009301034123400) (lf 50033081294923) (lf 66527500754985) (lf 3408215)) (node (lf 11289920813158069854226) (lf 132505178595533) (lf 16040943847) (lf 3506559)))) (node (node (node (node (lf 10134560903) (lf 113259898847256) (lf 10134560903) (lf 10134560903)) (lf 12416622771) (lf 133605361361107) (lf 1085498367650955440)) (node (node (lf 47830433718279) (lf 138552827412566) (lf 47830433718279) (lf 47830433718279)) (lf 11584834533905444192282) (lf 119311441666201) (lf 14020102025498824769596)) (node (lf 1826971) (lf 1679561) (lf 6241853521) (lf 3326259)) (node (lf 7315365933) (lf 1053962173398212746) (lf 58830516477995) (lf 3342691))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 11437260579116744491030) (lf 7852466261) (lf 1099011914909499570)) (node (node (lf 118209782145171) (lf 133057014022256) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 12765570287405265141786) (lf 1958111)) (node (lf 3691323431) (lf 127008023060679) (lf 1892455) (lf 3375425)) (node (lf 1360121175547920422) (lf 15906611405) (lf 1071986469458493610) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 113262180548666) (lf 95118293049483) (lf 95118293049483)) (lf 66524279136281) (lf 12617996333166656897094) (lf 139104933028053)) (node (lf 50031738707987) (lf 139100906021037) (lf 6241869853) (lf 3326211)) (node (lf 3825606697) (lf 7047159881) (lf 131407143297191) (lf 3244363)) (node (lf 131954281685164) (lf 8191291231262545068174) (lf 130307900154029) (lf 3424633))) (node (node (node (lf 5570453523) (lf 136352327729216) (lf 5570453523) (lf 5570453523)) (lf 136901614297241) (lf 999917328870719638) (lf 136905641238745)) (node (lf 120409073868947) (lf 4228341815) (lf 1135028616763703452) (lf 3260709)) (node (lf 3959775243) (lf 58829979607051) (lf 13282196222757367775272) (lf 3539287)) (node (lf 133603213615283) (lf 1728595) (lf 1974385) (lf 1490998))))) (node (node (node (node (node (lf 1138823) (lf 1785946) (lf 1138823) (lf 1138823)) (lf 837769598330101906) (lf 63227623530515) (lf 13577380161132188991536)) (node (node (lf 12013723795) (lf 128656685744206) (lf 12013723795) (lf 12013723795)) (lf 136901614182553) (lf 5973401625) (lf 136905574121656)) (node (lf 10478164998020038606868) (lf 96718788228421268288241712) (lf 778327) (lf 3162411)) (node (lf 129205167038635) (lf 113813212455051) (lf 136904835915977) (lf 3473755))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 16443187381) (lf 133605092909203) (lf 1666395641519816786)) (node (node (lf 10256777027746147745798) (lf 136354072559706) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103366643826858) (lf 977398781112287384) (lf 139104127525053)) (node (lf 1581213) (lf 47834058006599) (lf 1585337443887546448) (lf 3522871)) (node (lf 12685025453) (lf 6241787981) (lf 131407546245347) (lf 3211625))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 828762948696850582) (lf 16443416787) (lf 66528306159669)) (node (node (lf 7896026202252887867526) (lf 138555109113976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723839311901) (lf 122610245066955) (lf 8658067521)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 1612345848116297766) (lf 3522881)) (node (lf 4362477613) (lf 43435743043599) (lf 62129722712109) (lf 3506545))) (node (node (node (lf 5301723143) (lf 131953878499386) (lf 5301723143) (lf 5301723143)) (lf 66524816023577) (lf 119311441748167) (lf 1117027414004367540)) (node (lf 12550643867) (lf 139101174472861) (lf 8389369933) (lf 3547567)) (node (lf 11342766217) (lf 14564335817) (lf 1071984270166769830) (lf 3490127)) (node (lf 63225878454323) (lf 1712209) (lf 1135039063399416012) (lf 3391869)))) (node (node (node (node (lf 1105927) (lf 1982578) (lf 1105927) (lf 1105927)) (lf 4094074931) (lf 63228026183699) (lf 132507192107185)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (lf 1531963) (lf 8120901705) (lf 1121530463204868280)) (node (lf 121508719730843) (lf 11806492703664571351088) (lf 6376054863) (lf 3440943)) (node (lf 128654404575370) (lf 129207314800843) (lf 136904835670185) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1499191) (lf 1089990970819895442) (lf 134706483716307)) (node (node (lf 10268893319) (lf 133056342933606) (lf 10268893319) (lf 10268893319)) (lf 102816283967642) (lf 1794139) (lf 139104060407996)) (node (lf 368681) (lf 56630151012359) (lf 194620672491619) (lf 3359035)) (node (lf 15906349229) (lf 14027432139) (lf 130307900137643) (lf 3391851))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 100617260679318) (lf 16443482325) (lf 13724936101522781667380)) (node (lf 14564139161) (lf 106115557187765) (lf 999920078253801626) (lf 1056881)) (node (lf 100066833784966) (lf 1035945575462789254) (lf 128108608643271) (lf 3227973)) (node (lf 7583834161) (lf 12322848423038629232654) (lf 13429788191944845393964) (lf 3424627))) (node (node (node (lf 113259295359110) (lf 113262583201856) (lf 113259295359110) (lf 113259295359110)) (lf 101717107974297) (lf 122609976631447) (lf 66528306077785)) (node (lf 102814874558603) (lf 9298023808194401697948) (lf 139103053766861) (lf 3375385)) (node (lf 15637815465) (lf 15638012041) (lf 62129454243913) (lf 3293523)) (node (lf 63225610002451) (lf 7583965261) (lf 16175194347) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 7852204085) (lf 120410953392339) (lf 1085498367919587504)) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (lf 11584834534455804051498) (lf 136903762043093) (lf 68727329235005)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 14967038159) (lf 3162419)) (node (lf 4094042157) (lf 981897982156300426) (lf 1925227) (lf 3514795))) (node (node (node (lf 109961364447366) (lf 117658213859356) (lf 109961364447366) (lf 109961364447366)) (lf 11437260579666835947558) (lf 6241820755) (lf 134156727894226)) (node (node (lf 118209782161559) (lf 133056611369066) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026781) (lf 12765570287955625001034) (lf 1056831)) (node (lf 1482925) (lf 118211393167559) (lf 15705358563) (lf 3522875)) (node (lf 3288686607) (lf 14832771277) (lf 129207851638955) (lf 3244397))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 35737953558569) (lf 48934106587207) (lf 136905641320629)) (node (lf 50029725442067) (lf 103916399665309) (lf 6241869909) (lf 3187075)) (node (lf 1384489) (lf 7047028807) (lf 131407143526599) (lf 3162439)) (node (lf 132504104607913) (lf 113813078204559) (lf 132507057873069) (lf 3342709))) (node (node (node (lf 5570224147) (lf 128655746220096) (lf 5570224147) (lf 5570224147)) (lf 136902151184567) (lf 999917878962176150) (lf 13872528070710125199416)) (node (lf 12550627467) (lf 4362592315) (lf 139103053652125) (lf 3178789)) (node (lf 1400875) (lf 58829979639883) (lf 66528037642313) (lf 3424599)) (node (lf 11289920815357093109778) (lf 132505178595529) (lf 16040943823) (lf 3539327)))) (node (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 12685058227) (lf 120410819158163) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 103916399648939) (lf 136903762043033) (lf 14020102025498287898684)) (node (lf 1237135) (lf 1745097) (lf 12987084340327049003088) (lf 3359031)) (node (lf 11879686315) (lf 1679437) (lf 1630362445917470794) (lf 3359079))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 101717107957927) (lf 5973385237) (lf 133605831098546)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (lf 35738221977629) (lf 122610379350227) (lf 1949918)) (node (lf 6912548903) (lf 118210990497927) (lf 57731273482311) (lf 3408193)) (node (lf 1360121175547920398) (lf 15906480269) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 112160656171146) (lf 117660227125306) (lf 112160656171146) (lf 112160656171146)) (lf 35737953542169) (lf 12617996333166656897046) (lf 139104933028021)) (node (lf 50031738707979) (lf 139100906021021) (lf 68725718605901) (lf 3350935)) (node (lf 7046832169) (lf 14027399367) (lf 1071984270166999238) (lf 3342667)) (node (lf 131954281685160) (lf 8781587041621250719886) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 136902151184565) (lf 1777753) (lf 136905641238713)) (node (lf 120409073868939) (lf 516155) (lf 1135028616763637916) (lf 3309861)) (node (lf 7181131819) (lf 12175328513094859710474) (lf 13282196226605859799080) (lf 3211609)) (node (lf 102816619585683) (lf 50033618231379) (lf 62129722695729) (lf 1523770))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 1089971177462849682) (lf 63228026216531) (lf 13577380161132188794928)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 7084382990303170461848) (lf 66526426882073) (lf 136905573990584)) (node (lf 10478164998020038606860) (lf 11806492703664705601592) (lf 778319) (lf 3309867)) (node (lf 129205167022219) (lf 129207314784459) (lf 136904835915945) (lf 3490139))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 12685058197) (lf 133605361344659) (lf 1666395641519816754)) (node (node (lf 10268893331) (lf 138553095848026) (lf 10268893331) (lf 10268893331)) (lf 103366643826842) (lf 1117012018962530456) (lf 139104597410012)) (node (lf 1581209) (lf 56630687899719) (lf 1585337443753328720) (lf 3211577)) (node (lf 11879686285) (lf 7315529805) (lf 131407546245323) (lf 3309929))) (node (node (node (lf 9597722763) (lf 105565330604086) (lf 9597722763) (lf 9597722763)) (lf 101167352135846) (lf 14832836821) (lf 68727597867093)) (node (lf 1253401) (lf 68723570810909) (lf 120410684874907) (lf 8658034801)) (node (lf 100616656707719) (lf 1035945575865450695) (lf 1612345848116068390) (lf 3547567)) (node (lf 7583703085) (lf 12322848423588720623686) (lf 68727060930637) (lf 3539313))) (node (node (node (lf 1216014781350232070) (lf 133053390143546) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 94298575369917379513745432) (lf 119311441748119) (lf 1135041812513849524)) (node (lf 14698127515) (lf 139100905971869) (lf 6241755165) (lf 3383707)) (node (lf 15637749927) (lf 15638077641) (lf 1071983720075411622) (lf 3539279)) (node (lf 63225475784723) (lf 5436465229) (lf 1080994218401956012) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 2031736) (lf 1543626759) (lf 1543626759)) (lf 7852171315) (lf 12470404365078758055954) (lf 132507192074449)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 33539064487979) (lf 5973286937) (lf 2072701)) (node (lf 14832345237) (lf 12953559225) (lf 14967070935) (lf 3457327)) (node (lf 128655344099466) (lf 120410416439435) (lf 1080992019110232232) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 102265050841116) (lf 110511187370119) (lf 110511187370119)) (lf 34638441930803) (lf 1089990970954113170) (lf 134706483716275)) (node (node (lf 12282175639) (lf 136354877866086) (lf 12282175639) (lf 12282175639)) (lf 1548349) (lf 51133398278219) (lf 1139544861982818492)) (node (lf 160532187676712) (lf 56630687883271) (lf 194621209362531) (lf 3391803)) (node (lf 15906218125) (lf 14832738507) (lf 131407411962059) (lf 3457387))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 1515577) (lf 14832803989) (lf 13724936103172250435636)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 990912328639266970) (lf 8657969217)) (node (lf 126456052383911) (lf 1646665) (lf 131407277777095) (lf 3260741)) (node (lf 62126769446957) (lf 131405666967755) (lf 13429788193594314162220) (lf 3506547))) (node (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 136901614297269) (lf 118211661586583) (lf 66528305946681)) (node (lf 120409073885339) (lf 9298023808194401632412) (lf 121510733389981) (lf 3162395)) (node (lf 15637881001) (lf 8560262142083443769480) (lf 62129454243881) (lf 3342675)) (node (lf 63225878437907) (lf 7583965257) (lf 16175194343) (lf 3441023)))) (node (node (node (node (lf 4764917767) (lf 102264782405656) (lf 4764917767) (lf 4764917767)) (lf 4094074901) (lf 133605092925651) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 11584834534455804051482) (lf 119311441764505) (lf 14020102025498824900700)) (node (lf 1269911) (lf 696397) (lf 1827031) (lf 3277107)) (node (lf 3288702989) (lf 1053955576194228362) (lf 59930565173323) (lf 3539297))) (node (node (node (lf 109962438189190) (lf 119857237147676) (lf 109962438189190) (lf 109962438189190)) (lf 11437260579666835947542) (lf 7852433491) (lf 134156727894194)) (node (node (lf 12282159251) (lf 136355146301546) (lf 12282159251) (lf 12282159251)) (lf 68723839311931) (lf 12765570287955625000986) (lf 778303)) (node (lf 12081004712) (lf 127007486189767) (lf 16242229475) (lf 3277117)) (node (lf 4228259855) (lf 15906513101) (lf 1071986469458690250) (lf 3309933))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 35737953558553) (lf 48934106587159) (lf 139104664576213)) (node (lf 32437539397643) (lf 139100906021045) (lf 6241869901) (lf 3285391)) (node (lf 3288670247) (lf 5973352521) (lf 131407143526567) (lf 3211591)) (node (lf 105564995944616) (lf 131405532684431) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 3422773267) (lf 131954281152576) (lf 3422773267) (lf 3422773267)) (lf 101717107875993) (lf 972895731106496662) (lf 13872528070710125068344)) (node (lf 14698111115) (lf 4362592311) (lf 1135028616763703500) (lf 3195173)) (node (lf 3959791659) (lf 50033081278475) (lf 66528037642281) (lf 3473751)) (node (lf 102816619602099) (lf 114912791199944) (lf 16040911055) (lf 1245208)))) (node (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 12148170901) (lf 133604958691475) (lf 1990771)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 103916399648923) (lf 136903762026649) (lf 139104664527069)) (node (lf 1826967) (lf 1745101) (lf 1585318752055656528) (lf 3408183)) (node (lf 12684992683) (lf 5436448843) (lf 1630362445917470762) (lf 3408231))) (node (node (node (lf 2885804043) (lf 133051376877596) (lf 2885804043) (lf 2885804043)) (lf 101717107957911) (lf 7852499029) (lf 2007157)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (lf 68723839311925) (lf 121510733439179) (lf 8658067577)) (node (lf 3691307015) (lf 127008023109831) (lf 57731273252903) (lf 3440961)) (node (lf 1360121175547887630) (lf 8707854109071898132620) (lf 1071985919098699946) (lf 3408241))) (node (node (node (lf 112161729912970) (lf 119859250413626) (lf 112161729912970) (lf 112161729912970)) (lf 66524816023605) (lf 12617996333166656798742) (lf 136905641074869)) (node (lf 10404368996933625331722) (lf 139101174472885) (lf 68725718605853) (lf 3449251)) (node (lf 7046897705) (lf 14564270279) (lf 1071984270166999206) (lf 3359055)) (node (lf 1466419) (lf 8781650092566125297806) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 5973401685) (lf 136905641107641)) (node (lf 8043618171440365453450) (lf 516151) (lf 1135028616360984732) (lf 3326245)) (node (lf 7181000715) (lf 12175328519691929477130) (lf 136905372803303) (lf 3359067)) (node (lf 133603213631667) (lf 63227757764691) (lf 62129722499121) (lf 1572928))))) (node (node (node (node (node (lf 1204363) (lf 1917034) (lf 1204363) (lf 1204363)) (lf 1089973376486105234) (lf 50033618214931) (lf 13577380161131920359472)) (node (node (lf 12013756563) (lf 133054732320846) (lf 12013756563) (lf 12013756563)) (lf 9150418326558640242840) (lf 8120901717) (lf 1121530463204868280)) (node (lf 10537361557) (lf 11806492703664705601584) (lf 6376087639) (lf 3359023)) (node (lf 102266125508746) (lf 120410282221707) (lf 136905372803273) (lf 3318163))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 16443220149) (lf 981902380739747986) (lf 1666395641519685682)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 103366643761306) (lf 1117012018962432152) (lf 139104597409980)) (node (lf 12953297049) (lf 56630687948871) (lf 1859683) (lf 3277113)) (node (lf 15906250925) (lf 5436448781) (lf 131407546245291) (lf 3342697))) (node (node (node (lf 11476770955) (lf 113261912113206) (lf 11476770955) (lf 11476770955)) (lf 101167352135830) (lf 16443449557) (lf 68727597867061)) (node (lf 10330573028832560988180) (lf 68723570745373) (lf 999920078253867210) (lf 1056889)) (node (lf 127005875314855) (lf 963883583378350214) (lf 1612345298024710182) (lf 3178821)) (node (lf 4362477609) (lf 12322848423588720623630) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 13892706443) (lf 136351925076026) (lf 13892706443) (lf 13892706443)) (lf 94300641405253634983526424) (lf 122610110881991) (lf 1135043461982617780)) (node (lf 102814874558611) (lf 139100905906333) (lf 8389369885) (lf 3162383)) (node (lf 12416589993) (lf 15638143177) (lf 1908841) (lf 3211601)) (node (lf 32439284424723) (lf 5436465225) (lf 1135037413930401964) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 2064508) (lf 2617368583) (lf 2617368583)) (lf 4094107701) (lf 12470512451469814947858) (lf 132507057856689)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (lf 33539064422427) (lf 8120901657) (lf 68727329366109)) (node (lf 14832607389) (lf 12953559217) (lf 14967070927) (lf 3506479)) (node (lf 1417261) (lf 129206509461643) (lf 1117020816129196200) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 31339772796967) (lf 1744981) (lf 134706483585203)) (node (node (lf 14429659287) (lf 138553901154406) (lf 14429659287) (lf 14429659287)) (lf 35738222026805) (lf 51133398212635) (lf 1139544861982818492)) (node (lf 1417385) (lf 12027736546106405347334) (lf 194621209395299) (lf 3440955)) (node (lf 8707709976289488486540) (lf 15906480331) (lf 131407411962027) (lf 3506539))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 35737953558581) (lf 16443416725) (lf 139104933028083)) (node (lf 1269787) (lf 106115557187741) (lf 999919527894007962) (lf 1056833)) (node (lf 126455112851590) (lf 5436416071) (lf 131407277777063) (lf 3293509)) (node (lf 62126769446953) (lf 114912858300559) (lf 139104396091627) (lf 3277173))) (node (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 106115288719529) (lf 999917878962176198) (lf 66527500640313)) (node (lf 12550627475) (lf 9298010295745849426076) (lf 139103053766813) (lf 3490077)) (node (lf 15637749897) (lf 1663051) (lf 66527500755017) (lf 3359063)) (node (lf 11289668611578937106450) (lf 12396716465226540220488) (lf 16175194319) (lf 3473791)))) (node (node (node (node (lf 9597689991) (lf 105563317338136) (lf 9597689991) (lf 9597689991)) (lf 7852236853) (lf 118211795902611) (lf 1085498367919390896)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 11584834534455803985946) (lf 136903762043081) (lf 14020102025498824900668)) (node (lf 1269903) (lf 178126521466952) (lf 1827023) (lf 3309875)) (node (lf 7315267629) (lf 1053962173263995018) (lf 59930564976683) (lf 3162467))) (node (node (node (lf 109962438312073) (lf 126454307012636) (lf 109962438312073) (lf 109962438312073)) (lf 11437260579666835849238) (lf 6241853525) (lf 134156727763122)) (node (node (lf 14429642899) (lf 138554169589866) (lf 14429642899) (lf 14429642899)) (lf 68723570860085) (lf 12765570287955624935450) (lf 210015311609918)) (node (lf 1368103) (lf 113812943986823) (lf 16242262243) (lf 3350935)) (node (lf 4228177935) (lf 14027432077) (lf 1071986469458690218) (lf 3342701))) (node (node (node (lf 7453250302387237781643) (lf 105565599039546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 66524816023607) (lf 48934106488855) (lf 139104664576181)) (node (lf 50031738724379) (lf 103916399599773) (lf 8389369947) (lf 3293443)) (node (lf 3825541159) (lf 7047094345) (lf 127008828350631) (lf 3162443)) (node (lf 131953275011240) (lf 8781650092566125297862) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 5570256915) (lf 133053792796736) (lf 5570256915) (lf 5570256915)) (lf 136901614297257) (lf 999917878962077846) (lf 13872528070709319761976)) (node (lf 14698373275) (lf 532543) (lf 995415378645057692) (lf 3227941)) (node (lf 7181017131) (lf 58829174300683) (lf 13282160193960348811304) (lf 3490135)) (node (lf 133602945179827) (lf 131955422757064) (lf 1080995317913796814) (lf 1277980)))) (node (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 16443154611) (lf 133605361377491) (lf 64329148424243)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 103916399583387) (lf 136903761928345) (lf 139104664527037)) (node (lf 122056126677134) (lf 14228750536) (lf 1585337443887579224) (lf 3424567)) (node (lf 11611234445) (lf 6241755211) (lf 1630362445917274154) (lf 3424615))) (node (node (node (lf 5033287691) (lf 136349911810076) (lf 5033287691) (lf 5033287691)) (lf 101717107859607) (lf 14564368595) (lf 68727597867123)) (node (node (lf 14429905047) (lf 136355683172466) (lf 14429905047) (lf 14429905047)) (lf 35738221912093) (lf 121510733439131) (lf 8658067569)) (node (lf 6912663591) (lf 118211393151111) (lf 56631493189671) (lf 3473729)) (node (lf 1360121175145234446) (lf 1695823) (lf 1941613) (lf 3457393))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 35737953443865) (lf 12617996332616565440534) (lf 139104664330421)) (node (lf 10537361555) (lf 106115557073053) (lf 8389369941) (lf 3482023)) (node (lf 11879653543) (lf 15638012103) (lf 8781695141208057757862) (lf 3408207)) (node (lf 32439284441139) (lf 8781650092566125265038) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (lf 136902151184553) (lf 5973401673) (lf 136904835801273)) (node (lf 1286173) (lf 1581121) (lf 1826911) (lf 3162407)) (node (lf 10994736881380184383498) (lf 120410416455883) (lf 132506789404873) (lf 3391835)) (node (lf 133602945163411) (lf 47834460741651) (lf 62129454063665) (lf 1687630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf12462c1cb0ff9 0xc7a463c3e90a0a 0xd6c1ee48c986c6 0x1fa43cd48cb87c2) (w 0x1c2e3ed870a8f37 0x15a4466c48f103d 0x23463f48738919f 0x234e45d848f1045)) (q (w 0x1d0a46ac1850011 0x123c3fa47438dc6 0x233646688ac91af 0x1cf446cc7db0fb1) (w 0x235e46b880c91b7 0x156a46ec3630951 0x126418f48df8a62 0x23863f487068933))) (q (q (w 0x1f64471c7db0f19 0x19d4472c5230fb3 0x23a62b4867091cf 0x1ada475c01f0011) (w 0x1f5c476c6e50fce 0x23c63f487d691df 0x1f9a479c7e90f11 0x23d635b87890fd2)) (q (w 0x1e6c3eb48f78a46 0x1cae3f4872a8f37 0x1b7c3d048f98f12 0x23a247dc5470f43) (w 0x234438348fd91de 0x23c6478871a8e0f 0x164247fc24d048d 0x5942c8490186ca)))) (q (q (q (w 0x241600f83de9207 0x2322483c04f0011 0x1eea484c3df0756 0x22485c7e70fd2) (w 0x1f543d9490d80a6 0x24462e586f7121f 0xc5c2e5890f0e95 0x244e09f81b8921f)) (q (w 0x20ea48ac1cb0611 0x19d248bc89f09b2 0x1fc435b48ef91de 0x246e19083de9233) (w 0x6ea484c90907c1 0x19bc303491d82f6 0x1eec1848523123f 0x2012490c7390f12))) (q (q (w 0x22491c801067a 0x1f7438949258402 0x4b40f886f30e27 0x249e05f811e83e3) (w 0xc0a494c2570465 0x88c333492b856a 0x7242ba8602925b 0xd6c1b18476925f)) (q (w 0x1aec2ac84769263 0x24d610c82029267 0x24de0ce81a10d4d 0x184249cc72b0e71) (w 0x126c344493b8b9e 0x24fe3278636927b 0x25063f187e50f15 0x1e424a1c2f3060d))))) (q (q (q (q (w 0x251e3a089458f26 0x1f043b049498a42 0x1d8e3c987628ec3 0xb7409a494b8e1e) (w 0x1b7636e871e929b 0x1e244a7c7e90ef9 0x254e370873092a3 0x1e12396c7e50e59)) (q (w 0x1b3c437495392a6 0x255e070800892ab 0x1bf418b86db0ea1 0x256e19e83d692b3) (w 0x1ada4aec4210011 0xdfc26547ed8fda 0x125424c495f89d6 0x258620f846e8933))) (q (q (w 0x224b1c6df0e19 0x3d4004496580ce 0x1c6a4b4c0f112cf 0x25b639c896b8fd2) (w 0x1b84390496f846e 0x25ce3ed877292e3 0x1f5c3b7c7e90edd 0x1c343e087ee92eb)) (q (w 0x25de0de870d8d6e 0xc7a388c6e30e21 0x1204429497989d6 0x1dbc3c4497b9092) (w 0x25fe3f287e292fb 0x4d24c0c49b0d09 0x1f7c37a498382ca 0x1482392c12d0e4a)))) (q (q (q (w 0x1c52370c6e10f22 0x7ce37c81f30daa 0x1bf236ac747062d 0x1d4436dc12d0db6) (w 0x132a108c3170422 0x193c34246fd871a 0x261630388748e2b 0xb34189819b0545)) (q (w 0x1a243298982930f 0xb4415249838d0a 0xa9402882a29313 0x263602682aa9317) (w 0x47a4c7c947060d 0x1084239499181ee 0x265607780089327 0x2594435499781e6))) (q (q (w 0x2446488812c9333 0x18d24cdc38d0011 0x1fa43ae499d8c9e 0x1dfa4cfc7890ebb) (w 0x12d43b8877f8fca 0x1b0c35e88788ee3 0x268e32786809343 0x269636786c710f1)) (q (w 0x24a385c70b0e3d 0x446112844d0222 0x226a112c38d098d 0x210238fc8ab080a) (w 0x1f9a4d3c2b50566 0x234635b830711a2 0x26a642f82b3106d 0x26ae437840510ed)))))) (q (q (q (q (q (w 0x26b641c82c3116d 0x99a4d7c5690a89 0x87404947258e4a 0x125420b84729363) (w 0x184c1b2858e882f 0x1e4c3f849b38c2e 0x1b2c36388ba8fe3 0xb2c0fa82a2936b)) (q (w 0xd8c1b38618936f 0xd8c1d583f69373 0x1efa4ddc3df07c2 0x6ac2dc49bd8dbe) (w 0xc741fb49bf833a 0x1fa43d449c18636 0x270e1a083de8f53 0x271615c817b052d))) (q (q (w 0x271e0978133050d 0x272615380870409 0x1f6c3e549cb8546 0x18944e6c72f0f97) (w 0x1f1e3f487c6939f 0x179a3f4c5bf0c25 0x274630c8613076a 0xeb41ca49d382da)) (q (w 0xa924eac4c9099e 0x59c0ea49d783f6 0x5360b0814c93b3 0x226a4edc5011005) (w 0x1c724eec84b027e 0x13f24efc7c90fca 0x1f6429249e18766 0x2796034896493c7)))) (q (q (q (w 0x224f3c7d70ced 0x27ae05e89e9816e 0x259a47cc8f90a49 0xa924f6c081017a) (w 0x4d24f7c2190442 0x1c2c0df49f18336 0x27d60ce818a93e7 0x1b424fbc2a50556)) (q (w 0x437989f98fba 0x5dc0be89fb825a 0x27fe247867493fb 0x6fa3e4c7e50f91) (w 0x95c4394a0182f6 0x1c1c1834a03916a 0x1b4400047078376 0xd6c1a546d18da6))) (q (q (w 0x281605a80088da7 0x25fc3de4a078176 0x282601383de8f7b 0x19da505c63f0c4d) (w 0xf72506c23711e2 0x13f2369c3e10da6 0x43c0944a0f8882 0x284e16981349423)) (q (w 0x285612a8257104d 0xc1449cc939052d 0x28661778312942f 0x4bc0988a1b83a6) (w 0x287e0bd8866943b 0x812510c0f70991 0xfcc18f4a238436 0x289e0408008944b))))) (q (q (q (q (w 0x1a62371c6e30e65 0x9644ff47338c7e 0x278e24789e313ff 0x1f82514c13f0a8d) (w 0xe2c1f04a2b8e56 0x28be4ef8626945b 0x28c6026804f0b79 0x16da519c5690ced)) (q (w 0x1b7c39f4a358b9e 0x28de31e86a48dbf 0x1aa236fc6df0f7d 0x1a923dfc63d055a) (w 0x13a44bc4a398b9e 0x1ffa51dc4c712f3 0x111c3314a3d8a0a 0x25b64b68234947f))) (q (q (w 0x28da520c21f0d51 0xa9a51bc6230b7e 0x18f43544a43897e 0x1f043d64a4589a2) (w 0x1a9411386628f5b 0x7a414a47c18d56 0x29260bd859e948f 0x10a23d5c7e50f55)) (q (w 0xfcc1ef4a4b8886 0x293e10f8204949b 0x1aaa528c5290b41 0x1b8c1494a538b7e) (w 0x295e2bf861094ab 0x1aaa52cc13f0465 0x1f743b44a5b8896 0x1d5a52ec7470ed3)))) (q (q (q (w 0x18fc44547578fba 0x2986170813494bf 0x2022531c2d10d51 0x23144044a658396) (w 0x28ce3588a3294cf 0x91a534c5c10d35 0x199c31a4a6b83ba 0x29be12c887894db)) (q (w 0x29c60348025023d 0x11cc539c35d0691 0x107c2674a7588f2 0x29e62e0860494ef) (w 0x91a3cfc7db0f3d 0xcf41f047db840e 0x17d44ad4a7b8bea 0x29f6199831e92b7))) (q (q (w 0x11e253fc2b9105d 0xc7a540c0250052 0xa41ec4a83888a 0x1a44cc4a858042) (w 0xdfc18f499990d6 0x185c0b5858e950f 0x68c1744a898c22 0x2a3619f84789517)) (q (w 0x92a385c70b0371 0x4bc1444a8f83ba 0x16ec2f885349523 0x28cc3cd85429527) (w 0x28ce220831e8f37 0x1a0434482230cc9 0x2a5e2428674952b 0x7660ed812f03b1))))))) (q (q (q (q (q (q (w 0x76e438852910e5 0x1a2251bca370b35 0xa1254cc24d0ace 0x5b42c64a9b8432) (w 0x167a54ec6810d0a 0x6ac2f24a9f8f5a 0x53a550c6a50d52 0x92c551c24702c2)) (q (w 0x1b943f0869a954b 0x44fc87468dcb 0x89c3334747862e 0x149c31a49f98d42) (w 0x2aa60fe824a954f 0xa9a555c1fd0555 0x25640964aad859a 0x2abe15686aa92b3))) (q (q (w 0x2212558c4470d49 0x1ffa559c8930a16 0x2ade5338ab58bde 0x4fc35a870b0471) (w 0x2ae609f881e8e17 0x2aee350822705e1 0x2af636086cf10f5 0x147a55fc35d068d)) (q (w 0xc7427d498f931e 0x1e4c3e144f989f2 0x2b060b0813489f7 0x132a561c41f08e5) (w 0x18ca562c4eb070a 0x125c3404ac78896 0x5b43424ac98b16 0xd742394acb8d02)))) (q (q (q (w 0x7cc0964acd88f2 0x2e4060800883e7 0x133c1d684c8959f 0x2b4e0fe863a95a3) (w 0x147a56ac63f11dd 0x1dfc3f54ad791ea 0x2b6e35b84b315b3 0x2b7628086c109ae)) (q (w 0xdd61b883750e8d 0x2b7e1b2835b0ac5 0xe52570c1ab0d49 0x2b8e26484c700a6) (w 0xc12572c1ab0269 0x198a573c6c30586 0xa92574c21f0c5e 0x1b943be4aeb81ee))) (q (q (w 0x18f433846e58966 0x74c309477d8ace 0x2bbe2e0859a95db 0x148a578c57d0c31) (w 0x1d1a579c45d12fa 0x18621fdc40707f6 0x19dc0e084078ace 0xa8a57ac2630612)) (q (w 0x19da57bc21f044e 0x23962b4848f11ca 0x2be6289833d08f1 0xf7257dc4d7096d) (w 0x147a57ec0530096 0x16d257fc4b512a2 0x13ec3c84b018baa 0x1e460e7860289f7))))) (q (q (q (q (w 0x1802581c1fd0c69 0x1e422b5c56b07da 0x25c43bb47918aea 0x4d2582c23512e3) (w 0x238c28f4b0784fe 0xfa430047738ee6 0x2c260c28aaa91c7 0x2c2e0a385810ab9)) (q (w 0x147a586c3e70a45 0x1fc43bb4b0f891e 0x1fac35b47f18d6e 0x2c4e0d081869623) (w 0x92258ac4e715ad 0x2b5a58bc14504ea 0x1f943f54b1989ae 0x1a543f1c6b70fc6))) (q (q (w 0x1d463a883168fcb 0x1a5a3f5c26f0269 0x23cc38d4b1b8fc2 0x1f9c479851a8e37) (w 0x1dde3c987768fcf 0x1fca479c1851249 0x1adc14c8b1d8dc6 0x2c863a18ae6963f)) (q (w 0x1d143914b238f2a 0x1adc11a87f30e47 0x26c593c259164b 0x11bc01384729653) (w 0xf7401183d69657 0x2cbe15c8294965b 0x2cc6595834908dd 0x2cb61eb8b2d0695)))) (q (q (q (w 0x53a599c3e90c09 0x9141238b35804a 0x91c0988b34966f 0x2cd64968667048a) (w 0x1ada59cc4431539 0x9dc09a490b9216 0x2cf60b382489677 0x2cfe3c6897308b5)) (q (w 0x1a225a0c085048d 0x2d0e2c2855d02c2 0x2d162c281470ab9 0x2d1e32981f70c69) (w 0xd1a3a5c74b062d 0x156c5a4c55d0052 0x156c48185649697 0x2d3614d82029207))) (q (q (w 0xf7a5a7c57d0d01 0x193c3524b518042 0x2d5633e824696a7 0x16325abc16b0b19) (w 0x18f434c4b5982ca 0x18da5aeca9d16b7 0xdf25afc65303ee 0x25f428d4b61807e)) (q (w 0x1d3c18b4b6388ba 0x2d961c284c68e9f 0x18cc31d821f0ccd 0x243e0cb890e96cf) (w 0x1ada5b4c7d10c91 0x297418b47e78fce 0x2dae24e868494bb 0x131a3c2c7930f09)))))) (q (q (q (q (q (w 0x3ec2674b6d888a 0x2c7658e86b696df 0x147a5b8c5eb1511 0x1541c94b239646) (w 0xa525b9c5b70b6a 0xab41894b1d963a 0x1adc56c84b496eb 0x2dde0b6831295b3)) (q (w 0xf125bcc5670c25 0xc9c4634b7b864e 0x2dfe041800896fb 0x18425c0c33d08dd) (w 0xc841e44b838afa 0x2e1e12a8308970b 0x2e2612380250489 0x1a125c5c0530725))) (q (q (w 0x1f44d84b8d84e6 0x257e287895e9363 0x256a53bc50d14ed 0x112c4fc495b8a26) (w 0x23a636288e893f3 0x89220bc0a9082d 0x144c54642258a1e 0x29c628b8a70951b)) (q (w 0x2ada4ffc6c713fd 0x2c458b4ab785fe 0x2bee2808afa962f 0x24aa497c6c5125d) (w 0xbd4494492b85e6 0x2e3e28a811e9253 0x2bca4f1c6c713c5 0x1b3c4c74af38a06)))) (q (q (q (w 0x2c662808b18931f 0x2bfa5b1c50316c5 0x1b1c4724aff8a02 0x2486364892091cb) (w 0x236bc6d70001 0x1bcc09640018db2 0x1bce37a812c8db3 0x4b237ac6f70259)) (q (w 0x1bec09646f78df2 0x1be63a48316825b 0x1ada18bc74d062d 0x1fbc35b46fb8fe6) (w 0x1bbe3c986ee8d6f 0x1e5a378c7450de1 0x1f743a947458fba 0x1b9e3ee86e68e93))) (q (q (w 0x1bb2374c7dd0dd1 0x1f7437f46ed8fba 0x1c0e3ee87028dff 0x1be2379c7df0de5) (w 0x1f5437a46f98fbe 0x1d2e3ea874a8deb 0xc5a37bc7b90ded 0x1e1c3b543178f72)) (q (w 0x1b5e3c386d68e9b 0x1c023a7c7870e9d 0x1cdc38c47018e6e 0x1ca639b87288e33) (w 0x2ba2000c7370001 0x1b0c49547378886 0x1dae17d89c48ea7 0x2dea3c3c6c11631))))) (q (q (q (q (w 0x1dfc3af479386e6 0x1e5e06b8b2e8ebf 0x19ca3dcc23d1269 0x1f5c30186970602) (w 0x2c4447689bd12fe 0xacc18247d58d6e 0x1f7e1dc86168fbb 0x15c62b7857112b1)) (q (w 0x2a923f7c0510315 0xa923f9c005010a 0x2244fb492b93ea 0x23b439c49c5800e) (w 0x2ba6485860493eb 0x4d258cc6df0c09 0x1b5c38b4b2f83a6 0x19d44ba845a8e2f))) (q (q (w 0x2dee0e88b2e92eb 0x2a225c8c37f1659 0x11045634b938bb6 0x18d4221863a958f) (w 0x2e5e2f686ba972b 0xf5c5ccc04f072d 0x69c2f34b9b87be 0xa925cec6110c32)) (q (w 0xb0436d4b9f81c6 0x2e8e07980089743 0x2c425d2c1490011 0x2142134ba78efe) (w 0x2eae04584269753 0x1e625d6c5270c75 0x1340c54baf8002 0x2c6658c83069763)))) (q (q (q (w 0xc223dec7bd0d2d 0x236c33b4bb393ea 0x7042b38bb58612 0x18da5dbc6170c22) (w 0x2eee0ee8bb987f2 0x3f25dec5850269 0xfe45d64bbf800a 0x7745534bad83ba)) (q (w 0x2f060b18034954f 0x2f0e0ff80b5048d 0x1aaa5e2c1dd11fd 0x17045744bc785a2) (w 0x11e41a1800895d3 0xfe42644bc981e2 0x24ac5554bcb819e 0x108c23c492b83fa))) (q (q (w 0x2f3e1a18478979b 0x12ca5e8c40b06e9 0x1f8434c475f8ebe 0x25d604d897497a7) (w 0x1b923e1c7850f85 0x2c1a372c5c106e6 0x27d41824bd584f6 0x188c2ca869497af)) (q (w 0x1aa22cac97f0966 0x6842f44bd98886 0x2f7604d845a97b7 0x188a4bac25912e9) (w 0x1d3c3d24bdf8c7a 0x2f862e78b728f4b 0x17243dac74f0f69 0x1e8c2bb4be38332)))))))) (q (q (q (q (q (q (q (w 0xacc5eb46f38de6 0x2f9600889fa8f47 0x2f9e2e385c512b1 0x18025f4c90b0c01) (w 0x17cc35d4beb8b82 0x2fbe32c8aa097db 0x2d2a5f8c6590d49 0xfe42394bf38afa)) (q (w 0x2fde31e868497eb 0x2fe618486df0c0d 0x1aaa3f9c08b0fe5 0x7741524bfb844e) (w 0x8c23c4bfd819e 0x30061d685b497ff 0x2b6a207ca5d081d 0x441984adb86e6))) (q (q (w 0x1f9e1f487e68663 0x11ca601c3b307e9 0xc7a602c515015e 0x1eda603c4f109e6) (w 0x11145584c098db6 0x181c0ac86729563 0x170434a4c0b8aea 0x303e1fc846e981b)) (q (w 0x231c2598c118642 0x11bc042842a9827 0x1ecc2e44c1588ee 0x17b42bf855a8b93) (w 0x149c3124c178672 0xd7c1ad86109833 0x185c1b286129837 0x307e0578476983b)))) (q (q (q (w 0xcc61e383310789 0xf2a46fc5f111bd 0xca6194845d001a 0x192a610c5310b69) (w 0x18ca325c6770426 0x19c2611c655082a 0x2cc23b464b8c96 0x309e32b8634984b)) (q (w 0x30a61d1839f0789 0xf1401f800d0001 0x1cc2084c2b8792 0x1db2616c45908ba) (w 0x117403984111856 0xebc1ca407388b2 0x1a9422187c08823 0x30be52e8c2c8edb))) (q (q (w 0x4d2618c0850011 0x1e42064c3385ca 0x16d2206c6250c46 0xf1261ac5d1070a) (w 0x24ea5b0c3c916c2 0x3045e7493b8bd6 0x181c1d4890e979f 0x166a61bc5690c02)) (q (w 0x1e9a61cc3a9073e 0xce42374c3b8db6 0x30fe4a3851e987b 0x2b1c5b34c41860a) (w 0x311631f8c0c9887 0x4d2623c3910995 0x26c40664c49843e 0x312e035811e9363))))) (q (q (q (q (w 0x31362b2835f0ab9 0x313e15582d90315 0x147a628c2d1054d 0x3b41524b3f967e) (w 0x3156159898e98a7 0x14c461083ad16e5 0x315e1a184769843 0xaac62cca23054d)) (q (w 0x306e60d846e98b7 0x31761b183671275 0x306a62fc1dd0469 0x306e2f585cf18ba) (w 0xc22630c62b0d4d 0x3ac1534c638e72 0x31845b94c65830a 0x132c044842898c3))) (q (q (w 0x31a6043824698cf 0x31ae0e782610ea5 0x27d615a89f51285 0x1a62636c32708b1) (w 0x22c4e24c6f8cda 0x17a2638c429138b 0x31ce2de85b50306 0x31d61668183054d)) (q (w 0x305263bc5c50c01 0x189a63cc31b0672 0x31f60ee8c7b87f2 0x22463fc3950995) (w 0x32065718429000e 0x912560c2211581 0xb6409a4c8383fa 0x23bc3df8304990b)))) (q (q (q (w 0x322605e8008990f 0x2f6a645c2d51909 0x2f6e2da85bd0772 0x11da646c0bd18ad) (w 0x1d5c36a4c8f817a 0x1b8448c4c9196c2 0xc4a649c3e90dc3 0xa40a54c9584e6)) (q (w 0x32662ed86a4992f 0x132c1fc836f146d 0x325c2ad4a378992 0x8641034c978aba) (w 0x52464dc24b0492 0x125c23b4c9d8176 0x11ec3424c9f8672 0x2b5c651c24d1943))) (q (q (w 0x17c435d4ca5860a 0x11dc02f8b84994f 0x161c18f4b85823e 0x125c249831e9953) (w 0x32b60608c569957 0x32be26f847d0a35 0x32c62ad835d1695 0x32ce24f849d063d)) (q (w 0x232265ac5eb0d75 0x2a52464c4450766 0x1a1265bc31b0b0e 0x319c2634cb98cca) (w 0x32ee15a830498cf 0x52a65ec2b51285 0x15840128161047e 0x9b4341423f88ee)))))) (q (q (q (q (q (w 0x8fc3444cbf8cb6 0xe14580423f8672 0x175c16c86aa9603 0x330e16a86a89983) (w 0xa7c2dd4cc58cb6 0xe1456285d50d56 0x1a6a562cb010d72 0x43ad45fd8bfa)) (q (w 0x1fb43e586228eb7 0x331e1fc8c049603 0x92a664c9d70011 0x159c2a24ccb83f6) (w 0x333e1368684999b 0x1aaa668c2270cc9 0x33562eb8cd385ce 0x161466bc2770d11))) (q (q (w 0x184c0b3868899b3 0x336e2e785eb0b12 0x75266ec65b0269 0x4c43324cdf8336) (w 0x10045e84ce18b1a 0x338e0fd800897a3 0x51c672c1f50269 0x1fc42028c6c99cf)) (q (w 0x2d565aa86348fe3 0x4d2636c653199d 0x25e45a94ccf9596 0x1d744a78c1299d3) (w 0xee41d784c69827 0x33b62758b5299d7 0x107c2868ceb1955 0x33c64a2852299df)))) (q (q (q (w 0x1a12679c3b3063d 0x7f41524cf584f2 0x2fae1f48bea99ef 0x33e632981f90c6d) (w 0x33b66558cef19d9 0xc541ff875b06f9 0x1cc22c803f001a 0x1d743b788c70792)) (q (w 0xfa428d8b630f12 0x1a9c16d84f680e7 0x1a9a18ac64f16a6 0x176c5a9437d8bba) (w 0xffe20c8979063e 0x1d6e3198bab0c69 0x2cda463c2cd0625 0x174418f4b6383fa))) (q (q (w 0x17d419e855a9757 0x33ee1bf8c6699df 0x1a1267ec381063d 0x241423b465d8cba) (w 0x196454e4905867e 0x4d40c786da99ff 0x33fe18d8cfe9a03 0x340e2c4857d029d)) (q (w 0x188c314820d0c99 0x341e32c831e9a0b 0x2f72684c5d70d4d 0x2fbc18f4bdd8906) (w 0x33ee18e8cfa97df 0x2fc64bc8bf1063d 0xa92685c24d0d0d 0x541974d0d844e))))) (q (q (q (q (w 0x3052197c45b08b2 0xf72687c31b0666 0x1cdc3564d11809a 0x1f663ec851e9a27) (w 0x253268ac3f908f1 0xc6c27b4d1785c2 0x7340e786da9a33 0x187e30f82349a37)) (q (w 0x15020f8c20903e1 0x1d3c5b44d1d8642 0x347e1d68a8296d3 0x2da2690c5670ac5) (w 0xf72691c2170872 0x2e42394d25871e 0x19443194d278846 0x1a52695c4151a53))) (q (q (w 0x1842691c69b1a46 0xfc45124d2d875e 0xfcc2c38b9c944b 0x11ca697c5ef063e) (w 0x10c42074d318846 0x3174558831e9a67 0x59c30c4c5d8b9e 0x256c5cc83de9a6b)) (q (w 0x16fc30a4b99867a 0x34de1998b9a8c2b 0x34b45ce4d398632 0x34b62c08aec973b) (w 0x1a12519c3ad1465 0x1d3c3e84d079a0e 0x34f627d85229a77 0xd042b14d3f8c02)))) (q (q (q (w 0x10fc2154d418292 0x11dc0428b809a87 0x240a6a2c33d0a26 0x1f326a3c55b06ce) (w 0x176c3e04d498eee 0xa0c3444d4b863a 0x57c0a54d4d8b0a 0x35461da831e9a9f)) (q (w 0x354e2c282770d05 0xc226aac31d0bc9 0x1ce429186770bfe 0x1fb4476894511b2) (w 0x13ec3034d579232 0x356e202845a9ab3 0x116260fc499183d 0x15a43034d5d880a))) (q (q (w 0x35864a982969abf 0x1d426b1c1dd0489 0x83438cc1ef0e32 0x359e32d86849acb) (w 0x1a026b4c65b0d51 0xa5a6b5c6a51192 0x17745ea4d6d8dc6 0x35c604584289adf)) (q (w 0x1a9a6b9c27f0d11 0xb2c09a4d75834e 0x35e622386649aef 0x4cc0eb4d7b8d06) (w 0x8b40f74d7d8262 0x14ac31186250806 0x1b6c36c87990e26 0x19145f3422d97ce))))))) (q (q (q (q (q (q (w 0x15cc11647138c8e 0xb1c16282b90aea 0x1a5433a867111d2 0x1acc31f8699188a) (w 0x1e2c4bf87890f8e 0x12d2116c78d11b2 0x29dc44f42c581ae 0x30c2163c5091566)) (q (w 0x2f408f4573804a 0x2ace19f84768aeb 0x311636c870302fd 0x842663ccc70969) (w 0x5640ca83a70876 0x263a082c1050206 0x133a0cac2c309ce 0x846210847907a6))) (q (q (w 0x204a1d3c26310a5 0x252465e443b815e 0x123c21d494989ae 0x16f221dc85312f6) (w 0xae434d4d7f8a62 0xcfc26283e09b03 0x10fc4844d83951a 0x2a3419f84771b0b)) (q (w 0x36260c282aa9b0f 0x2dc40984831091 0x98c6204d8b814a 0x121c4ac4c41891e) (w 0x284e16b8a129b1b 0x363e12e82bd0609 0xaf418282130d31 0x70c0e386d89b23)))) (q (q (q (w 0x29f653e84769b27 0x31526cac3a50b99 0x96c1824c5589b2 0x71c0964d97855e) (w 0x3dc2674d998386 0x367607682a69b37 0x2be26a7c0211a9d 0x136457f4d9f8846)) (q (w 0x111c21f86329b43 0x369616d82a69b47 0x368a6d3c5270ab5 0x18fc3384da98a62) (w 0x36b621f84269b57 0x1dc26d7c21b0d51 0x2ea23b8cd5d080a 0x25442594ba9887e))) (q (q (w 0x7e41514db18a3e 0x16dc1d783929b67 0x267e4cf83c69b6b 0x1296252831b094d) (w 0xa92253cd3b0c95 0x15a45da464b8402 0x69c3554bb58396 0x36de1b3831e9a77)) (q (w 0x36e60fc86530c69 0x35da6ddc66b0d29 0x21c1514d77859a 0x68c30b4dbd854e) (w 0xf4c1e7836c9b7f 0x25e427584cf072a 0xcd418f43cf8992 0xc1c3fe433592be))))) (q (q (q (q (w 0x1dac5158a6887a7 0x25e42644a2b8572 0x370e0f486249b83 0x338654a8ce11539) (w 0x1d626e2c63d0d0d 0x277c11b47598dea 0x1a2431e824d0c46 0x289c23949df8d02)) (q (w 0x11bc2b98476944f 0x37261d583f49b8f 0x372e05b80f1023d 0xaaa49cc9391285) (w 0x25bc1844dcd8482 0x373e6a1847692df 0x133c265844119e5 0x18cc10f820299e7))) (q (q (w 0x68409a4dd18c76 0x375606581289ba7 0x18ea6ebc41f0c75 0x376620f8633043e) (w 0x18ea6edc19113f5 0x377620f8dd90406 0x25ba6efc35b19e5 0x5940a5496f84aa)) (q (w 0x14ba6f0c55b0aca 0x10fc23b4baf975e 0x16826f1c33f151a 0x17d44e14de58a4e) (w 0xaac16582049387 0x2c4c2da4de7854e 0x279451e4b138b7a 0x37ae1b385629bd3)))) (q (q (q (w 0x15924f4c9e91035 0x377c1ee4ded867a 0xce418f4ddf87c2 0x37c619e8de09bdf) (w 0x53c09881610fb5 0x25a44ed4df39936 0x50409d89fa9beb 0x29e427d852493f7)) (q (w 0x1a9c1dc84f69bef 0x27343114df98d52 0x14a43114dfb852e 0x37fe4e686269bfb) (w 0x218445981e9052a 0x380635a88b3909e 0x7a431189cd0529 0x202c3fd87f90a52))) (q (q (w 0x19f410382471c02 0x1f0415682270c7a 0xc7c1da86ab0d4a 0x28aa4e6c5f30d6a) (w 0x1fdc4078a2b89ce 0x27342f986b1100e 0x12fc26283d91262 0x3dc0728d83083e)) (q (w 0x11dc54683f913b6 0x37d40028de3067e 0x1fec067811509fe 0x189a4e6c9db01ee) (w 0x91c3e5884d03d2 0x19f414b82070e5e 0x1f04156863d044e 0x28ac45786ab0d4a)))))) (q (q (q (q (q (w 0x20dc18f817b076a 0x2734455885f114e 0x1406786b50d62 0x3dc1fc84771bc6) (w 0x17cc25f841f01ca 0xf644988d830bea 0xcfc54689db098a 0x1f0627f81151bea)) (q (w 0x1a94156863d1bf5 0x1daa4e6c6b50d56 0x273445e84e711f2 0xc7c0bd8529076a) (w 0x22a441d88b910c6 0xf8c49887c11162 0x17cc2f785f507b2 0x360c20f84c5097e))) (q (q (w 0x1ac44ed80f701ca 0x2a341fc8de3019e 0x37d419f847708f6 0x180a3b5c4ff022a) (w 0x1a142b3863d0f7a 0x1c0c36c47bd8d12 0x5ec6f387fa8e07 0x7ac5f247c182e6)) (q (w 0x151c0e281c90412 0x6e40df8239046e 0x1eac384871d0f3a 0x202c29487c10b3a) (w 0xe344038a770b82 0x4fc0048bed0072 0x1e760e5896e838b 0x13fc09f81c50ffa)))) (q (q (q (w 0x2dc04a86b50d62 0x16fc2dd47c1817a 0x29a434d81731042 0x1cec470897f0372) (w 0x23e60e583070e72 0xa940b981dd0e15 0xab415a8815054e 0x1ad435881cb11f2)) (q (w 0x7143fe470b827e 0xe3453b85350e16 0x1ad427f87c113d2 0x2dc04a853908a2) (w 0x132a0e2c0bd015e 0x714268870b9336 0x47c05e80b7124e 0x7164ed876b09fe))) (q (q (w 0x11b420989e107b1 0x1e743fe8123099e 0x20a41c6813f0996 0x25435a86b10012) (w 0x47c05e80af016e 0x7144ed876b09fe 0x13fc3b589270ff2 0x1dac49387f8838b)) (q (w 0x14a43cd479d89fe 0x202c2b48259091e 0x277a3cdc13f101a 0x1e6c40587c18a52) (w 0x189a3cdc13f0d6a 0x1e6c40348f98f92 0x1fd42fc83f706ca 0x17cc057809512be))))) (q (q (q (q (w 0x119423683e107b2 0xe3453b84cf07f2 0x1e740e284ff0ed6 0x1e6e38881b8838b) (w 0x2f400481c513b5 0x7a411941c5816e 0x13fc0e2811e8f3b 0x266c53d41c58ed6)) (q (w 0x278610f86a6939b 0x372c05e89cd1009 0x71427f876b023e 0x27a60e58b86838b) (w 0x231a0e2c1c513b5 0x1c6c11b4a2b83a2 0x22ec46982590a4a 0xf8c67983650f82))) (q (q (w 0xfe4232846d07b2 0x132c26788b909a2 0x22c409f838d14ee 0x214445480091046) (w 0x1ad435886bb0bde 0x2f44e680af012a 0x7145f68927016e 0x47c27f89db0ed6)) (q (w 0x11da0e2c4ff0ed6 0x28f2292c36706be 0x16b45b641c5838a 0x1c6e15c883a8d63) (w 0x2b2c110830d0509 0x8c539476b8d0a 0x16ea3e0c47908e6 0x27361c284cb0772)))) (q (q (q (w 0x326a539c1ab0bd1 0x1a9a5b6cdf30042 0xa9c15285a70e6e 0x2f96026818c970f) (w 0x360e01080230ac9 0xc7a6e5c63f0ce5 0x37a40e24df5887e 0x37a410889da9bd3)) (q (w 0x28f427f811b022e 0x12a423941c5838a 0xc644988d3693b7 0x37a64d387fa9a6f) (w 0x37ee07284ef0995 0x2002627cc4f0549 0x132a0e2c503038a 0x38065b784290882))) (q (q (w 0x380e00180070185 0x358a702ca07023d 0x1b8c0dc8293026e 0x2ec5bf4d638e22) (w 0x10a2703c249048a 0x17bc35d4e098882 0x17bc19b8a4c9c17 0x13a45ec8dc0949b)) (q (w 0x15f42ae4bd98636 0x4bc0af8a189c1b 0x2ec0a781311433 0x26ca707c247048a) (w 0xf8c2034e118b7e 0x384e2238682880f 0x2eaa70ac0691385 0x4dc5474bab9372))))))))) (q (q (q (q (q (q (q (q (w 0x385e294889c951f 0xd2a70cc35f0695 0x14a4312434b86ba 0x38763278b029c37) (w 0x36de49a8db70d05 0xeb410d8b4d0b75 0x2d362ea86a50d4e 0x1a9c25e829b0b75)) (q (w 0x1a8c5214e1f8d4a 0x16f435c84ca9487 0x169426186ba9c43 0x1aa414e8e208b4b) (w 0x12ec3544a439486 0x290c2d3829b0d76 0x1a0c49a8e1f0b4a 0xc7c65583670eb6))) (q (q (w 0x18d4319808b169a 0x1a9a25dcda30c9e 0x86409a85d705b2 0x12ec3428acb126a) (w 0x193c31a86330116 0x16dc1d785bc8977 0x1aec230875a9487 0x368c31985b1070a)) (q (w 0x1184288875a969b 0x18cc6d186bb1c3f 0x222c3c3887e9c43 0x389619383c89c47) (w 0x2af430383e90ffd 0xd161a2802a9c4f 0x6e2714c70d037d 0x4fc361870d14ca)))) (q (q (q (w 0x21d445488bd058e 0x128a163c88510a2 0x1c361b380bd0156 0x6ec47087bb1c4d) (w 0x17c2b382c7118a 0xb1e6d1870d023e 0x1c3617b82fd1089 0x388435c85f3058e)) (q (w 0x23cc14d8313169a 0x19fc25d81730542 0x80c0b58da3063e 0x22c1b3858d0262) (w 0x34fa163c6350c66 0x227a5a6c6cb07d2 0x2d3469fc8bd0f0e 0x16fc3fc82fd1c46))) (q (q (w 0x38ae17e87f89c43 0x1b2c1f4899f0a45 0x11ec7158e231a7e 0xe24004802b00be) (w 0x28f471085bb06de 0x27343ad846508c6 0x2d642b3847b0976 0x18d4045858d02de)) (q (w 0xc7c52185f30d72 0xe263198da306ce 0x118c08b802b1745 0x80c6d1875b08ca) (w 0x18d4319808b0262 0x22c098820301ee 0x5bc5ac86350c66 0xd9c163858d0712))))) (q (q (q (q (w 0x17640c185ba82df 0xe142518283026a 0xc7c163c2190632 0x1fe21c4c08b126a) (w 0x254186870d046a 0x1d841e5805f0056 0x11643bc87750e46 0x118e126847b064e)) (q (w 0xfa41198cf10e41 0x224c17e813f0d7e 0x11ec23188491132 0x2c145ee4463849a) (w 0x207c4cfc2fd0136 0x2f7251ec88f109a 0xbf409f823312e2 0x118c423887d1032))) (q (q (w 0x16c40a682a7147a 0xe441c586bb0012 0x7741b784c3098a 0x22c49a824d07f2) (w 0x2fb44cf881888c7 0x29624b8c84710fa 0x138c648499f85fa 0x1b2c1f48073195e)) (q (w 0x1e244cf885110aa 0x1dd43b787230ec2 0x11ec19384590ef2 0x1dd607b84ca80e7) (w 0x1c844a2851b09a2 0x224c4cf86bf07d2 0x25c403988491132 0x31cc35c85f3147a)))) (q (q (q (w 0xd7424f836908c6 0x107c1638389069a 0x12ec30e85930956 0x368c23d83f903ba) (w 0x1a0c49a81c5049a 0x18d4319808b02de 0x1b2c1f4852280e7 0xbf436087ec858f)) (q (w 0x1fb21c4c2c7117a 0xe2444286cb05fa 0x267c39086dd128a 0x31d4583438988f6) (w 0x245442244638432 0x12d406784630e1a 0x1e543c48743129e 0x215426b86cb058e))) (q (q (w 0x934423884b10a2 0x27a44384849926a 0x253c25a80cf08c6 0xb1c3ca87890e86) (w 0x207c26b82fd0d96 0x220444d88a9115e 0x11845f688490712 0x714039875b0936)) (q (w 0x5bc341824d126a 0x22c1fc81dd0976 0x368c23d86350c66 0x5be273851e80e7) (w 0x368c3198e1f194d 0x59c341407380e6 0xc7c2c589b9058f 0x16f46dc8183026a)))))) (q (q (q (q (q (w 0x1d6c61a84c31b6e 0x1cc65a85eb08c2 0x18d4319808b1b46 0x17ac2e985b680e7) (w 0x14c28b83928713 0x16dc0d585bd054e 0x60c521831f0832 0x24d45658219026a)) (q (w 0x1cc31a808b0d0a 0x1d6a261c6bb0c66 0x389a2d2c6330b4a 0x2e2a424c875118a) (w 0x107c35d82a70a26 0x6ac261831b0b4a 0x60c52185bd0b6e 0x1a1410c8135126a))) (q (q (w 0x18cc04580731596 0x1afc30044c38c6a 0xa9c0798c888b4b 0xa124b8c9350356) (w 0x6bc166899f815e 0x17c454e852512e2 0x4d449a81830712 0x22c56586850432)) (q (w 0x1cc34086350c66 0xa9a4b8c4c30d72 0x69c0d185bb1716 0x1241c94a3d8306) (w 0x28f44b881ad0b76 0x2a7418c85f3083e 0x60c1c484c30be2 0x1a1410c8135126a)))) (q (q (q (w 0x18d4319808b1596 0xfa41e341ad80e6 0x22a419383ca92e3 0x2c843e24a3d910a) (w 0x389c445883110d6 0x1f1651e88c512e2 0x1d0c3dd83051091 0x21f2424c7650eba)) (q (w 0x21243e2889312e2 0xac02f81c5157a 0x1c3415682d70156 0x118c1538009050a) (w 0x9341b784c50722 0x86409a81830ace 0x5360a6808b126a 0xa9a231c6cb11c5))) (q (q (w 0x16ec0d587c581ee 0xdac0d6875b029a 0x17c454e831b06be 0x60c1c484c30be6) (w 0x1a0449a8219026a 0x12ec03986851596 0x1ce31a86330116 0x290c2db8a73054d)) (q (w 0xd8c1b28686829b 0x130e52a86fa835b 0x1b5c3824687856a 0x212607b82aa8e0b) (w 0x238e42e82f91095 0x2bfa4b8c9450f99 0x101457f4a3d8902 0x2966166813494ab))))) (q (q (q (q (w 0x10aa539c0f3054d 0x198a582c4bf0882 0x1ff2583c6a70896 0x2e544964b21824a) (w 0x3bc08f492d8c6a 0x32c60240a5814a 0x1f663ec86749717 0x133a639c021029d)) (q (w 0xbec42b4caf8116 0x34fe626834699e3 0x36de438832710d9 0x330270fc2210545) (w 0x2c1e16c85d7160e 0x28f635984051479 0x109a710c2d91395 0x296c3314e238882))) (q (q (w 0x389e49b818a94b7 0x112c35581a10315 0xbdc5904e2d9c4e 0x2c8417a87f89c5f) (w 0x387e10c8e1e9643 0x2102330ca5b0cc1 0x1fea52dc4d709b2 0x3bc3fd4e3181e6)) (q (w 0x4d2718ce310012 0x371a719c27504d6 0x2412580290196 0x145402880ef0542) (w 0xbec3fd4e35815a 0x38e628a86ba9c6f 0x31ca71dc2690269 0x31ce0b0806b15f2)))) (q (q (q (w 0x2d326d0c6b31b41 0x20ec4188b4d8ad2 0x226a71ec83f106e 0x228c43f889f169a) (w 0x2d3635a8e3d1b42 0x38fe41f848f1021 0x3906451848f1039 0x163a678c2f719e1)) (q (w 0xfd430b4e438a4a 0x391e2f689b89c8b 0x3926239867d0c65 0xbe63fd82f90ff1) (w 0x184a725c4d91059 0x1e642964e4d8b9e 0xdcc1e2452d8db6 0x393e2118a748f33))) (q (q (w 0x394654080291b9d 0x1ff2729c9710c4d 0x8c0044e5585ee 0x2a041254e57809a) (w 0x249c07982a10012 0x145405f84791cae 0x332c639811e9caf 0x395c002800701de)) (q (w 0x158a639c0bf0a2a 0x9cc7154e578be2 0x8c08f4e599caa 0x397610282a49cb7) (w 0x396a72fcb7f1895 0x276a72dc515017a 0x276e18c831d0856 0x1d7e35a875f0795))))))) (q (q (q (q (q (q (w 0x1d7c730c373100d 0xa9a3afca5b0ffe 0x38dc00480f30302 0x3972731ce55061a) (w 0xbf44254e5d93de 0x38ee1378e3a9ccb 0x398e72a8e631c56 0x398c71580ef13ad)) (q (w 0x275e72a830d1c6e 0x524731c5af0a65 0x2aa435d82a3125a 0x3dc6e74e6783fa) (w 0x92c1528a810052 0x39a605e80050a2a 0x206423187c30969 0x1ad424788cf103a))) (q (q (w 0x139c45247c3901a 0x234c3e184d91cd7 0x20d23e1cb4d1c7e 0x20925a6ca5b1cd6) (w 0x2034247866b0c4e 0x6dc3d087cb0a8a 0x1d7c46687830f02 0x2d344018aff096a)) (q (w 0x6bc2df87c30bd6 0xc8472d80cf0542 0x10fc09a8c5708ee 0x1acc4ed842b00b6) (w 0xc1888e2f0d6a 0x774134826f000a 0x38ac05e8e671cd2 0x275c28a8e590246)))) (q (q (q (w 0xfe471b8e55061a 0x132c63a8394836f 0x12a418c84fd026a 0x3dc2098e5b08ee) (w 0x2f40018e2f036e 0x38ac134826f13ae 0x145471b8e590246 0x297c44341b79caa)) (q (w 0x203433a8e610ebf 0x8b444247818d66 0x1f0e44388891116 0x190c52fc571115d) (w 0x19d44058aff8c7e 0x203412686b30cee 0xe2471e87c306e2 0x23642df84b70f02))) (q (q (w 0x1e340c781af129e 0x16c28f81350f12 0x2d340678803085e 0xa9c29a84a913b6) (w 0x2f3c23d835d0f8a 0x6dc5958c7308f2 0x38bc12686b50d66 0x9bc00280030622)) (q (w 0x48c7158e6704d2 0x395418689d7017a 0x6de28a8e371cb2 0xc46407863f1015) (w 0xdc635a86b30fb1 0x6de28a81b70d75 0x378c49380f70855 0x399c0db8a8d00d2))))) (q (q (q (q (w 0x396471b85151c56 0x2f40028e55061a 0x111435441b793ae 0x2aa41ae8a3f0952) (w 0xe265408b2b08f2 0x13dc09a81a1178d 0x12a40fe83190546 0x10be002843f0856)) (q (w 0x92c58287370d51 0x11dc72d80291552 0x9bc1348389085e 0x38ac05e80050a2a) (w 0xc340918e591c5e 0x38dc0db89d71caa 0x2e1c39b8e268713 0x396c15286bb08f2))) (q (q (w 0x6dc1c480f70f8a 0xc344eb8003017a 0x396472a8e370a2a 0x17ac2f68532836f) (w 0x10be6d18b668713 0x1a9a3c0c2fd10a1 0x1dcc6ad47c38c9e 0x275e294884c8ee7)) (q (w 0x17a2639c3271099 0x273451885bb0bd6 0x2cfa4e6c04f009a 0x211a713c6b50d66) (w 0xee42f24e3d85fa 0x398616a82a29cb3 0x1ff25dcc63d1771 0x39643544e6785ea)))) (q (q (q (w 0x25e427b4e598d4e 0x39a62258c070766 0x1a0c342836716b1 0xc6c5ac86889cd7) (w 0x39b67358665088e 0xa92737c31d07e9 0x87c1138af700a2 0x39c61f4852095ef)) (q (w 0x72c739c5690c05 0x367616d8d9c9ceb 0x28e273bc2d10625 0x295a5fdc5cf17f6) (w 0xecc27b4a578bda 0x1a9c73486aa9cf3 0x15f42f686129cd3 0x186c2f6858e9cf7))) (q (q (w 0xb543534e7d8c2e 0xbd456b4e7f8cb6 0x186a740c1c50d9e 0x9fc73b4e8382ce) (w 0x3a1e2e786a69d0b 0x1322744c373096d 0x17045f44e8b81da 0xb943544be98d7e)) (q (w 0x3a3e6558dac9d1b 0x19fc0b683670b21 0x3a4e0bd859c9d23 0x3a561b3835d11bd) (w 0x6f274bc3910011 0x12144ba494b9296 0x3a662fa86ba92eb 0xf661ec86b907b5)))))) (q (q (q (q (q (w 0xbb21edc5ef0c31 0x231a175c2eb0266 0x1b1c46142ed84e6 0xb9c3574e9b8d82) (w 0x17d42c64e9d980e 0x9545d94e9f8bde 0x23ec35b4ea18d9e 0x2ec00448fb8a52)) (q (w 0x3a9613986889d47 0x3a9e2408483104d 0x81a754c48f1035 0x87c3178eab8116) (w 0x3a9c75488969d5b 0x3aa608c86ba9d4f 0x3abe40c848310f9 0x2cc2300c7bb0c01))) (q (q (w 0x2082758c46f06be 0x120c4124eb38906 0xdee3ac837a9d6b 0x9241228083040d) (w 0x1a0c2238baa8eb3 0x18a25d5c68913a2 0x35262028d5b1a92 0x274275bc997124d)) (q (w 0x1a247534eb98b12 0x13245a64ebb88f6 0xfa44234ebd89a2 0x197c18f4ebf90a2) (w 0x3b0618e84a28cbf 0x11945d44ec38632 0x2c160448b049753 0x30d24b0c50d12c1)))) (q (q (q (w 0x17b45c14c358bd6 0x249e28a89269707 0x37ea53dc51314f5 0x145c70a4dfb8a22) (w 0x34b62f68d2c9c2b 0x32f25c0c5131701 0x1afc53c4cbd8d86 0x362e05a8d8a94f3)) (q (w 0x1cca6f1c5131bc5 0x1afc53447338d7a 0x356e2838d5a94d3 0x37b2726c5eb1c99) (w 0x14243c94ded8bea 0x241628989048f27 0x363a687c5131a1d 0xbcc6cb4d8f8d7a))) (q (q (w 0x39c63658e709b2f 0x39d2583c133160d 0x1b3c1824e758d8a 0x2e662898b989d8b) (w 0x2faa64ec0051939 0x14243f84beb8d96 0x31561798c548fe3 0x34da60fc515183d)) (q (w 0xbd44f44d378a26 0x37c62fa8df093d3 0x23f275cc12f1d71 0x1af456a48fd8d8a) (w 0xca6285832895ab 0x1f9a5c8c3191721 0x1b1460547e78d96 0x252628089489817))))) (q (q (q (q (w 0x3642620c6c71881 0xbdc3834d918d86 0x84628782108e0f 0x25ba4fac2f313e9) (w 0x143c6ef496f85ea 0xbce17986869bbf 0x2732343c6bf1bed 0xbd4750404b8096)) (q (w 0x2bfe3208afe939b 0x2b5a5dac2f71769 0x1af43ea4df78d9e 0x2ede3648bb68fab) (w 0x1ef25c2c5151709 0xbec6b147bd8d7e 0x2bd63648af49ac7 0x2f722b5c6cb0ad5))) (q (q (w 0x141c6ae4bdd8a06 0x343e24b8d0e9abb 0x2e62738c5051ce1 0x13ac5624b998bea) (w 0x31562808c54958b 0x3ada4f4c6cd13d1 0x143c5c84ea18a2a 0x1f9e28287e69723)) (q (w 0x308256dc50915b5 0x1b3c4a44c218be2 0x1dc628387709293 0x361a4fac6c313e9) (w 0x1b0c1794d878a26 0x2ed63668bb485e7 0x234261bc6c5186d 0x6842f24eb78566)))) (q (q (q (w 0x7bc02187169d8f 0x12cc0378099041a 0x356c3148623096a 0x10e35a8529080a) (w 0xe5a0f7c9c7118d 0x29b2106c0530982 0x7c5ff44c1972a 0x29b62028da08e2f)) (q (w 0x2d225ffc4d10991 0xfd246fc8df0a62 0x6644ac4b49876a 0x3b2629485429b43) (w 0x47c5dfc003177d 0x3b361c58dde9d97 0x147a767c9c70625 0x9a41894ed1928a))) (q (q (w 0x3b5619385449da7 0xfd276bc5110d75 0x86c1234ec19d82 0x3b6e04382069db3) (w 0x3b761038005029d 0x3b7e4458327115d 0x922770c34908ed 0x9b459d4ee3803e)) (q (w 0x91c10f8eda9677 0x1543694edb823e 0x157462685908da7 0x22bc2b488c29dcb) (w 0x3ba626c88029dcf 0x16dc2da8055030d 0x15e661d8578830f 0x2932775c5550c69)))))))) (q (q (q (q (q (q (q (w 0xc941fd4a4d80d2 0x3bbe11386829ddb 0x3bc6341821f048d 0x3bce2db8a430bd1) (w 0x3bd64558569117d 0x31a269fcd3f0ac9 0x2d408f4c69816a 0x34f669e86069def)) (q (w 0x226277cc3730971 0x168277dc8950c7e 0x6dc1234efd86e6 0x3c0622184729dff) (w 0xbb2781c0e70011 0x2041524f0583a2 0x1fbe3f782a49e0f 0x26de1658133136e))) (q (q (w 0x2f1a784c14f0485 0x2cc1234f0b8b9e 0x185c32a8e789e1b 0x3c3e0fe892c9cf3) (w 0x1aea788c5dd0d55 0x19841be4f138a1a 0x17cc2db4f158bba 0x2d8c0af8c829e2f)) (q (w 0x16e02d81ae96c7 0x202a78cc4430cc9 0x18fc45c4f1b8c4e 0x1bdc39a4f1d917a) (w 0x3c7e2b486728e6b 0x32be07c8caf0549 0x18ca790c50f099d 0x107c5954f23883e)))) (q (q (q (w 0x3c9e07684ca9e4b 0x2dba794c1450485 0x2d6c3424b6f8722 0xa9c16b8ce496b7) (w 0x2a4c2dc4f2b8556 0x3cb60fe82a29527 0x91a797c0270491 0x3cc60fe8c83004a)) (q (w 0x940a28ce5048d 0x3cd668d87509e67 0x1a9a79bc9870269 0x1acc5874f398cc2) (w 0x2c1435446b58d6a 0xd745414f3b8e6e 0x2c1a541c47308f2 0x2c1e16681831e5a))) (q (q (w 0x396479c8d550cc5 0x196422286849aab 0x3b8e0108ee29e7b 0x3cfe1b283630d11) (w 0x199219bc33707b1 0x227a0c1fd03ea 0x25fc3994f439dc6 0x35540d38f389e8b)) (q (w 0x3d2605c82469e8f 0x9225ffc3f917fd 0x1cca673c24719ce 0x1a627a5c6bd0fc6) (w 0x1f845dcc4b51772 0x3d3648c88ed0f0a 0x16247a7cd7b1d49 0x2f4e4768bd29ea3))))) (q (q (q (q (w 0x1a227a9c5130d75 0x16147aac6831af2 0x26c5064f5784fe 0x8d2506c259090a) (w 0xb541524f5983d2 0x34366868b029eb7 0x3d76028805514ed 0x1a127afcd450011)) (q (w 0x271431b4f61850a 0x2b8657086a89ec7 0x33c1fc8dff0531 0x37fe17d84cb098e) (w 0x184c30c85db07e9 0x220409f88469ecb 0x1a0c34f86129ecf 0x3dae0e983129ed3))) (q (q (w 0x20127b6c17b0ff5 0x1a0a7b7c7f9027e 0x183e18986a70c1e 0x183a7b8c57d192d) (w 0xc4c0e88f6b19ba 0x54266ecd170c1f 0xcc05b81711db6 0x1ac09280050946)) (q (w 0x186c51286b91e7e 0x193c32c8aed1a5a 0x1c34186890d3e 0x183c2c482d1000a) (w 0x1a0a0a8ccdd03a6 0x5ec4034f6b8c9e 0x1e963d2857a9ee7 0x183c2c485ef1ed1)))) (q (q (q (w 0x29d27b4ccdd03a6 0x3dd600180570236 0x2405e8e5b08f1 0x33ce679842b1eea) (w 0x10ac07e800314e9 0x3dde6fe880a9eeb 0x213445581e91bfd 0xa5c39787cb1eee)) (q (w 0xbe426383f90ff6 0xfe417c88b31eda 0x45c76d8f75098e 0xedc67980cf022a) (w 0x1a240c483f50946 0x186c35c8f3f1b92 0x1a7c32c8aed1a5a 0x3da4341863d0d42))) (q (q (w 0xb8416882ad024a 0x74c3078e4d05c6 0x33742c48f6b02a2 0xa8a307cd6f02a3) (w 0x17ac51a472f85a2 0x28d65ea81509167 0x1472576c2d10d4d 0x26c2418d5b12fa)) (q (w 0x196409184f697ab 0x1a9c33d861b0766 0x28d40e8815105c2 0x22c4ea4cdd8c1e) (w 0x3dc0c082a51cba 0x1ae42f78cdd0f8a 0x1a9c33d86131c9a 0x1f0c0e8815104e6)))))) (q (q (q (q (q (w 0x33763078a3505c2 0x218202dc18d00b5 0x277c313852903d2 0x8dc38e87c91016) (w 0x7a4517471d827e 0x1c7442f88ab1eb2 0x133c04a83f90ff2 0x114024871d823e)) (q (w 0x15438e49df85f2 0xbe44ef81af17ca 0x3d430985ed0d72 0xecc09184f700b6) (w 0x196472681d10c36 0x1a9c31e867b0cfa 0x7440a88273049a 0x183c51a82e10f86))) (q (q (w 0x5ec427405b99ba 0x16c355471d9086 0x16e3078a3505c2 0x23da307c6c70dc1) (w 0xbec3ce49df8d8e 0x123c363851a8f3b 0x28d63cd86fa945f 0x2f96429813f1159)) (q (w 0x132266ec5ed0ab9 0x143420f8ad11506 0xd7c1b3896099e7 0xd6c1b189609a5b) (w 0x241c68eb09adf 0x258431b854b0106 0x347c2258ac71e4a 0x33cc53b8d2d063e)))) (q (q (q (w 0x107c28684c915a2 0xbec35f86b69bff 0x6e401e8dda9ed3 0xbec58e4ddb837a) (w 0x150c31e8aa6963b 0x1b743cf86731252 0x7e46134aa791b2 0x3dd60c18f2c9edb)) (q (w 0x9227bbc1cb060d 0x79c11c4f799e66 0x3df613982449ef7 0x227bfc5851ae5) (w 0x941138af71e0e 0x87c1118245048e 0x328631e8ca095ef 0x3cb25d9c2571765))) (q (q (w 0x18da7c0c2cd0302 0x25b44f44f8383fa 0x16bc0c54f8584aa 0x2a460998a909f0f) (w 0x1d3a6b0cd61096d 0x98c7624f8989be 0x2e8615e8ba09f17 0x1f4a63bc3eb18ed)) (q (w 0xf40bf4f8d9a36 0x17f62fe86e09f1f 0x3e4627184df0ea1 0x84e1098f8d0c91) (w 0x19260dc8f8f0379 0x3e22586c48b1619 0x2c41244f8989c6 0x1d627c7c1491f1b))))) (q (q (q (q (w 0x191c2964f938c3a 0x5742bc452d8c7e 0x6ec00781429f2b 0x36ec28d4f978372) (w 0x1b6437f8f969b77 0x3e5e09f85428dff 0x9127ccc26117cd 0x1eb42ce4f9b99ca)) (q (w 0x25c64b886249f3b 0x29a47cfc4e71065 0x2b5a7d0c2ad059e 0x3e4447687e118de) (w 0x363c1828b0d0db6 0x23b439c88ed0f12 0x15ce1c6857298df 0x17227d1c57d0d05))) (q (q (w 0x3e747b445c98dea 0x35b437d4fa58b82 0x2e465c88d2e9adb 0x109a3f4c5670fd1) (w 0x12da697c63b172a 0x2ee22cbc69b0b2e 0x1a125dcc97f0efe 0x39327d3c65304f6)) (q (w 0xfac79a4fa98b02 0x3eb617d88ec9f57 0x3ebe65985d50a65 0x19327d8c4d90589) (w 0x16243094435886a 0x162465986889f67 0x31ea7dac2830bb6 0xbec5234c7b8c7a)))) (q (q (q (w 0x3ede32786a8948f 0xbec7dcc4d90dc1 0x1bec3a18ca49f77 0x151c1a9857a994b) (w 0xee418f4fbd8a86 0x180a7dfc6171372 0x122c28d4fc18b82 0xbec0bd84c29f87)) (q (w 0x3f1632c8a248987 0x10d631284350c51 0x1b6c3a287d30a56 0x14c425d452b8db2) (w 0x5d60ba81b89f8f 0x1aa27e4c08b0405 0x17ac30b4fcb8caa 0x11147df4fcd8b9e))) (q (q (w 0x395c29b85609f7f 0x28c40288dde9f9f 0x3e246cc4a318b7a 0x1be43bd84909bbf) (w 0x66c0d385b88923 0x18642ef8ca88ef7 0x5ec14945df8c2e 0xa4c03a81f09953)) (q (w 0x39b203ac2fb052e 0x1a9a0f8ce6b043e 0x18a27e8c2230442 0x30747344fd38a52) (w 0x30da7ebc6171fab 0x134456b4fd98916 0x3dac1b38b569fb7 0xd9c6034b578e2a))))))) (q (q (q (q (q (q (w 0x3f7638a8f6b1f6e 0x196c2c683670d09 0x7dc6134fdf997e 0x302660485cc9fc3) (w 0x1a227f1c3a10b99 0x3f9613c8583093e 0x14a458887ab0b41 0x1b6c3d38fbc9fcf)) (q (w 0x86c11082449fd3 0x3fb60e589f49fd7 0x184a524c3731491 0x15f459b4bab9756) (w 0x95c4154fef84e6 0x3fce20286269fe3 0x2c8a7fac3210ac5 0x48428887f7169a))) (q (q (w 0x1c3412b8b23901e 0x12043fe8abd0ff2 0x3fe63c388029fef 0x7f43c58f451015) (w 0x2d3412382c30a3e 0x484288811d0fee 0x20343fe84811fee 0x44a7a2cabd101e)) (q (w 0x1204591419f833e 0x934717880d0ffa 0xbc2591cabd1e8a 0x3d1615282ab033a) (w 0x36643a783a50d35 0x6841534ff7849e 0x4d42c488509ff7 0x1a6431e8ca49ffb)))) (q (q (q (w 0xc841ec4fff8fc6 0x400e26b8802a003 0x401623f847d12b1 0x16e2164c7350591) (w 0xb0c41845d98bb2 0x401e1938a288e6b 0x1ca5d5c5891755 0x20d2804c62f0c62)) (q (w 0x296c273900b8a22 0x6ac0d18e7a94b7 0x403e16187f6a01b 0x403c55e8a5b1ffd) (w 0x2c8c090880f05ee 0x17660c185d894b7 0x202252dca5b0ff9 0x203a591c7ff1ce2))) (q (q (w 0x120440650118d82 0x203a80ac51f2027 0x405480bc7f709ce 0x2eae0e98baaa033) (w 0x406e3ff83e91011 0x2ab280ec4e70fed 0x296a463c8c70336 0x7e44054a5b824a)) (q (w 0x40860e088d0a03f 0x408e08781090549 0x128a812c44b1e81 0x1a14341844506ce) (w 0x40a626b8772a04f 0x204a815c4d717a5 0x205a1d3ca15074e 0x203250aca1514de))))) (q (q (q (q (w 0x26c3fa4a6f8cee 0x40be24187f4a05b 0x2342818c2f7102d 0x9f434250338396) (w 0x193c3ad50358cb6 0x333e3278ccea06f 0x20ea67eccfd0b69 0x262c0045039a066)) (q (w 0x1b3c3fe498b9712 0xc7c2ed86aaa077 0x4fc4bb503d980e 0x40fe0af8c9692ef) (w 0x201a820c2571019 0x1a9a821c8090b9e 0x91a57bc2d515ee 0x6844e44e339c66))) (q (q (w 0x62c6de49c98266 0x396432d8205000e 0xc9c47d49c99392 0x1fbc1515045827e) (w 0x3fee16c8ffa8fdf 0x12742c28faf0eb5 0x4d41418acb1ed6 0x8127d7c64f03f2)) (q (w 0x176c0038cb3206a 0x3fec15389c90316 0x411e80d88f69393 0x4d45658fb508f6) (w 0x20ea824c2d50d3e 0x200c48586051f72 0x27242e7901b14ce 0x3ebc7fd85bf2092)))) (q (q (q (w 0x1b82485c4511ff6 0xecc30b89c9a036 0x1344225819b09ee 0xb6435586a7054e) (w 0x32943fe4faf8d72 0x1f0c5a982ad09a2 0x3ecc09a4fb98c9e 0xab446881c114ca)) (q (w 0x1c35c818b1b7a 0x1e6c3ca4fb3840a 0x299c28f81370f37 0x16145c1847b1cae) (w 0xd1c2da85351a9a 0x13dc18c83b3075a 0x4d4268844b02e6 0x1ae435586a7054e))) (q (q (w 0x13644c743479cfe 0x2e0c23d8a672072 0x14d409a83ab1a9a 0xa6c54985b70726) (w 0x3ecc4018347055a 0x1c00284510d72 0x39fc7d78fb9040a 0x21d21a3c7fd1216)) (q (w 0x1d0c4de83070c0a 0x299c29187950f1e 0x11ec34185892036 0x1a7c09a8acb0506) (w 0x2612485c2ad0b7e 0x26f480d8a67060e 0x1e3c2b385890e86 0x32c28f86830f2a)))))) (q (q (q (q (q (w 0x333c09a84d108f6 0x2b6a4c2c64f16a6 0x202c40384d9080a 0xf8c7e64e7f8fee) (w 0x234437081c114ca 0x39fc3fb84d91f5f 0x26143fe88030ffe 0x3d6c15682d91216)) (q (w 0x296c28b8347054a 0xd1e08c85110242 0x66c32c8fd50bbd 0xb647fd82a706fa) (w 0x40ec1a3490b8d72 0x261616c8f10868f 0x3c4680a84d90fed 0x1fe27d9c80311ea))) (q (q (w 0xc147dcc80d04ae 0x4844d28fb29fab 0xd1e2888347202b 0x104602a85ab0821) (w 0x3de2599c1cb1665 0x148a7bcc2790162 0x3d9480d8a670f36 0x594344847b093e)) (q (w 0x4dc13c86b902be 0x299c3cd8520a073 0x1aac268890b2036 0x5cc81c8ce51ff6) (w 0xf4a3cdc137054e 0x148c1e9c7950e86 0x127c7b2901b14ce 0x57c0b2868908f6)))) (q (q (q (w 0x1e6c15682d9026a 0x1e6e0fa82790d72 0x340c0af8fb50c25 0x21d44858f79026a) (w 0x7d435c86cf0d96 0x47412382490f36 0x296c28b82790232 0x39fc4014347868e)) (q (w 0x7f47fd8f388f37 0xb64485c2a5026a 0x14441a3901494b7 0x296e0978a5a868f) (w 0x39c21a3ce55068d 0x39c227dcb3309f6 0x203a6acc3e91ab2 0x14544004e7fa006))) (q (q (w 0x20ec16188bc9ecb 0x39c44a389149ef3 0xd1e1a388009f6b 0x3fee27284e10ea1) (w 0xd1a801c4d10a41 0x9845d043478a2a 0x269c7ff880ea02b 0x1fec2888121169a)) (q (w 0x193c3cd4fff957a 0xacc26c8ca51f5e 0x4843fb88030ffe 0x145c7ff87fb0a22) (w 0x1e6e1a38cf11002 0x252e09f894b1c49 0x203a3cdc6cf0f35 0x14447d94ca5856a))))) (q (q (q (q (w 0xd1c4008cf10242 0xd1e3fe879b134a 0x18423cdce7f0a3d 0x77458e4e259f8a) (w 0x21fc06b88309f5f 0x3ffe0a387589f8b 0x92281cc34f1859 0x6f41848137049a)) (q (w 0x16fc5249042a093 0xd1e28a8346a097 0x12da826c57d0d11 0x2c44370877f073a) (w 0x3cc4004504f89aa 0x414e6728b36a0a3 0x415618289151ef1 0x3d6e09a8ce51eb5))) (q (q (w 0x1c3a810c2ad2041 0x2e847c8470f9da2 0x415e161880e9da3 0x1a2282cc2ad035d) (w 0x1d6282dc31f0b0e 0x1a2438a905d82ca 0x287e50f88b4a0bf 0x24a2830c0030691)) (q (w 0x38ca831c2c90416 0xb9c3e14e3383fa 0x72c5d950658bae 0x27cc11c50678d92) (w 0x40ce366903293e7 0x21fa834c1e91639 0x2e92835c5170a22 0x3dd4719506d81de)))) (q (q (q (w 0x2e965d285329c67 0x12d27e1c3e71f85 0x1a1225bc4b717a2 0x20125e8c27d0ca6) (w 0x4fc76a47938f26 0x41be529859e9dab 0x1b3c12b84810ced 0x41ce0fc82a4a0e3)) (q (w 0x3f342e783651cd1 0x12046d550759c9a 0x22126d5c8871112 0x20fa83bc8830b82) (w 0x95c4444ff19fe2 0x16143415079908e 0x13bc355507b8506 0x11fc1f388f6a0fb))) (q (q (w 0x3ade3678eb6a0ff 0x2272840cfdd1015 0x202a841c8b709ae 0x6740c350859ed6) (w 0x24d22dbc6b90b6e 0x421e31986350116 0x1b5a844c6531f45 0x403409a508b81b6)) (q (w 0x422e06c908aa11b 0x18c1f283e707f5 0xf2c1e284b300c2 0xc7c2ea8cfc878b) (w 0x423e316868299fb 0x3bb622d8eed08b9 0x1aaa848c4d9105d 0x5ac4f8509389ee)))))))))) (q (q (q (q (q (q (q (w 0xd1e0928346a12b 0x355284bc13f1d91 0x3c52597c2d1165e 0x2964152509985c2) (w 0x426e78a813494b3 0x22d284ec48111dd 0x427e45388b11e3e 0x217c4318f1f10cd)) (q (w 0x428632b8b7a9e3f 0x2032851c6071011 0xb7472c50a58d8e 0x89c31a50a78266) (w 0x42ae58a87f6a153 0x1b0445e50ad901e 0x5ec45850af8d96 0x26c478650b190c6))) (q (q (w 0x400c35549b18166 0x42ce0af8248a007 0x2eaa85ac6cb1011 0x4dc0b850b78d72) (w 0x42ee2738e70a173 0x20dc85ec5291d25 0x43060b58e76a17f 0x1aa2861c1d10625)) (q (w 0x3dac3ac50c5a04e 0x22a2863c1470b0a 0x123c44450c9864e 0x406c29150cb9032) (w 0x433e2478866a19b 0x400e0d3901b2005 0x359a868c8d70a3d 0x4644854d6784da)))) (q (q (q (w 0x3c5473c86aa9217 0x1ae42ee837d03a2 0x39e675390cd05c2 0x9cc0a890031929) (w 0x144417081231cf2 0x23d409a85170a2a 0x3a9c7ed4e79868e 0x35f410f805b0d52)) (q (w 0xb74769811d048e 0x14541a38e7904d2 0x9cc4858e369cf3 0x231c3fd490b85c2) (w 0x4d417d890b0232 0x91c0fa87fa9217 0xbec4858269023a 0xc4c08e90b29217))) (q (q (w 0x3ba43fb500384de 0x144447a90d11dd3 0x411a859c3470246 0x39e413790b302a2) (w 0x417c75341518a2e 0x400c168815108f6 0x145473c813104de 0xb443fd4151868e)) (q (w 0x54417d890b2006 0x12ac3cd41518ffa 0x20a424788c29217 0x417e5a68ad69cf3) (w 0x2262859d0cf1029 0x3e7e5a6850d1f3e 0x433641884e71115 0x3a940e88c491fdd))))) (q (q (q (q (w 0x139c41d4fef971a 0xe5c19b50cf917a 0x20a42418898a1a7 0x3fe67fc880ea1ab) (w 0x42ee40890bb1045 0x120c4498f9f1ce1 0x2b5a7cfd0d52176 0x320c7a750d79d4e)) (q (w 0x9bc098815f02d6 0x9bc09790b6a1b3 0x432c1f488d2a16f 0x23d486dc51f0a42) (w 0xbbc0d18e4491eb 0x383c251821b063a 0x2e343418fa306ce 0x1a6434d863d0b7e))) (q (q (w 0x417a722c2ad04e6 0x207a82fc5110246 0x1f8c72250dd8906 0x11ec86a8fef192a) (w 0x14541a386b920be 0x14440918b4d0a2e 0x3fbe08e82469c8b 0x9cc7228f0519ca)) (q (w 0x2d3428a834721ae 0x222a722c5110246 0x406c85150dfa0ee 0x1a641568c950382) (w 0x1e3c3c589bd12fe 0x2e342b38f9f0c7a 0x11ec75d8eaf21aa 0x2d3428a834720be)))) (q (q (q (w 0x145c72285110246 0x231c6734e4584e6 0x435a7cfc11d0232 0x48c5a68e450a2a) (w 0x39b2722c3470a22 0x3e7c124824703fa 0x9bc09890b7023a 0x400c17790d720bf)) (q (w 0x2d347228131025e 0x145428883470246 0x428e07182a69c8b 0x53a85bce371c89) (w 0x3e7c12488c71e66 0x9cc86bc11d0232 0x231c67250e1a16e 0x21fc5368886a1c7))) (q (q (w 0x2282872c87d1062 0x20d4452889f045a 0xc441b8422d9146 0x46415281fd101a) (w 0x435c1268123169a 0xd1c8708ea70a22 0x35dc85b8e450a2a 0x3b7c1e24371a16e)) (q (w 0x1a6c45288991116 0x184c2de85bf06de 0x41dc34d43c593a2 0x1e4c40349d19116) (w 0x224c7d088908f27 0x274411687931132 0x14d41e2901b1de6 0x91c0b2829b03fa)))))) (q (q (q (q (q (w 0xc3c08e8f9f0492 0x253c3ae82ad025e 0x147c3c5897f0f12 0x417c7538511169a) (w 0x145428b8e37059e 0xdc413790030d72 0x1a621b8c3471c8a 0xf1644c88971df6)) (q (w 0x5460a883710ff9 0xdc61c48b470269 0x193c7db8ae11299 0x1c541b38e9e929b) (w 0x162c2514d779ed6 0x39167b587151b46 0x2532495c5af1255 0x129a4a6c64f204e))) (q (q (w 0xfb41d188d9087a 0x2b5c3f6856911fa 0x4cc84c44a793be 0x17ac2e781869de7) (w 0x2e5c7798535030f 0x3e861668f749f3f 0x22f444f90291171 0x4c47ff8534a053)) (q (w 0xa945ec8d70a0ef 0x35c607684ef1d16 0x92423c802914e9 0x3df42aa863a9d17) (w 0x423e2a4908ea133 0x42de752854d12c1 0x19e412084690ac1 0x42648478f23216e)))) (q (q (q (w 0xfa447b508f883e 0x53c0018398a133 0x183427c8249077a 0x6a40d584651d1e) (w 0xc4c5c6868305be 0xdc459b81d11d5a 0x108c13986bb172e 0x2ea42a78ea48353)) (q (w 0xb7e13982471efa 0x1a0c232854f0491 0x17dc16f8ead171a 0x6a613986bb0352) (w 0xb7e752854d08dd 0x156a1b8ce7f21a1 0x1a0a1ccc46f0cf2 0x92474581651d5a))) (q (q (w 0x351c23b43bd848e 0x435e18e84a8a16f 0x3c3c870c5550a65 0x7f41238aa904e6) (w 0x43a60bd8a34a1cf 0x22e2875ce0b14e9 0x4332876c8bd15aa 0x43be28f852307d2)) (q (w 0x22da85bc33d216d 0x256a878c86902f6 0x24045c08c790ae6 0xcf46778d471206) (w 0xa46f945739dca 0x11dc480c7f31936 0x3ffa481c47b08e6 0x170485e4c798262))))) (q (q (q (q (w 0x2024405880f0ff6 0xc8468a4d47900e 0x9cc78290529a2b 0x2cdc5158ce49dcb) (w 0x26de0fa89b69fff 0x1aec4db854f1e9d 0x1582829cca704e6 0x241a18c571d22)) (q (w 0xa9c0fd823b0302 0x43b445d4c57854a 0xc6c1b38cb8a1db 0x2cdc0fa8f4f0b1a) (w 0xc444744cb984e6 0x43ce40688051012 0x3d4287ac8ed0fae 0x33927a8c26f0262))) (q (q (w 0x43de18982a503a6 0x430a87cc33d08ed 0x24c473450c385c2 0xb842ee81d10c36) (w 0x390c1c48fe1026a 0x390e35d85ed00b6 0x29024f3c8ed13cd 0x423c5d44a4185ba)) (q (w 0x15244a682490c66 0x3dac38a85850a9e 0x308c254508f8c9e 0x11cc23c835d0aa6) (w 0x35d66ba8e58a1f7 0x193c38a8ba90c65 0x43fe53086aaa1fb 0x12a2684c2e11a11)))) (q (q (q (w 0x4406239847906ba 0x2a12881c64f1cd5 0x12a446e8319072e 0x4416001833f1b8e) (w 0x2a92883c56913cd 0x37e2884c24b220a 0x17d44844a6194c2 0x29041034909867a)) (q (w 0x175c3308d08a217 0x14103510d85c2 0x1d640b2814f166e 0x443e75286850cb6) (w 0x198a888ce4b10b9 0x4d2780ca3f1e02 0x9bc8285113a21a 0x3f8456981350fe6))) (q (q (w 0x1442fb8fa10b5e 0xb4479681fd054a 0x9240af8ce49f43 0x1802828ce77048e) (w 0x23f43f388ed0d1e 0x186a300c3e90ad2 0x3d44772468fa0ba 0x3dd42998f0ea0bb)) (q (w 0x9c2348abea22b 0x18b474c8561222f 0x16141248f7d0d06 0x130a88cc1471efe) (w 0x446e40387fb03ba 0x200288ec1a703ad 0x89c64a511f8902 0x39b43ac51219afa))))))) (w 0x449622d8800a247 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(33,276898478962457506218146157910980581873302523649376281),(37,623992812530662258855233314955),(45,139104932995265),(57,9187577560622870315190),(58,6368958884011645846577117779017768),(82,999901931882307726),(130,47189460052425859839010432891090083866),(136,121508719665298),(150,222104838832168),(166,623994324130717185555184304282),(168,1004403330808266816),(183,12987084357369613451293),(186,11142112676136280760358),(195,9335137998015013798060),(202,37782400247195524602920989),(207,66497856833793073716871316),(212,23021427561532283093552791443236475109988302774440),(214,1121530461661241528),(219,14429921343),(226,95),(236,16107700401),(237,8634112159971199967296),(247,74960522101592658407694488),(248,623997044361407791257462661287),(249,34456525915544702910005266),(262,1053963822531436699),(264,66196621656182437750923407),(265,297140974715081595626671513649),(274,990912328639307915),(278,480520577804869152488502464714038332555327),(287,616564265785070723021783359689),(354,104575551798932480008347677),(355,1121530463204548777),(356,37478951172067865624117276),(367,5050911796471701757343560338251959),(373,1135012671898730652),(374,9187347846252058771629),(377,4612109392530448465962),(380,12483739711),(392,138554706436213),(394,626472924476854018960980017339),(395,220457719136328),(404,103375480398456633684475911),(407,6937391252185562137352696987500616),(408,6775131975356348764950071230414920),(410,76473081472792229632860314),(411,7674777890850203615367),(418,4665484109443757495728421985124487),(419,14966530142),(421,1035947225669755014),(440,106394770402113081545064542),(442,27506161805062804009533446),(445,262466865186226001313681178634),(446,1139544862318100653),(452,16175194339),(460,5050926653868125452665631855493318),(467,1116992773347090489),(478,41376886872724711234737960058751361174),(482,7707939646129764596837884078243900),(487,344404639948935173435506349456663721885832),(489,13024266077540303994928),(492,936862535504150670),(493,1085495067505451184),(509,27506272503542194532073478),(511,76473745663681217957617864),(515,1085498363892015185),(518,916177787583101432530488442964),(519,34457559077345613054541842),(520,130305953980587),(523,999917329071677587),(535,9298276039463033053394),(538,921139219441970303187357696050),(541,1116992773280178230),(561,1657386792527921231),(584,36271058496239748084465688),(588,119311441690777),(594,136354006220952),(595,2596455474971368998528150510698558),(603,7017998477485664975873325538689030),(605,9335174031210683580598),(608,9298276039463032750258),(609,4722848419710847377458),(636,138553297944732),(637,4722875449007340642369),(658,1049460773398061206),(661,61479310120983581885907971940762877992),(662,37783396502000237560561704),(693,1657386792527913033),(696,36573880323514957748928556),(697,337600322000811083619728704477560063721623),(698,999917325112164487),(700,36271648864101102147436584),(714,4650209049288385189583074884517069763633700946),(715,517286689427102108695301729244003095109658),(722,13577366650333306880080),(731,8707921672963121193146),(740,33853944816841031007174696),(748,8781708637711678005421),(751,75264524673627467636146349),(766,7707632599820793068957096401666097),(768,2596457950851410630759608411086910),(775,544987238133006398),(778,8892402627796626964589),(783,767558189680284468151704805398),(804,747805852612919974604967346214),(805,1094478076094660755),(814,1121515068766748853),(815,1139545409590984885),(816,9150688575525389566132),(835,37783101309053563637989424),(839,40214035517578754756249343699296059561),(856,591806371546135859858295660754),(858,1585333595462426649),(859,233105055793214),(872,213856219643910),(873,4827783005190447963240506927964294),(874,213310893555784),(875,222652312666118),(876,213308745809960),(877,224853617901608),(878,3449143),(879,3023169),(880,576512435524599870),(881,3547451),(882,21270183513565901537836806884918157372),(883,3186959),(884,3186967),(886,3186971),(887,3514653),(888,3547421),(889,33853797224871843798024232),(890,218256548134952),(891,220455571390504),(892,216059672625224),(893,237503102304318),(894,8191345281055478464651),(895,6125540258811161372208434004705320),(896,3350823),(897,164380478373928),(898,164378196393990),(899,4722659249833994698766),(901,67103500542406479582478470),(902,12886392895),(903,1364661062146424920),(904,3547439),(905,37783396502006285545832488),(906,1139547611231617208),(907,999917328870269063),(908,207996898847108949220239237138),(909,8855139785649448001595),(910,1053944579600334891),(911,8929260079443331440723),(913,3547447),(914,36269877760486248263516184),(916,3350841),(917,3383611),(918,3416379),(919,1139516821147631786),(921,14020088512500852293692),(922,7600761188634916823101),(923,136355885244595),(929,3547457),(930,3187043),(931,3099395317538511470598),(932,3187015),(933,218258695880776),(934,3318099),(935,222656742391880),(936,224306009833544),(937,11806479192865622130736),(939,3187019),(940,8929061902373466046630),(941,9003105606939157643476),(942,3383631),(943,9298248997517256466510),(944,3481935),(945,3514703),(948,3187027),(949,9187577545776375971992),(950,9335169527061367455955),(951,3383639),(952,34760011924706101771681818),(953,316947410142773538019747749910),(954,999920078253801659),(955,3514711),(957,1071985917487882413),(958,13873055053439984148568),(959,3416411),(960,131953610063935),(962,3514715),(963,68725584363582),(968,111225898316026438285271081),(969,100953940049925980071526479),(971,94905288935628472513347613),(972,100949253964441708053258310),(973,12987642854852979834968),(974,11437499272096421175334),(975,3449191),(976,3481959),(977,38689094508322055585726493),(978,36271907132035531643879464),(980,3383659),(981,3416427),(982,3481963),(986,200666509836360),(988,837771247530205330),(990,616559428347343398083389521968),(991,139102985822269),(992,69521425950599287017750671),(993,1139547611231781052),(994,120409141239978),(995,3383667),(996,3416435),(997,3449203),(1002,2535600817008984084450777093382206),(1004,38690090862203211298308152),(1005,73146875104243433853862034),(1006,96718788228421268221132829),(1007,8892402621749313249456),(1009,209465555796030),(1010,38690238436163497690366014),(1011,508957341333971006),(1012,1085498363892047977),(1013,869296445190471852),(1014,230906032537662),(1015,1053945679448522924),(1016,316947410474810426097557692478),(1017,126457998663827),(1060,120409074057386),(1113,1139543212648317098),(1122,12885827633),(1123,869297544769151130),(1124,14832836817),(1125,8781650092016033931406),(1126,1117019161626460249),(1127,8486186887577791701081),(1128,4722789856972907184176),(1129,1117024659184681049),(1130,1058448728246075526),(1131,16644243545),(1132,3449209),(1133,3088705),(1134,1117012018828288152),(1135,601710798849976560801864597704),(1136,3383599),(1137,981886985562701887),(1138,36574175471425634928361497),(1139,38690090862203211029807160),(1140,13872496542763753201752),(1141,83022926962826),(1142,227057741840446),(1143,38690090862203211029659704),(1144,3088695),(1145,8966176068551625236614),(1146,614090802635468669987196731454),(1147,576512435256164414),(1148,1878064824006098994),(1149,316947410622438425180156444710),(1150,36574286196931022201487422),(1151,100617260548153),(1152,73148498539327906729353366),(1153,599232500440074639142510837849),(1154,8781623074816718921863),(1155,111610229284998),(1156,69823657414512892748357774),(1157,12987642805372674859096),(1158,111610833289350),(1159,37480722275689318188646449),(1160,37480722275684918531293224),(1161,11142297325370740178986),(1162,11806492730053186011192),(1163,1080983767806247005),(1164,235304079048766),(1165,8781650092566124806215),(1166,11142315339769518096398),(1167,911162559004888571988586995760),(1168,1020099166546584232057572409392),(1169,113812808974422),(1170,1094477525801844870),(1171,118209782169742),(1172,11437526296992653131814),(1173,601711100786080870905408602250),(1174,9298276039463032791218),(1175,1657391190910009385),(1176,999917328803635350),(1177,8523395679932774670486),(1178,837771247731761298),(1179,139104596893867),(1180,316932297389292601654705995802),(1181,1139543212648366288),(1182,1121523864993988761),(1183,1139547611231568050),(1184,3121505),(1185,11806492703664571375664),(1186,3514721),(1187,2892097),(1188,4612095889978306289712),(1189,2089320948200596116646685110042638),(1190,626472924476754926023403176088),(1191,3383643),(1192,2892123),(1193,2842939),(1194,119859653386330),(1195,86322065850502),(1196,3099395317540793450536),(1197,1040449725382910154),(1198,986406530055225478),(1199,1139531116141191322),(1200,1094495120471548102),(1201,3481903),(1202,113809252540550),(1203,120406926311558),(1204,14698111110),(1205,3383607),(1206,11843088949288446083094),(1207,38688024552122086167093270),(1208,1589834447854518322),(1209,3449175),(1210,316949224343168704206558650393),(1211,38689426680319771282898958),(1212,139103053766856),(1213,1117010367546597430),(1214,2892119),(1215,3416445),(1216,1121530462063755417),(1217,9187573042176412975271),(1218,1139543211641364653),(1219,869297544769192109),(1220,1139516821147631770),(1221,6936818046012461826194),(1222,842270997189091467),(1223,28413151358205853660839984),(1224,999919526350078094),(1225,8191340775807120490643),(1226,102814740201606),(1227,12550627462),(1228,864771402401169472),(1229,986402131471908998),(1230,1139547611231699122),(1231,64986847187276621310918807),(1232,136352327803005),(1233,1139547611231748312),(1234,16644571265),(1235,1134992872366907451),(1236,8486340029205837258813),(1237,8929206021953145167936),(1238,9298212941231439749181),(1239,13208413754460270542886),(1240,534855084556336815274632355976),(1241,74962293218737005958398120),(1242,16644964481),(1243,1053948428227633333),(1244,1085498366644265136),(1245,72544330826975264409960590),(1246,3481969),(1247,1071985917487980717),(1248,16107872465),(1249,8523395675534191083655),(1250,128657021952147),(1251,1116994424628682904),(1252,8855364967278876262462),(1253,8929070911221921120426),(1254,423374102792110105),(1255,1418697662014439474),(1256,7707939643711617773674649356976188),(1257,623994626362167563072124059817),(1258,70730351788228314701971594),(1259,8486321992267675230262),(1260,105565532856492),(1261,5030636811788055126606656084033682),(1262,1035947773277192231),(1263,544987237864570942),(1264,1139540460714762419),(1265,4464634533977390506009),(1266,13892731023),(1267,38690090808160015501213752),(1268,1441214007528054809),(1269,14429642890),(1270,120410952917143),(1271,102816753819802),(1272,98967926169768),(1273,18740379571077933921648654),(1274,563001634830377008),(1275,1053945129088532618),(1276,136355885326525),(1277,3800263490556664102922),(1278,3947837442596651810822),(1279,1693419988129865753),(1280,11142315339769518014478),(1281,9150639008432972570679),(1282,100615448510598),(1283,12282159242),(1284,71939277558301695017074823),(1285,13651153631026661179442),(1286,316949223900415307494430392345),(1287,1135028616293875868),(1288,121508921319576),(1289,103916399558813),(1290,1116998270905163831),(1291,316932297389292601655242866714),(1292,623980117333645621125616820380),(1293,5111763965556690314089785361506460),(1294,76171218835662161023672476),(1295,1117021362931564587),(1296,999920078253867195),(1297,1089975025887764626),(1298,132505379938511),(1299,67103352950441140731068550),(1300,1612345298024710199),(1301,1085473625619234989),(1302,71939757236704607076925582),(1303,12987052815129657344025),(1304,71939757254719005586440331),(1305,121510196502728),(1306,4722789855322700070950),(1307,61484137663793644405439341881795108962),(1308,1139544862318485724),(1309,9335052420824927125704),(1310,36574249208860685067870234),(1311,1117027414004408500),(1312,1139531664957284531),(1313,1071985919098724522),(1314,139100838338653),(1315,11585073225236054728730),(1316,13355929156955451023419),(1317,1103514963975757970),(1318,1085489569880154247),(1319,1103514961828012178),(1320,13355960682153647882282),(1321,139102986403949),(1322,38689869393186286190911514),(1323,1085497268072218825),(1324,7121285484550198460570),(1325,76473708517959602951004314),(1326,186372858675272),(1327,5111736710019457214804648511569964),(1328,626471412397134196851934036124),(1329,1139544860908855483),(1330,16106659889),(1331,16107700273),(1332,14020088508102268911676),(1333,101167351906355),(1334,34759975017706604103704602),(1335,13873068506512894918712),(1336,113810661916807),(1337,103366643761291),(1338,69521425950599287017750662),(1339,1094495120404332698),(1340,13577366650333239574576),(1341,1040449725315760270),(1342,67103352950442243732897942),(1343,7084252354570109820987),(1344,999917328870465671),(1345,8191349782456284315798),(1346,8191291231262544814215),(1347,986404880519880904),(1348,74962293218737005958660296),(1349,7084401006900703273116),(1350,968389382498336903),(1351,100615380688935),(1352,1116998273120706712),(1353,1090000867967975594),(1354,9298280542513307254996),(1355,113643749955257344492765209),(1356,136903694032953),(1357,7084382990303103352984),(1358,9187577558973267247304),(1359,1914089222441615402),(1360,9335151511563212128460),(1361,8486326530505945825414),(1362,1035928531555762310),(1363,69955552220664109067963232467118645286),(1364,1094477526070509718),(1365,1094477526070542490),(1366,869297544030929050),(1367,139104060407869),(1368,139104060383445),(1369,8191327264457945694343),(1370,16175194190),(1371,131396874543153),(1372,1035911480870232088),(1373,9039899997201130422428),(1374,16913006721),(1375,977398780709625990),(1376,103916265373863),(1377,8966117539351138853014),(1378,9335110971468977643707),(1379,133605831188693),(1380,1121530462063894697),(1381,136905573990569),(1382,999917328870744214),(1383,118209782145162),(1384,999919527894032538),(1385,1094498968359362743),(1386,37783396492988639521259576),(1387,576512435524665406),(1388,38689094629935189986885658),(1389,38689574245281106435366974),(1390,562999986703908926),(1391,1071983718934585510),(1392,139104597278893),(1393,70730351792736862400528588),(1394,130304812941480),(1395,11806479192865823457309),(1396,316950433158366405036788400176),(1397,120409141239986),(1398,1139544861982597307),(1399,13356005721448725102666),(1400,9187564047074940551344),(1401,4722762847470978908182),(1402,62480206769723252257225476491820122137),(1403,1139540460647669941),(1404,1040449725517127830),(1405,1558314196654440474),(1406,8781650092566124912779),(1407,623991297499098549949783703596),(1408,38689906390261073732845630),(1409,1099011914909311159),(1410,133055739748507),(1411,76473708734137883092770989),(1412,8966176068551893532811),(1413,8892402627248079167657),(1414,12987084355170590122057),(1415,12987084355170590228505),(1416,228707009282110),(1417,8781708649256550088842),(1418,4722929484506019119133),(1419,100616656593031),(1420,316946806196318507278103183408),(1421,15200693646216236204092),(1422,4722789854223926706202),(1423,38689094494809606832078874),(1424,12215066687),(1425,193530154303580),(1426,38689094494807957900247062),(1427,316949223531367832180928749590),(1428,316949223531480426020239458329),(1429,999917878962176135),(1430,589328980125787105439929417928),(1431,5132063721132004198084110181605548),(1432,69521425955105635693084872),(1433,13577380161132188786753),(1434,76171477324290564715634866),(1435,1035929081647349928),(1436,75264487744112722557165768),(1437,136901614297260),(1438,824256049930616982),(1439,38689094629933541055152150),(1440,950360688727310483),(1441,9187550532427432263849),(1442,9187550532427431993513),(1443,1121529913046130869),(1444,130306155331784),(1445,71939646596776410226475208),(1446,138553096110173),(1447,1121530463808970968),(1448,71939277558301698171396231),(1449,1139547611231781084),(1450,75264598406563314047271062),(1451,76473745663680668939780273),(1452,1080992019110232231),(1453,940909693458982192140555878460),(1454,63143380714055553290371001503145754684),(1455,1121529911972389045),(1456,6775141880085588885621298107613254),(1457,8966153550553824026801),(1458,8670969634721743126733),(1459,9298276039463033012434),(1460,36272091640008665385730100),(1461,1121530461929537689),(1462,73148498426729117535846543),(1463,8670969634171383144587),(1464,74962293209729256948105416),(1465,71939794188743398680805580),(1466,106115221553213),(1467,1049444828667314345),(1468,1085498367919128681),(1469,132504104632497),(1470,12322934004626561294410),(1471,98416425255046),(1472,1040450275608510671),(1473,1121528814205984976),(1474,827009236169686802115452338255),(1475,626472622097820655264481108122),(1476,101167352135815),(1477,118211594363033),(1478,1121530462130938039),(1479,118207835979918),(1480,343046002966324821347025084603806607081679),(1481,626472622171621152804904214728),(1482,133605831123122),(1483,16175128798),(1484,70730683825120790760251596),(1485,589330189051624734467613622470),(1486,76171219038350535755956427),(1487,103366643826845),(1488,1842040971433844776),(1489,102814740267142),(1490,8634098644228005576842),(1491,190773858123838),(1492,119861331779735),(1493,623997044324505275569823645865),(1494,133597307232307),(1495,4206335084793312657414),(1496,128654404575375),(1497,38690090763108074564018224),(1498,4464621029226359300152),(1499,4888650045273050160963861810233400),(1500,69290938346567771454956415572857290778),(1501,134156726722611),(1502,1121524415823511724),(1503,981886983818403975),(1504,109962371080326),(1505,133603012305043),(1506,100615380738099),(1507,1139540462862344379),(1508,571995401613476592586383868042),(1509,999920078252826651),(1510,8966117537150907105427),(1511,8523395679382683443335),(1512,1121529912375025817),(1513,38690238436155800974508092),(1514,284754622187009191975177347097),(1515,4722789856972907184184),(1516,9335052420825128337562),(1517,76171182144862937690120394),(1518,1540278906819895321),(1519,1666466560019808338),(1520,626470506440742849764356899020),(1521,33853944816845430664527933),(1522,1117019163639873575),(1523,37783101318056363772248104),(1524,37783101309060161110409278),(1525,13577366650333239771215),(1526,15772401871),(1527,76473745650166570851860680),(1528,9335174027361318961352),(1529,616566986126441793166385987784),(1530,999917878961684563),(1531,136903694680181),(1532,316946806048744554688426737712),(1533,1139543212648267957),(1534,103366642786331),(1535,999919524135018579),(1536,8781713157805590683853),(1537,121510062309576),(1538,118761685926041),(1539,139103053611165),(1540,37480832969660159670714408),(1541,113652604392412726822567977),(1542,114852675792886373922201692),(1543,999917878962077779),(1544,999917878961135687),(1545,68625898512183373512969270458294329418),(1546,73148203422957272563351750),(1547,1085494518957662409),(1548,1666456664482406450),(1549,76473450479736795956920521),(1550,1085498367919333552),(1551,118211191816345),(1552,73450951463264434129682638),(1553,1139544311555875029),(1554,8191327264457341984921),(1555,1139544311555596466),(1556,12322848430735546228806),(1557,1012735900909727103666564030482),(1558,6937420966373282454330931436748870),(1559,56826809247259901320677718976149127238),(1560,116008611299462),(1561,1139514621117661341),(1562,1085496717980950733),(1563,61147003124512628533347499552801423432),(1564,1630361895557636173),(1565,198465338834984),(1566,8523395679932775022793),(1567,1445725855439093848),(1568,36573474445595293937795097),(1569,9298276039463033086162),(1570,32038674276311596202786826),(1571,8670969634721742667915),(1572,134702188298408),(1573,8191282194922742038662),(1574,1071983720075436198),(1575,9335106446426121650314),(1576,1139516821147566234),(1577,986391685037965469),(1578,3357703773920434716701),(1579,2676403882285903832351453737372691970445754518),(1580,73146911988722182323912850),(1581,8929066404872709161106),(1582,1139543212648243404),(1583,11437787504121840328726),(1584,42041764581562445830645806811278049468),(1585,15200693613227263066160),(1586,1058449279075721355),(1587,73148203431966121018425546),(1588,101167351947411),(1589,96718677800186443045756969),(1590,1121529912375042229),(1591,21270183533369012603965208392865513512),(1592,8929278091650200658107),(1593,8486321976872633163830),(1594,1058452027854921882),(1595,13577380167729594302541),(1596,8929264565456276480169),(1597,1666466566462398514),(1598,1666447872617250931),(1599,579423041886100374585972310154),(1600,4908922547125590342974219367334092),(1601,1094477526137757862),(1602,1139514622124392616),(1603,53174251825758666165099982740552925240),(1604,118207634620554),(1605,139100906021032),(1606,1040453574210543751),(1607,999917878962077831),(1608,55497418992198156086805039802011418694),(1609,4722875441310759247934),(1610,1121502422705299632),(1611,8781695141208057626792),(1612,1139544862318362829),(1613,8929061901822569136274),(1614,1089998115900416135),(1615,9187519002281500024982),(1616,136901546647641),(1617,136905572950073),(1618,138542827675707),(1619,15772475614),(1620,11585037197538614534194),(1621,136903762043084),(1622,8523395679932774801543),(1623,8191340768108727459987),(1624,71939646596776410427867342),(1625,136903761952921),(1626,16175161566),(1627,9298280542513911234761),(1628,5111783787408652625986082460590248),(1629,96718788498638895332155448),(1630,1441220604597854256),(1631,1139547610493149365),(1632,1139539913106481325),(1633,1139544860908806325),(1634,1139547609687875765),(1635,856719797112531394326944243738),(1636,6936818045460759527558),(1637,842273746773524627),(1638,1612416766616059942),(1639,9335174031209408135340),(1640,1135041812513849533),(1641,1139540462862180509),(1642,1139539913106366621),(1643,1121523865061089449),(1644,1121523315305275561),(1645,9335174030111171870889),(1646,1085495069049110694),(1647,105564995936424),(1648,623997044361407791259610415304),(1649,842273747645841542),(1650,842273747646120104),(1651,8523238036351483216022),(1652,9335174031210750632136),(1653,1067475172176052429),(1654,9335174031209609765079),(1655,1044962122311327951),(1656,12886425663),(1657,1094495120403939478),(1658,1121530462130856089),(1659,1094478076094898330),(1660,1121529911972421813),(1661,73148203431966121018384589),(1662,76473339799274552521515208),(1663,9335174029561080512725),(1664,1842071214915747880),(1665,1121528814004134022),(1666,921139219441970303187357958226),(1667,9335174016365196017848),(1668,1139544861915488429),(1669,1121530463204868153),(1670,73450582312183786861117594),(1671,9187568539678377894089),(1672,71939277558301698439864459),(1673,76473708738656327737770163),(1674,999917324843245639),(1675,139101174472872),(1676,995415378108162204),(1677,1842034374364004401),(1678,1612398074985767010),(1679,121510599155912),(1680,1071983718196101225),(1681,63140926257734053179022696360545189960),(1682,71939757236698559762514059),(1683,8966117537701804040339),(1684,1121529913046376658),(1685,1121529913046393045),(1686,1094502817254269129),(1687,8966135553199758000274),(1688,8966117537701803770003),(1689,34457669766817254566592530),(1690,8892402627796627038377),(1691,71939720325199862125109398),(1692,589330189051624738315971453129),(1693,1139531664621707437),(1694,38689795660254836148535344),(1695,71939609680763667063554182),(1696,8781695141206782566535),(1697,1089990971155439762),(1698,1040450275608486035),(1699,109417084924140156848914535),(1700,284755831186615783449415794710),(1701,9335169527061703000269),(1702,1121523315305160857),(1703,100067437764751),(1704,130306356682952),(1705,1121530463137489065),(1706,626472622208523650349258932396),(1707,316949224232488240312916361272),(1708,4722875446808317386800),(1709,12618090910408166268950),(1710,12618090910408166268998),(1711,111225898316026437949849648),(1712,1906774311216278323433512003518490),(1713,130873009199294454394388522),(1714,289703359439220281805547921426),(1715,1139547609419407541),(1716,1139547609687883957),(1717,9335174031760506552529),(1718,38689094494810157191872538),(1719,1094495120404390089),(1720,626470808081829878869823807645),(1721,1121523865061171369),(1722,9335151511563211866289),(1723,76473745663680117640462504),(1724,1135041812513890484),(1725,76171514204269013099806900),(1726,16107610289),(1727,8966189605742276329642),(1728,114852675792881974466011165),(1729,1071983720074961031),(1730,71939277598836294445219982),(1731,8781618566815152193671),(1732,1058448728715903115),(1733,83022993629238),(1734,36573289906100810423828520),(1735,11806479223652350410805),(1736,114859759342597481028894773),(1737,213309618290737),(1738,13429788193594314203180),(1739,11806492703664504217625),(1740,222105711312945),(1741,999919527894007995),(1742,1139531114798727325),(1743,8966158069548157419667),(1744,32946327979816186408239144),(1745,133605831155925),(1746,1139513521471725722),(1747,1071984270166769763),(1748,1094503917571219669),(1749,7626800102380126349793428614340686),(1750,981904030141407378),(1751,1139544860908757171),(1752,38689094629935190389702730),(1753,1094478076094881962),(1754,589330491430653589614803370122),(1755,8486466149785069477952),(1756,1121529913046163637),(1757,63145469524914422804438884659791364176),(1758,103366643761299),(1759,8892402629995650326701),(1760,9335052420824927109274),(1761,13651113095330338922551),(1762,1121523865061097589),(1763,8191327264457341853834),(1764,114912791191752),(1765,113643749973274493660758072),(1766,6899906535768877908119),(1767,599230082440861471039386992786),(1768,8966135548799832473746),(1769,130304208887976),(1770,119309898031260),(1771,1094498968963571890),(1772,1094498968963571893),(1773,6125441223305713281887692984041478),(1774,73450582456316567458594962),(1775,4612104892779514462257),(1776,8781690634857772138630),(1777,968391031765778567),(1778,1630427866859126826),(1779,73147133372170714242826386),(1780,1135009371148263485),(1781,8781690629910171271334),(1782,1040455773166624934),(1783,1040449725651321031),(1784,8523413693780991590534),(1785,73148498426729117535846534),(1786,119311173255368),(1787,423388948413816894),(1788,9335151499467107565724),(1789,139102919409821),(1790,13651113095330943262802),(1791,1094502817254269082),(1792,4908892835657731691631724427624587),(1793,963870386017198219),(1794,999899732926120074),(1795,101167352037514),(1796,1089992620221554834),(1797,16175055055),(1798,9187564047074940698790),(1799,623991300155740482876634185884),(1800,74962293218733703799570541),(1801,1121523865128444088),(1802,127007553347719),(1803,8634058074443668545626),(1804,1049465171377447046),(1805,13651113095330943262770),(1806,9335174031210079281335),(1807,102816753819818),(1808,76473487157030168680571050),(1809,995415378779332754),(1810,626472924550663524250682196175),(1811,3394597274164025352214),(1812,4722789855322297384974),(1813,1491007),(1814,9335106460720444039306),(1815,1253439),(1816,10402971706),(1817,73450914358082912417685654),(1818,64986662719836433367130265),(1819,1523775),(1820,1949911),(1821,106115288719532),(1822,113261912113215),(1823,1116978479696125980),(1824,1117012564556595289),(1825,5132051341428937266602425405735062),(1826,626472924476808980763803721880),(1827,1085494518353567920),(1828,616567590146589204267715207318),(1829,837755298839748666),(1830,1139543212648366256),(1831,601708380518645410685210747014),(1832,599230082440861446846909923463),(1833,1589834447854387250),(1834,1572927),(1835,1058473471284658342),(1836,9335151511563211866284),(1837,118210855911559),(1838,73146948904731627220058258),(1839,8191282208666905821318),(1840,1139513522210095274),(1841,131407076417707),(1842,119858981978175),(1843,12885418039),(1844,1139540462124204220),(1845,9187577558973266985127),(1846,623997044361407791257462669479),(1847,117112015798472),(1848,193521630543951),(1849,111225898316026438285582384),(1850,13577348635934797389889),(1851,1139516821147680944),(1852,1135043455740772441),(1853,1121528814205984944),(1854,74962293209714411527602344),(1855,16913219677),(1856,50583440990263),(1857,8892393620597372297385),(1858,9335174003719671251113),(1859,1139544862318485692),(1860,104576031423286146071388186),(1861,569519521387309359251695526038),(1862,1139544860908757149),(1863,9187460452737296728210),(1864,131957033476281),(1865,1630362445917470779),(1866,1094503917571219657),(1867,1058466322579603590),(1868,15503966415),(1869,16913465473),(1870,9335151509361906786461),(1871,1076488417939357864),(1872,968376736503939206),(1873,100615448576138),(1874,1121523865061171383),(1875,136353804386393),(1876,1949851),(1877,1089987120784113843),(1878,134704335896755),(1879,963883580156223566),(1880,70428415494743934782554318),(1881,1053925882802675799),(1882,1089954680358510679),(1883,3468280653921995063325),(1884,76171514199768713148104873),(1885,1044952773643403353),(1886,9298158927726081425501),(1887,1080977172481056822),(1888,8006850813222993854616),(1889,119311374590104),(1890,1441187619047702584),(1891,1080994218401956011),(1892,13208386729564038815782),(1893,67103426606783359226069127),(1894,8781708645408594673806),(1895,74960522106096258035064984),(1896,4612104892779514535976),(1897,869298094457921712),(1898,13208337187767973437495),(1899,1949915),(1900,851281496925184150),(1901,606663767453115159190724329614),(1902,73148498426727470214742183),(1903,9298194954321929101383),(1904,569519521424225365398324953222),(1905,101167351849095),(1906,75264524637588223847489704),(1907,9298276032309361516649),(1908,14631010397),(1909,9003105614086855344295),(1910,56826586140754563383757954812007759878),(1911,1121523863249158325),(1912,9187523484988258820246),(1913,9335169527061702779053),(1914,9150675058121249792105),(1915,999899732926161038),(1916,104576031423285595711594522),(1917,9298249001915302977622),(1918,13355924648408021327914),(1919,968374537145204799),(1920,74962440810696296556298390),(1921,842259452384067718),(1922,9187564022332975931565),(1923,846779546229465235),(1924,69520023853916902279790726),(1925,9335137998014611202235),(1926,968375087236792473),(1927,76171477315281164759933111),(1928,106394622413779844234698839),(1929,15973703895),(1930,76473708765689468830515373),(1931,1062978719843999914),(1932,1135041812513841332),(1933,1666464910819344434),(1934,9298249016208954138736),(1935,7626800101776549144912080545464376),(1936,986403781008244890),(1937,1099011914909573335),(1938,8966117539351138852999),(1939,8191345281055143190685),(1940,6789226075724801294471),(1941,6899906535768945041562),(1942,1094478076094898346),(1943,896317493198766215),(1944,1094477526137757831),(1945,6899911046515666509959),(1946,34155253799430815851380785),(1947,7121285486749356015784),(1948,9335169527061367193780),(1949,76473708765672976156090523),(1950,1139547609755197624),(1951,136903225057464),(1952,9298262511619103187123),(1953,828762946549178506),(1954,76169411027718040785748122),(1955,626472622208523650349258932401),(1956,968375087236792467),(1957,37783396492988639789695036),(1958,40378910957826702094111176657683841050),(1959,623997044361371742119478616244),(1960,76171514204273959291510953),(1961,15973671119),(1962,9298280542513306992820),(1963,76171514204268461733347497),(1964,93695994050526330485137430),(1965,9334894775044209442970),(1966,1094495120404078731),(1967,8523368657784717525126),(1968,616567892008974100318041473176),(1969,9003105611335123484819),(1970,1826902),(1971,1035941176207327271),(1972,1909594969065898043),(1973,1139547611231748280),(1974,1139544311555645621),(1975,15436529703),(1976,75264524673637914204618920),(1977,15703957547),(1978,8966176069101918019757),(1979,11806492730053186011196),(1980,9298239962829606625341),(1981,93694038682141518159069203),(1982,1121502422369714342),(1983,1121523315305357481),(1984,8965986917367544127627),(1985,1099011913835569335),(1986,34154552760096273249542166),(1987,1076485117055426698),(1988,222659493994568),(1989,11806461178467314008089),(1990,828762947891437703),(1991,1040432681274515591),(1992,224308761436232),(1993,6863017558368784269427),(1994,36271648864101102483046444),(1995,1612345848116297783),(1996,2535600816102142037683230346780724),(1997,6899911046515666518182),(1998,1914089222441812010),(1999,626472622208528154500923924666),(2000,5132051341127333068558416144195767),(2001,1121530463808970936),(2002,37783101309056862575353898),(2003,1121529912375124149),(2004,9335137998015349260457),(2005,34155253821948813988233265),(2006,227057741840443),(2007,6604510890821396422682),(2008,12765570287405265018909),(2009,74961444299155063119208510),(2010,38689795606203392739229752),(2011,1139547611231649980),(2012,136351656190009),(2013,4722789871267766296605),(2014,891425031574052344718489354278),(2015,8892402621749917253808),(2016,111225898334040836727963696),(2017,106390195037557475152355401),(2018,8043708243427744768027),(2019,9335174031210683621558),(2020,950361788171845811),(2021,1139544311153205436),(2022,1139543212648169648),(2023,1089998668676251814),(2024,139104060121269),(2025,13651108587333000773682),(2026,96723215973956399202287676),(2027,9335137999664952344752),(2028,61147003124512628533347499553137000528),(2029,995365892702011454),(2030,9335174031207529119901),(2031,626472924366146514227314466984),(2032,1139544311555612853),(2033,13429788193594314154028),(2034,1121523314298642585),(2035,316947410622438425180424880170),(2036,7261399777570449922909246547361830),(2037,103916131229862),(2038,563012082137047099),(2039,122607896027314),(2040,9150404801458388541468),(2041,13651113095329869389874),(2042,1071984270166507591),(2043,4237315833063735541206336191818178218428915761),(2044,138553095553086),(2045,224306613780509),(2046,75264229273503114548084790),(2047,72846267003352858939023528),(2048,936862535503691847),(2049,1004408832393666729),(2050,3283912300072813297704),(2051,13208332681419566997559),(2052,9187573052623585460403),(2053,122606016217116),(2054,1121528813870096557),(2055,85770296107069),(2056,2064513),(2057,16643727447),(2058,15089999668772650590265),(2059,16912711773),(2060,106394770402078995073712215),(2061,16107814993),(2062,10470006877),(2063,102816485367922),(2064,6973666467371308032062),(2065,121508585685149),(2066,9298262516566905512115),(2067,9187577548526832779416),(2068,41875590804626043737734984586106691606),(2069,38690238436155800907399228),(2070,83568722632727),(2071,10201276503),(2072,105563317329944),(2073,508958439301955644),(2074,1139547609419391129),(2075,76473745663672971553325268),(2076,56831352556529929865878990329846833225),(2077,1572993),(2078,9335137985368885264541),(2079,71939646596776408078753959),(2080,136343804387383),(2081,139104126632042),(2082,2596433187819015579085188584947767),(2083,8855364967278876229694),(2084,6491118844266153752437047683317774),(2085,109417121795039927789543483),(2086,1121528813870317752),(2087,4722789871267564994586),(2088,76471679376112044857458838),(2089,5111783787408320548563958669697191),(2090,792357796324418884869007327288),(2091,138542827675677),(2092,8707655931444491026493),(2093,9187564034979037544632),(2094,623997044361412294857694077111),(2095,76171514118679177689751721),(2096,1035941177416278155),(2097,421970740470230873575832562115997887414300),(2098,9335174031210683146397),(2099,4464621024277013446711),(2100,38689869402176441069002778),(2101,14966014030),(2102,8523238035800653521034),(2103,109417121718520516639801386),(2104,13872496536164938293303),(2105,1094478076094881946),(2106,1139543212648005808),(2107,8929246551057766998185),(2108,9150512902143969075257),(2109,1121530463137374361),(2110,1139540462795194525),(2111,4722789869068676046910),(2112,9335174000970690699378),(2113,1135035763588415581),(2114,1139547610493157490),(2115,9003105606937009922230),(2116,9187573055923462537397),(2117,1824007880823758854),(2118,9187564043223831052456),(2119,5132066197314498862329139012493464),(2120,864776896603971648),(2121,76473265935729366899589276),(2122,128105185681579),(2123,13208386729564038815799),(2124,4722875441310490812478),(2125,76473708765689468830515368),(2126,38690090862203210962550840),(2127,7626800101776696917023053826572344),(2128,9335156016812576481457),(2129,103366643761309),(2130,2031745),(2131,9335151511563211907253),(2132,1094498966950027442),(2133,5755960680475469217854),(2134,9297861645066536943678),(2135,16913399937),(2136,1080992565912535083),(2137,1116994972370542650),(2138,1966209),(2139,5030631864864080928438935612940438),(2140,8560118009301033877543),(2141,106394327265887861101682712),(2142,13355960682703672369211),(2143,896338107433145284539848286236),(2144,9335101946125633388713),(2145,1139543209829400749),(2146,76473745668169972097417368),(2147,626472924033906962516938227881),(2148,8855473044873370263623),(2149,1117005967486820430),(2150,1135020366264770638),(2151,1135039057962598493),(2152,12987624804170586636380),(2153,4746623651983399795855580090941575),(2154,1135024764043100249),(2155,1117012018358452376),(2156,76171513983567890065268905),(2157,871584749913088801013112750172),(2158,1035911484024758359),(2159,9298240005716868702286),(2160,131407344853159),(2161,58337570707452373815853210),(2162,4908882930625964778946045627850778),(2163,623995230861970862932915314838),(2164,38689574254272361227747366),(2165,72846267133972643040116870),(2166,5111781311528573523746344162279480),(2167,871585957584304625453523255384),(2168,1135035761441079339),(2169,113648325319814056639250520),(2170,5111781311528574055189792292536382),(2171,596745436543167744371519226010),(2172,8523395679932774998166),(2173,42041866005990771028660504276531085462),(2174,76473745663672971553079447),(2175,9335115471768325095592),(2176,74961592138866218084008086),(2177,76473745663680668939780263),(2178,41210814502890918383829890497495892103),(2179,316949224232528776009641082936),(2180,2765610947133043381507417514841441401767657622),(2181,76473487305655004100452498),(2182,76473708765686170631176365),(2183,5132066197011935298478160670556343),(2184,981886983817895994),(2185,76473708765686170631176360),(2186,5111781311830436386093232746324141),(2187,119310837670039),(2188,616567590331056632908437971113),(2189,8633913994441642459196),(2190,131957301584040),(2191,14362288217),(2192,9187582062570411319477),(2193,5111783787408652625982233968566452),(2194,12618536768420543348758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2002893c029029d 0x44a647687892032 0x1bdc18b85c70ad5 0x191432382650e4e) (w 0x31dc3eb88e913ce 0x99647687bb0ad2 0x191659b8edd0eb1 0x1c9e3fd84c3100d)) (q (w 0x14a451b48e9855a 0x329c4db8f36946f 0x3b76641814703fa 0x1e2487790cf15ad) (w 0x17043f24f3791da 0x26dc2aa84c0a1df 0x329c0fe8c830d76 0x132c5078f20a257))) (q (q (w 0xa7e1c585bd053e 0xc741c28bdb18cd 0xbfc0a88b96941f 0x6a620f81a897b7) (w 0x74464a82ad2235 0x48c70781f7026a 0x2f6c17f8151196a 0x3b8c07e8e04a237)) (q (w 0x92420f814f0006 0x38165e180bf1d16 0x48c88d8e0b2252 0x446e17f815117b6) (w 0x446a50dc12f1435 0x383c0fb8a1b1c6e 0xf8250dcbdb0246 0x54465a511b92ca)))) (q (q (q (w 0x38dc856512d85fe 0x191410f8b8d08f6 0x44be0918e0f143a 0x44c673c84e71c7d) (w 0x23b43c490ad21a2 0x18fc4b886b4a267 0x2194433852909ce 0x21a4430885f105a)) (q (w 0x44bc89982fb102a 0x286c0918e0f03ba 0x1c6a4b8cbdb225a 0x1c6e0bd8d6314f2) (w 0xc4c1568a691011 0x406c80e871b0382 0x25fc403880f0ff6 0x1e543c7878b137a))) (q (q (w 0x224a38dd01b0a46 0x181c50dc8230906 0x1a6415683130382 0x1e3c3c589bd12fe) (w 0x3ab408a8ebd0a42 0x159c2a782450492 0xbfc0a890d51d76 0x6a416f501d8c7a)) (q (w 0x1c6c23d8685203a 0x329c35d8e992036 0xbfc0a891190246 0x29a444f41a992e2) (w 0x3ace759889085bf 0x407617f81511d31 0x3a9c05f89330491 0x407438d911988f6))))) (q (q (q (q (w 0x54465389710352 0x3cda0d4c12305fe 0x25c417f815117da 0xef4702471b8246) (w 0x120c85d43bd817e 0x435447688010f12 0x2054241885a9e6f 0x1c6c79b8eaea03b)) (q (w 0x48c5f683bd12e2 0x38dc17f81510352 0x1c6e71b9132877b 0x1aea1dec123077a) (w 0xbfc0a88f378bee 0x1fdc15c8bd2a177 0x120c4194bd38a32 0x1b84273912d9022))) (q (q (w 0x4074342863d17a6 0x2f4e856847b21aa 0x3ab45468a19029d 0x2f4c05f82491cd6) (w 0x383c0fb89712176 0xef61de81a90246 0x39047d889530f2d 0x38fc23983f9083e)) (q (w 0x203c3fd90ab08f6 0x5441de9129017e 0x48c70781dd05fe 0x329a0d4ce370352) (w 0xc4a1dec2ff02a2 0x448c7078d7d0436 0x254c46b90f492a7 0x48c0d48971077a)))) (q (q (q (w 0x3d3c8908682877b 0x1fd4241880091af 0x154422183991433 0x44843ac86650a9e) (w 0x235c856847b0d0a 0xef429b82ff02a2 0x6a44b881231c6e 0xe6488c90ac8733)) (q (w 0x48c71b82ff02a2 0x23343d68d468733 0xe644a990f50d6e 0x6a40918e37077a) (w 0x52470341a992e2 0x18fc47e43998012 0x6a609281a8877b 0x153e3c48e3711d9))) (q (q (w 0x292441846658a3e 0x33ca4a9c8351072 0x9cc38d497181ea 0x6a60d482710246) (w 0x3c9488086b11b45 0x239441b4271883e 0x1ac6408883b107e 0x3cfc38dc5e70c35)) (q (w 0x16244c184a30632 0x3b947828f7d16c6 0x2e5405f80ad04e6 0x26dc1c490e70982) (w 0x7f435d8b97196a 0x2f4e5cb905c91cb 0x200c40587731001 0x29be2b38a6e9a8f)))))) (q (q (q (q (q (w 0x2012707c067023d 0x159c6d58f05864e 0x3394120803302e2 0x1f14155831b061e) (w 0x1324568805509fa 0x117476f83f9099e 0x1e243b780bb1c4e 0x405c28f878d11b2)) (q (w 0x48c04a81150352 0x49475382ff02a2 0xf140e98b749b57 0x1e2c4bf8dab026a) (w 0x26dc00490170a3e 0x48c7058cb52266 0x4945e98ea717b6 0x239405a80bb1456))) (q (q (w 0x2dd617f81510352 0x221c40c804310fd 0x117438f83271106 0x253c3b788011c4e) (w 0x36ae28f87890f8e 0xd1a106c3ad0419 0x2fc77f434789fe 0x293628b8a4c89ff)) (q (w 0x35fa585c5ed1615 0xbec14a4d7f8be2 0xa5e17d8296852b 0xa4a14cc2fb0531) (w 0xbec3cb429385f6 0x247617d891c8f2f 0x1e62516c50f1459 0x14047d847998a12)))) (q (q (q (w 0x3bce02d8ef29dff 0x3bc2792c1332219 0x17c446f4ef184da 0x3c1e0418f0691bf) (w 0x34327a7c1311ead 0x1b3448a4d0d83ea 0x31de35f8c76922b 0x39ca586c5051619)) (q (w 0x4cc52d46c58d8a 0x39ce3638fc294b7 0x24227a8c05b1ea1 0x88476c49098a26) (w 0x3c560998f149db3 0x3d8a6b0c2fb1ac1 0xbf44bb4f578402 0x3d8e17e906692ef))) (q (q (w 0x2c7a7bec277218d 0x1b1c4734b1f85f6 0x3e1617e8f8491cf 0x2eca5eac50317a9) (w 0x1b0481542f585ea 0x3ec63678fb49767 0x1dca6b6c2fb1ad9 0x142c82247738a02)) (q (w 0x27ce17e89f28a17 0x42da6b8c2db1ae1 0xbec7184fb58a26 0x3f0e3608ad69c63) (w 0x40625d5c05b1755 0x1b1c6dd45038a06 0x3bb62838eec9b77 0x10a2b9c5130ae5))))) (q (q (q (q (w 0x17cc516404385f6 0x3d6617d8f58945b 0x2c3248ac2f71229 0x14147394b0d8d8e) (w 0x39ce2848e888a0b 0x3dc2654c2fb1951 0x1b2c6ac4e898bda 0x2cce3668b329ab3)) (q (w 0x35227b8c1311ef9 0x1b2417a45078a0e 0x2ba635f8ae885eb 0x13ea280c5011765) (w 0xbdc7d844fb8d9a 0x142e17e850a9767 0x283a4a5c2fd1295 0x142425b4a0f986a))) (q (q (w 0x14263618ff6896f 0x382c8998b4d1b55 0xa2c1158cb516ea 0x2f4c753812317b6) (w 0xbfc0a881a911ca 0xa925bac095024a 0x4545ba830d047a 0x28ac87b4b758352)) (q (w 0x36ae34d880e9a93 0x20347bec3110ce1 0x8409a81710ace 0xb2c14f806b002e) (w 0x28ac0258d49061e 0x2f6c29a85eb141e 0x405c28f878d11b2 0x48c07b8b75023e)))) (q (q (q (w 0x6a44728bd31d4e 0x5e09282ff02a2 0x3802025d0170a3d 0x7ec7a1829f809e) (w 0x47c00b8bb10556 0xbfc0a888e501ee 0x5e0d48a2b16ea 0x221a507c5bf1b55)) (q (w 0x18fc1f188a10f26 0x203c2b3861b0d32 0x20346d58f7d0b7e 0x1e3446c87890eba) (w 0x147c3c5897f078a 0xaac0fd89e5169a 0xab41878cb51762 0x2dd45ed811f1a92))) (q (q (w 0x3a9c09180171456 0x5440d488e517a6 0x20023c9c12505fe 0x20344058803147a) (w 0x33c5a68ad7147b 0x2f4c7538123002e 0x5443c9812511ca 0x39ba00bc1a905fe)) (q (w 0xc4433a47938636 0x12c3c688d9101a 0x23945e98ea70246 0x49417f81510352) (w 0x186a00bc017049a 0x13f45bac3b90766 0x186a6a4c4130996 0x276c21585e70f26))))))) (q (q (q (q (q (q (w 0x3a84004804f1a92 0x5140e981651c62 0x28ac1248fff1d16 0x44cc27f81b703f6) (w 0x48c5e98bdb1c16 0x32d447280bf024a 0x6a417f8151002e 0x1541ec85f6802f)) (q (w 0xd7479f80091612 0x3b7473586510946 0xaac6418f311306 0x1aec0fe82a5059a) (w 0x44ac73184c089ff 0xaac16586bb09fe 0x2f0c08d8115054a 0x13fe0fe8125048e))) (q (q (w 0x3dd4152811521cd 0x13fc71d830d0d76 0x414c7cd44ff83fa 0x380400445e79e9e) (w 0x351a4c1ce9711cb 0x2d7486a4bd3969a 0x1e2c4bf8bd308f6 0x406c4c18b4d0a42)) (q (w 0x266c4724bdb8be6 0x351e534880691cb 0x25fc6a390291125 0x351e407879b0f16) (w 0x202c4008ff31005 0x18f434c87e10f8e 0x351c23d90d5153a 0x2f6c2fb88e5169a)))) (q (q (q (w 0x25405d80b503ba 0x32541248245055a 0x32e486c81650b16 0x1aec46b88c70bce) (w 0x5c27f81250246 0x179e17f81510352 0x203c4048687100d 0xab44e883c7036a)) (q (w 0x38041b78055054e 0x44a480d90170012 0x5440d4801709fe 0x25fc3c4875d05fe) (w 0x179c753804b0f16 0x2d405d8123024a 0x3a6404a8bd3036b 0x179c65381251d4e))) (q (q (w 0xbfc0a881a909fe 0x231c67380170246 0x260c5e946878352 0x13fc04a80bb016a) (w 0x48c0928ea7002e 0x179c0d482ff02a2 0x2a4c1568a0e91af 0x6140278313169a)) (q (w 0x3b8c035815f1306 0x47c12481fb19ca 0x1e2c4bf88d7048e 0x13fc0918bed0096) (w 0x179c75382ff02a2 0x6a463a8017024a 0x1e3446c90f28097 0x6d24c1c79b11af))))) (q (q (q (q (w 0x1a1c025898311ca 0x13fc2f381251d4e 0x6a400b82ff02a2 0x25920dac0b50176) (w 0x91c77185f703f6 0xc7463f45e78d76 0x23964ea84290882 0x12c0da85e7023d)) (q (w 0xbfc0a881a9002e 0x235c28f404b8d0e 0x91c12481f11d4e 0xbfc0a884ff024a) (w 0x6a407b8b4d022a 0xe6402580170246 0x6a402580ef01e6 0x17dc53785608097))) (q (q (w 0x1e34034802311b2 0x6d629b879b0012 0x1584214831b0b21 0x1a401185f713aa) (w 0x47c02681b50012 0xa9c0fd823b047a 0xc34137824d054a 0x14dc13981251d4e)) (q (w 0x1aec0d4801709fe 0x6d602582ff02a2 0x201a2c8cea711ad 0x164474c90e51ce6) (w 0x1e6c3c4822d129e 0x42b406780f7169a 0x49409181b51d4e 0x5440d4801709fe)))) (q (q (q (w 0x6d6025827305fe 0x406c406831111cd 0x3a9c12681b517da 0x13fc0258273024a) (w 0xbfc0a881a9002e 0x4d40a385e68097 0x1340fa8249155a 0x91c0fd8ee30012)) (q (w 0x3a820dac927017e 0x2fc08b80f71ca2 0xee426589da845b 0x6d463a8a930bd2) (w 0x24026804f024a 0x7ec11689271dc6 0x6d605f8249048e 0x7d40da90531cd9))) (q (q (w 0x6d605f82470492 0x315c00480690bed 0xa945d8804d03f6 0x249c05f82a70d76) (w 0x6dc139913289ff 0x5440918125036a 0x12c00b81a905fe 0x1c5c0118dce802f)) (q (w 0x445483682a4836b 0x38ec13982cd1f02 0x5c0fe8aa9048e 0x5e0d4804b017e) (w 0x2cbc79c85a70d75 0x3144152819b03ea 0x5c16882ff02a2 0x3ce40d38b2e8097)))))) (q (q (q (q (q (w 0x2b5a0d4c2d1136e 0x2c1c82845919dd2 0x39dc02581150352 0x133c849404b802e) (w 0x381c0c280551d8e 0x292c32c84a30632 0x57c0b586830d12 0xa94463813503f6)) (q (w 0x49409182d118a2 0x17da0d4c05b1cee 0x241cc8a93150a 0x3cf427b83ad0766) (w 0x9240d3819b0d56 0x3dc07980ef20a2 0x1aec6be81a9022a 0x54473b804b00b6))) (q (q (w 0x48c00b82d105fe 0x1fdc26c8a3c8097 0xa9c06785911006 0x3ce47538dd30f8a) (w 0x12c137826904e6 0x5c1688123024a 0x6a66be8f468097 0x179e353821f166d)) (q (w 0x1a1e41e90bf1071 0x226c45090bd1139 0x1eac343c68709b2 0x199488882fb1622) (w 0x2e5c09a85e70b7e 0x134433245e78352 0x3c2246bc6ab0f37 0x32042148a4d016a)))) (q (q (q (w 0x199426884c91482 0x4d446b85db063e 0x2e5c0e985e717b2 0xbfc0a881a92186) (w 0xc4c0928ea70246 0x1aa22f3c04b002e 0x2b5c5ec84d10cc6 0x235e3fd82fb0b22)) (q (w 0xc4c2f38f9f1afa 0x12c00b82ff02a2 0x179e0928ea70246 0x1db2473ce370b21) (w 0x23dc80d895f0bca 0x134426487fb05f6 0x10a3b6c8e70cca 0x1e243b7894f0f8e))) (q (q (w 0x205442e91110d6a 0x216c42f886510ce 0x10e75382fb10c2 0xf8c34785bf0d0d) (w 0x2c4447b91110f56 0x3a9c115804315ae 0x223a021c5371616 0x25422d8891146e)) (q (w 0x1fcc40581451be6 0xfe429b8b0b0eb2 0x25cc3e587ab0992 0x2b5c3f68b1109a2) (w 0xc3c02187fb05f6 0x179c16e82e10eda 0x12c09181251d4e 0x4d417f8151002e))))) (q (q (q (q (w 0x5c2f382e105ba 0x1a1e17d8ad68bcf 0x1344265838b208d 0x1fec17d85910d0e) (w 0x5c17f81511f3e 0x190632089588d1f 0x179c134830d11ad 0x5c17f81510d1e)) (q (w 0x49475381230096 0x81c79480088bcf 0x239c35ac0f501e2 0x3a6459b476d8262) (w 0x3c4268901b2216 0x38dc2c88ad711ee 0x5c17f81510eda 0x49475381230096))) (q (q (w 0x22fa3b6c5e7022a 0x427484f8e930a52 0x1fec402863d0b7e 0x3a6435486ab1002) (w 0x134446c87ab2036 0x2b5c3f68b1111ee 0x5c17f81511c6e 0x9340928ea70096)) (q (w 0x9a4889876d061a 0x1db600b876d04de 0x4c40e986b50085 0x179c08a81250246) (w 0x12c00b876d1f3e 0x2902021c2ff02a2 0x3a9c09a82470f36 0x12c2f38115024a)))) (q (q (q (w 0x10c00b876d2186 0x9a4186909a8087 0x5c3b6804304de 0x90e09b82428087) (w 0x132c26487f31335 0x1fec17d859112d2 0x325435086bb0bee 0x443c0af814508f6)) (q (w 0x4c463c87591cd6 0x164602d82730246 0xbec47b8e992035 0x191402d85e78ff6) (w 0xbfc0a8804b0b22 0x1ad600b804304e6 0x407417d90e91d65 0xb8418981c10d6a))) (q (q (w 0x9cc3ac8137026a 0x12c0218591024a 0x164617f8151002e 0x1ad616e8d7d1da5) (w 0x11ec2a7c54f0a45 0x329c5f6910f2036 0xbfc0a886b50b22 0x10c02d82730096)) (q (w 0x16bc8704043802e 0x3dc077824b1a5e 0x7f479682a5022a 0x15c004404b85a2) (w 0xeec08d81150176 0x57c2f28249075e 0x4bc5e183130d56 0x45405d870a8237)))))))) (q (q (q (q (q (q (q (w 0x1c9c0ee82471a5e 0x1994268811b055a 0x14cc09781891786 0x12c0928ea70bee) (w 0x10c17f81510d76 0x406c2a7411b802e 0x12c2f3811a8a9f 0x5c17f81510d76)) (q (w 0x46e02181251d4e 0x4d41568d3b0625 0x77433284d10e4e 0x54435d804b166e) (w 0x3a9c00b804305fe 0x12c2f3811b024a 0x10c17f81510d76 0x46e0928ea7002e))) (q (q (w 0x1aa431e86751019 0x19943f684d111b2 0xc3475387fb05f6 0x1aec025811b049a) (w 0x5c02182ff02a2 0xc9c617411b824a 0x200440287ff20fe 0x1ddc56b88f70746)) (q (w 0x1fdc26c84e11232 0x1fec17d861d15ae 0x12c0918b971c16 0x10c17f81510d76) (w 0x13860928ea7002e 0x5c27086b50235 0x2fb465a854e8237 0x12c0928ea70236)))) (q (q (q (w 0x10c17f81510d76 0x168c299404b802e 0x409c7228b530237 0x9cc847864f129a) (w 0x10c35d81250096 0x10e17f8151002e 0xee427f8b051505 0x3ce429b86a90626)) (q (w 0x1ad405f8f010352 0x44142fb404b85a2 0x3dc07780090292 0x3cb415280511c5a) (w 0x1aec02581fd1552 0x12e09280bf05a2 0xab41868a6b0e4d 0x3c0433284d10d52))) (q (q (w 0x10c02586b5017e 0x6a617f8151002e 0x21c0458af91cbd 0x436a270c207000e) (w 0x390426c8eff12a2 0x1384499824a89ff 0x11dc2398901193a 0x1ad405f81a908f6)) (q (w 0x54400b80430096 0x3ba428f41a985fe 0x33c14a8731128a 0x44140048067023e) (w 0x37e4156830d0492 0x108c88481dd0c5e 0x17dc6119101083e 0x48c05f85330ff6))))) (q (q (q (q (w 0x6a435d804b024a 0x5c02182ff02a2 0x18bc0a38a6089c3 0x107c35a82470492) (w 0x153e35d90fb082a 0xc644a984f714a5 0x24cc40184a91dfe 0xc346fc87370496)) (q (w 0x1e244a787a90a9e 0x105480d87fb0a46 0x43ec74c83f9083e 0x49409180bf09c2) (w 0x5440d486bb0096 0x138600b804305fe 0x13644a7878921a1 0xfe420f8e411dfe))) (q (q (w 0x11ec71f90b308e6 0x54402581a909c2 0x10c05f801705fe 0x4142025c1250246) (w 0x138658381a98fd6 0x1a3c1378c690fb5 0x1ad42708123026a 0x10c0258f25017e)) (q (w 0x329c2708903002e 0x1ad402582ff02a2 0x153e00b8043017e 0x20ec41f84a7106d) (w 0xfe420f88031dfe 0x253c17d861d1d16 0x164680d85230f12 0x9c620f827114e9)))) (q (q (q (w 0x179e3e08ecb14e9 0x253c3588eff1005 0x148c2c88789049a 0x42ca2c8d01b0ff6) (w 0xfe42c88e3f09fe 0x13842a782710bce 0x12c5f68ca70d76 0x1a3417f81510d6a)) (q (w 0x48c02180bf002e 0x390c78a404b824a 0xb444db81a9025e 0x3aac74541a9996a) (w 0x2782138c7eb048e 0xb7476982470c16 0x382c779827104d2 0x20e2138c1a90d76))) (q (q (w 0x130c58e84e181ae 0x37e415687fb1006 0x308c12381dd0c5e 0x390a27fc41f0a66) (w 0x308c88084ff04de 0x494091853304e2 0x2fc02581a9196a 0xbfc0a880170086)) (q (w 0xbfc0a8804b172e 0x7ec11688c68097 0x2fc124824720a2 0x11e41ea86ba8353) (w 0x21c04589271cbe 0x6a41038005000e 0x1ad405f8273048e 0x423c88141a980b6)))))) (q (q (q (q (q (w 0x16c12481a90d76 0x544092804b04e6 0x10c05f801705fe 0x12e003829e8087) (w 0x6a63bf87c90b29 0x141a138c5670c35 0x35c42043d58a52 0x279c56a8ee689ff)) (q (w 0x356c193889a8a0f 0x35c44d454f88ba 0x48c1774591906e 0x1656240885a85df) (w 0x43b44f385071de9 0x179e24088988a0f 0x91a332c4a7115d 0x4ec4ac468f817e))) (q (q (w 0xa545dd82c48d63 0x2cc2385c72b129e 0x5942b94727882a 0x17d46778ded1f6a) (w 0x1db620f84c68ae7 0x2fd23cdcc3d063d 0x14a440347c788f6 0x1fae0bd8b1e8fb7)) (q (w 0x216e45d84811125 0x228a46bc59510cd 0x2a3c2a348e789b2 0x11dc1fc83210c52) (w 0x2544739454788e6 0x240e06b84d91ce2 0x151a499c1fb1e91 0x7fc7a4494d8a52)))) (q (q (q (w 0x20942b48dca92b3 0x233473c88d30fae 0x260e28388ed091e 0x2e431b84472201) (w 0x26de2118d2703fe 0x2ed24c9c0b91325 0x3a9c87a49db84c6 0x58e0b1814e93c3)) (q (w 0x283e43d83bd10ed 0x27860218e5513c1 0x205a51ec0431ca9 0x290641188291fda) (w 0x283e4388a0f10e9 0x20a440f83bd1049 0x141c50782631046 0x1302283ccf1077b))) (q (q (w 0x7f458485331a1a 0x7f45518aa8941f 0x240798a0e949b 0x2b4c4958aaa94a7) (w 0x294c00387f30102 0x24ae4f086bb149a 0x1ff24f0c04319e1 0x203c53387fb13ea)) (q (w 0x21747f6886e94a7 0x17da332c6650f0e 0x294a530c391071a 0x15c2495c92b0086) (w 0x277c1d184df0c8e 0x37dc47789e70386 0x218c411826313ea 0x294e43a88bd1152))))) (q (q (q (q (w 0x218c41182b51f15 0x4002535c875117a 0x2e45524a6f87c6 0x83c7cc4a8f83f6) (w 0x18fc81989830faa 0x234c4678825102e 0x123c243848b1cf2 0xef651e8043077a)) (q (w 0xef40fe80bf1549 0x290485943bd9256 0x141e0218507091e 0x26dc264890d098d) (w 0x2b5c33284d1083e 0x278430e804314a6 0x141e1de892b0a0e 0x1d444fa8d8f1a35))) (q (q (w 0x23b44de873918ee 0x234c46788171ed2 0x121c24590b31cf2 0xef44f08507091e) (w 0x28f487a43bd8086 0x2e846cc88d08a0f 0x199656b8f911f12 0x2cc2398c7d1549)) (q (w 0x21dc436863f0fab 0x368430148cf90f6 0x83c1f5866f04c2 0x24368198921122a) (w 0x120423d88cf0396 0x1eec39c848b090e 0x24ae58887c911da 0x233e240847b119d)))) (q (q (q (w 0x216a495c0431255 0x24ac78e88b90faa 0x28f41de8b110f92 0x2532283c50708f6) (w 0x2b452647d58166 0x1992495c3bd0a0e 0x1ce4486494d8ade 0x122c24388ed0f76)) (q (w 0xad4432490d8396 0x260e336863f060a 0x21cc0b985271e2d 0x16fc2e081b90a86) (w 0x1e84497813b0392 0x99443589bd12c6 0x215c2b486011ed2 0x1c4a132c87110f6))) (q (q (w 0x23f4362860707da 0x203c47687bb0ad2 0x72c402910704c2 0x8ac02180c504ca) (w 0x20241de892b1c6e 0x50406c86d084cb 0x31dc4d784b50daa 0x24644de87a10f0a)) (q (w 0x15a47b4803909ae 0x21ec42b800910de 0x122c243890d10e2 0x11dc19083f91a4e) (w 0x33c40598473083e 0x99423d84811002 0x10c1de892b0a0e 0x65c1d086b08c03))))))) (q (q (q (q (q (q (w 0x191c34d85450ea6 0x1f843cf866b0cda 0x23b43f685010e72 0x22a4245848715ba) (w 0x227c26b8863056a 0x33c43008875117a 0x11dc1fc841f0642 0x120440080b308e6)) (q (w 0x24ac283826508f6 0x332a132c043077a 0x1a8426543bd9546 0x14cc02a8b031a5e) (w 0x141e58482a50556 0x180615382d91eb5 0x1dca350c0430ff9 0x7f428346b189b2))) (q (q (w 0x126408880cc8a0f 0x18040c08f5a8223 0x141e00385068c03 0x1ab673a85bf0d59) (w 0x47c0268da50251 0x18f426886ac921b 0x23b447e8ad70f76 0xbc4d846ad855a)) (q (w 0xbe300897904ea 0x2cfa356c6ad2065 0x133c26583f909a2 0x1e543a1891491fb) (w 0x98412e8da09257 0x248448a8e7507d6 0x23b481987390f76 0x1ab4243848b0396)))) (q (q (q (w 0x28f402187fd100a 0x17cc589426584ca 0x11cc40046ad8716 0x2022490c47b0902) (w 0x105431b426584ca 0x26be05c8cca925f 0x13224d8d09110dd 0xb6c66449e189de)) (q (w 0x21bc77c886a9483 0xac42b84a5390e6 0x98c7c58d9713ce 0x20322b8c8ed0e72) (w 0x82479a426584ca 0x413c58e83ed0862 0x3eec77f830515ae 0xacc26c8eb701ae))) (q (q (w 0x24643c288ed0e72 0x135c2fe420985f6 0x23b43f089f5056a 0x1f1c25a443185f6) (w 0x17f648c878515ae 0x4a23e3c507141d 0x2be608f8aa3815a 0x2c1617b911f15ad)) (q (w 0x35742f780671235 0x1fc43bb83e31062 0xbdc240891913be 0x136441b8833107a) (w 0x246e3e38b051006 0x11c582c44f0225 0xa9c152821f0cc6 0x242c26882db0d52))))) (q (q (q (q (w 0xbdc476878915ae 0x1ff448d81211d4e 0x11e13280430f8e 0x200a331c327110d) (w 0x10fc7704047808e 0x1f043e3c42b0636 0x249c05f8067149a 0x1c62023c047000e)) (q (w 0x1f94312840b074a 0x179c77d82bd0352 0x1fb43e58b11078a 0x6a644a88ed0fc2) (w 0x205a1e2c0551a21 0xef2467c48f119e 0x2405a83bd83f6 0x246e54780089217))) (q (q (w 0x2c1e43d88cf0f0d 0x18a41a786430e31 0x101422c806d1602 0x230445780090a52) (w 0x134c26a90831132 0x1ddc56b89df0f0e 0x1c663f687cb1232 0x135c29481a90dc1)) (q (w 0x179c44788951122 0x1c6424084870916 0x1f2c021822b160e 0x10147e941a98fda) (w 0x11e023890a8e33 0x21ea485c4d9106d 0xc12583c87715aa 0x230457f83090326)))) (q (q (q (w 0x279c477873909aa 0x2c1c4768ad70f0e 0x19c4130894c95ff 0x236431f8ad51b1e) (w 0x253647687390fda 0x22aa583c5ef07c1 0x2546ad845d0cc6 0x2062331c5ef1be6)) (q (w 0x2092584c8310242 0x12bc6b64b138242 0x3a4c2d08c090332 0x22bc12e82610a52) (w 0x230457f908310f6 0x2c443d5886921e2 0x2bfe56b84d50f0e 0x1c597c0bf1be5))) (q (q (w 0xcb41a783fa967f 0x356c455845d08b6 0x2540038df2865b 0x277c3bb84d5065a) (w 0x120401c891915ae 0x1f1c53a432d9002 0x38dc59f832c8f8f 0x484410432d808e)) (q (w 0xfec19483ee967f 0xd3c25686f90ece 0xfbe400845d08b6 0x2d342b881211051) (w 0x120443d886907f7 0x1aaa256c4d509a6 0x24741568ab72096 0x17c3fe88070986)))))) (q (q (q (q (q (w 0x34bc0ee87fb023e 0x14cc00384ad0d76 0x13443c38b110f56 0x134c26a83ef012a) (w 0x1bec3888ad713be 0x33c448c87630eee 0x17e401c88010902 0xca406c874687df)) (q (w 0x220458f907f06e6 0x1aec69785ef03ba 0xfbc42f88a702f6 0x1d8c2998039000e) (w 0x135426989190eee 0x33c4400848115ae 0xab4257906e81b3 0x13440bd84c3163e))) (q (q (w 0x36602180d887df 0x2f5c468825d1b31 0x2c34354874f055a 0x2a9453a88590e6e) (w 0x21a435d80bf0bde 0x24644a2826510ae 0x135426984d10f0e 0x12b60218cf115ae)) (q (w 0x135426983fb10f5 0x20e42b88b3e87f7 0x2a940ee83ef10e6 0x135425683fb017e) (w 0x1e1c56b84d309b2 0x11c6788b110f56 0x14643cc43fb8086 0x1aec2f7885915b6)))) (q (q (q (w 0x12b648c876310c2 0x39e2257c999124d 0xbcc4d385718242 0x5ec2618adb095e) (w 0x2cfc41c44af8086 0x1e1477f84af0ecf 0x15c45a644af9232 0x1d9a257c4af09ae)) (q (w 0x1e1477f8b0915b6 0xfbc3b345719232 0x12bc35d85ef0ae2 0x77419084ad1dfe) (w 0x2484552847707f2 0x1c23d848f017e 0x1e14132832d01b2 0x33c458887ab1232))) (q (q (w 0xfba256c043008e 0x2fc4578aa503ba 0x2b5c1fd885f114e 0xcb406c84ad0f0e) (w 0x33c458887ab04ca 0xc7a06cc043008e 0x289469c832d9726 0xfee17d878687df)) (q (w 0xf8c51c877d1275 0x2b5c4ef88d909a2 0x32d413244ad8fda 0x151a06cc0d9095f) (w 0x6a457f80b908f6 0x1f2c3cf82650bf2 0x240218cf10fda 0x219442f88610a52))))) (q (q (q (q (w 0x2c041a78d648353 0x1ddc2028d5d0c52 0x15c63f687cb1232 0x2bd419684171029) (w 0x1fcc53a85ef1a6e 0xf8c2b888010172 0x147c29184d309aa 0x1f5c3c487390456)) (q (w 0x10c42b8cf111da 0x217c430852900da 0x2fc2a3441784ca 0x6a420b847b11ae) (w 0x33c43f687cb0f3e 0x218429480090086 0x312a0d4c86510be 0x20042f78663016a))) (q (q (w 0x105e67889190eee 0x1b440bd83791fcd 0x1ba40508af510e6 0x357400a834f0daa) (w 0x2c4a050c3e31ab6 0x28443b883d15ea 0x105c5028df300da 0x1ddc3eb87390456)) (q (w 0x135426c84d31232 0x1e2429183e30a3e 0x6a44008cf111da 0x10c023826501b2) (w 0x36c1bb84b88143 0x1b543a486d1065e 0x356c6ae8015069e 0x22ac38f88a700da)))) (q (q (q (w 0x1ddc40080a10012 0x3640d489190f0a 0x147c26a84d30a46 0x10c67888ed0f12) (w 0x1fcc87540a1808e 0x36405080090172 0x240449040a184ca 0x120440080bf08ee)) (q (w 0x11e02380a108f6 0x2860ff87f30c75 0x11c29981a98012 0x67478a404781b2) (w 0x11a06cc1871166 0xebc5444047895e 0xdde5cd83d70632 0x105e18e83f10659))) (q (q (w 0x200a2b8c263152d 0x122c6ef4047808e 0x25344fa8d8f1e96 0xbec4768739056a) (w 0x19943a690388cc7 0x137c6c781c71b32 0x120447b8ad713ea 0x24643bb88ed0e72)) (q (w 0x1ce4643474d85f6 0x3e2434c476791da 0x363c1828d990cda 0x1f8439c82b513ea) (w 0x1df624582fb11da 0x61a41eccb510e5 0x3802455c8b3033a 0x1f146648055000e))))))))) (q (q (q (q (q (q (q (q (w 0x28161c88e009333 0x223c44a894d1131 0x31bc3af4a9788b6 0x19c41ab86648ebf) (w 0x70c3eb88f70ebe 0xc1412e88d1038e 0x1162332c8ed0e72 0x199444c8aff9dbe)) (q (w 0xe3402a82a7055a 0x271400489190eee 0x134426484cb07f2 0x159c30a4b0995ae) (w 0x2c2230ac6710d2e 0x2c263508047147a 0x1d7a502c0071409 0x71c26586150716))) (q (q (w 0x1f5c3f081c10386 0x23b446884d107c6 0x18562f58ad711ee 0x132c1fc838b15fd) (w 0x246426887770992 0xab430a889915ae 0x99458482f71332 0x22da30ac6a1008e)) (q (w 0x199445788c11fa6 0xa9c15582ad03ba 0x132c1fc838d00aa 0x1fb426887cb0992) (w 0x1a84023891b15ae 0x99465a8a3d0c2a 0x1a646ef88d08c2b 0x266477d8d8f055a)))) (q (q (q (w 0x1ce424584810bce 0x189a2f3c8ed0fc2 0x133c1fc880b0622 0xa9c152805503ba) (w 0xc4602387ed0f96 0x7743138c6f110d 0xfe44cd80550556 0x1a6426884c90996)) (q (w 0x23b43f687cb0fc2 0x22dc3ea8e788ccb 0x19b433288af1182 0x234418281c3038e) (w 0x2a3c48d8311055a 0x1ce43cf87cb0bce 0x11c17b88ed0fda 0xc4630a847b0d42))) (q (q (w 0x14a43cf87cb0a8d 0x17ac78985e68a8f 0x185417b82650622 0x2be2188c0470d42) (w 0xa7e6b88007053e 0x4422f3cce3189d 0xa9c265816309d6 0x1340278249121a)) (q (w 0xa7c0db8927017e 0x44665a85e7000e 0x1f2c3d58a3710e5 0x1fb458884ad09a2) (w 0x58e438887715ae 0x254056845b1035 0xfe43bb804f023e 0x202c3208626853f))))) (q (q (q (q (w 0xa7c209831f069a 0xab40ee88d10386 0x2402a82a70556 0x271412e826104c6) (w 0x132c6a5876707f2 0x13441d187cb0992 0x2b5c47b89190fda 0x11c188811102c6)) (q (w 0x444256804304ca 0xc4402382650086 0xa7e71790308223 0x20f405985470fd9) (w 0x21c443b886d102e 0x3f34448454788f6 0x1034370852907c6 0x364c36d87691ff6))) (q (q (w 0x1f2c182866d04ba 0x7040e181c70e72 0xab446888ed0fda 0x35c444788951066) (w 0x121c24084ab1332 0x13449345e78916 0x2082320c2a70c2b 0x189c29481dd1e1a)) (q (w 0xc14126866d1602 0x23b439c8641055a 0x2332320c7ed0f96 0x13bc4058641005e) (w 0x133c26583f90882 0xbe65a848f08f6 0x190626483f91e35 0x1b8475883e30c35)))) (q (q (q (w 0x190426884bd0d46 0x234418281c10cda 0xa9c15582ad03ba 0x1ce43e5802f00aa) (w 0x1aec2f788ed0fda 0xa7c2a385e71236 0x44423d8481091e 0x99418880470086)) (q (w 0xe444ae8800805f 0x14a429d887308b2 0x132426583f91602 0x18fc56b867109a2) (w 0x1ddc42b8fad0fae 0x21dc43d88cf1232 0x33c443887ed0f96 0x2a5c04a8df28223))) (q (q (w 0x249c1fc89190eee 0x11c0888007009e 0xa7e021802f19e2 0x25348788fe7116d) (w 0x32f46c78dde8623 0x230229dc85f115e 0x14ec18888650e9a 0x2b5c4008459069e)) (q (w 0x24643bb873911ee 0xdbc14f895d11da 0x134426484cb07f2 0x44467884ab15ae) (w 0xa7e0238043005e 0x14ec193894d110d 0xe2c22c8edf069e 0x134426484cb07f2)))))) (q (q (q (q (q (w 0x2b5c47b87390eee 0x33c440088ed1232 0x132c2108e968623 0xa7c1888fdb0992) (w 0x11c017811119e2 0x37f4430429f8086 0x1a6415a885f10ca 0x19ac68e43119306)) (q (w 0x14a40598b0108ee 0x22bc46088b71052 0x132c1fc84d10622 0x1f8439c847b099e) (w 0x1fb43e5879f11da 0x14a433188608a8f 0x1df443245e78c46 0x188c2f3853a8c47))) (q (q (w 0x1ce424589830622 0x1fb43e588ed0fc2 0x43c452888b68623 0x42ca2f3c8af1182) (w 0x13440598f4b056a 0xc441fc84c91242 0x151c1b785e70c46 0x20042478b110f56)) (q (w 0x260c34a43118902 0x134440787e10e72 0x17ac2da84cb0b7e 0xc44004839111da) (w 0x11ec24088011326 0x4446788535053e 0x10c1328047005e 0xa7e0458b408223)))) (q (q (q (w 0x207c4128a371041 0x25405991248623 0x179e3f98df28a8f 0x179a311c21f1b5d) (w 0xfe413183110a8e 0x2b5c26884c90ece 0x24643bb804702c6 0x2c443d587ed0f96)) (q (w 0x994088853501b2 0x446021802f19e2 0x200423d8993165d 0x11c01781110902) (w 0xd741b080cc805f 0x58e50780088223 0x2004193853b1b6d 0x21ac3a688588623))) (q (q (w 0xd3c188899b1dbe 0x23dc39c877708b2 0x12ac476891915ae 0xc4667888010902) (w 0xc421b0cdb710d5 0xfe4212841f02c6 0x187402184c90996 0x3e0a188c047005e)) (q (w 0x58c152842513f2 0x2fc239416383fa 0x11ec2408801083e 0x11c017853b95ae) (w 0x10c678831109a2 0x11c017831102c6 0x313c7ae850682c7 0xc460fe8aab196a))))) (q (q (q (q (w 0x77439b88e90d51 0x1d9c12684c9048e 0x1164265838d06c2 0x1ddc400845b012a) (w 0xc44678841f1232 0x2426483f90086 0x107c4008481095a 0xc4467884c9084a)) (q (w 0x994023802f02c6 0x134429d44ad8086 0x9941888cf1095a 0x10c023802f02c6) (w 0xbc0798995005f 0x58e05f8800808f 0x20ba188c0891745 0x200a256c87b09ce))) (q (q (w 0x2bf229dc8011e22 0x14ec05f87c70bde 0x23b447b878907c6 0x99401780fd1c62) (w 0x14ee0178957008e 0x14ec2408b2f1001 0x29b4416453b808e 0x3ecc17d886510ba)) (q (w 0x375423945479002 0x22404080871e92 0x33c06f854701be 0x14ec04080891242) (w 0x11e0218047005e 0x3c40238967005d 0x2b4a023c047005e 0x14cc023802f0622)))) (q (q (q (w 0x44443f588388623 0x34bc29dc1dd01c2 0x136406785330012 0x1204678880315ae) (w 0x23fc84e45479002 0x20404486390c7a 0x14cc6788547010e 0x11c01780431002)) (q (w 0x14ec55245478622 0x14cc06780bf0352 0x33c05f85fd09b2 0x10c6788547005e) (w 0x6a618880471006 0xc4604380890c75 0xc4401789670351 0x12bc01780470a66))) (q (q (w 0xcb4292893a805f 0x2b1c27a40478bd6 0x12be017880c8353 0x1f12121c24d0485) (w 0x3b5a29dc9990c2a 0xba435445478bea 0x3c3c79845e795c2 0x185601484768bfb)) (q (w 0x146f1842b1519 0x6d600281b48c83 0x32a21bbc5ef06ed 0x3d47074663934e) (w 0x19ae32a892e8ccb 0x18ea338c0910225 0x313a350c1ff0846 0x3ec700473783f6))))))) (q (q (q (q (q (q (w 0xe1c263474d800e 0x1bf607a86fc8ebf 0x132c3bec421120d 0x2fc4b48a75023e) (w 0xe1c07d84ca8fab 0x1fae1af8348870f 0x2f3240dc0671a49 0x209629b8009159e)) (q (w 0x26323afc75f15c5 0x225675081fd01e6 0x1322467c4151701 0xe343a648e9944e) (w 0x241e12b87fc91ff 0x24364ad83ad1731 0x24a248dc13f1251 0x354368492183c2))) (q (q (w 0x121440c40d181a2 0x24be05b8d3081ab 0xa5a4a6ce03023d 0x3d462349579f8a) (w 0x259e6f7896092bb 0x18d219fc33f191d 0x260e3428acb1536 0x32c23dec5c10f79)) (q (w 0x57c75c498d8afa 0x264e744857d19ba 0x2e3a03fc07f0121 0x23b2048c0bd00d2) (w 0x28544224995838a 0x222c73988a4934f 0x13fc4524a0f916e 0xb7e16f889c89ff)))) (q (q (q (w 0x289e011801f08ed 0x1af635e86bf1175 0xd2251bc2fb15b5 0x2fc4938477144e) (w 0x201c51b88028693 0x48c55e8520946f 0x406c3074a3d838a 0x29b617d8cba94a3)) (q (w 0x2e9a4fac1c513e9 0xa3c5344a97838a 0x1e143f0859f1ce6 0x3da448c88ed0f5a) (w 0x7142e086bf05f6 0x21bc15a82de851f 0x167e05e8b7e85bf 0x71417d8faf1e99))) (q (q (w 0x1eac6f28dd09537 0x337a57ccb1107f2 0xc6c27a4aff8b12 0x2b6c4034b098632) (w 0x2cc41fc8a369627 0x2c242688e390bda 0x28de28a87ff157a 0x32a42d08bad0965)) (q (w 0x253c395837302f6 0x2b72395c1c50f52 0x71414582fb15f2 0x2cbe1b98d6095f3) (w 0x28de51b85eb1c71 0x28bc5c280af102d 0x48c51b4b3f838a 0x4fc7144a3789f2))))) (q (q (q (q (w 0xee40d44b41838a 0x2da20d4cc210a62 0x10e41f283e71b22 0x1e1c370874312fe) (w 0x71437d8b110a02 0x2d6e1268b5a96d3 0x310a3efc3b30fbd 0xee45b84b8f8a4e)) (q (w 0x1dec3ef4b938766 0x162466b477b875a 0x21ac15a89d09733 0xa3e1b9828e93a3) (w 0x25fc4e88809100e 0x1af417d89d19622 0x2e6e0e284d1146e 0xb7a372c1c50dc9))) (q (q (w 0xbec2688b9b0fc6 0xb7e0e28a370d7a 0xa444118095164d 0xfe457c8c0508e6) (w 0x2b6c73988bb10a2 0x2c443bf8373051e 0x145449782fb0d7a 0x494410428f838a)) (q (w 0x22c445a83e9145e 0x24644a28043051e 0x1ffc0e282fb0d7a 0x200c16f8a3709a2) (w 0xbec0908a6a851f 0x141438942918516 0x2cc41fc84b306f6 0x171c32380db0a2a)))) (q (q (q (w 0x2cfa06dc1c50b8a 0x36c635886b07d2 0x1a6c34c80cf0522 0x1dfc37d87431536) (w 0x25143b18b1112fe 0x36e0e282fb1232 0x121c5f386911815 0xfa43f3850508c6)) (q (w 0x21ac43a88710ad2 0x1f5c06d82b5056e 0x246447689450f76 0x36e35e81c505f6) (w 0x22ec43c81c50861 0x13e458481a901b6 0x164c51b86bd09a2 0x108c10140db851e))) (q (q (w 0x13e409180da851f 0x13444e840db9006 0x6a40e28a3705f6 0x2c444bf8b5c8523) (w 0x28f215bc1c505f6 0xad4435887507d2 0x24644a284d1056e 0xa4458484f905f6)) (q (w 0x36e0e28a3701b6 0xa2c45890b1165d 0x20c3dc4291838a 0x14540848348856f) (w 0x1afc361887485bf 0x3eb206dca3701b6 0x1454646437b838a 0x171e09184f88863)))))) (q (q (q (q (q (w 0x152c31940db81b6 0x9ec14746478d02 0x2e3434286330c6a 0x1a46323846e851f) (w 0x304a06dc0db1005 0x36c40746bd838a 0x111409084a881b7 0x36c23d83fa8e27)) (q (w 0xfec6fb886e87f7 0x36c23d82fb09a2 0x227a06dc5c7038a 0x227a1fdc87f07d2) (w 0x19e431945c78fce 0x27461b98aee8fc7 0x285a06dc0db101d 0x220c159826302f6))) (q (q (w 0x22247e288311032 0x20e250bc2fb10d6 0x71417d8adb058a 0x11cc05f8dd0945f) (w 0x1dfc5174a37925e 0x28be0e282fb1622 0x29ae30d8a8b0d4d 0x20c440c82630f45)) (q (w 0x71417d886b1112 0x1cc43c28efe8f47 0x5ec602829707f2 0x20c44418a170566) (w 0x269443f886b1f8a 0x3f48308476942f 0xc1207ec349017e 0x20d442582b304ae)))) (q (q (q (w 0x1ce451788a310de 0xfe418c80fd06f6 0x14cc6118a3709ee 0xbec2688a17172e) (w 0xd26145892f134a 0x251445a8b0f1041 0x285e0e2891915b6 0x2a2e0e28e4115ad)) (q (w 0x48454dd0cb1bed 0x71417d84d110d6 0x2c3e2688a1695f3 0x7144378e411bed) (w 0x2c3e4d284d1161e 0x2c3a589c4d11625 0x28dc1fc8af90242 0xbec1a48b970a66))) (q (q (w 0x22121a4c28b01b6 0x21fc43588310412 0x23d2104c1c5134a 0x2be64d281c505f6) (w 0x2be460283f9145d 0x183a517c209134a 0x28bc451889f07d2 0x8260e2820905f6)) (q (w 0x28be43f8eff1061 0x8261a484d10411 0x301c19c8c1f1535 0x71427984d110d6) (w 0x251473888b09537 0x714268891915b6 0x13c43cd83f9134a 0x2a6e17d8a9b09e6))))) (q (q (q (q (w 0x301c19c8c1f1515 0x269417d84d11536 0x36c10484f30692 0xbec58987fe8413) (w 0x14cc51b83f9134a 0x826401828b0412 0x11cc6e880830c75 0x82628a82088693)) (q (w 0x7147e28cc70f45 0x173c2f58c1c8f47 0xee461184f69537 0xcb257ccc210a62) (w 0xb14738883b0bd6 0x24643bf89450f46 0x110427b83b31622 0xbec2688b3107f2))) (q (q (w 0x34623d1c1c5134a 0x39c444f4b138632 0x1d040578945008e 0x95c6208305103a) (w 0x21bc41a884b0566 0x3f43d1887f1146 0xa2c17d84d1125e 0x110427b83b3134a)) (q (w 0x82457c8b131662 0x31823d1c1c501b6 0x17ac60d8a9b2042 0x1b8480d81c50b9e) (w 0x71427989a509a2 0x205c05780469537 0x21e41f4848f10ea 0x1b8454d83e310d6)))) (q (q (q (w 0x13c44d284d115ae 0xbec60381c5194e 0x145406d87a30412 0x118c4878606808f) (w 0xfa43f38569090e 0x20fc41d88370a0a 0x1eec3c282c5145e 0xbec47689190f12)) (q (w 0x72c1814209838a 0x1aec2a68476858b 0x8844cf454d817e 0x19ac2a58df908ee) (w 0x1c542a68935133a 0x24bc3278acb0d02 0x3f449a86348a9b 0x193c497854d0a66))) (q (q (w 0x11c1458b130e2a 0x108c3dc454d81b6 0x14942998eb10c6a 0xa2c2a68c070b06) (w 0x11c32786810e2a 0x26fc174454d81b6 0x2a7451982210bd6 0x193c1458b131bf2)) (q (w 0x19ae2208715194e 0x1e8e36586cf10e9 0x71417d901b0dc2 0x3ac43358c070b0e) (w 0x1a04268854d194e 0x11e06d80470c9e 0xade23582b7127d 0x80a023c515008d)))))))) (q (q (q (q (q (w 0x308c6fc82dd01fa 0x14cc31984230c6a 0x36c023828b172e 0x154c51b40fd9626) (w 0x26d44e4446b88de 0x3f426881c505f6 0x1536091804681fb 0x1b1c44440fd81fa)) (q (w 0x39f45bb861a8cd7 0x39a4487cb7b0f73 0x195c4fc869d1626 0x3f602380db01fa) (w 0x28ba235c46b1661 0x1a760e282fb174e 0x1a740928a171515 0x13444da846b07f2))) (q (q (w 0x1aec07e828b05f6 0x287a07ecb13008e 0x3f2235c28b0d8e 0x946f040fd8a9a) (w 0x14c419c8c4d08ee 0x26d4104454d8be2 0x110427b839b1006 0x2c4c57c8b3107f2)) (q (w 0x164c34684d1196a 0x11c09180db01fa 0xadc23a40fd8a2a 0x152c18f844108de) (w 0x1f0c29983b90b06 0x9ec09a8d171a12 0x1c543408acb051e 0xa2c02380fd0c9e)))) (q (q (q (w 0x11ec343404781b6 0x71402384d1134a 0x2c4c57c8b9281fb 0x21ac74088468413) (w 0xade23d8ad6851f 0x315223ac1c515ad 0x21cc41c88b10396 0x1a760e282b68a97)) (q (w 0x24d602382fb09a2 0x1ee24cfc3a70611 0x35841568df92142 0x20fc45a80d706e6) (w 0x24d4363846b0cd6 0x2c4c06d80fd09a2 0x111427b83b90766 0x20ea235c1c5008e))) (q (q (w 0x71434347b98fce 0x11ec268846b136a 0x3f607e8123008e 0x11ae0e289b515ad) (w 0xbec26884f70412 0x11c222847b01b6 0x3174235468781fa 0x134407e868709e6)) (q (w 0x11c23d80db05f6 0x162470240fd9006 0x108c53582030cfe 0x14cc4ce86330436) (w 0x193c6fc828b1706 0x13dc1dc83b301b6 0x11ae02380fd088a 0x1e24371872b12ad))))) (q (q (q (q (w 0x147a33fc17b0f2a 0x152a343c1c50f46 0x11ec23586870cfe 0x193c2228df9055a) (w 0x134406d804701fa 0x35c385446b8a2a 0x1e2433f88390a97 0x71428f467f838a)) (q (w 0x20ec06b82908e57 0x19fc39586cb110a 0x11ec268846b00b6 0x193c2228df9055a) (w 0xa4602380fd01b6 0x3efc2c486b91c09 0xee41d9828b1706 0x3dac4c781c109ee))) (q (q (w 0x3b1412a884b049a 0x255428f87950e86 0xab417d84d108f6 0x36c32784451bf2) (w 0x11c07e849b103a 0x227a235c1c510de 0x21bc4c7846b0396 0x11ec17d84d108d7)) (q (w 0x193c2228df9055a 0x11c07e829101b6 0x16c2e3467f838a 0x1344148887f0cfe) (w 0x3f4023847b05f6 0x125c06d8c0701b6 0x32d2148c04701fa 0x4d410d863708c2)))) (q (q (q (w 0x24ec2f58589137e 0x1c2c41845c78c9e 0x152a33fc1c51f8a 0x72c4c7454b838a) (w 0x1e242a5882f1076 0x11ec17d85c70d0e 0x171e0e282ad0c9e 0x1a1e0e2901b0a39)) (q (w 0xbec33f854b0f71 0x152c3c486868a97 0x193c23d85c700b6 0xbec235454b855a) (w 0xeb42a582ad08f6 0x11146fc84f70766 0x134406d82910c9e 0x11ae0e2804701fa))) (q (q (w 0x23419580d10205 0x1ecc3ab86f516c2 0x35640cb85cb0f62 0x1d744de856708c6) (w 0x1e243c78f6b0de2 0x39c40a9827f0f2a 0xb7444f813507d2 0x226c235805b1a12)) (q (w 0x152c43f881d106a 0xe6c1d983ad055a 0x134457c84f71bf2 0x36c32784450d1a) (w 0x164c02380fd0936 0x125c60381c50522 0x11e06d804701fa 0x46c1c511a1))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(11,1135013221251416158),(23,614087780911355058662230925406),(33,106115154051166),(35,8966113035201688485947),(37,599230082477750442390086344843),(45,139104932995265),(57,9187577560622870315190),(58,6368958884011645846577117779017768),(63,954879131560116373),(70,576496490592567344),(72,118211392782471),(80,1094501168456327315),(82,999901931882307726),(106,7600743172038122463310),(108,76473708765689471985008826),(130,47189460052425859839010432891090083866),(136,7416487435122425118868),(141,131407546204387),(150,222104838832168),(166,623994324130717185555184304282),(168,1004403330808266816),(177,12282159190),(183,12987084357369613451293),(186,11142112676136280760358),(195,9335137998015013798060),(202,37782400247195524602920989),(207,66497856833793073716871316),(212,76171292811814381706494158),(214,1121530461661241528),(218,73148203422956718444896391),(219,14429921343),(226,95),(236,16107700401),(237,8634112159971199967296),(247,74960522101592658407694488),(248,623997044361407791257462661287),(249,34456525915544702910005266),(260,344406966321081349235832932194475289714844),(262,128657693171867),(264,66196621656182437750923407),(265,297140974715081595626671513649),(274,990912328639307915),(278,599230082330054890412320186514),(287,616564265785070723021783359689),(289,824256598410469415),(306,614090803521227667738425557086),(312,1085497266528452713),(327,7600923349558523265102),(329,1414163272303001642),(330,1414163272303001626),(331,1414163272302936090),(332,1414162721943142426),(335,116010826260627),(347,977351494192562238),(354,96718788444595699803717688),(355,1121530463204548777),(356,37478951172067865624117276),(367,569519219192770461741031547037),(373,1135012671898730652),(374,9187347846252058771629),(375,9298028311794029068460),(377,4612109392530448465962),(378,544987236320862256),(380,12483739711),(392,133605830647955),(394,626472924476854018960980017339),(395,220457719136328),(404,103375480398456633684475911),(406,626472622171621152805172674760),(407,6937391252185562137352696987500616),(408,6775131975356348764950071230414920),(410,76473081472792229632860314),(411,7674777890850203615367),(415,999917878962151559),(418,4665484109443757495728421985124487),(419,1826969),(420,601707171592830304607492587702),(421,1035947225669755014),(432,8486466157489234174016),(440,106394770402113081545064542),(442,27506161805062804009533446),(443,5030634339535196768080110814879942),(445,27717009467),(446,1139544862318100653),(451,8191345281055344517259),(452,16175194339),(460,1040432681274458250),(467,1116992773347090489),(478,8486344547652093501574),(482,8781650092566125043851),(487,344404639948935173435506349456663721885832),(489,13024266077540303994928),(490,284758551601751309691830812694),(492,936862535504150670),(493,1085495067505451184),(503,344406966280509102086394483570649251610831),(509,1080983771161509969),(511,76473745663681217957617864),(515,1085498363892015185),(518,916177787583101432530488442964),(519,34457559077345613054541842),(520,130305953980587),(523,626472622171621152804837105864),(535,9298276039463033053394),(536,127008090284167),(538,921139219441970303187357696050),(541,1116992773280178230),(570,70374918914110),(584,36271058496239748084465688),(588,119311441690777),(594,136354006220952),(595,2596455474971368998528150510698558),(598,1135012669683376192),(599,74961887318280646809354334),(603,856689267197407851383156326406),(605,9335174031210683580598),(608,9298276039463032750258),(609,4722848419710847377458),(624,8633778846318163615771),(636,138553297944732),(637,508966137695428673),(639,9298140883638609731611),(640,563013731203137596),(641,12987642871347533578327),(642,1585333595462557769),(643,5132051338104391258155297012924555),(644,517249968773450285720801619280754649784369),(645,38689869460746877604061239),(658,1049460773398061206),(661,61479310120983581885907971940762877992),(662,37783396502000237560561704),(669,4908892835656772393383698097070214),(675,15503941839),(678,601709892007992852997763309750),(679,6937153602757642903437406078885910),(693,1657386792527913033),(696,113643749955257344492838937),(697,74962330121229603585056975),(698,999917325112164487),(700,36271648864101102147436584),(712,8486484144393913065499),(714,963872582959571002),(715,517286689427102108695301729244003095109658),(719,118209513709706),(722,13577366650333306880080),(731,8707921672963121193146),(740,33853944816841031007174696),(748,8781708637711678005421),(751,75264524673627467636146349),(755,76473561092630749182853276),(766,76171477315281164759916679),(768,9334894775043940892811),(775,544987238133006398),(778,8191327264455261339783),(783,767558189680284468151704805398),(785,139102986346675),(800,8929206034605582499975),(802,73148498426729669506531496),(803,75264635376620353927921863),(804,747805852612919974604967346214),(805,1094478076094660755),(814,1121515068766748853),(815,1139545409590984885),(816,9150688575525389566132),(817,94909974701381909932892210),(818,999919527692255371),(821,136353267327054),(824,4462655056206179551408873255616652),(839,118209849516210),(840,616567893005273942676473569490),(846,119305602302014),(848,1094498968694874259),(854,8670987648569691291786),(856,38689869388681037228515350),(858,1139542660073578677),(859,233105055793214),(862,8377184876975509462031282068906058),(866,13577348635934797389872),(872,213856219643910),(873,4827783005190447963240506927964294),(874,213310893555784),(875,222652312666118),(876,213308745809960),(877,224853617901608),(878,3449143),(879,3023169),(880,576512435524599870),(881,3547451),(882,2596457948433337581060219975884860),(883,3186959),(884,3186967),(886,3186971),(887,3514653),(889,33853797224871843798024232),(891,220455571390504),(892,216059672625224),(893,237503102304318),(894,999920078253842571),(895,6125540258811161372208434004705320),(896,3350823),(897,164380478373928),(898,164378196393990),(899,4722659249833994698766),(902,12886392895),(903,1364661062146424920),(904,3547439),(905,1117014218187014301),(906,1139547611231617208),(907,999917328870269063),(908,111829881547431942942285874),(909,623994626214584615929455706284),(910,1053944579600334891),(911,8929260079443331440723),(913,3547447),(914,36269877760486248263516184),(915,601708380518649919236868784328),(916,3350841),(917,193522637176920),(918,3416379),(919,1139516821147631786),(921,14020088512500852293692),(922,7600761188634916823101),(923,76473192009125537338515594),(929,3547457),(930,3187043),(931,3099395317538511470598),(932,3187015),(933,218258695880776),(934,73148203427459771806474379),(935,222656742391880),(936,224306009833544),(937,11806479192865622130736),(940,8929061902373466046630),(941,9003105606939157643476),(942,3383631),(943,70730351792736862400528523),(944,3481935),(945,3514703),(947,5131994362031248947700329339142200),(948,3187027),(949,9187577545776375971992),(950,8966117539901095993546),(951,3383639),(952,34760011924706101771681818),(953,38689869393186286190911510),(954,999920078253801659),(955,3514711),(957,8892402629446767059117),(958,8080642294216769265798),(959,3416411),(960,131953610063935),(962,3514715),(963,68725584363582),(968,111225898316026438285271081),(969,14295900366),(971,11585118278274758623261),(972,12322906976431257542726),(973,69823657410009293121011916),(974,11437499272096421175334),(975,3449191),(976,3481959),(977,16107700353),(978,36271907132035531643879464),(980,3383659),(981,3416427),(982,3481963),(986,200666509836360),(990,616559428347343398083322413104),(991,139102985822269),(992,69521425950599287017750671),(993,1139547611231781052),(994,120409141239978),(995,4908912643605202254936924618899590),(996,3416435),(997,3449203),(1002,569519521571817337334716096646),(1004,38690090862203211298308152),(1005,128650578813027),(1006,96718788228421268221132829),(1007,1085498366912733360),(1009,9187573051525080752338),(1010,38690238436163497690366014),(1011,508957341333971006),(1012,1085498363892047977),(1013,1049465170840576134),(1014,230906032537662),(1015,1053945679448522924),(1016,316947410474810426097557692478),(1017,126457998663827),(1037,8781708647057929658507),(1042,579424553117143850369313489030),(1054,1085489568872742976),(1060,120409074057386),(1069,1117024663345430617),(1098,8966085996559346000006),(1109,9335137998015013822650),(1113,1139543212648317098),(1122,12885827633),(1123,869297544769151130),(1124,14832836817),(1125,8781650092016033931406),(1126,1117019161626460249),(1127,8966158070098450620623),(1128,4722789856972907184176),(1129,1117024659184681049),(1130,1058448728246075526),(1131,1117010367815032890),(1132,3449209),(1133,3088705),(1134,1117012018828288152),(1135,73450914556265487358607560),(1136,3383599),(1137,981886985562701887),(1138,4908922547125553426963671872061578),(1139,1117012562409136157),(1140,549711876443434446675709608070),(1141,83022926962826),(1142,227057741840446),(1143,38690090862203211029659704),(1144,3088695),(1145,8966176068551625236614),(1146,614090802635468669987196731454),(1147,576512435256164414),(1148,1878064824006098994),(1149,316947410622438425180156444710),(1150,4503237210804313894902606722686998),(1151,73148203427459772142018699),(1152,73148498539327906729353366),(1153,4169446095851568455709),(1154,8781623074816718921863),(1155,105561236906039),(1156,8523373161384681005198),(1157,1035913683048046683),(1158,70730683838633239379574991),(1159,614091105973980459235259416756),(1160,37480722275684918531293224),(1161,11142297325370740178986),(1162,175929444278328),(1163,1080983767806247005),(1164,235304079048766),(1165,11437526317884045189170),(1166,1360145915297792014),(1167,911162559004888571988586995760),(1168,93696215650149293718151206),(1169,113812808974422),(1170,1094477525801844870),(1171,118209782169742),(1172,11437526296992653131814),(1173,194071386136632),(1174,9298276039463032791218),(1175,1094496769738989715),(1176,999917328803635350),(1177,968376736571383955),(1179,139104596893867),(1180,316932297389292601654705995802),(1181,1139543212648366288),(1182,1121523864993988761),(1183,1139547611231568050),(1184,3121505),(1185,11806492703664571375664),(1186,3514721),(1187,2892097),(1188,4612095889978306289712),(1189,255044061059643080644877484046),(1190,67103279014815271662764171),(1191,3383643),(1192,2892123),(1193,896339318646771018263444283420),(1196,1094492919300546707),(1197,1040449725382910154),(1198,1058467972988493963),(1199,1139531116141191322),(1200,1094495120471548102),(1201,3481903),(1202,113809252540550),(1203,73450766923757856256327884),(1204,14698111110),(1205,3383607),(1206,11843088949288446083094),(1207,38688024552122086167093270),(1208,1094495120403906699),(1209,3449175),(1210,316949224343168704206558650393),(1211,4722830405312002261006),(1212,139103053766856),(1213,1117010367546597430),(1214,2892119),(1215,3416445),(1216,1121530462063755417),(1217,616567893005251421378190950552),(1218,1139543211641364653),(1219,869297544769192109),(1220,1139516821147631770),(1221,6936818046012461826194),(1222,616566986126441793166587379918),(1223,28413151358205853660839984),(1224,999919526350078094),(1225,623997044324505298112966574262),(1226,27717009470),(1227,12550627462),(1228,4908892835657731628581331590660230),(1229,986402131471908998),(1230,1139547611231699122),(1231,792356585258758943291015151664),(1232,136352327803005),(1233,1139547611231748312),(1234,16644571265),(1235,9150449851754151936057),(1236,8486340029205837258813),(1237,8929206021953145167936),(1238,9298212941231439749181),(1239,968376736504135827),(1240,981890282352779328),(1241,74962293218737005958398120),(1242,16644964481),(1243,74962366933644158732271763),(1244,1085498366644265136),(1245,72544330826975264409960590),(1246,3481969),(1247,1071985917487980717),(1248,16107872465),(1249,8523395675534191083655),(1250,128657021952147),(1251,1116994424628682904),(1253,8929070911221921120426),(1254,423374102792110105),(1255,1418697662014439474),(1256,109412398870107956041179215),(1257,623994626362167563072124059817),(1258,70730351788228314701971594),(1259,8486321992267675230262),(1260,105565532856492),(1261,4464621029226359300121),(1262,1035947773277192231),(1263,544987237864570942),(1264,9335052420824926757018),(1265,4464634533977390506009),(1266,13892731023),(1267,38690090808160015501213752),(1268,1441214007528054809),(1269,14429642890),(1270,120410952917143),(1271,102816753819802),(1272,98967926169768),(1273,2029367051181713702926),(1274,68723839295536),(1275,1053945129088532618),(1276,136355885326525),(1277,3800263490556664102922),(1278,3947837442596651810822),(1279,1693419988129865753),(1280,11142315339769518014478),(1281,9150639008432972570679),(1282,599234011597367187220919959691),(1283,12282159242),(1284,71939277558301695017074823),(1285,13651153631026661179442),(1286,316949223900415307494430392345),(1287,856730678146176996341057290266),(1288,121508921319576),(1289,103916399558813),(1290,1116998270905163831),(1291,5030616983587903749327548393840702),(1292,14362542169),(1293,1080981568514555993),(1294,76171218835662161023672476),(1295,1117021362931564587),(1296,999920078253867195),(1297,1089975025887764626),(1298,132505379938511),(1299,999917878961627271),(1300,1612345298024710199),(1301,1085473625619234989),(1302,1058466322848465038),(1304,71939757254719005586440331),(1306,4722789855322700070950),(1308,1139544862318485724),(1309,9335052420824927125704),(1310,1585405617836359760),(1311,1117027414004408500),(1312,76471457997153916479946886),(1313,1071985919098724522),(1314,139100838338653),(1315,11585073225236054728730),(1316,13355929156955451023419),(1317,1103514963975757970),(1318,8966153550553756647558),(1319,1103514961828012178),(1320,8855364963430585565246),(1321,7018293144695921616952871096942618),(1322,38689869393186286190911514),(1323,1085497268072218825),(1324,7121285484550198460570),(1325,9335169496821240537242),(1326,186372858675272),(1327,5111736710019457214804648511569964),(1328,8855513642150062022795),(1329,1139544860908855483),(1330,16106659889),(1331,16107700273),(1332,14020088508102268911676),(1334,11806492736650255753272),(1335,932356183070220359),(1336,113810661916807),(1337,103366643761291),(1338,69521425950599287017750662),(1339,1094495120404332698),(1340,13577366650333239574576),(1341,1040449725315760270),(1342,67103352950442243732897942),(1343,7084252354570109820987),(1344,999917328870465671),(1345,8191349782456284315798),(1346,8191291231262544814215),(1347,986404880519880904),(1348,74962293218737005958660296),(1349,74961444281140664475533374),(1350,968389382498336903),(1351,8486470650642897723526),(1352,1116998273120706712),(1353,1090000867967975594),(1354,9298280542513307254996),(1355,23287824446),(1356,136903694032953),(1358,9187577558973267247304),(1359,1914089222441615402),(1360,9335151511563212128460),(1361,105565398466711),(1362,1035928531555762310),(1363,69955552220664109067963232467118645286),(1364,1094477526070509718),(1365,1094477526070542490),(1366,869297544030929050),(1367,139104060407869),(1368,139104060383445),(1369,8191327264457945694343),(1370,16175194190),(1371,131396874543153),(1372,1035911480870232088),(1373,9039899997201130422428),(1374,16913006721),(1375,977398780709625990),(1376,103916265373863),(1377,8966117539351138853014),(1378,9335110971468977643707),(1379,133605831188693),(1380,1121530462063894697),(1381,136905573990569),(1382,999917328870744214),(1383,118209782145162),(1384,999919527894032538),(1385,1094498968359362743),(1386,37783396492988639521259576),(1387,576512435524665406),(1388,38689094629935189986885658),(1389,38689574245281106435366974),(1390,562999986703908926),(1391,1071983718934585510),(1392,139104597278893),(1393,70730351792736862400528588),(1394,130304812941480),(1395,11806479192865823457309),(1396,37783101309054662612598832),(1397,120409141239986),(1398,1139544861982597307),(1399,13356005721448725102666),(1400,9187564047074940551344),(1401,4722762847470978908182),(1402,62480206769723252257225476491820122137),(1403,1139540460647669941),(1404,5132051339615880605609152222970012),(1405,1558314196654440474),(1406,8781650092566124912779),(1407,9187564044323543982251),(1408,38689906390261073732845630),(1409,1099011914909311159),(1410,74054823978158554413744268),(1411,8892330556458291216526),(1412,138553297944777),(1413,1085494518957400233),(1414,193522167308361),(1415,5030617004445195002006667218509886),(1416,228707009282110),(1417,121510666248348),(1418,4722929484506019119133),(1419,100616656593031),(1420,316946806196318507278103183408),(1421,15200693646216236204092),(1422,4722789854223926706202),(1423,4722789853673566847002),(1424,12215066687),(1425,193530154303580),(1426,38689094494807957900247062),(1428,316949223531480426020239458329),(1429,999917878962176135),(1430,589328980125787105439929417928),(1432,69521425955105635693084872),(1433,1657386792527716417),(1434,76171477324290564715634866),(1435,1035929081647349928),(1436,75264487744112722557165768),(1437,136901614297260),(1438,824256049930616982),(1440,4722830387719816167438),(1441,9187550532427432263849),(1442,9187550532427431993513),(1443,1121529913046130869),(1444,130306155331784),(1445,71939646596776410226475208),(1446,138553096110173),(1447,1121530463808970968),(1448,71939277558301698171396231),(1449,1139547611231781084),(1450,75264598406563314047271062),(1451,76473745663680668939780273),(1452,1080992019110232231),(1453,940909693458729988909940834361),(1455,1121529911972389045),(1457,8966153550553824026801),(1458,8670969634721743126733),(1459,9298276039463033012434),(1460,21270183530899177634224969841885298748),(1461,1121530461929537689),(1462,73148498426729117535846543),(1463,8670969634171383144587),(1464,74962293209729256948105416),(1465,71939794188743398680805580),(1466,1085495068377850032),(1468,1085498367919128681),(1470,12322934004626561294410),(1471,98416425255046),(1472,1040450275608510671),(1473,1121528814205984976),(1474,827009236169686802115452338255),(1475,626472622097820655264481108122),(1476,101167352135815),(1477,118211594363033),(1479,9298276039462697451619),(1480,343046002966324821347025084603806607081679),(1482,133605831123122),(1483,16175128798),(1484,1121528812863414441),(1486,76171219038350535755956427),(1487,103366643826845),(1488,1842040971433844776),(1489,102814740267142),(1490,8634098644228005576842),(1492,119861331779735),(1493,75264524673617020665036969),(1495,4206335084793312657414),(1496,128654404575375),(1497,508957340729876536),(1499,4888650045273050160963861810233400),(1500,69290938346567771454956415572857290778),(1502,1121524415823511724),(1503,981886983818403975),(1504,109962371080326),(1505,133603012305043),(1506,100615380738099),(1507,1139540462862344379),(1508,571995401613476592586383868042),(1509,999920078252826651),(1511,8523395679382683443335),(1512,1121529912375025817),(1514,34760011924705551545983001),(1516,9335052420825128337562),(1518,1540278906819895321),(1519,1666466560019808338),(1520,626470506440742849764356899020),(1521,33853944816845430664527933),(1522,1117019163639873575),(1524,37783101309060161110409278),(1525,13577366650333239771215),(1526,15772401871),(1527,76473745650166570851860680),(1528,9335174027361318961352),(1529,616566986126441793166385987784),(1531,136903694680181),(1532,316946806048744554688426737712),(1533,1139543212648267957),(1534,103366642786331),(1535,999919524135018579),(1536,8781713157805590683853),(1537,121510062309576),(1538,118761685926041),(1539,139103053611165),(1540,37480832969660159670714408),(1542,114852675792886373922201692),(1543,999917878962077779),(1544,999917878961135687),(1546,73148203422957272563351750),(1547,1085494518957662409),(1548,1666456664482406450),(1549,76473450479736795956920521),(1550,1085498367919333552),(1551,118211191816345),(1553,1139544311555875029),(1554,8191327264457341984921),(1555,1139544311555596466),(1556,12322848430735546228806),(1557,1012735900909727103666564030482),(1558,6937420966373282454330931436748870),(1560,116008611299462),(1561,1139514621117661341),(1562,1085496717980950733),(1563,61147003124512628533347499552801423432),(1564,1630361895557636173),(1565,198465338834984),(1567,1445725855439093848),(1569,9298276039463033086162),(1570,32038674276311596202786826),(1572,134702188298408),(1573,8191282194922742038662),(1575,9335106446426121650314),(1576,1139516821147566234),(1577,986391685037965469),(1580,73146911988722182323912850),(1581,8929066404872709161106),(1582,1139543212648243404),(1583,11437787504121840328726),(1585,15200693613227263066160),(1586,1058449279075721355),(1587,73148203431966121018425546),(1588,101167351947411),(1590,1121529912375042229),(1592,8929278091650200658107),(1593,8486321976872633163830),(1597,1666466566462398514),(1601,1094477526137757862),(1602,1139514622124392616),(1604,118207634620554),(1605,139100906021032),(1608,55497418992198156086805039802011418694),(1609,4722875441310759247934),(1611,8781695141208057626792),(1612,1139544862318362829),(1613,8929061901822569136274),(1614,1089998115900416135),(1615,9187519002281500024982),(1616,136901546647641),(1617,136905572950073),(1618,138542827675707),(1619,15772475614),(1620,1414189110893436978),(1621,136903762043084),(1622,8523395679932774801543),(1623,8191340768108727459987),(1624,71939646596776410427867342),(1625,136903761952921),(1626,16175161566),(1627,9298280542513911234761),(1631,1139547610493149365),(1632,1139539913106481325),(1633,1139544860908806325),(1634,1139547609687875765),(1638,1612416766616059942),(1639,9335174031209408135340),(1640,1135041812513849533),(1641,1139540462862180509),(1642,1139539913106366621),(1644,1121523315305275561),(1645,9335174030111171870889),(1648,623997044361407791259610415304),(1649,842273747645841542),(1650,842273747646120104),(1651,8523238036351483216022),(1652,9335174031210750632136),(1653,1067475172176052429),(1654,9335174031209609765079),(1655,1044962122311327951),(1656,12886425663),(1657,1094495120403939478),(1658,1121530462130856089),(1659,1094478076094898330),(1660,1121529911972421813),(1661,73148203431966121018384589),(1662,76473339799274552521515208),(1663,9335174029561080512725),(1664,1842071214915747880),(1665,1121528814004134022),(1666,921139219441970303187357958226),(1667,9335174016365196017848),(1668,1139544861915488429),(1669,1121530463204868153),(1671,9187568539678377894089),(1673,76473708738656327737770163),(1674,999917324843245639),(1678,1612398074985767010),(1679,121510599155912),(1680,1071983718196101225),(1681,63140926257734053179022696360545189960),(1683,8966117537701804040339),(1684,1121529913046376658),(1685,1121529913046393045),(1686,1094502817254269129),(1687,8966135553199758000274),(1689,34457669766817254566592530),(1690,8892402627796627038377),(1694,38689795660254836148535344),(1695,71939609680763667063554182),(1696,8781695141206782566535),(1697,1089990971155439762),(1698,1040450275608486035),(1701,9335169527061703000269),(1702,1121523315305160857),(1703,100067437764751),(1704,130306356682952),(1705,1121530463137489065),(1706,626472622208523650349258932396),(1707,316949224232488240312916361272),(1708,508963938672173104),(1709,12618090910408166268950),(1710,12618090910408166268998),(1711,111225898316026437949849648),(1713,130873009199294454394388522),(1715,1139547609419407541),(1716,1139547609687883957),(1717,9335174031760506552529),(1718,4722789854223926640666),(1719,1094495120404390089),(1721,1121523865061171369),(1722,9335151511563211866289),(1723,76473745663680117640462504),(1724,1135041812513890484),(1725,76171514204269013099806900),(1726,16107610289),(1727,1094503917571096746),(1728,114852675792881974466011165),(1729,1071983720074961031),(1730,71939277598836294445219982),(1731,8781618566815152193671),(1732,1058448728715903115),(1733,83022993629238),(1734,36573289906100810423828520),(1735,11806479223652350410805),(1736,114859759342597481028894773),(1737,213309618290737),(1738,13429788193594314203180),(1739,11806492703664504217625),(1740,222105711312945),(1741,999919527894007995),(1742,1139531114798727325),(1743,8966158069548157419667),(1745,133605831155925),(1747,1071984270166769763),(1748,1094503917571219669),(1750,981904030141407378),(1752,38689094629935190389702730),(1753,1094478076094881962),(1754,589330491430653589614803370122),(1756,1121529913046163637),(1757,7708187196958688130282974318657616),(1758,103366643761299),(1759,8892402629995650326701),(1760,9335052420824927109274),(1761,13651113095330338922551),(1762,1121523865061097589),(1763,8191327264457341853834),(1764,114912791191752),(1766,6899906535768877908119),(1768,8966135548799832473746),(1769,130304208887976),(1771,1094498968963571890),(1772,1094498968963571893),(1773,6125441223305713281887692984041478),(1774,73450582456316567458594962),(1775,4612104892779514462257),(1776,8781690634857772138630),(1777,968391031765778567),(1779,73147133372170714242826386),(1780,1135009371148263485),(1781,8781690629910171271334),(1782,1040455773166624934),(1784,8523413693780991590534),(1785,73148498426729117535846534),(1786,119311173255368),(1787,423388948413816894),(1788,9335151499467107565724),(1789,139102919409821),(1791,1094502817254269082),(1793,963870386017198219),(1795,101167352037514),(1796,1089992620221554834),(1797,16175055055),(1798,9187564047074940698790),(1799,999912927065718923),(1800,74962293218733703799570541),(1801,1121523865128444088),(1802,127007553347719),(1803,8634058074443668545626),(1804,1049465171377447046),(1805,13651113095330943262770),(1806,9335174031210079281335),(1807,102816753819818),(1808,76473487157030168680571050),(1809,995415378779332754),(1810,626472924550663524250682196175),(1811,3394597274164025352214),(1813,1491007),(1817,73450914358082912417685654),(1818,64986662719836433367130265),(1820,1949911),(1821,106115288719532),(1822,113261912113215),(1823,1116978479696125980),(1824,1117012564556595289),(1826,626472924476808980763803721880),(1827,1085494518353567920),(1828,616567590146589204267715207318),(1829,837755298839748666),(1830,1139543212648366256),(1831,601708380518645410685210747014),(1833,1589834447854387250),(1834,1572927),(1835,1058473471284658342),(1836,9335151511563211866284),(1837,118210855911559),(1838,73146948904731627220058258),(1839,8191282208666905821318),(1840,1139513522210095274),(1842,119858981978175),(1843,12885418039),(1844,1139540462124204220),(1845,9187577558973266985127),(1846,623997044361407791257462669479),(1848,193521630543951),(1849,12765628834750780792858),(1851,1139516821147680944),(1852,1135043455740772441),(1853,1121528814205984944),(1854,74962293209714411527602344),(1855,16913219677),(1857,8892393620597372297385),(1858,9335174003719671251113),(1859,1139544862318485692),(1860,9187564043226314096808),(1861,569519521387309359251695526038),(1862,1139544860908757149),(1863,9187460452737296728210),(1864,131957033476281),(1865,1630362445917470779),(1866,1094503917571219657),(1868,15503966415),(1869,16913465473),(1870,9335151509361906786461),(1871,1076488417939357864),(1873,100615448576138),(1874,1121523865061171383),(1875,136353804386393),(1876,1949851),(1878,134704335896755),(1879,963883580156223566),(1880,70428415494743934782554318),(1881,1053959970750283865),(1882,1089954680358510679),(1883,3468280653921995063325),(1885,1044952773643403353),(1886,9298158927726081425501),(1887,1080977172481056822),(1888,8006850813222993854616),(1889,119311374590104),(1890,1441187619047702584),(1892,13208386729564038815782),(1894,8781708645408594673806),(1895,74960522106096258035064984),(1896,4612104892779514535976),(1898,13208337187767973437495),(1899,1949915),(1900,103916131229846),(1901,606663767453115159190724329614),(1903,9298194954321929101383),(1905,101167351849095),(1906,75264524637588223847489704),(1908,14631010397),(1909,9003105614086855344295),(1910,6936839127603273488371326264623110),(1911,1121523863249158325),(1912,1121523862846480534),(1913,1139543762806513837),(1915,999899732926161038),(1918,13355924648408021327914),(1919,1558295504352665629),(1920,74962440810696296556298390),(1921,842259452384067718),(1922,126449676312647),(1923,103366643605651),(1925,9335137998014611202235),(1929,15973703895),(1930,9335169527061702738093),(1932,1135041812513841332),(1935,7626800101776549144912080545464376),(1936,986403781008244890),(1937,1099011914909573335),(1939,8191345281055143190685),(1941,6899906535768945041562),(1942,1094478076094898346),(1943,896317493198766215),(1944,1094477526137757831),(1945,6899911046515666509959),(1947,1080992568866226382),(1948,9335169527061367193780),(1949,76473708765672976156090523),(1951,136903225057464),(1952,9298262511619103187123),(1954,76169411027718040785748122),(1957,37783396492988639789695036),(1959,9298280542513239957673),(1960,9187568552321285021865),(1961,15973671119),(1962,9298280542513306992820),(1963,1099011915446182035),(1964,11437499272096421175318),(1966,1094495120404078731),(1967,8523368657784717525126),(1968,616567892008974100318041473176),(1969,544997683627565111),(1970,1826902),(1971,1035941176207327271),(1973,1139547611231748280),(1974,1139544311555645621),(1975,15436529703),(1976,9335174024610325127337),(1977,15703957547),(1978,8966176069101918019757),(1979,11806492730053186011196),(1980,9298239962829606625341),(1981,93694038682141518159069203),(1983,1121523315305357481),(1985,1099011913835569335),(1986,4169256924874063159318),(1987,1076485117055426698),(1990,828762947891437703),(1991,1040432681274515591),(1992,224308761436232),(1993,6863017558368784269427),(1994,36271648864101102483046444),(1995,1612345848116297783),(1998,1914089222441812010),(2000,5132051341127333068558416144195767),(2001,1121530463808970936),(2002,37783101309056862575353898),(2003,1121529912375124149),(2004,9335137998015349260457),(2005,34155253821948813988233265),(2011,1139547611231649980),(2012,136351656190009),(2013,4722789871267766296605),(2014,891425031574052344718489354278),(2016,111225898334040836727963696),(2017,563001636642553918),(2018,8043708243427744768027),(2019,9335174031210683621558),(2020,950361788171845811),(2021,1139544311153205436),(2023,1089998668676251814),(2024,139104060121269),(2026,96723215973956399202287676),(2027,9335137999664952344752),(2028,61147003124512628533347499553137000528),(2030,9335174031207529119901),(2031,626472924366146514227314466984),(2032,1139544311555612853),(2033,13429788193594314154028),(2034,1121523314298642585),(2035,316947410622438425180424880170),(2036,7261399777570449922909246547361830),(2037,103916131229862),(2038,563012082137047099),(2039,122607896027314),(2040,9150404801458388541468),(2042,1071984270166507591),(2044,138553095553086),(2045,224306613780509),(2046,75264229273503114548084790),(2049,1004408832393666729),(2050,3283912300072813297704),(2051,13208332681419566997559),(2052,9187573052623585460403),(2053,122606016217116),(2054,1121528813870096557),(2055,85770296107069),(2056,2064513),(2057,16643727447),(2058,15089999668772650590265),(2059,16912711773),(2061,16107814993),(2062,963872585039945786),(2063,102816485367922),(2065,121508585685149),(2066,9298262516566905512115),(2067,9187577548526832779416),(2070,83568722632727),(2071,10201276503),(2073,508958439301955644),(2074,1139547609419391129),(2075,76473745663672971553325268),(2077,1572993),(2078,9335137985368885264541),(2079,71939646596776408078753959),(2080,136343804387383),(2081,139104126632042),(2084,6491118844266153752437047683317774),(2086,1121528813870317752),(2090,792357796324418884869007327288),(2091,138542827675677),(2092,8707655931444491026493),(2093,9187564034979037544632),(2095,76171514118679177689751721),(2097,421970740470230873575832562115997887414300),(2098,9335174031210683146397),(2100,38689869402176441069002778),(2101,14966014030),(2104,13872496536164938293303),(2105,1094478076094881946),(2106,1139543212648005808),(2107,8929246551057766998185),(2108,9150512902143969075257),(2109,1121530463137374361),(2110,1139540462795194525),(2112,9335174000970690699378),(2114,1139547610493157490),(2115,9003105606937009922230),(2116,9187573055923462537397),(2117,1824007880823758854),(2118,9187564043223831052456),(2122,128105185681579),(2123,13208386729564038815799),(2124,4722875441310490812478),(2129,103366643761309),(2130,2031745),(2131,9335151511563211907253),(2132,1094498966950027442),(2135,16913399937),(2136,1080992565912535083),(2137,1116994972370542650),(2138,1966209),(2140,8560118009301033877543),(2144,9335101946125633388713),(2145,1139543209829400749),(2146,76473745668169972097417368),(2148,8855473044873370263623),(2149,1117005967486820430),(2150,1135020366264770638),(2151,1135039057962598493),(2152,12987624804170586636380),(2153,4746623651983399795855580090941575),(2154,1135024764043100249),(2155,1117012018358452376),(2157,871584749913088801013112750172),(2158,1035911484024758359),(2159,9298240005716868702286),(2161,58337570707452373815853210),(2167,316950433269073898224575283262),(2168,1135035761441079339),(2172,8523395679932774998166),(2174,76473745663672971553079447),(2175,9335115471768325095592),(2176,74961592138866218084008086),(2177,76473745663680668939780263),(2184,981886983817895994),(2187,119310837670039),(2189,71939277553795349764784262),(2190,131957301584040),(2195,126457193234599),(2198,963856092365529116),(2200,9298275991629310173273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268446186c910f5 0x36e6788ada81a3 0x3f658181fd1669 0x222a081c8950011) (w 0x11c3fd42918e6a 0x2aa430a8a4c88c7 0x152e17b8f7688d7 0x171e23785531885)) (q (w 0xa3a2e5c515172d 0x24944fb428fa196 0x5240608aa88c2b 0x33dc0288f028cff) (w 0x36c43046879e5a 0x2c3c14740db90b2 0x1c341fc84d10242 0x2d9c1fc80db01fa))) (q (q (w 0x13e402384d101a2 0x36e2e58533158e 0x211c40c8ab71399 0x2f8a07ec1c510d6) (w 0x20846918b690912 0x2b6c4bf8355116e 0x7145888ad70dc2 0x1bc655e86690c3a)) (q (w 0xade1fc82b71661 0x71455e85f90de2 0x134438680fd0ffa 0x2b1c27a839b1612) (w 0x13e409085cb0a66 0x3f628a80db0d76 0xb7c0fe80bf16a9 0x36c2318b0901fa)))) (q (q (q (w 0x36e27c85cb0a66 0x200a07ecba916a9 0x36e27c812301b6 0x274434a87910a59) (w 0x253c4de87ad0fc2 0x1b9425982c10f06 0x14b60e285c106e6 0x1eec3f08dbb17d5)) (q (w 0x17043d787a9128a 0x2742372c1c507d2 0x14b41fc86e5171e 0x21a442b886310ce) (w 0x14e4268885910c2 0x27e4343452d81a2 0x408a372c67f1606 0x14b435d85c70c62))) (q (q (w 0x1c4c02384f901b6 0x171e28a84f91612 0x3440908a17051d 0x2d9c1fc86e50e1a) (w 0x134429685c7158e 0x34606d84f9008e 0x27443d789451ce1 0x2164430886910c6)) (q (w 0x11bc2a986ba851f 0x206461f89e88a5b 0x7144358885108e 0x22c44f488208b8f) (w 0x1ea477e8873109e 0x147c3ca87890e86 0x2407582a702e6 0x71423d8527157a))))) (q (q (q (q (w 0x1b94073864a8dcb 0x2af426886870b8e 0x11e2073c49b08f6 0x14b40738343017a) (w 0x13e40688527051e 0x39e268804701b6 0xa3c0738631173d 0x11c06d84f90a4e)) (q (w 0x912073c51509a2 0xa3e0fe8b3b028e 0x39e27c810f01cd 0x218c296c5c109f5) (w 0x2164430886910ae 0x1bc633f86868dcb 0xc240dc824d2171 0x28f43ca87430e22))) (q (q (w 0x1ff409a85852036 0xcc49281730302 0xa9415381d914ce 0xce55e80e30242) (w 0xca37ac1cb1ab1 0x1c3426886e51b72 0x134437286f10862 0x7141e985208de3)) (q (w 0x2af453383d3a036 0x4d2385c2ad0e1a 0xb5c6dc870b19b2 0x1bc626886e50de2) (w 0x36e4343870d0065 0x17c38781ba8067 0xa9c533811f02e6 0x1c3407181c5017a)))) (q (q (q (w 0x2af426880330cfe 0x1f8c2ad403388f6 0x118635c846108ce 0x3f60fe80fd15a5) (w 0x1bc4230810f0065 0x34458480e70dca 0x36c27c804709a2 0x49c14340339006)) (q (w 0x13e4091803281a3 0x39e07185748067 0x36c01985f71c71 0x36e28a8b308067) (w 0x2a9a230ccb50065 0x1114598446784ae 0x289c07345758882 0x1302378c0090dcb))) (q (q (w 0xa9415582d30b5e 0x16ec37288f285a7 0x12a459882d30c62 0x15d407181210d76) (w 0x15d427a83b9075a 0x6a4584846309f2 0x3e0a169c5150066 0x16e2260c4410896)) (q (w 0x17ac3ef861115fe 0x13d41d683b90766 0x16ec0c286f08c63 0x2cc454e84230c56) (w 0xab453288d08dcb 0x1bc60e280e3054e 0x47c004810f1e0d 0x2142073c0e301ce)))))) (q (q (q (q (q (w 0x72c385c8a9027e 0x39c02f81bf0376 0x1c443788173030a 0x21d2378c1c50df6) (w 0x1c3426886f10fce 0x11ec24d85c708f6 0x1b9655e84d10dca 0x1bc6598862b1539)) (q (w 0xb4c27c86310dc9 0x13d423183ad0772 0xcc58481a90aea 0x3d82318c4f90246) (w 0x11042258cf91596 0x18c628a86308dcb 0x1182387c5eb0ef5 0x11ec3f344618a2a))) (q (q (w 0x218c2688cf105be 0x13e4023846110b2 0x18c401981a91612 0x1c3c59d8b6285bf) (w 0x16ea230c5eb0fbe 0x1bc469380c111aa 0x42c55545bb88d6 0x16ec07e85af1e5a)) (q (w 0xee458484f90d76 0x130427a8461075a 0xcc16981a90c62 0x3cc449988d481fb) (w 0x1ae42dc85d91676 0x13d41dc83ad01fa 0xcc16982df0982 0x1b0400b40338c62)))) (q (q (q (w 0x262a00bc1c510d2 0x256400b81fd059e 0xb4c318803304e6 0x153200bc4f9008e) (w 0x7143f640339d2a 0x1c8c04a8c5e81fb 0xfe437d8a830c76 0x42e0e284d115b6)) (q (w 0x6a60e28a511111 0x11d486d847b1809 0x2b6c1fc88ed0f12 0x22c2167c1c5134a) (w 0x134412b82cf1766 0xb4e64988ba859f 0xb3c40142df838a 0xb3e4d284d105be))) (q (q (w 0x11ec2478c05102d 0x21d456d83f90fce 0xb3c437887310f2 0x3452167c9a509a2) (w 0xb3c0d442df815e 0xb3e3fc85cb09a2 0x1fb40e0827108cd 0x211c4408f6705ea)) (q (w 0x7144d2886b1112 0x71415b8ada84e3 0x1c42438746856f 0x15bc28f806300c2) (w 0x25140de8929046e 0x1d04470896b08ce 0x4fc18487390e7a 0x201a230c1c504ae))))) (q (q (q (q (w 0x269426882b7856e 0xcb413886b91006 0x13dc1d983b91626 0xb3c00b85331846) (w 0x269428a82b684e3 0xaec2458d8c856f 0x1d0c46c83050cee 0x1e543c681cd039e)) (q (w 0x15a412b8e711ab2 0x228c437889b113e 0x2c4c4d282b7106a 0x14cc61184f70736) (w 0xb3c13881a9002e 0x324c42842b789a2 0x134413881a9056e 0x12a20d4c1c5134a))) (q (q (w 0x1af43cc84b305be 0x39c43c4875d129e 0x7141b9851507d2 0x6a638681a884e3) (w 0x1cf215bcaf9002d 0x211c7b3891508ce 0x41e444288810ad2 0x299c23042cf9112)) (q (w 0xe6c26888bb1152 0x2eca16fc9a5059e 0x134416f880d04ae 0x1bd216fc9a5059e) (w 0x214c42688510ad2 0x13dc10482cf05be 0xadc00b84d10aea 0x145458989a50352)))) (q (q (q (w 0x22120d4c70d0ffa 0x7144448f63172e 0x2b6c34e8c0e8413 0x95c5d9889f1162) (w 0x13441048b9705a6 0x6a46038339134a 0x8263fc81c5002e 0x1ce439190630609)) (q (w 0x23b437d81c70386 0x222483c8f6705ea 0x42c40142b7838a 0x26942798257100e) (w 0xadc4068533002e 0x269407f868d008e 0x11e00b82090352 0xfe456b843b1505))) (q (q (w 0x212c423884f15b6 0x269427984d1008e 0x11e0e280170352 0x23cc5c3871701cd) (w 0xa9c1528c650d76 0x11c073c2db01c6 0x11e00b81a908c6 0xfe456b847b0f35)) (q (w 0x714435887315b6 0x2852019c86f0066 0x14cc439810b0242 0x39c00b410b90d6) (w 0x13cc26880330216 0x21bc4d2846309e2 0x6a40238c07108a 0x71447a4033802e))))))) (q (q (q (q (q (q (w 0x1c3428a8032808f 0x11e4da80468067 0xb4472c8d7503dd 0x2e5c268804681cf) (w 0x243a023c033024a 0x3db427b83b30772 0x1aec29985750bee 0x11c085c01705a2)) (q (w 0x11e58984630066 0x168c397862d15d9 0x71456c41a98b5e 0x406c4f187f883df) (w 0x82665a880d0fea 0x308c6fc863d024a 0xb4426880470352 0x5c01984630d76))) (q (q (w 0x11e28a80330246 0xade2e78e6916e1 0xb3e7b685a91fa1 0x195413882fd109d) (w 0x42c5cb80e70f02 0x13447328e3d1626 0x118c0238033002e 0x37e431e820884e3)) (q (w 0x2c8413881a91846 0xcc16884d10d76 0x14542318047002e 0x2d5a019c0330246) (w 0x126c094404782ce 0x82622286e48353 0xf4a138c7a30b8d 0x3daa169ca670f46)))) (q (q (q (w 0xb4c09a85891d06 0x1a8c16a82d90766 0x8246fc84f7055a 0x193c231820989a2) (w 0x37e2169c0170066 0x118c2ba82df990a 0x2c4c00b80330c9e 0x1a4422082de865b)) (q (w 0x1c54565827d065a 0x193c23182d30936 0x82213ec0170066 0x118c13e83470c9e) (w 0x1c52104c0170066 0xcc10481b70352 0x145434841a9802e 0x2c4c6fc8a9d0882))) (q (q (w 0xb4457683b91956 0x193c23181a900b6 0x14920d4c0170066 0x14cc4c183470192) (w 0x32ac34085831fba 0x4d20dbc64f05b6 0x12ec2eb85a91c3e 0x13cc7ee8ac9036e)) (q (w 0x6de16d8c070c9e 0x9ec6e9810918a1 0x301c7ee8ac9036e 0x13cc27882db062a) (w 0x118c019864f0352 0x38d45484033802e 0x144004818b1e62 0x2c0c4fc8cf71e5a))))) (q (q (q (q (w 0x6a635d83890d42 0x14667b80511e59 0xcc231867f0205 0x118c0d486bb0bee) (w 0x154c53a41038066 0x108c05386a1104a 0x40c0028007136e 0x29e28a80330d76)) (q (w 0x11ac12380cb0951 0x3dd2081c1fd017e 0x2be408141a985b2 0x29c00b84c11626) (w 0x33da081c03308c6 0x118c08182db01c6 0x2932081c0170066 0x4d45678aa9028a))) (q (q (w 0xeb42dc8af7030a 0x130457c84f70772 0x1ae400b80330352 0x5141678288836f) (w 0x3047988aa91c66 0x6dc16d86871e5a 0x5c05384630206 0x2c4c08540a78066)) (q (w 0x118c02189b5172e 0x4240e280a70066 0xb4401981fd054a 0x145400b80a708c6) (w 0x32d46538fa08207 0x408c0db410b8d76 0x118c0fe81030216 0x29e0198017014e)))) (q (q (q (w 0xb5416c828f0269 0x108c33f800900a2 0x91a081c64f1f06 0x2cec38a810b9752) (w 0x3e0c08185330352 0x118c3278e1d03fa 0x5e00b8033014e 0x1162019c1c50fb1)) (q (w 0x71429140a7838a 0x6de0e284b48207 0x1482104c1c50965 0x71428e427d838a) (w 0xb3e0e2851a851f 0x117a169c1c508b9 0x71422d42df838a 0xcb60e284b8862b))) (q (q (w 0xf2219cc1c5078d 0x7141e543c7838a 0xf2e0e2898e8793 0x2c921e9c1c515a9) (w 0x7145944459838a 0x11760e288ee88b7 0x2c4222fc1c50df5 0x71448c4461838a)) (q (w 0x119e0e286b688c7 0x25d2198c1c50661 0x714615446b838a 0x12d60e28b1e8967) (w 0x30a225cc1c51859 0x7145c244c1838a 0x13e60e28c9089eb 0x23da197c1c5065d)))))) (q (q (q (q (q (w 0x714179451b838a 0x6560e2819485e7 0x23ea28ec1c517d1 0x714580451f838a) (w 0x148e0e28df68a43 0x1b822a6c1c51399 0x7143f245a3838a 0x16ee0e28f4a8b73)) (q (w 0xbd22e3c1c51639 0x7144ef42f5838a 0x17660e2860e8b97 0x165a307c1c51f49) (w 0x7142614597838a 0x18b60e28ae88987 0x2ee2318c1c51fd9 0x7147dd467f838a))) (q (q (w 0x1a460e28fe68d0f 0x28d234ec1c51f85 0x7144bb46a1838a 0x1af60e2894a8d6f) (w 0x4342370c1c51ad9 0x71486d46e5838a 0x1bd60e28eb68de3 0x54237dc1c51ec5)) (q (w 0x7148194151838a 0x1c5e0e290688e27 0x10a253c1c5094d 0x7148774043838a) (w 0x153e0e2854e8e6b 0xdc20b7c1c502dd 0x7144f34371838a 0x1dee0e28b148eaf)))) (q (q (q (w 0xba3c0c1c51a79 0x714529402f838a 0x9960e282648f07 0x355a3c8c1c52131) (w 0x71447e479b838a 0x1d9e0e287668f47 0x12ba3d4c1c51b61 0x16c46041c5838a)) (q (w 0x12be36586c11172 0x19723d7c5891ae5 0x35ec3d7465d84f6 0x16c098858904fe) (w 0x1f663bb82d28f73 0x18e2015c0370055 0xa479740378216 0x18e609f89f28217))) (q (q (w 0x217a3f1c221199d 0x6d23f2c8370572 0x12343a841b5803e 0x2afc2b047ed8912) (w 0x15922b0c58519b2 0x5241a08ca70a6e 0xea430248258bea 0xfac3c487bb04fa)) (q (w 0x144c0608ab28753 0xf9426a827c9173 0x2346292858c9183 0x6e246ac0ed1e55) (w 0x17b457848ed82ae 0x23ce2ee8dbe91df 0x23d65c181a711dd 0x23de00287f314e9))))) (q (q (q (q (w 0x1bfa47dc51321f1 0x1c4482446ff91da 0x2d6412448ed8e86 0x9e423b868906be) (w 0xb3a1afc3470936 0x1b1c2408463128a 0x23f619082d2859f 0x1182487c0f31b11)) (q (w 0xbdc389491992fe 0x24960bd84b48e27 0x22fa49ac2c30a95 0x398245fc6c7095e) (w 0x28124a5c13519ca 0x356c43749558a22 0x7ec04082aa92af 0xbc408784ca8103))) (q (q (w 0x7f429985071a5e 0x9dc12342f199ee 0x25660a385608a0f 0x33dc123819d1581) (w 0x25d60fe8aa91556 0xf7c1ec85f30419 0x3cc41168248841b 0x8b605e80ef0a2a)) (q (w 0x25de87e8ced0e29 0x91a4c1c40503dd 0x3cfc251426b84d6 0x184c0b383470d12) (w 0x18624c5c6b90b12 0xb1e35c8589058e 0x1aa24c7c4050659 0x17b465849a18442)))) (q (q (q (w 0xeb41c949a58afa 0x1dae3b586a8875b 0x62c5d880030da5 0x26de70f89ca8da7) (w 0x13824e4c1e910c5 0x32a414a889d1952 0x27363c28e7289c3 0x27460c580550e99)) (q (w 0x277e40b809b1089 0x278e413809b10a5 0x279e3fe82f51019 0x1a021d3c3a7134d) (w 0x27ce5a789a79d62 0x2b8a1c9c0070725 0x622502c5db0b9e 0x1774669418993a2))) (q (q (w 0x2d0c66d853693a3 0x285e2c489a30bda 0x1ac5528087023d 0x28be05a8007000a) (w 0x1802519c99518c5 0x145c35d4a3581e6 0x25e43544a378bde 0x294620282de947b)) (q (w 0x294e18289950e71 0x326a535c5cf1cd1 0x2dca53ac0050176 0x1aaa2dac5b50756) (w 0x1774459870f033a 0x2a6e51b87fe8e1f 0x156a553c2631031 0x119a2adcb4b06b6)))))))) (q (q (q (q (q (q (q (w 0x41e44354ab3937a 0x28cc4de891e956f 0x137433f491f88ce 0x2af63bb82de8cff) (w 0x118255fc1cb1465 0x86c31b4ac191f2 0xe2c7904ac9844e 0x2a7e54f8466959f)) (q (w 0x186256ac4d70e55 0x3bba56bc5810bda 0x2ec44a64ad98442 0xd1c251494d8316) (w 0x2bc613d831295d3 0x2c6a57bc7ad08cd 0x2be62e086bf132a 0x81257fccb30e29))) (q (q (w 0x1c40f94b018116 0x7ce10581f29613 0x33ea587c3e90205 0x196c72c4b118a1e) (w 0x56c3794b158266 0x2c6e1178fbc8de7 0x285a58ec76308c5 0x173c3558f391192)) (q (w 0x14d42c0893b0262 0x35e48264b1f8a6e 0x353c1ef4b219f46 0xdcc54f455f8abe) (w 0x12fc0448426953f 0x42a43f74b258882 0x7e409985eb0712 0x1e0e4d58782964f)))) (q (q (q (w 0x213c20283730659 0x1a6a196c84b108e 0x11fc3a8469b9232 0x1f5c57a491988fa) (w 0x25f46ad49ab8e72 0x168a4bec4830206 0x118a57ac6c109ce 0x146a3ecc3270fb2)) (q (w 0xad434d4b2985f6 0x22dc26e88388d37 0x2bde57b85a0965f 0x2cd6433825710ad) (w 0x2cfe487818518b1 0x26ce09785dd1365 0x6e25a1c1e90969 0x96440641b98396))) (q (q (w 0x26c4be4b4b8fea 0x219642e881510ca 0x28c236fc6df1665 0x27144ea4a318716) (w 0x152a07cc00701f2 0xb406646df8dbe 0x2cce16d90a2805b 0xa9c4e580531c0d)) (q (w 0x2d5616d8b9e969f 0x37e2539c18514e5 0x95411b4b59888a 0x2d861a3847696bb) (w 0x3b925b1c5f319f9 0x1c6443e4b679ea2 0x21fc44388831102 0x2da61568712910f))))) (q (q (q (q (w 0x1a125bbd025204d 0x3c642148b7b887e 0x11d45ff83149707 0x29e25c2c0fd12e6) (w 0x25f44364b878396 0x72c43b886f102e 0x3aec50d85670c0e 0x10a4bed03b0206)) (q (w 0x356c4014b8da16a 0x29461938a50971f 0x21dc4abc95710d9 0x2e4e559860690ef) (w 0x38925cdc0bb19c5 0x17b47064ba78bde 0x3ae0758f2a975b 0x22725d8ce1b1009))) (q (q (w 0x22864508bb59c36 0x3d025dcce1b1071 0x44a582d025160a 0x1642518b770892) (w 0x3cc05680bf05ae 0x162409a85871736 0x7d411e81fd1eaa 0x2c845b38aa28893)) (q (w 0x2a8e0fe823d03ea 0x1f6440044498892 0x1f2c4438b21900a 0x2c125b3ce5501fa) (w 0x1a1455182d700b2 0x3d542c481350892 0x3cc11e81f503fa 0x40ec5b344499736)))) (q (q (q (w 0x28862888a209547 0x3f3c29a88b31546 0x2aec34f8ba7222e 0x2fc04a82a71666) (w 0x266255dc47b00b6 0x17bc36949998a22 0x1f2c59088870a2e 0x2c2c4cc8e5501fa)) (q (w 0x2aec14d8185163e 0x40ec341847b1496 0x16c09785891732 0x2fc0798449146a) (w 0x2540fd81fd03ba 0x2e6c0018241047a 0xf641f1897c8537 0x23415682a700aa))) (q (q (w 0x25143dd8a6710ee 0x3f4231899512e6 0x3cc033903b1caa 0xf54454444988f6) (w 0x1b2c44988b1113e 0x7742248043117e 0xa6c056823d012a 0xc1a5847b03fa)) (q (w 0x10a1eac0bf1736 0x395428d4449a15e 0x3342369c3e32076 0x1b4c73b83131382) (w 0x163679f858d02d6 0x232369cc510891 0x40ec72a887714ce 0x1545a782ad0da6)))))) (q (q (q (q (q (w 0x19c0fa858d07b2 0x3864342829b01e6 0x25412083d50d12 0x2e6c001823d03fa) (w 0x3954231458d817e 0x39dc8574877a076 0x231c09a804302d6 0x1a242c6877710ee)) (q (w 0x3cc11e81f507aa 0x28d21eac29b1736 0x8f475284492182 0x1cd22c6c29b1736) (w 0x40ec72a851d0a32 0x189c294871e917f 0x1f2c4008eb50c4a 0x40ec4bece5501fa))) (q (q (w 0x163423d8bf71d66 0x2fc056823d03ba 0xf561ea847b03fa 0x178c0d786d303b1) (w 0x60407980490706 0x16417681288093 0xb5c0244059834a 0x3cc02c8057146a)) (q (w 0x122176c18100ce 0x15c1768129059a 0x28d409a818100b2 0x19c1ea85f5168a) (w 0x3cc056829b03ea 0x1260fe85371736 0x2e6c079823d21c5 0x256414d8f3680af)))) (q (q (q (w 0x14dc5cd800300ae 0x400a02cc0bf03fa 0x15c02c905f05a2 0x5ac75d8aa280af) (w 0x111c1b484a280b3 0x5c6344868302e2 0x2ba4813831d17dd 0x25f475942ed8cf2)) (q (w 0xbb4342863d1546 0x40ec02c81710b16 0x14dc00186b91a7e 0x18f445f90d5146a) (w 0x286c75d86850ace 0x34fc551847b1d66 0x2fc00180950d72 0x435202cc537015a))) (q (q (w 0x3abc50d8eb317d6 0x5c681d8e551566 0x2d3481d8e5508e9 0x6042b380eb02e2) (w 0x158451a81351eaa 0x2fc00186bb0bee 0x15c02c8537015a 0x9045cd829b0092)) (q (w 0x7740fe81f5047a 0x189c20288a08093 0x1662a7887e80af 0x20243fe8b6914e5) (w 0xa6c02481850da6 0x2882024cb9b01e6 0x158451a8b8316ee 0x7d40fd86bb14c2))))) (q (q (q (q (w 0xa6c0018241047a 0x3cc4aa8537015a 0x2fc28888ff0e9a 0x1265cd804903fa) (w 0x10aa075c4d90b45 0x72c43d41718886 0x5c4342429b917a 0xe3c29b42ed9a86)) (q (w 0x200a1b4cded14f6 0x72c7e043d5880a 0x158641188211052 0x3d522c5d00f101d) (w 0x7c22c6c2770b12 0x9dc2c6824919ce 0x1240fa81fd026a 0x163608c88c683e3))) (q (q (w 0x10a224ca2b0891 0x112413985e39d36 0x189e08c8a5a8893 0x112431382730b19) (w 0xb4480181348893 0x178c2c6c44903ea 0x7c6224858d03e2 0x3fba224cf070011)) (q (w 0x46452c458d83e2 0x16340f8826f04d2 0xce363803283e3 0x9aa134c11d0491) (w 0xfa4757426b83ee 0x3a6c1b8426f9436 0xc4c0f882ee86e3 0xc3c80142ef84e6)))) (q (q (q (w 0x1d62177c13505de 0x16367b8815f008e 0x273a134c27304d1 0x42c445882930a52) (w 0x1b2c25788631152 0x47428381dd0086 0xc4c1568f7100b6 0x41dc2db81f104e6)) (q (w 0x39ac881863d0d3e 0x3dc42c6831304d2 0x7c409a82ef00b6 0x430c40741f184e6) (w 0x7c402186c1171a 0x1f7c1fa41f184e6 0x177460e86170d56 0x74435c85170bc6))) (q (q (w 0x9a417085e284d3 0x1acc2e5880c84d3 0x59430c83e30086 0x4d40e9811d0492) (w 0xd1c28a8ea70d72 0x4760f882691c76 0x7c408e89b50085 0x7c68528042823b)) (q (w 0x4044021426980b6 0x1ad4857426984d2 0x3e5208ec269023a 0x9b4844426986ae) (w 0x194c01b8c6c84e7 0x128a01bc26d03ee 0x3e8c82684471372 0x26c16941f78bda))))))) (q (q (q (q (q (q (w 0xbc2257c48305df 0x1acc02142f180aa 0x163617e87f91caa 0xf7a1a5c4690695) (w 0x11821d5c3e10756 0x35dc32244698e5a 0x382c5c645b78bea 0x53c8938b508bc7)) (q (w 0x178e2f187fe8c4f 0x178e2f1811d0085 0x1aea33cc0490491 0x9c55446b5956a) (w 0x67478346d38052 0x3e1c569472d8102 0x1c04080850e5a 0xc442aa8a4c8103))) (q (q (w 0x14040824b12ea 0x3dc43f408183fa 0x1cec44588310cfe 0x4d418181a905ae) (w 0x3cb470f81cb055a 0x2fb42d7888510d6 0x40ec2c685550a66 0x93435d86b50bc6)) (q (w 0x7f4125824702c2 0x652181c975019e 0x1fd440787f70906 0x65653388010ffa) (w 0x17f433e827908ee 0x4d436982d905ae 0x91c0b086350446 0x65233fc1fd0496)))) (q (q (q (w 0x3b435585fd04f2 0x7f45698d2f164a 0x19f471a8288832b 0x374c2fb81951172) (w 0x4d433f8f2d1eea 0x25d435d80810292 0x18d4111824b02c2 0x16345d181fd048e)) (q (w 0x1aec04086b50bc6 0x3a8a0cac30312ea 0xb6416b8f4501e6 0x2040fe85e30266) (w 0x3fac775814e85af 0xbc2113c131044e 0xbc655581fd121e 0x17d4442871310d5))) (q (q (w 0x1aec35a82ad0bc6 0x2e8c17880088607 0x2ec05f82270606 0xb5c04081fd0bc6) (w 0x1122040c6bb032a 0x65404080510176 0x9e4659802c8103 0x6562758b10805b)) (q (w 0x28f2113c1331c41 0x1caa16bc31b0cb2 0x120408142f18902 0x91633c82448607) (w 0x9122f1c069023d 0x47a2fec14504ee 0x144426546799e0e 0x1ad62c189788cff))))) (q (q (q (q (w 0x1caa396c1cb2161 0xb6c629473b89a2 0x47608e903a8e9b 0x24ba3acc50d0ed9) (w 0x193c319476d8a2a 0x1dd628887749143 0x2a3a0b7c6c102dd 0x13ac6a548bf800a)) (q (w 0x19962878664918f 0x206a37ec50f0df9 0x1b0c536481b8be6 0x152e366854a91ff) (w 0x244a497c5171c1d 0x1b0456a491385fa 0x25662888d9a92ab 0x112208ec11d02a1))) (q (q (w 0x145c2f1415180a2 0x178e3658b0e8893 0xef2017c6c7005d 0x8943af43bd800a) (w 0x1d7e0018894844b 0xea244ac6cd1269 0x1c39b43a98d96 0x1f7617d87dc8e6f)) (q (w 0x2eaa0dcc2f70371 0xbec37a493584fe 0x1e0636587808deb 0x1a6a2bac31b0ae9) (w 0x1b3c36f469b85f6 0x25f62f98a308dbf 0x1dea35fc6bf0e69 0x1b345fc47358d82)))) (q (q (q (w 0x1dee28687d48d9b 0x14ea20bc5ef082d 0xbdc7ea453b81e6 0x157e2fa855e8fab) (w 0x41524ccc007167d 0x1b3c3cd49b985ee 0x1e6e17b88ec8d9f 0x1422364c6c90ecd)) (q (w 0x40ec18345098602 0x9c1a5430785fe 0x1d9e28b881a8697 0x24d2017c669005d) (w 0xbf45a0481b825e 0x24d62f58be091db 0x3f7a34dc6c30d35 0x3ec02546c384da))) (q (q (w 0x1e4636587908097 0x264a29dc5110a75 0x2e447b49938bda 0xb6058802c91ef) (w 0x1cea1afc0b306bd 0x1614299473b8f12 0x28362b48a0c939f 0xa945318b250c6d)) (q (w 0x12040194a2b85a2 0x41e08380928067 0x33ca518c1c30de5 0x107c28689711792) (w 0x28f631e8a6292e3 0x371a4e3c9c7130d 0x360c19e80031212 0xf72525cdf11bda)))))) (q (q (q (q (q (w 0x44b2465c8cb1aa2 0x296628d90d515ea 0x7c45c6805b101d 0x7c4360804283e3) (w 0x1cc44a281028087 0x1fec654880683e3 0x405c23a41f183e2 0x1f2402b871e8e63)) (q (w 0x120c3c340579582 0x435426b881c8e3f 0x1144081827d0906 0x191e328864694b7) (w 0x2dca530c6230269 0x425430845e98bd2 0x290c2e885b50c2e 0x174612c845c8b6b))) (q (q (w 0x1ff440789491005 0x4d24a4d01b0ff6 0x80431d4a438bfa 0x57c59e44238846) (w 0x29ee03b8d3294db 0x2a3e7db8ae516a5 0x22ea551cb351085 0x2aae428887504ae)) (q (w 0x22ea2dac5b51269 0x2d4a559c8890f22 0x23fa0d5cfb70356 0x432c3c34ab584ae) (w 0x276a55dc87f1116 0x221440c88892196 0x135c44549db9102 0x2b9632b8e8c95ab)))) (q (q (q (w 0x29a56acad510fd 0x38242674b05864e 0x27042134b0f8996 0x2c7e86488849623) (w 0x213459ac09b103d 0x21aa59ecb05062a 0x1f0a59fc87507d2 0x218a4dfc5d7137e)) (q (w 0x2d1c0394b4187d2 0xe444744b458ca6 0x14543ac841f1656 0x41e083802c8eb3) (w 0x13e21b5c36b0199 0x37d431b48e9873e 0x2d3e09a86570c46 0x1cac08183e71f21))) (q (q (w 0x1a3e126868e96a3 0x2932082c3550209 0x10142354a4d9e62 0x21c46af887888d7) (w 0x202a5b3d03b10ea 0xdcc19c4b738f86 0x16962e085a496ef 0x21aa5c1c64f1595)) (q (w 0x220a5c6c8310566 0x2a5c3c14b9b82f6 0x5ec3704783a076 0x2a5e0e98ad68dc3) (w 0x21ba5d1c0430ff1 0x22c25d3c81d04aa 0x207254fc89f153e 0x223443788a30ae2))))) (q (q (q (q (w 0x152c5554571a076 0x2b025d5d03b060a 0x2eee202898317fa 0x256c1ef804f1ebd) (w 0x9e47c74905920a 0x268611189a092b7 0x2f2600285151c9d 0x32da5e6cee908e9)) (q (w 0x5d436c4bd38c3a 0x5d612782531b26 0x5e60bc806111d9 0xc525ebc09d1ef5) (w 0x187e3b7896b0c3e 0xe761ce83a50b35 0x55e0ae81570a85 0x23ba2cdc5f31d99))) (q (q (w 0x1c525edce7b076a 0x11ca3f1cfb70fc6 0x125628a8415092a 0x1d4a278c4f11f95) (w 0x130c3508739045e 0x2f8615a817b132a 0xba25f1d0870d09 0x3f840d58fb71c3a)) (q (w 0x2184294885e85d3 0x275e4eb884e97cf 0x244a5f4c4810a35 0x2bf44974beb82f6) (w 0x2fd63b183c895fb 0x24d23f1c1ab0fc5 0x2fde2f585cf1802 0x3bf4020832b0e8d)))) (q (q (q (w 0xe741a7840b0802 0x2b6c2948e730792 0x1eb43b0837316ee 0xf26231878508ce) (w 0x2eb473d815f1d11 0x102e16590728803 0x3a125bbc2cb1b65 0x11e5bb8135008e)) (q (w 0x2dde3278aff204d 0xc7a5fcc2791f19 0x24ea5fecda91d2a 0xecc2634a6b94d6) (w 0x35bc20f83f51b92 0x30162fa8d409803 0x3472605c0430ff9 0x2ec2244c0f8ace))) (q (q (w 0x922610c0f71827 0xf640138a85950a 0xefc04088249853 0x30ae0e08a32904b) (w 0xc18c836521a5 0x16345338a32985b 0x93460580432076 0x15e02b8460985f)) (q (w 0x2a16614801f1509 0x200c4028719100d 0x11843e487199002 0x2094021903b0b1a) (w 0xefc040880b1842 0x20940ee8b88904b 0x20967058bed185e 0xc0e44783031159))))))))) (q (q (q (q (q (q (q (q (w 0x28ca412c5171049 0x30861268b8994ca 0x12d2614c58d0a35 0x43401644b5a1e2) (w 0xc7a016c31f09fa 0x33479f8685089e 0x2c431383ab1966 0x524010834704f2)) (q (w 0x2fe400d8029028a 0x11ec15681f08037 0xedc1da8689035e 0x3cfc18f8e9f03b2) (w 0x17bc021903b07c6 0x43600185f3031a 0x7640d7812105d5 0x2094001818d0086))) (q (q (w 0x2a142f983b1075e 0x4d47368651021a 0x17bc735821f0b6e 0x2c412381dd0292) (w 0x20945fc81450036 0x13220c6c279068e 0xc7c1cb8107005a 0x19440868a85031a)) (q (w 0x87c2db81351cda 0x91c73581dd1d5a 0x51400d85f30bde 0x9e41a38bf90292) (w 0x209400180050162 0xb60728de88037 0x218c43081cb0f79 0x21a2058c469052a)))) (q (q (q (w 0x33c01680b1096a 0x158424185228163 0x132426889950f76 0x87c61685b70162) (w 0x1a142b38e9f1d5a 0x302c021903b0d12 0x1ae42c688251002 0x3b8c00d85ef0be6)) (q (w 0x2c62fa8b3703ba 0xb438985c710c5 0xe5c75684c9019e 0x3cfc1b383370d06) (w 0x384a016c1dd0006 0xb2083c4a31d3e 0x16dc23a84d10632 0x41c1b38683043e))) (q (q (w 0x3b8c59b80b108f6 0x209460580432076 0x17d42f986b90b1a 0x2e22016c01b0bde) (w 0x2c612680432076 0x17bc2c68c0b005a 0x51413b8e06805b 0x1fea016c003005a)) (q (w 0x2fb47594107904a 0x77449283e30a36 0x42c12380cf07be 0x6c03480bb1826) (w 0x1634021903b005a 0x302c05881070a2e 0x15f4602401b8b1a 0x2c63bb8314805b))))) (q (q (q (q (w 0xe62016c02d1011 0xc1cc41079d22 0x934366410d800a 0x72c6028567021a) (w 0x3852086c58d1816 0xb6016810d07c6 0x39fa086c01f1411 0x107c23a82492206)) (q (w 0x2a34021903b0b1a 0x6c45c847b0182 0x1902016c02d146e 0xf8c542802d150e) (w 0x125c0608de30a26 0x146c51b801b1172 0x11ec021903b0b1a 0x308451b801b1172))) (q (q (w 0x28dc021903b0b1a 0xc140e090588037 0x6c605402d8612 0x6360e587808037) (w 0x25d20d7c0c11519 0x2b4c6978089010a 0x449c5b041d983fa 0x395448f85ca83e3)) (q (w 0x2caa175c1cb05fe 0x251c2f14305885e 0x2f46f84337922a 0x27ac6cf80088763) (w 0xc7a1dbc06900ce 0x3a5468f442f8756 0x14541eb8905121a 0x233a227c017067a)))) (q (q (q (w 0x5c2278a251192 0x34d4344444f8bda 0x124c39344698b12 0x242225ac5150636) (w 0x27b456843b7876e 0x16de28a841f12e2 0x822217c33d085d 0x105421745cb92a2)) (q (w 0x11ba313c5151702 0x1454655831f0c8e 0x1b360218e2a8c8f 0x1c9e241809b1c4d) (w 0x25404d8f65023d 0x1a343608a588f03 0x135c2d147bd8b1a 0x25f435648cf8d82))) (q (q (w 0x24262778f268d5b 0x1d42486c9d10269 0x11d428d84d307ce 0x118c4a288c10fda) (w 0x71c12f8a329183 0x294c377810484bf 0x139c231873515ea 0xd6433787a4923f)) (q (w 0xe94488466f82ba 0x1e9620886aa874b 0x2bd2488c259046d 0x1214177495187d2) (w 0x1c16038870485df 0x24624bec279048d 0x12ce22b84b30982 0xf1a4f6c4d108e9)))))) (q (q (q (q (q (w 0x15f42ad445788ae 0xab483a4a0991ea 0x5ac0af8e56950b 0x98c24286c8950f) (w 0x2b4e06b882e951b 0x18a25b0ca671239 0x1b443a581e50806 0x173460487b10f66)) (q (w 0x440cb815b0bf6 0x6fc3508353007e 0x1e8422f87111d92 0xe8423087c908ce) (w 0x39a01fc52915ee 0x110431b40e78086 0xcf448241e58896 0x173658e87988807))) (q (q (w 0x240358d45117d 0x2d6c47f474b944e 0x17d420147b1856a 0x1ece2df8a488807) (w 0x241626984d50da9 0xa4a524c4bb1015 0x2c760f4879d0362 0x208a5adcdd71015)) (q (w 0x1b1c365882700b6 0x2d0c5e58ac097f3 0x2fe44144bcb83d2 0x18bc53146c18d82) (w 0x1b2c4284c05964a 0x2fe4241828e9827 0x304c11a8721128a 0x18e4402428f8086)))) (q (q (q (w 0x1b0604d86c08c73 0xf3c02b8c130c72 0x1aec08f85f500be 0x202c02185170b1a) (w 0x304c360828e879f 0x394a147c0430d66 0x15c732827d080a 0x1ae42888c97051e)) (q (w 0xc41e7901b1cbe 0x39740ee80051e0e 0x2004405812f1312 0x14dc779818102e6) (w 0x19f433d84d10c7a 0x9340998f390502 0x31c4168819b0626 0x24dc0d08bc70896))) (q (q (w 0xc602182270306 0x168c7328bd50fe9 0x406c40087f91016 0x1b2c5ea889e851f) (w 0x406c1478c1317f2 0x3bcc405880101ee 0xc4c79c828109a2 0x4cc16880310336)) (q (w 0x10c11381a1178e 0x120c3b8889e851f 0x12ba1e7cbf90d96 0x118c40e884b0eee) (w 0x83419083cf1776 0x3dc08c84f70766 0x424147858d022e 0x20044058031019e))))) (q (q (q (q (w 0x112c268863d1de6 0x3ce41408937178e 0x66c18981330342 0xc61688043044e) (w 0x24dc0cd864f1d9d 0x3b3a0d0c2d10086 0x10c5e38fb7223a 0x11d2106c12f05a2)) (q (w 0x134475389b51c56 0x430c0d3820d0f86 0xc409280431cee 0x155401541a785a2) (w 0x1aec58980090aa6 0x1f140798117022a 0x4246de812f0232 0x193c6848533155a))) (q (q (w 0xa1c7db8c051142 0x69c556812f0266 0xc409281a10546 0x11a015c04305a2) (w 0x39647e384bb0b52 0xb44021864f0f86 0x26da018c05b0056 0x10c57690270b52)) (q (w 0x11e018853705a2 0x2a1c7bf835d15d1 0x196c22581351d0a 0x14dc29a8ca7008e) (w 0x39da023c0310056 0x4260988219223a 0x1ee226807b011d 0x1a2a047c27b0451)))) (q (q (q (w 0x3a140b3816b088a 0x1ec04781351bf2 0xb4409182a515d6 0x1a2c4ac8b5880f7) (w 0x3a140b3816b0b56 0x10c09a89cb1602 0xb4472c8aed0246 0x2bb403d810900b6)) (q (w 0x144472f407b80b6 0x128c344408f959e 0x1c0c5808f1626 0x293c58082a1000a) (w 0xd14004408f8896 0x4545898ca716c6 0x243c0778119022e 0x23c15287ef15d6))) (q (q (w 0x59c0b5815f02d2 0x112c09a89cb1d0a 0x11c091807b0cb6 0xc401582d10086) (w 0x1a8420289dc808f 0x1b2c44f407b9582 0x1b2c7b786a0811f 0x232c80d8bd48213)) (q (w 0x424428889f122e 0x38ac400880b0fea 0x2bac08c8117194e 0x298c32c805b0246) (w 0x4d474281c102e6 0x1fbc2d585a7054a 0x33144e58bc70056 0xb440188043008e))))))) (q (q (q (q (q (q (w 0x227c48b8bd48213 0x1b2c614411990a2 0x3aec80d87f50232 0x466400880b0a2e) (w 0x23c384840511f1 0x17c2c6807b0376 0x1fe203dc1dd023e 0x1ea047c7f50136)) (q (w 0x44c400880b0232 0x16a4266805d0aba 0x62c2d385ab0baa 0xa840038f0700fa) (w 0x7040848a4f1602 0x59c0b5815f02e6 0x18f409a89cb1d0a 0x11c5318bc7198a))) (q (q (w 0xb44021805b0062 0x35f473b40318056 0x39642d38ea8808f 0x88c7e88e1f13de) (w 0x283202ec02b05a2 0x220444488191ece 0x28aa03dc885108e 0x11a084c65703f2)) (q (w 0x19c30a404780ba 0xed41ec8069022e 0x2fb46aa85e5075e 0x145c01582d1178e) (w 0x11c4da8ea713da 0x2d2c11b40478062 0x10c3fc813f00bb 0xb4c40287790e46)))) (q (q (q (w 0xc475380470642 0x26c42840479002 0x23c02341199046 0x2bca023c0431002) (w 0x1ec80d808f1e0a 0x3a9c0218801008e 0x10c7158031136a 0x10c0478800808f)) (q (w 0x1de4391805c80f7 0x17609f832705a6 0x23e12c8a371111 0x19d40afc4d11479) (w 0x28dc33588890e56 0x1c844b589450fae 0x4fc02e808f046e 0xc475380470d9a))) (q (q (w 0x1fd4402807b1002 0x2c3a023c0430ff2 0x40a02ec0f7195e 0x3fd4169407b8d8e) (w 0x77411a87210eee 0x23e2f68fa90fde 0x1b1c235815f0ee5 0x298a0afc83f106a)) (q (w 0x174431e861f0e76 0x399435888a304b2 0x10c0af90a50d62 0x1ac440e415f8246) (w 0x48c0af8bf91022 0xc47538ba31002 0x2bb20afc1091016 0x17410f81890b56))))) (q (q (q (q (w 0x57c57587c50a22 0x17601582d10212 0x9340b0858d011d 0x4d40e985810626) (w 0xac168880100ba 0xc475380471746 0x2a5c1f1851a80bb 0x27b4530408f97f2)) (q (w 0x295440e415f8fde 0x87c1528aeb019e 0x57c7858e8709a2 0x23c09a81091016) (w 0x17404d8bf905fa 0xac16888011d4e 0x1765d180470062 0x2514047cee90e55))) (q (q (w 0x1f14653894c8213 0x2f320afc0f70a22 0xb440af81231c56 0x3a9c02380430056) (w 0x49402e8031136a 0x203402d88088057 0x1baa018c6c70d96 0x7401a404792d6)) (q (w 0xd623880cd0222 0x17628a87c1023d 0x40ea088c1251695 0xddc00b40318062) (w 0xc4808415f92c2 0x59e496880a8063 0x430a0b4c63b1015 0x10c099812f01a2)))) (q (q (q (w 0xb443f740d180b6 0x68677987ee82d7 0xfe4293862102d1 0x69e81f855c82d3) (w 0x2c20e9c657214d 0x32dc18f41f987f2 0x83602d8fa70cba 0x2d4a113c93f1015)) (q (w 0x3f1c5ab4229802e 0xa3e28889d48503 0xb12150cbc91015 0x174c29b42c58062) (w 0x2e4a1a2cbf31cf6 0x17142dc43778062 0x2d121dac03109b6 0x333434443cf8a62))) (q (q (w 0x41347b78805089b 0x2bd423d879f0782 0x38ac3fb873501fa 0x9ec02187ff101e) (w 0x35f4018805b0246 0x12be4ff87f488d7 0x123c2e88a4508e9 0x107c40544bb8062)) (q (w 0x81e30e8206883f 0x202a266c6531015 0x18cc40544db8c6a 0x160631b880a8aa7) (w 0x14da298c5311015 0x18ac40545378c3a 0xc2601883088b57 0x812185c0310615)))))) (q (q (q (q (q (w 0x187421542058c3a 0x40e01881028857 0x202a2dcc0310e55 0x195440545c58c9e) (w 0x174e01886748ba3 0x19ca2f2c0310ced 0x1054405461f8062 0x106620c880a882b)) (q (w 0x10a220ec41d1015 0x187421644298c3a 0x1096212880a885b 0x1812310c62f1015) (w 0xc434a46058062 0x180e01886028c57 0x9f2317c0310d2d 0xc434c427d8062))) (q (q (w 0x7f60fe880a8c67 0x202a31ac6511015 0x7fc40542018402 0x181e018860683ff) (w 0x202a31bc0311285 0x187429a463994ee 0x18ee30e8a3e8a6b 0x2a52327c03115e5)) (q (w 0xc423a46518c3a 0x1166018845888eb 0x202a329cb531015 0xc422d46559552) (w 0x195e5af880a88b7 0x202a32cc61d1829 0xc44ca466b9846 0x1176018845c8ce7)))) (q (q (q (w 0x3f222fc03108bd 0xc423040fd8062 0x118e018846288c3 0x2b6a233c03108cd) (w 0x2f0c40546758062 0x1a2e563880a8cef 0x202a34acb951015 0xc469146979a56)) (q (w 0x1ac630e8c9c8d33 0x319a359cced1015 0xffc40546c18c3a 0x1b1e3ad880a87ff) (w 0x1fc2365cc6d1015 0xc41bd46cd8062 0x1bae6d1880a86f7 0x365a384c61d1a1d))) (q (q (w 0xc438347218062 0x1cae6ee880a8e0f 0x202a39dc61d1be5 0x187464d475b9bb2) (w 0x1dce70e880a8ee3 0x146a039c0731015 0xc44b7451b8062 0x1f0e30e8ce08f83)) (q (w 0x379a3f8cdb91015 0x18745b648cb8c3a 0x24b6724880a91f3 0x147a330c61d0cc1) (w 0x1874736451f8062 0x192e325880a927f 0x14824a1c61d1cb9 0x267440545218062))))) (q (q (q (q (w 0x237e46f880a929b 0x168a4b0cf231015 0x187478a45a38062 0x2656798880a92df) (w 0x202a4cecb031015 0x320c40549b59e5a 0x27be30e8eda93db 0x3ce24ffcc271015)) (q (w 0x187479d4a0d8c3a 0x28f630e8f4e9457 0x202a51fccf91015 0x3d744054a459ba2) (w 0x2986674880a94ab 0x202a2e3c0310b8d 0x37fc4054a779eea 0x2a566b7880a950f))) (q (q (w 0x202a54bccf31015 0x18745494aa99eae 0x2b1e696880a9527 0x130a2cbc0310b2d) (w 0xc404644c38062 0x2b3e7db880a811b 0x202a38ac7151015 0x2d1c4054adb9fc2)) (q (w 0x2bb6697880a95d3 0x1a1a579cfc71015 0x35fc40546878062 0x1a4601886909607) (w 0x1ada350c0310d41 0xc428146b78062 0x142e018850a8a07 0x1bc2372c0310dc9)))) (q (q (q (w 0x18744e546f18062 0x2d160188f1e9397 0x129a38bc0310e2d 0x18742b944a78062) (w 0x191630e86448ae7 0x24025a3c61d1e01 0x187477949018c3a 0x2d5e722880a96a7)) (q (w 0x1d5a5acd1031015 0xc46c047578062 0x12e30e804a96bf 0x992050c0a11015) (w 0x187406c42658062 0x1e8e01887a281b3 0x6d2463c61d118d 0x187432041b58c3a))) (q (q (w 0x1f1e30e87c68c83 0x7123d4c0310f51 0x187429d41c58062 0x1d7e3af880a8a77) (w 0x202a188c3111015 0xc44764017802e 0x2a2e0188a8a91db 0x202a4cfc031133d)) (q (w 0x14440543498692 0x2d8e832880a80a3 0x288a0d4c1a91015 0x259c4054a238c3a) (w 0x7be01881ee92cf 0x202a3b6c76d1015 0x18544054b6da012 0x1ee630e87b88c2b)))))))) (q (q (q (q (q (q (q (w 0x260a53ac61d14e9 0x18747e749838062 0x62630e81889727 0x26da472c61d11c9) (w 0xc451949b78c3a 0x1e6e018879a9467 0x202a5cad0371015 0x268c40548a19142)) (q (w 0x25de4bb880a9347 0x293a5ddcfa71015 0x187478c4a4f8c3a 0x2bfe57f880a9787) (w 0x21925a1c0311685 0x1f72432c0310c3a 0xc43ea47dd8062 0x1f6601887d88fab))) (q (q (w 0x202a57bc03115ed 0x2c9c4054bc999ee 0x2b26564880a964f 0x2ca24ccc61d1331) (w 0xc41784b298062 0x2e160188b8485e3 0x296a590c0311641 0x2044054a5b8062)) (q (w 0x9ce139880a8103 0xbb25eac61d1ea9 0x187444342ed8c3a 0x29660188a58910f) (w 0x202a4bac9751015 0xc42b0415182a2 0x65630e81948ac3 0x350a5fcc61d18b5)))) (q (q (q (w 0x25c44054c058c3a 0x1cc6018873092e3 0xda2560c0311581 0xc44dc43698c3a) (w 0x5c630e81709373 0x202a01bc0371015 0x34a440546d38da6 0x2c3e30e8b0e9827)) (q (w 0x2f320d5c1ab1015 0x18743c14bcd8062 0x26fe4df880a8f07 0x202a60acccf1015) (w 0x2b9440547598eb2 0x2a3e547880a95cb 0x2a7a529c03114a5 0xc458c4a9f8062))) (q (q (w 0x249601889249633 0x202a606c0311819 0xc45a84b839706 0x108e211880a96a3) (w 0x202a5a7cb4f1015 0xc40bc4a4d949a 0x113e227880a82f3 0x202a610c0311855)) (q (w 0xc412f44f189e2 0x2dde5bb880a84bf 0x1b82205c40b1015 0x2ff440546e18062) (w 0xede1db880a97fb 0x2afa181c0310605 0xc45c44abf8062 0xf2601883c89713))))) (q (q (q (q (w 0xbaa323c6471015 0xc402b42eb8062 0xc446040578c3a 0x189e313880a9183) (w 0x202a3f1c7e31015 0x12544054ac39586 0x3006600880a892b 0x2c02016c0310059)) (q (w 0x2f8c4054b018c3a 0xc16182880a97c7 0x202a5f0c03117c1 0xc448f42e985d2) (w 0x12d625a880a923f 0x202a2dbc5b71015 0xc449c41d983b2 0x3ae01880ea9273))) (q (q (w 0xfa5f4c03117d1 0x794405403f8062 0x173601885cc83cb 0x2f2a3d8c0310f61) (w 0xc40474bcb8062 0xc60188108811f 0x682084c15f1015 0x74c405415f8c3a)) (q (w 0x74e114880a8343 0x202a114c2811015 0x9ac405428197a2 0xd1630e834484d7) (w 0x1ff21e7c3cf1015 0x2f04066461d9f72 0x8ec041807d000a 0x202c03e836a9017)))) (q (q (q (w 0x9e46b38689040e 0x202e28a847686d7 0x3bf25e0c6dd01f9 0x21bc4358bd18a52) (w 0x26c47394c2390e2 0x274e09789d2984f 0x1e62614cb4d0b45 0x19cc3f04c2b86a6)) (q (w 0x13744e68462985b 0x107c4ea49cd8b1a 0x30be12a8a5293ab 0x137415c8597052d) (w 0x145c74c44dd81ae 0x1aa42ed865e8b2f 0x14a47ce465f8d56 0x12044514c3d88ce))) (q (q (w 0x9cc2998036987f 0x20e428f8836806f 0x218428f885e84e7 0x11e02380c69883) (w 0x78c65482171581 0x20fa063c45f0dc6 0x15a47644c439dfe 0x18141348602988f)) (q (w 0x1b0e09886c284d3 0x218442f90971085 0x314e1f68faa989b 0x153428d872109a6) (w 0x1c8622f87430a46 0x3a7262ac4d108e9 0x425c42245e18bc2 0x3166888847498af)))))) (q (q (q (q (q (w 0x245c40887211055 0x1f3c21a472189b2 0x21c462b887298b7 0x218c3c8885898af) (w 0x31860f4892498bf 0x1e144a28505096d 0x35c4c144b788c6 0x318e18c90d68a0b)) (q (w 0x131e263843f0d81 0x1b066ad897301f9 0x1602632c7890205 0x404c23a4c6783ba) (w 0x2b1c54a861098d7 0x203448380328c23 0x1a9c31e86111002 0xe2460e81d10346))) (q (q (w 0xce4bc84d10bba 0xa1e8618125050d 0x1846115812f0266 0x1844733848108e9) (w 0x18462688801101a 0x1f12483c96d133d 0x186c4fc8a4513e2 0x2a544b08b5b0106)) (q (w 0x145420f8a83158e 0x8ac4bc80330c22 0x13ac2ee812f0266 0x1ff48208ec48067) (w 0x399c156845f0e86 0x177401986ab05c2 0xb866b5861a8067 0x13ac0d18bf10b0e)))) (q (q (q (w 0xcc0d585c516e6 0x93401640338bba 0x27c40d286890ffa 0x4cc2d183e30c36) (w 0x117c3a18587025e 0x17742688979005b 0x6960198b531cce 0x13440d2847b0b71)) (q (w 0x2d4c73386730f12 0x130c40341a58066 0x14d445987fb03d2 0x2614156900d033a) (w 0xcc2ee81a50d56 0x18465518a52834b 0x246c453496d90ae 0xa4c2618a1f10e6))) (q (q (w 0x1c8c371896d03d2 0x8ac29a80d908be 0xb641568b531cce 0xce01981a512de) (w 0xcc0d2c5ed1dad 0x4cc16c8a0c8067 0x27c60978e8892db 0x301c02d85dd0059)) (q (w 0x2744268805b1cce 0x283626885a2805b 0x1344016847b08e9 0xb602d8e6713a2) (w 0x25ba522c4051581 0x1ff2541c02d05ce 0xccc0844ac785ea 0x205c4008347002e))))) (q (q (q (q (w 0x12ec17883e308f6 0x13c481e85a308ea 0x1aac26886730f12 0xcc17385dd1506) (w 0x9f2084c02d1cce 0x30842b3861b07c6 0x1e2408482570c3e 0x134407e867311b2)) (q (w 0xb9c353863d0d56 0xb44068e670bba 0x2d4e1f185a28213 0x42481e8e6714ae) (w 0x2a0c35584d109e2 0x279a084c5dd05ce 0xb408490750382 0xa1a016c0d105ce))) (q (q (w 0x4bc099822b00b6 0x4267338c6a81a3 0x20fa143cc431145 0x168c5f482e791ce) (w 0x21641598a5293cf 0x202a541c86b1062 0xacc38b4bf18642 0x1e9c58d84348e2f)) (q (w 0x94c37b86db0f9e 0x6cc1e44b1b849e 0x13442f788591dfa 0x294c15686ab1fae) (w 0x217458d8c211466 0x63c34685f910c2 0x3f43e5879f0bba 0x34473384670f5a)))) (q (q (q (w 0x71c7f44c1d8066 0x63c2fc8a33027e 0x2c6c73380fd0f3e 0x1a9c31e862503c2) (w 0x1a342fc8c1d05b2 0x1f2c3cf85dd031e 0x30760688e6701fa 0x1c3e3878a371269)) (q (w 0x1c3c33487db1839 0x272a3edc0330a6a 0x2a6c4398efd02e6 0x215c43982d90a52) (w 0x8ac38787db10de 0x119c3d685350266 0x1f6e01980d11cce 0x2a8c1568a5310ad))) (q (q (w 0x24d62ee896f12da 0x8ac49a87db1009 0x21c23edc0d11cce 0x16462c888370e2e) (w 0x5cc4598e171635 0x291c149825701ae 0x1a342fc82b30fba 0x1d0c0f48535031e)) (q (w 0x1f2c3cf845f0dc6 0x1f6c2c88e6701fa 0x1ff4019802d01a2 0x14a441c471781a2) (w 0x18f43878bb8926b 0x2c6a387c5dd0d4e 0x294c4598257126a 0x20bc38782ad033a))))))) (q (q (q (q (q (q (w 0x1e7c3e585910e2e 0x14d43ed81e901fa 0xb40c7868d0bf2 0x63e01980d11cce) (w 0x2347f881c11cf5 0x30644f8419d94a6 0x1774353896f0c7a 0x1c3e7338a0c8b23)) (q (w 0x95c38bcad310dd 0x1c3c570863d0c3e 0x184c1f18567101a 0x40340d188f3148e) (w 0x8ac0f48591055a 0x63c2f6802d0bba 0x1f2c46c845f0dc6 0x344733803301fa))) (q (q (w 0x29ac58986aa8b23 0x27c42be900d0a6e 0x134413e47db8bba 0x251430f863d0d4a) (w 0x3b1439e874111b2 0x159c4338aa310ae 0x228a39ec5ed0c26 0x236c762493581ae)) (q (w 0x164439e48db8c3e 0xab40d188f307c6 0x17b43ed896f12da 0xcc2ee822b031e) (w 0x63e0688e67005a 0x20fa2c8c25711b5 0x11ec5f1473d926a 0x185a3edc38908ea)))) (q (q (q (w 0x13442e287db16a6 0x294a41fc5dd0356 0x1c5c41f873d04ae 0x399c01680330456) (w 0x1c5e145818f01a2 0x1b8441e8a0314a5 0x399c4d986b90bd6 0x239c0ce473d81a2)) (q (w 0x8ac2d189b10b22 0x34401680331cce 0x185c1f186130ace 0x177438b873d0bda) (w 0xa2c3ed88f2833b 0x13442e285dd16e6 0xe4c10147178356 0xefc29981e5137e))) (q (q (w 0xecc54d8be309ee 0xb8438b860d1192 0x67473d81ab0b8a 0xcc2ee81330456) (w 0x63c0688e67005a 0x2b1c43c419d8516 0x7040d18b73011a 0x34473385dd033a)) (q (w 0x704046419d831e 0x163c27b8b7503cb 0xb867338b130d16 0x1ff417089850c21) (w 0x4bc11585ed0712 0x344733802d0066 0x1642170c19d031e 0x1aac43381a316f2))))) (q (q (q (q (w 0x34473385dd130a 0x16446108b788727 0x399c11588671546 0x13dc0f287de8767) (w 0xecc16c86a70896 0x399c01680330bba 0x674170839301a2 0x113c635880083cb)) (q (w 0x1aac5898e691512 0x79442b89b105b2 0xb401985dd05c2 0x6740c780d11cce) (w 0xb640d1883e833b 0x1774115819d16e6 0x6760c780d11cce 0x7963a0894504f9))) (q (q (w 0x4bc73e83e30e1d 0xb40198b130346 0x18f41be85dd0d4a 0x68c41f80d1033a) (w 0x67431e837d05b2 0x63c0688e670456 0x4260848800833b 0x4220d1c4d1089e)) (q (w 0x13dc0d18417002e 0x2dcc268844b1626 0x67415686ab0d4e 0xcc01680d1031e) (w 0x2fb400b402d8bba 0xd746f540338a2a 0x4263bb8b8e81a3 0x180a0c7c94508c5)))) (q (q (q (w 0x152c0e5873f137a 0xc440418a96833b 0x319a041c72b16b6 0x10f429041a38c7a) (w 0xc942a042e187fa 0x1014197431186ae 0xd7633e863a865f 0x406c28881231851)) (q (w 0x11d21c9c58d0a2e 0x15f475d87f905fa 0x10c2888b4d0726 0x9ec09281230a2a) (w 0x196c16e90c485fb 0x49428a827b05fa 0x1a0c5708bbc85bb 0xbe42d142fda04e))) (q (q (w 0xc34354839389a2 0xece015804305fa 0x325c09a85d70a6d 0x19ec13f83930d56) (w 0xecc0158043061a 0x1a7c88e8312861b 0x1f346e143fda1fe 0x32c401888650a4e)) (q (w 0x3dfc2c2847b0ff2 0xc680d80431002 0xc34018839307f9 0x16c80d83b30c7a) (w 0x10c28b86b905ba 0xac0918511024a 0x14445e640318a2a 0x49428a8ea70246)))))) (q (q (q (q (q (w 0x20542028726861b 0xbec47191111086 0x14440158031061a 0x48c28a80431002) (w 0x406c2d14031824a 0x7441a242fb969a 0xc3651e813517a6 0xbee28b851105f5)) (q (w 0x74430983631691 0x4d42be88f5061a 0x145416e8a3d05f6 0x163435c81230a2e) (w 0x3a9c5e640318062 0x48c092858d0062 0xf4a018c5150a22 0x1b0445288a304b2))) (q (q (w 0x8c456042dd8136 0x1014360863f07a6 0x204c40e8829104e 0xbec16e87f885f7) (w 0x205426c850485bb 0x156a17dc811103a 0x15f483a88ef0a6e 0x163455f430da11a)) (q (w 0xd8e158852a868b 0xe4e2508bdb063d 0x19421d9d01d18bd 0x23bc1368793061a) (w 0xc3666c904d0afa 0x2f321e9c0311ca9 0xf4c2888347205e 0x24321e9c5151002)))) (q (q (q (w 0x406c268837115ae 0x146c23a878907c6 0x146a1fece550ce6 0x15fc32f4417a036) (w 0x13441b8861905ca 0x146c23a878907c6 0x105c18683fd0ce6 0x3d9481786b91caa)) (q (w 0xd1c28885170a2a 0x1ff2186c3d30062 0x23bc3fa880d151a 0xf8c80d84d11cfe) (w 0x1c3450c851b08ea 0x145c28a830d1002 0xc3601883470a22 0x391c47787930725))) (q (q (w 0xe4c72a84168727 0xc34252847b0062 0xc3628b83470a2a 0x1ffc6ae83c10f35) (w 0x146c3608777012a 0x200c605887708be 0x21bc2a6881c8727 0x2f743fc43c19096)) (q (w 0x101443b87770fea 0x3d9481783930782 0xc41a385110a2e 0x2862186c30d0382) (w 0x395418643938a2a 0x2afc08c40318062 0x2f72186c45913be 0x315454643c1880a))))) (q (q (w 0x95c76243d39112 0x105e55e846287fb 0x4352225c1251c05 0x113e7598a1b0d7e) (w 0x8da250c2190625 0x20a2252c84b174e 0x2f4a282c85516ba 0x21ea2c7cbf3131a)) (q (w 0x29a22c8cde914fe 0x14444c845dd985a 0x184662985a28c1b 0x1902309c4d11ce1) (w 0xc18182 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224851335921670),(11,995415378846400626),(13,136903090692231),(21,139102583791803),(22,139104395567159),(23,1035949972367917177),(24,15503974515),(25,1058467423098429554),(26,4503229787095153383947023041085588),(27,75264524655616365983866994),(31,2515303550009019421672903255867430),(33,1581239),(35,11474271161402553188372),(36,1121499123834839191),(37,67103463626389338171990131),(40,846779546564911218),(43,579425459663488706752232800306),(44,6937153602761000305435512970862614),(45,139104932995265),(46,8486470663288825004182),(57,9187577556224219463794),(58,6368958884011645846577117779017768),(61,193522167382096),(63,954879131560116373),(64,999901933895303246),(65,8338914727845095194738),(70,35738289143856),(71,193528677498968),(72,118211392782471),(80,1035952171391279218),(82,999901931882307726),(83,1540279456911474758),(88,1932092624492707862),(96,8043748803868984664179),(99,4243233067197463486517),(104,1071983719471456422),(106,7600743172038122463310),(108,76473708761182573218447475),(109,8486475169637500305608),(115,626472622282310626644432740504),(117,50033148280861),(124,8634076146023695605907),(126,3440702),(129,23623041104),(130,5760432135305891039584357900853274),(131,72544146400066922349740170),(132,15828288263189386944534),(133,109413756493959),(134,8781650092566124880007),(136,136352394321975),(140,8855256894083166822423),(141,131407546204387),(142,14966775872),(150,222104838832168),(166,623994324130717185555184304282),(168,6936818045460558168178),(171,1612345298024603689),(175,626470506292979725097529393267),(177,12282159190),(179,9298276030114432434290),(180,97863179329587),(181,9335106449725260710060),(183,193522435817501),(184,1103501769634365555),(186,960732746783191983022968070182),(188,463914196288331787),(195,9335137998015013798060),(196,70730351788230511443665011),(198,508963938403745857),(199,2891838),(202,9335038907277064642675),(206,508966138500620348),(207,66497856833793073716871316),(208,9335133493863415980146),(209,115456573587507),(210,16175128795),(211,8781695141208057626801),(212,9335110950026084720754),(213,1139547609687761010),(214,1121530461661241528),(215,968389382498607239),(218,8191336271652905345139),(219,1558296054712647706),(220,1360149214235279398),(226,1117019166324744326),(233,76473745632143375913828466),(236,8338910223695779127410),(237,8634112159971199967296),(242,21542699088),(247,414381199000584218),(248,69521204589647310141726870),(249,34456636623030742931537938),(251,75264524642103368145567896),(252,1932160244524965910),(254,102816619585650),(255,100617327632498),(256,102816350888050),(258,819754100241612915),(259,837768498751094899),(260,1558296054712647754),(262,9187564034978500583605),(264,66196621656182437750923407),(265,297140974715081595626671513649),(274,8634076146574324023435),(275,1139547609016713330),(276,626472924366169032225384177778),(278,7932942225992777425031),(287,616564265785070723021783359689),(289,824256598410469415),(290,1121499123901980838),(303,35738288988185),(306,9150666050929243381894),(308,7464223873909382567510261274902572),(309,824258247879999602),(311,8855401038960740999249),(312,594273485621062148359784693838),(313,579425457376087913271931486236),(318,23623073872),(320,1121515066619011186),(323,104581233963596472277155899),(327,8634062630277010899082),(328,9298086840439994327101),(329,1414163272303001642),(330,1414163272303001626),(331,1414163272302936090),(332,1414162721943142426),(333,1135039060378615857),(335,116010826260627),(336,8486470661086043594866),(347,76473708761182573486997692),(354,11806425149670295044152),(355,9187577559522553233577),(356,37478951172067865624117276),(359,544986138285834302),(361,1540279456911376406),(363,1139547609620979900),(366,5111781304272878963901548773171262),(367,1540278906820018198),(368,4243192540849809039422),(371,1117012564825276509),(372,626472923849592648565219623026),(373,66528037437505),(374,9187460449436949430387),(375,12618117929805699014681),(376,193522167414871),(377,562985691509047338),(378,66524816007216),(380,12483739711),(381,539798077935106641481139994648),(382,626472924513724986909359767704),(385,12987624847057311547472),(386,623996741539576004203577925746),(387,1441187619047702576),(388,1441187619047669808),(389,1441187618913452080),(390,4868253728863219482284192925409330),(392,13208332681419567013961),(394,1540279456911474710),(395,220457719136328),(404,103375480398456633684475911),(406,7018293144695921571928420030791706),(407,6937391256114866212516770131591240),(408,827042477460455760500823244872),(410,76473081472792229632860314),(411,508955141706620984),(412,1504246261309063182),(415,999917878962151559),(418,7583834168),(419,1826969),(420,559616001109942325397215953010),(421,126458401448087),(430,1103501218133999731),(431,9187559539076192723097),(432,8486466157489234174016),(433,4125806661722910743014262085153365794906062888),(436,69823399115032921807872115),(437,42041886221535592520729387290466631795),(440,1585405623944298648),(442,27506161805062804009533446),(443,508963937866727472),(445,3383355),(446,1139544862318100653),(451,8191345281055344517259),(452,16175194339),(457,14966521945),(460,1040432681274458250),(462,1630361895557537869),(466,37480722275687667310362664),(467,1116998272919207993),(468,226506979254320),(469,8781650092016235233422),(470,995415378242396298),(472,8523413693780991590551),(473,72543445311185086191222842),(474,4612208498112677388350),(475,8523373161384681005170),(478,1035930730914562195),(480,12618090910408098897945),(482,8781650092566125043851),(483,1504246261309030414),(484,284758551601755814940188852238),(485,3394597262068055244848),(487,1121525515335147634),(489,5132063710246284894841432816730137),(490,119854485659731),(492,936862535504150670),(493,1085495067505451184),(503,344406966280509102086394483570649251610831),(509,1080983771161509969),(510,11806461178467314008119),(511,76473745654661923538010226),(512,9187564045975429071030),(513,8523395679932775006415),(515,1085498363892015185),(517,869297544567668850),(518,916177787583101432530488442964),(519,34457559077345613054541842),(520,130305953980587),(522,118211795902578),(523,391858252256100374),(524,120410819158130),(526,117112149532786),(527,120410953375858),(529,1017931725836279922),(530,120410684416114),(532,963886882650996851),(533,981901281160478835),(534,981902380672106611),(535,589329282357246514895873704078),(536,127008090284167),(538,921139219441970303187357696050),(541,1116992773280178230),(548,113809789468807),(549,963876435344416907),(550,108208048306936699987476518),(551,5111761502069134267896934521577534),(555,100948589850123809736286222),(556,279253966913945622),(557,4464503913093844582425),(558,544999332492329016),(559,3539006),(560,3407934),(561,3506238),(563,3473470),(564,9187564047073933918377),(565,9187406396345615261711),(570,6174736446),(584,36271058496239748084465688),(586,968391028141899890),(588,119311441690777),(592,869298094323687600),(594,6288086777024300898165160124137494),(595,37481165033591828967522366),(598,1135012669683376192),(599,1693437030896140343),(601,826972057051852366034575220754),(602,9187514494833447780466),(603,299616249518986727677879336966),(604,846853145309220565352855535686),(605,9334899244551593451545),(608,1504253408134668358),(609,58827899101234),(611,67103500542411981167607923),(614,136905640812658),(621,134155586650226),(622,940939013525403961419945697309),(624,94909310897845370985340978),(632,1139527816330846322),(634,100953275899619970961244239),(636,6774587278111916776881606179225670),(637,508966137695428673),(639,9298140883638609731611),(640,563013731203137596),(641,1585405623943790679),(642,6288170953923550824228324293001238),(643,1121496924475957398),(644,63140865328790318081152541415906402353),(645,4243233078744013463607),(653,5906235454),(654,4612194984016132833342),(655,4243233078742872473638),(656,522480785270915134),(657,50583440990270),(658,1049460773398061206),(661,61479310120983581885907971940762877992),(662,4612194984015327518785),(664,129208120270962),(666,15436898419),(667,15705333875),(669,66195625441946407068024947),(675,15503941839),(677,175929444278332),(678,35737819283481),(679,846820508149126327687409426454),(681,134155586912370),(685,71939646596776410226499790),(687,4706091024657837483500576341147825),(688,911200040096166685227014955032),(693,1657386792527913033),(696,931005870987166365753912754266),(697,74962256293718162583183475),(698,8486502194534135013582),(700,36271648864101102147436584),(704,134154512908402),(709,138548934615101),(710,63),(711,5111783787106347388627873710063731),(712,9298023806543120015419),(714,963872582959571002),(715,1892559),(717,1058466322848104590),(719,118209513709706),(721,6174670910),(722,13577366650333239771216),(725,134705409843314),(730,626470506440742849764356898996),(731,1040451924875911282),(732,23623073880),(733,4612231017210392854588),(738,139104933027954),(739,32989308665882),(740,33853944816841031007174696),(741,1589821252104241226),(742,3948013103325702045758),(744,139104664330354),(745,1693419988130136120),(748,66526628151358),(750,4612194984015327379516),(751,75264524673627467636146349),(752,9335151492319476555933),(753,193521630511183),(754,1693419987324829752),(755,76473561092630749182853276),(756,5111761503278835184085114667237548),(766,1121499123834757255),(768,9334894775043940892811),(769,1657386792527921200),(770,1657386792527724592),(771,1657386792259289136),(774,120409073827982),(775,4612194984015730008106),(776,34155548983360943731146801),(777,193528878473295),(778,8633918484298045898866),(782,136352328237113),(783,1693419988130267192),(784,134704335839346),(785,139102986346675),(787,589329282135885583262109778034),(789,1711436585663037532),(790,4612194984014522073136),(791,1711436585663037500),(792,68727060570171),(793,1711436585662906428),(794,136905641074802),(795,1441187618913476656),(796,986406529451376754),(800,8043748803866770071667),(802,69520097645399546329890931),(803,75264155635162102235725938),(804,747805852612919974604967346214),(805,846779544618819698),(807,396364601333694486),(808,9298280537014675341427),(809,1139547610761887858),(810,842273746773524594),(811,1121511768218574962),(812,67103426741923787801411699),(814,1121515068766822581),(815,9335137989766931775669),(816,9150688572223633391731),(817,94909974701381909932892210),(818,120410416005259),(821,1139534964968824946),(823,4132543599405718667321),(824,4462655056206179551408873255616652),(825,3383358),(826,3948017612972844769342),(827,101167351881842),(828,8191201148271659737230),(831,120960977551514),(835,50033148256285),(837,124259646742642),(839,118209782366265),(840,4243233078743140909098),(842,124259109585010),(843,1121520566459342962),(844,7707625170669437038695704552898632),(845,563009333223759931),(846,68725651472446),(848,34088082030630),(854,1058470171944542394),(856,1040433780785995891),(857,9335174018015335997554),(858,9335174025712856965339),(859,56628540211214),(862,31133049948876931300982798),(863,4612208498113751253054),(864,4243161012903638188054),(865,9335174029561080242357),(866,13577348635934797389872),(867,9003029041347177382002),(868,76472675203001665288912952),(869,1121515066753458290),(870,34760417753075723381891134),(871,4464621020978478563384),(872,213856219643910),(873,896319142465953906),(874,213310893555784),(875,222652312666118),(876,213308745809960),(877,224853617901608),(878,3449143),(879,508966136822898748),(880,58827899101210),(881,3547451),(882,193530690732124),(883,3186959),(884,3186967),(885,124259378307186),(886,3186971),(887,3514653),(888,12987624852554333225052),(889,33853797224871843798065196),(890,35738087718941),(891,220455571390504),(892,216059672625224),(893,66528037314615),(894,120960977592459),(895,6125540258811272061682274808463402),(896,3350823),(897,164380478373928),(898,1346604327673872390),(899,292766964349485070),(900,9187460451637516640371),(901,1080990366620844071),(902,12886392895),(904,3547439),(905,7583834172),(906,1139547609419415666),(908,111834272426527470155358258),(909,623994626214584615929455706284),(910,1053944579600334891),(911,562999987039354905),(912,326707297398770894981849957310625963556923),(913,3547447),(914,36269877760486248263516184),(916,3350841),(918,8855491099952333332523),(919,1139516821147631786),(920,138548934803518),(921,14020088512500852293692),(922,68725382823965),(923,9335106446426457194643),(925,69520097640877802478682227),(929,3547457),(930,3187043),(931,3099395317538511470598),(932,3187015),(933,67103352950428498226438282),(934,1139531114798792861),(935,222656742391880),(936,224306009833544),(937,11806479192865622130736),(939,544992735422562360),(940,8670960626972531286130),(941,1017933926738862194),(942,3383631),(943,968376736503914610),(944,3481935),(945,3514703),(947,129206576603275),(948,3187027),(949,76473745668173272511332504),(950,118761685409906),(951,3383639),(952,6863013045421294633075),(953,9335174021861613166706),(954,120960977551547),(955,3514711),(957,69521352181640139468365958),(958,8080642294216769265798),(959,3416411),(960,693632411631820823),(961,4746623651378383082843009983168538),(962,3514715),(963,68725584363582),(968,62128313196606),(969,14295900366),(971,11585118278274758623261),(972,12322906976431257542726),(973,15975704609032015052814),(974,11437499272096421175334),(975,3449191),(976,3481959),(977,67103463572327997010272278),(978,9335043406478376927403),(980,414381199403401290),(981,3416427),(982,3481963),(983,1121528812863496361),(984,940931153109909574209830920251),(985,13356510121307381817403),(986,200666509836360),(988,1121528811319795827),(990,963856092365824080),(991,139102985822269),(992,2398324453952576495638),(993,623997044287575771271648575603),(994,120409141239978),(995,4665503920111717103122904545017971),(996,3416435),(997,3449203),(1002,1441288232414748732),(1004,3800425643785434152982),(1006,1441187618846343197),(1009,1139547609688113266),(1010,8486340029207381065789),(1011,508957341333971006),(1012,1085498363892047977),(1013,1049465170840576134),(1014,224306345377817),(1015,1053945679448522924),(1016,1121520564580032626),(1017,126457998663827),(1029,118761685827734),(1037,1121528814339891369),(1042,963884132261617799),(1060,120409074057386),(1069,1117024663345430617),(1083,3506368),(1091,7505070978810781986970028349177906),(1098,1441220607819128861),(1104,1139547610090717298),(1109,9335137998015013822650),(1113,1139543212648317098),(1116,972895730905047175),(1119,1035946124346056851),(1120,1837518681048334361),(1122,12885827633),(1123,9335169526510470668403),(1125,58337570698438026057629811),(1126,1117019161626460249),(1127,68725584298046),(1128,72544146395566073649102998),(1129,1117024659184681049),(1130,8080516178031825715357),(1131,1117010367815032890),(1132,3449209),(1134,1117012018828288152),(1135,71032952232058840738758770),(1136,3383599),(1138,4746633558828518346236402448023667),(1140,55497418989722276008234279252146061382),(1141,83022926962826),(1142,56628540162062),(1143,1121528813870252208),(1144,3088695),(1146,1121528813870252205),(1147,8486502191234995904659),(1148,69520097640877802478755955),(1149,1040450275608486038),(1150,1540340479873966102),(1151,1441220604597854264),(1152,69521020050158875686649971),(1153,4169446095851568455709),(1154,213311497658440),(1155,41209759644233675939008015520890224662),(1156,9335052420824390131869),(1157,1035913683048046683),(1159,129205167079563),(1160,93696215411453014768295958),(1161,1360143716006101034),(1162,175929444278328),(1163,1080983767806247005),(1164,224306345467980),(1165,11437526317884045189170),(1166,1360145915297792014),(1167,37781330218942909485654042),(1168,93696215650149293718151206),(1169,113812808974422),(1170,58827831918618),(1171,118209782169742),(1172,11437526296992653131814),(1173,194071386136632),(1174,616562452064250361556197621874),(1175,113809789468811),(1176,999917328803635350),(1177,968376736571383955),(1179,139104596893867),(1180,19647332235251280530194458),(1181,1139543212648366288),(1182,1121523864993988761),(1183,623997044287575753677314777203),(1184,3121505),(1185,56826413437437135541125235),(1186,3514721),(1187,2892097),(1188,76171182054774999942119472),(1189,9334894775044209459368),(1190,1139547610090455154),(1191,3383643),(1192,563012081130389533),(1193,896339318646771018263444283420),(1194,193522435842136),(1195,846816881224440323224990384150),(1196,120410617757883),(1197,1121523313090437255),(1198,1058467972988493963),(1199,1139531116141191322),(1200,1099002568590942322),(1201,3481903),(1202,113809252540550),(1203,69823546729544850863652978),(1204,14698111110),(1205,3383607),(1207,9335169526508390031475),(1208,1040451924875460722),(1209,3449175),(1210,842273745968218226),(1211,76473745587105728291856498),(1212,139103053766856),(1213,1117010367546597430),(1214,1121496924475826326),(1215,3416445),(1216,1121530462063755417),(1217,4243165518152533000218),(1218,1139543211641364653),(1219,869297544769192109),(1220,1139516821147631770),(1221,616566986052618781477324857513),(1223,12765664862997775466522),(1225,76171514199766513923932342),(1226,842274297670066290),(1227,12550627462),(1228,8670811987839701573747),(1229,986402131471908998),(1230,1099002566443196530),(1231,96723215973969593341820976),(1232,139102986379445),(1233,1139547610493419634),(1234,75264524642109967430238414),(1235,616567892525618061064776859854),(1236,8486340029205837258813),(1237,8356949515742184425547805762240537),(1238,9298212941231439749181),(1239,968376736504135827),(1240,981890282352779328),(1242,846779546565165170),(1243,6936818046562150465651),(1244,11807051246232075247672),(1245,72544330826975264409960590),(1246,3481969),(1248,16107872465),(1249,8523395675534191083655),(1250,128657021952147),(1251,74960522101592658541912216),(1252,8855274888140710928435),(1253,6936818044912748806259),(1254,4612167953620597448730),(1255,1121524965713928361),(1256,1139543211641249949),(1257,76171219038350532601577641),(1258,579423041849188872036688150642),(1259,8634112154473641828406),(1260,105565532856492),(1261,74962256289203563610619969),(1262,1035947773277192231),(1263,7084369463005371957271),(1264,9335052420824926757018),(1265,9150404799263056519191),(1266,13892731023),(1267,9150566931046450462782),(1268,1441214007528054809),(1269,14429642890),(1270,842274297670320242),(1271,606657721495842504986537869427),(1273,616567892931446430686386995406),(1274,68723839295536),(1275,1053945129088532618),(1276,136355885326525),(1277,3800263490556664102922),(1278,3947837442596651810822),(1279,1139534962686836850),(1280,11142315339769518014478),(1282,626470506403790811523314237646),(1283,12282159242),(1284,616566986126441793166385987757),(1285,13651153631026661179442),(1286,14831714366),(1287,856730678146176996341057290266),(1288,121508921319576),(1289,103916399558813),(1290,1116998270905163831),(1291,9335174030110903435433),(1293,1080981568514555993),(1294,76171218835662161023672476),(1295,1117021362931564587),(1296,120960977617083),(1297,851280397144834163),(1298,132505379938511),(1299,999917878961627271),(1300,1612345298024710199),(1301,76473708626048742719709299),(1302,1058466322848465038),(1303,1035949973911822483),(1304,33853797224871844670505009),(1305,35738289111088),(1306,1139513522344231051),(1307,1974479),(1308,1139544862318485724),(1309,9335052420824927125704),(1310,9298280536463375671411),(1311,1121511768487010418),(1312,76471457997153916479946886),(1313,9187320822455069933703),(1314,4280162589091381624882),(1316,9335174026812032729202),(1317,589329282504851994332544753846),(1318,8486344548204063932530),(1319,1103481976277581939),(1320,103367400792108542871592982),(1321,35738289143864),(1322,986406527370879090),(1323,1085497268072218825),(1324,9298122869241979469886),(1325,12987642854854590390352),(1326,186372858675272),(1327,5111736710019457214804648511569964),(1328,9335174027361318928498),(1329,1139544860908855483),(1330,16106659889),(1331,16107700273),(1332,14020088508102268911676),(1334,100617193595030),(1335,932356183070220359),(1336,113810661916807),(1337,129205234262155),(1338,837770147146031219),(1339,8670816494190054449266),(1340,13577366650333239574576),(1341,34457669766817254566592539),(1342,67103352950442243732897942),(1344,999917328870465671),(1345,62266764097633004798066744),(1346,1139543212647907389),(1347,1049459124130234482),(1349,9150566928847762833470),(1350,76472675203001115533099033),(1351,9335174018562608398450),(1352,1116998273120706712),(1353,1062978718233084019),(1354,986406529921523826),(1355,986406526230118514),(1356,136903694032953),(1358,9187577558973267247304),(1359,594281949060714866432859947050),(1360,9335151511563212128460),(1361,9150449853955188408377),(1362,1035928531555762310),(1363,7600743172037384085561),(1364,1099006964489412722),(1365,9150666030035837517881),(1366,869297544030929050),(1367,139104060407869),(1368,139104060383445),(1369,9150666037728257966142),(1370,11806479223652350386231),(1371,9150512907648506642489),(1372,1035911480870232088),(1373,76171477202680176609706046),(1375,62126769553464),(1376,522480784197009458),(1377,8191340775807120490610),(1378,9335110971468977643707),(1380,115461405974642),(1381,136905573990569),(1382,999917328870744214),(1383,1139547609687883890),(1384,999919527894032538),(1386,1135026966689980494),(1388,136904768463029),(1389,1139534962821079154),(1390,562999986703908926),(1391,1071983718934585510),(1393,70730351792736862400528588),(1394,1139531664151781490),(1395,11806479192865823457309),(1396,1121520564311597170),(1397,120409141239986),(1398,8338910223695174844530),(1399,13356005721448725102666),(1400,1121502422705283248),(1401,9335174026812368273522),(1402,68724845953053),(1403,481939041164967978),(1404,4612208498113751007292),(1405,1558314196654440474),(1406,8781650092566124871819),(1407,9335174009766783688818),(1408,950359589014364275),(1409,1058472919582457970),(1410,12618036865563303231567),(1411,8892330556458291216526),(1412,34456525915544702910005271),(1413,1085494518957400233),(1414,193522167308361),(1415,67103463626397585247453299),(1416,8855419057761257398418),(1417,121510666248348),(1418,9335174029561348718773),(1419,100616656593031),(1420,34156139261156903927382064),(1422,777520040665260331767880409137),(1423,8855473096552094556231),(1424,8486466092610464759830),(1425,193530154303580),(1426,121510397894811),(1427,1085498914386649202),(1428,5906235451),(1429,999917878962176135),(1430,589328980125787105439929417928),(1431,9298212941231439978587),(1432,69521425955105635693084872),(1433,139100771664029),(1434,8486186877130685997079),(1435,1035929081647349928),(1436,75264487744112722557165768),(1437,136901614297260),(1438,846820506821127387566534443087),(1439,1080977173152145472),(1440,1080966170586767418),(1441,517946396431958042),(1442,931005871798895159290219675704),(1443,74962440720620453369135219),(1445,136349642858551),(1446,138553096110173),(1447,626464158805286995980201558130),(1448,1837662170402979919),(1449,14026506302),(1450,139100771729565),(1451,626472923849565622568469332082),(1452,76473745650164369412382834),(1455,14020088505352482938909),(1456,11142914389991435493390),(1457,9335174026808475754610),(1458,8670969634721743126733),(1459,911198831170329078187952701488),(1460,12684501057),(1461,1121530461929537689),(1462,9187537010630480781426),(1463,8670969634171383144587),(1464,74962293209729256948105416),(1465,1139547610761625714),(1467,76473745564587181741637746),(1469,1121530461929758904),(1470,12322934004626561294410),(1471,98416425255046),(1472,1040450275608510671),(1473,1139547609419292786),(1474,67103463356118930945458198),(1475,13577366650333239574593),(1476,131945757917240),(1477,118211594363033),(1478,7600923335263932358715),(1480,343046002966324821347025084603806607081679),(1481,1044962120431878259),(1482,76473745587107379573063794),(1483,16175128798),(1484,1121528812863414441),(1485,1053955567737331755),(1486,76171219038350535755956427),(1487,103366643826845),(1488,1842040971433844776),(1489,1581110),(1490,8634098644228005576842),(1491,8043645190834743615543),(1492,119861331779735),(1493,792356587398761429513231908924),(1494,1121528813870399654),(1495,4206335084793312657414),(1496,13651626506238756216882),(1497,508957340729876536),(1498,916146359274931756155043266610),(1499,4888650045273050160963861810233400),(1501,1121515067424546930),(1503,981886983818403975),(1504,2547774),(1505,1135041810433212531),(1506,100615380738099),(1507,1139540462862344379),(1508,846779546565034098),(1509,4503239691820925187911339299233834),(1510,119857237131326),(1511,8523395679382683443335),(1512,109412029908202684592807978),(1513,9298280541962477576307),(1514,9298280537012527595635),(1515,93694961032858202682998803),(1516,9335052420825128337562),(1518,1540278906819895321),(1519,1666466560019808338),(1520,37782879758957000153030704),(1522,1117019163639873575),(1523,8634112156672665083962),(1524,66526292607038),(1525,11142315362309506523184),(1526,15772401871),(1527,76473745650166570851860680),(1528,118761685434439),(1530,1932087675817869326),(1531,76473450479738995382894798),(1532,6899902032168378056819),(1533,1139543212648267957),(1534,1058472920589369458),(1535,999919524135018579),(1536,8191340775256962482290),(1537,121510062309576),(1538,981904029939548275),(1539,139103053611165),(1540,37480832969660159670714408),(1541,1499200),(1542,14020088509751939129436),(1543,1612416773058781282),(1544,999917878961135687),(1545,1121520566325100658),(1546,9335174016363585175666),(1547,1085494518957662409),(1549,76473450479736795956920521),(1551,118211191816345),(1553,7342801794834034060705374474338346),(1554,8191327264457341984921),(1555,7018253522754801600073995938955290),(1557,100949254013981303954333769),(1559,292768064666525721),(1560,116008611299462),(1561,1139514621117661341),(1562,1085496717980950733),(1563,61147003124512628533347499552801423432),(1564,1630361895557636173),(1565,198465338834984),(1566,4243237584543737692202),(1567,1117012560395837527),(1568,579425458482892557694504747046),(1570,32038674276311596202786826),(1571,108203325485551235583762470),(1572,134702188298408),(1573,8191282194922742038662),(1574,886435798775119776134854410298),(1575,9335106446426121650314),(1576,1139516821147566234),(1579,886435798775146797732618633280),(1580,8043618171435868471354),(1581,990463861641951598581708652594),(1582,1139543212648243404),(1583,8855364999164310569018),(1584,517972784979566618),(1585,136354006147224),(1586,27649572944),(1588,101167351947411),(1593,8486321976872633163830),(1597,1666466566462398514),(1604,118207634620554),(1605,139100906021032),(1612,1139544862318362829),(1615,9187519002281500024982),(1616,136901546647641),(1617,136905572950073),(1618,138542827675707),(1619,15772475614),(1620,1414189110893436978),(1621,136903762043084),(1622,8523395679932774801543),(1625,136903761952921),(1626,16175161566),(1631,1139547610493149365),(1632,1139539913106481325),(1633,1139544860908806325),(1642,1139539913106366621),(1649,842273747645841542),(1650,842273747646120104),(1653,1067475172176052429),(1655,1044962122311327951),(1658,1121530462130856089),(1663,9335174029561080512725),(1664,1842071214915747880),(1665,1121528814004134022),(1666,921139219441970303187357958226),(1667,9335174016365196017848),(1669,1121530463204868153),(1673,76473708738656327737770163),(1679,121510599155912),(1680,1071983718196101225),(1702,1121523315305160857),(1705,1121530463137489065),(1709,12618090910408166268950),(1710,12618090910408166268998),(1713,130873009199294454394388522),(1716,1139547609687883957),(1726,16107610289),(1729,1071983720074961031),(1730,71939277598836294445219982),(1731,8781618566815152193671),(1733,83022993629238),(1735,11806479223652350410805),(1736,114859759342597481028894773),(1737,213309618290737),(1738,13429788193594314203180),(1740,222105711312945),(1742,1139531114798727325),(1747,1071984270166769763),(1750,981904030141407378),(1754,589330491430653589614803370122),(1760,9335052420824927109274),(1762,1121523865061097589),(1763,8191327264457341853834),(1766,6899906535768877908119),(1769,130304208887976),(1773,6125441223305713281887692984041478),(1775,4612104892779514462257),(1776,8781690634857772138630),(1780,1135009371148263485),(1782,1040455773166624934),(1784,8523413693780991590534),(1788,9335151499467107565724),(1789,139102919409821),(1793,963870386017198219),(1795,101167352037514),(1797,16175055055),(1800,74962293218733703799570541),(1804,1049465171377447046),(1809,995415378779332754),(1820,1949911),(1823,1116978479696125980),(1824,1117012564556595289),(1829,837755298839748666),(1830,1139543212648366256),(1834,1572927),(1836,9335151511563211866284),(1837,118210855911559),(1845,9187577558973266985127),(1848,193521630543951),(1849,12765628834750780792858),(1851,1139516821147680944),(1852,1135043455740772441),(1853,1121528814205984944),(1855,16913219677),(1859,1139544862318485692),(1860,9187564043226314096808),(1861,569519521387309359251695526038),(1863,9187460452737296728210),(1865,1630362445917470779),(1868,15503966415),(1875,136353804386393),(1879,963883580156223566),(1880,70428415494743934782554318),(1885,1044952773643403353),(1886,9298158927726081425501),(1887,1080977172481056822),(1888,8006850813222993854616),(1889,119311374590104),(1890,1441187619047702584),(1892,13208386729564038815782),(1896,4612104892779514535976),(1898,13208337187767973437495),(1899,1949915),(1900,103916131229846),(1903,9298194954321929101383),(1905,101167351849095),(1908,14631010397),(1910,6936839127603273488371326264623110),(1912,1121523862846480534),(1915,999899732926161038),(1919,1558295504352665629),(1923,103366643605651),(1929,15973703895),(1945,6899911046515666509959),(1951,136903225057464),(1954,76169411027718040785748122),(1961,15973671119),(1964,11437499272096421175318),(1970,1826902),(1971,1035941176207327271),(1975,15436529703),(1977,15703957547),(1980,9298239962829606625341),(1983,1121523315305357481),(1986,4169256924874063159318),(1992,224308761436232),(1993,6863017558368784269427),(1994,36271648864101102483046444),(1995,1612345848116297783),(2012,136351656190009),(2018,8043708243427744768027),(2020,950361788171845811),(2027,9335137999664952344752),(2028,61147003124512628533347499553137000528),(2033,13429788193594314154028),(2034,1121523314298642585),(2040,9150404801458388541468),(2044,138553095553086),(2045,224306613780509),(2046,75264229273503114548084790),(2050,3283912300072813297704),(2051,13208332681419566997559),(2053,122606016217116),(2054,1121528813870096557),(2055,85770296107069),(2057,16643727447),(2058,15089999668772650590265),(2061,16107814993),(2062,963872585039945786),(2063,102816485367922),(2067,9187577548526832779416),(2070,83568722632727),(2071,10201276503),(2074,1139547609419391129),(2078,9335137985368885264541),(2081,139104126632042),(2086,1121528813870317752),(2091,138542827675677),(2093,9187564034979037544632),(2101,14966014030),(2104,13872496536164938293303),(2106,1139543212648005808),(2109,1121530463137374361),(2110,1139540462795194525),(2112,9335174000970690699378),(2114,1139547610493157490),(2117,1824007880823758854),(2123,13208386729564038815799),(2131,9335151511563211907253),(2136,1080992565912535083),(2137,1116994972370542650),(2146,76473745668169972097417368),(2149,1117005967486820430),(2150,1135020366264770638),(2151,1135039057962598493),(2154,1135024764043100249),(2158,1035911484024758359),(2159,9298240005716868702286),(2168,1135035761441079339),(2176,74961592138866218084008086),(2184,981886983817895994),(2189,71939277553795349764784262),(2195,126457193234599),(2198,963856092365529116),(2200,9298275991629310173273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b231dc2791279 0x19c475452d89ae 0x172e2e5827c8cb7 0x14cc38a823d1299) (w 0x2b7c313423d84ca 0x2afc42b436986d2 0x106418f467b90c6 0x4341d5853715be)) (q (w 0x17d42b2850f145a 0x163420b4683803e 0x200419083f90d3f 0x2022387c46d012a) (w 0x37a442b47178c5a 0x12045f245918b22 0x1cae23d8b848e4f 0x172a39ece7f04f9))) (q (q (w 0x4341f083e306de 0x8e200fc01f004e 0x1c8c18a897b0e4e 0x118c22f81dd0eee) (w 0x17cc54e85330d2a 0xc6c400858d0bea 0x7e26b801e8b97 0x319234ac321082d)) (q (w 0x283437e47278ede 0x21458883e30b1a 0x2ce23e6ca07017e 0x2ea421387db8636) (w 0x113c23a47df810a 0x386411e86810c7a 0x2c3c1ec84d10696 0x1f7c1c680f50dfa)))) (q (q (q (w 0x2ec05685f504ca 0x2fc28b80670b1a 0x8f63e68767010a 0x25411e869507bd) (w 0x19c2c6816307f2 0x28dc50387cd0a2e 0x8f625e8e2282c7 0x43418a83e30e4d)) (q (w 0x25440080c31d4e 0x58c28b808507f2 0xd2e05e8c30821b 0x113e04282ed12ed) (w 0x2b74227850510f5 0x8dc252824d074e 0x21c2252c3f9012a 0x4fc385881f13d2))) (q (q (w 0x113c42a44a5894a 0x2afc56e824d074e 0x1294422884b10a2 0x1ce407e86dd07f2) (w 0x58c2c685330ce6 0x33bc1b283f6889f 0x6b44cf87fc86cb 0x299c33981610e72)) (q (w 0x14dc2d586270296 0x17d4201836906ca 0x58c28b858d089e 0xd2c0338465017a) (w 0xd2c1c6838f0706 0xe5a0a5ca3706de 0x145c2fa83ab0d06 0x380c0138069004a))))) (q (q (q (q (w 0x52c04281630186 0x20a409f87c0804b 0x6b642a88af10f6 0x208443982551465) (w 0x22c21b2c62d109e 0x299c0d683650e2e 0xda61f1858d0fc6 0x36141b489c10851)) (q (w 0x145c04a83df021a 0x30c0138069047a 0x52c51b8025010a 0x158440b436982c6) (w 0x19cc5c287bb0906 0xc7c3f1836d0ace 0x1cac3ed88010852 0x3a9c5c2436d9002))) (q (q (w 0x16341b483cd06da 0x8f44008517012a 0x2140618019004e 0xe5c2628a37004a) (w 0x660b1814b1c06 0x9618e837f084d 0x2f7486a801f1039 0x1fe43c4876f062a)) (q (w 0xf8c08687e314b6 0xe2c1ef8d85085a 0x9c01280190be6 0x2004061823d00d2) (w 0x2141fc80950296 0xc5200cc1630a2e 0x7e2318777205e 0xfe404a858d1002)))) (q (q (q (w 0x436042899a804f 0xa1c433414b817a 0x2292143c4af047b 0x82444e889f0d7e) (w 0x18f414387e3169a 0x1e1429984db0556 0xa1e07e88d908c6 0x277409f890b0411)) (q (w 0x1e1414381dd0472 0x1fe407e86dd08c6 0x48c5898e990b1a 0x14c1c18055063e) (w 0xfe404a8e0b0696 0x11b432c836f02c6 0x9c0a5851708ca 0x58c1d842878032))) (q (q (w 0x2d341048a8a8697 0x1e147058aa1153a 0x14dc091834b08c6 0xc742218441082a) (w 0x16340a582870636 0x641b7851707f2 0x27aa00cc02708ca 0x660138019071e)) (q (w 0x2d3428c8aff13cd 0x82434288a2804f 0x1e1418a8481004e 0xdbc2c688770eee) (w 0x49409080c91002 0x10b45d483f9012a 0x2bc01284270886 0x2ac08680850032)))))) (q (q (q (q (q (w 0x2d4c1ec40198032 0x134400c858d08da 0x105c53785a2804b 0x25401288010b1a) (w 0x6426584d107f2 0x9604289e50a2e 0x30c2013c65b07c1 0x7a012c02501ea)) (q (w 0x2ac40083f90b1a 0x7e04a8025017a 0x145c04285f5004d 0x227a012c0190e1e) (w 0x299c0d684d706ca 0x168c5a681210246 0x3dbc11b40278b1a 0x163407e86dd0222))) (q (q (w 0x16fc55787128193 0x324462860516ce 0x168c26886730f76 0x216a064c58d07c6) (w 0x10ec06488d3015e 0x168c28d84d10fc6 0xf8c0138ba90b1a 0x2c1c1f085f307b2)) (q (w 0x1c3c012851700ce 0x2540b1801f0032 0x109c22185ca804b 0x1a405e83e1160e) (w 0xfe404a80251862 0x640b18517010a 0x96387801f1752 0x58c2fa8095004d)))) (q (q (q (w 0x5c42f785f31542 0x942158441063a 0xf62013c085003e 0x1c3c01383e312ca) (w 0x9421680bd0032 0x2f488d8085003e 0x7c3878025085a 0x6628b80850032)) (q (w 0x24f200fcf6f0d41 0x163416e40258b12 0x21604d8910804f 0x294c046843d0425) (w 0x89a064caf90bba 0x1ddc0ee831507f2 0x43604d846308b2 0x4cc1368f330489))) (q (q (w 0x2e0400c88fa8223 0x2a120b1ccab0297 0x95c18483fd0382 0x6b60c88c4482e3) (w 0x2572109c4e917dd 0x326465542878a22 0x1ec216ec5c50fc6 0x444521434b88f6)) (q (w 0xd9627e8ae28223 0xb721b4c63d1945 0x2b5413842dd802e 0xdb63c1886c84e3) (w 0x17942e986430de5 0xe3e1f2827c86ff 0x11d21cbc6230409 0x44021d5c4d11d4e))))) (q (q (q (q (w 0xc7a1d8c473088a 0x1a142c38dad083a 0x13341108ad91592 0xf3635c881a8443) (w 0xfde2c681231799 0xfdc80d87bd21a9 0xd1c1e685170246 0xbe45e643f78a2a)) (q (w 0x8a473b82e308f6 0xfdc5c185c5218a 0xd1c1e6827f0086 0x409c55042298a2a) (w 0xfdc5c185c51d86 0x145413f83cd0452 0x273c8424229868e 0xf441fa427f96ae))) (q (q (w 0x128c2228bef058e 0x3b0c35c856301a2 0x5840b685c51706 0x34628a834704fe) (w 0x5b628a86eb1729 0x2e0c0b680d10a65 0x294c186884481a3 0x9dc400870d058f)) (q (w 0x3b0c62e8229049a 0xab40688515068e 0x89c0ee8445159e 0x2112171cb83087e) (w 0x3ff217cc8711f2e 0xbe4389882304aa 0x200416380fd0f3e 0x39542b3812f0262)))) (q (q (q (w 0x1f6428b8884858f 0x200404a819d1152 0x39541638249023a 0xb8c8428b590ace) (w 0x89c2df82ad03ba 0x111421f8ab1159e 0x5b4293847b0452 0x3b0c0688c5d17fa)) (q (w 0x4765c18515068e 0x1c2c4288119046d 0x5b607e8abf0dba 0x8d41fc81dd044d) (w 0xb1e3b7896b062a 0x5b628a816d1001 0x1e2428b8b3f0205 0x5b44ef8845058e))) (q (q (w 0x9dc28a88011caa 0x128c1b39085049a 0x34462e8bfd023a 0x14545c1847b1d86) (w 0x203c068c229068e 0x5b62c68786823b 0xb1e401811d08f6 0x2002171c9410c55)) (q (w 0x246217cc5150e3e 0x11d42808ba1076a 0x54c17c88171046 0x14544008acb0c7a) (w 0x16fc171415389ae 0x11a41f1898b14b6 0x18f435c84d702a6 0x14544008acb0c6a))))))) (q (q (q (q (q (q (w 0x8a406882c70b1a 0x346401811d068e 0x184208ec3eb0d31 0x7340e782c909b2) (w 0x72c0e38c0882a7 0x146254197832e 0x37e05a80df000e 0x97c0e1820b0db5)) (q (w 0x1534460845914a6 0x13641fd41cd84aa 0x38e2114c4750a36 0x1ce45d542c78be2) (w 0x2afa171ce550ce6 0x2afa17cc885156e 0x184368430d9f72 0xa8c431406380c6))) (q (q (w 0x18c0df8173051a 0x774038820b1b26 0x2aac11b823305ea 0xc34428870b1176) (w 0x258c07e86dd05f2 0xbfc17182ad08ce 0xc3653282f485f3 0xbdc460825f0db5)) (q (w 0x285448343679046 0x2f24428811915e6 0x1c040a142ff85fe 0x23042a686a10132) (w 0x2d540ee82ff0d82 0x218c41d8a9f01c6 0xafc0c88199117a 0x4ac16082b10386)))) (q (q (q (w 0x12ac411889305ee 0x26650d82ad0a72 0x214408c80470469 0x218c0718a451792) (w 0x82c10a82171076 0xd9c12d82bb055e 0x224c17b8a1b0132 0x2fea023c2ad1046)) (q (w 0xb64153409997ee 0x50e2c68bc08257 0x1cc2105d0dd111d 0x1ea10ac58d205e) (w 0x1204594407b8902 0x16345f48888846b 0xbde2c68462857f 0x40a17fc58d08bd))) (q (q (w 0x163428d43678906 0x24141a885cc876b 0xdd21a8c58d0a32 0x2642da437588fa) (w 0x14c4029814c8133 0x5360c285f11606 0x18dc762815900e9 0x1d62c687430dc6)) (q (w 0x16e21e6c7a70aed 0x163461743d19436 0xfde29488b087eb 0x286c201c9170b71) (w 0x25344ff8288882f 0x163409f8084883b 0x6f62c681bc884f 0x6fa0ddc58d0375))))) (q (q (q (q (w 0x163418441bf8b1a 0xc1e2c683068613 0x3b1211bc58d046d 0x1634119442d8b1a) (w 0x8e62c682388467 0xf2a220c58d08e9 0x163456e43cb8b1a 0x11162c68ae68887)) (q (w 0x116a227c58d08b1 0x163433944598b1a 0x11762c6845c88b7 0x3f222fc58d0fcd) (w 0x163423040fd8b1a 0x118e2c6846688c3 0x2eda232c58d0ce9 0x163436644678b1a))) (q (q (w 0x11d62c68d9088d3 0x1472251c58d1b1d 0x163428f44a58b1a 0x12f62c68520895f) (w 0x168a274c58d0a45 0x163432445058b1a 0x14762c68dda8a37 0x176228fc58d0b75)) (q (w 0x163431645218b1a 0x2362c6808c8a47 0x1a722b0c58d0d21 0x163435045638b1a) (w 0x14062c685008aef 0x1afa253c58d094d 0x16343ab45898b1a 0x16ae2c687348b47)))) (q (q (q (w 0x1b3a2dac58d0f21 0x163436445bb8b1a 0x17362c6899e8b97 0x260a0f7c58d03dd) (w 0x163437f45d38b1a 0xb3e2c682ce8bb3 0x26aa2eec58d1465 0x16343ec46118b1a)) (q (w 0x18ae2c68af68c4f 0x2e12316c58d15e9 0x163459046378b1a 0x196e2c68a588c93) (w 0x2b02339c58d0e61 0x16345e646758b1a 0x1a462c68ab28d07 0x294a34ac58d0f05))) (q (q (w 0x163458c469d8b1a 0x1ae62c68bd68d43 0x5d235fc58d1575 0x163412f41758b1a) (w 0x1b262c68b8884bf 0x15a1e4c58d0791 0x163446040578b1a 0xdde2c683768d9b)) (q (w 0x247a367c58d17c1 0x16344a846f38b1a 0x1bfe2c68a8c8dfb 0x24e2075c58d01d5) (w 0x163401f47018b1a 0x1c362c68bca807f 0xb12387c58d17d1 0x163425d42c58b1a)))))) (q (q (q (q (q (w 0x9ce2c682728977 0x7a38bc58d13cd 0x1634541401f8b1a 0xece2c683b28e3f) (w 0x1b021fec58d07f9 0x163462c46c18b1a 0x1cae2c68c5e8e4f 0x12da398c58d119d)) (q (w 0x163417d44b78b1a 0x1cd62c68c3c85f7 0x31023abc58d1401 0x163439047838b1a) (w 0x31e2c680c68e43 0xb821e9c58d07a5 0x163433d42e18b1a 0x63e2c6818e8cf7))) (q (q (w 0x322042c58d0109 0x163408640c98b1a 0x5c62c68170821b 0xeaa1b6c58d06d9) (w 0x16347fc43ab8b1a 0x54e2c681528f0f 0x8a20e6c58d0399 0x163417c42298b1a)) (q (w 0x16362c68a4485f3 0x68e22e81a3089d 0xf62325c0ef0c95 0xd723c8c0290042) (w 0x1434561435d8446 0x1ec602188ca8f4f 0xba23dec51715f9 0x14ec02842e98086)))) (q (q (q (w 0x14ee28a892c80a3 0x271a1a4c5150691 0x143460047cd8086 0x57e168815e8fb3) (w 0x27523edc5ed1411 0x144c525450d8a1a 0x10be2fa842e8a27 0x133a0f6c1ed1249)) (q (w 0x2022332c6650032 0x1f9e3fe87df8e26 0x206e17f87430fa9 0xe361c6850f0cc9) (w 0x21cc4308ab51169 0x2872287c8b7109e 0x12bc402466593a6 0xe3241ec8071ede))) (q (q (w 0x107c264438d81ea 0x216e2118082907f 0x195c136829f1b59 0x1e8423148658d96) (w 0x54412348c19d92 0x12ca462c1fd132a 0x145c77b409d813a 0xa4c02082948967)) (q (w 0xc545ff85b88083 0x1ce43a0876f128a 0x268c5c188d0852b 0x232604a8238862b) (w 0x232465c03f0e69 0xbda379c2c30de6 0x2142467c32717ea 0xd647ca48d19392))))) (q (q (q (q (w 0xc1c18485e3041e 0x12421acc7390f12 0x301c32f449186aa 0x13442e542e585ca) (w 0x7ac00086cc8b97 0xce41cf85048cbf 0xce617b876307ca 0x181c302819906b1)) (q (w 0x96c10b842c873f 0x123c2d146cd8c9a 0x8da46cc80d1696 0x8642c048db827e) (w 0x126c81a48e38446 0x6d628a81b491cf 0x14544058c0508f1 0x1454566831e91d7))) (q (q (w 0x23ee3a182fe91e7 0x1f8a044c0890855 0x1454612442b8936 0x105431a8580920f) (w 0x242e00c846e882b 0xa82486c0cf1685 0x95411b40a98152 0x20642da88228543)) (q (w 0x934344893d08f6 0x247e2ea86529223 0x16d41e3847b17e1 0xbdc3b1886b167e) (w 0xb4c1a78102878f 0xb4e2718f911232 0x108621080b708e5 0x101c2d1492d8012)))) (q (q (q (w 0xc842264407876a 0x6411b846f049a 0x12ba226c515012a 0x26d2007c00f0022) (w 0x1802008c26d1ba6 0xc9c105446f81f6 0x24d6126869c8c03 0x1ad63f186b51345)) (q (w 0x5a249cc2b507e9 0x4fc803823903ba 0x10b40c9837e82d3 0x22b413185bb0612) (w 0x3574234832306c2 0xf4c35f4323877e 0x98c2e5889887a7 0x2234436816d0882))) (q (q (w 0x41aa35fc515112e 0xe4c44ccd5b0a9e 0xbdc3bb8322927b 0xf4c22d87d70e72) (w 0x1ddc28b8d5d06c2 0x10c35f803105ee 0x2292191c3930a2a 0x21bc31f83ab0dfe)) (q (w 0x1afc19185711146 0x116c3eb83930086 0x11a442643238a2a 0x24f21d5c8471096) (w 0x145c01883ab0136 0x1ddc1c983231002 0x1102191c51505ee 0x144419143d38b96)))))))) (q (q (q (q (q (q (q (w 0x15c61f184668647 0x203a2e5c2b10bb1 0x110422e869d0d26 0xe4c605826307a6) (w 0x2b9409a4263901a 0xbdc0fc81a28d7f 0xc8c1c9880d04b2 0x98c40087f90136)) (q (w 0x3a3a0d1c7f50a2a 0x195c1368ec3053e 0x7e60d185150d96 0x3b02131c4191825) (w 0x145447a904d1e7e 0x1454432429f8346 0xcbc3a489048647 0xed43bb8d5d069e))) (q (q (w 0x1e1a197c2f70882 0x91c624821b218a 0x4cc098854f012a 0x68c13682f70eee) (w 0xd3e1c985151eca 0x222c2688623048d 0x1b040b68441012a 0x9b47b2834f20d6)) (q (w 0xd3e1c980310346 0x20041d5809b1131 0xe4c17b8777069e 0xd3e28885150062) (w 0xe4c40184691009 0x141c1d544199eca 0x77466a813517ba 0x1b34294858d1106)))) (q (q (q (w 0x1d3c41887d11a0a 0x2b5426984d509b2 0x5b404a832509a2 0x10143608d5d0882) (w 0x1064435906b1102 0x1ddc39c87c91eca 0xe4c17b845b08c2 0xd3c01881a30cd2)) (q (w 0x1ea2018c5170a22 0x238c4d083f909a2 0x160c7618b4e864b 0xc948428715204e) (w 0x133409983930a2a 0x2b9441c43258346 0xc9426884d906e6 0x68c1e783930882))) (q (q (w 0x43612a810c864b 0x203a192c0310649 0xf3e1c9834f82da 0xc40d180d1064a) (w 0x211c0868ad4864b 0xe4c220832510d6 0x68c01881f91eca 0xf8c0e088ee821b)) (q (w 0xed42a6889f064b 0x41ac437884b0b6a 0x68c1c981f9021a 0x2454023410d8062) (w 0x1d0c21682ad06fa 0x409c2dc824d0f2a 0x14542e281ab09a2 0x2212023c1a30726))))) (q (q (q (q (w 0x10b4156837d122a 0x16e412687950e86 0x17140d584d1204e 0x7e60d183930a2a) (w 0x68c28a85c505f9 0x302c023880e85fb 0x222a023c39302da 0xe4c0b6804703f2)) (q (w 0x68c06881351816 0xa1417e834e808f 0x3440868393008e 0x227a023c1a30062) (w 0x10b4156837d066e 0x16e412687950e86 0x17140d584d1204e 0x7e60d183930a2a))) (q (q (w 0x70442e80111cf5 0x1e543a1830911fe 0x40341f1824d06ce 0x68c06888f5053e) (w 0x7f45cf40119eca 0xb0c15a900b10ba 0x1e543a1854b055a 0x2294008889f0bc6)) (q (w 0x46835839303f2 0xa1414f85b5113d 0x11c835886f0022 0xe4c068810d026a) (w 0x1102008c0310346 0x1444008404789a2 0xe4c02381aa8023 0x297425c410d8346)))) (q (q (q (w 0x1d8426084df07ce 0x118c22083b512e6 0xf3c40141f981fa 0xc8c09a810d053f) (w 0x144401881a301a2 0x145464c822085fb 0xfea110cd69099a 0x88459f87270e42)) (q (w 0xed42688ae51986 0x68c26683930882 0x226c19381f88443 0xc8e407816d20d6) (w 0x145440083930442 0x886018801105fa 0x20041c9810d0645 0x145411081350022))) (q (q (w 0x144401881a301a2 0x406c1da40118a2e 0x68c28b839300b6 0xc4288829e8063) (w 0x1b0402c40118022 0x3f404d89730063 0x443fa40598756 0x1794478879c8023)) (q (w 0x11fc47440d18ace 0xc9c73883e908fa 0x63c281410d96fa 0x68e0e08406831f) (w 0x22a2110c4691005 0x1ffa14fc8810b6a 0x32217ec8050442 0xd1c00840c9856a)))))) (q (q (q (q (q (w 0x32cc2ea8a608023 0x70c03a4323893e 0x27d40bd82ff068f 0x1d5c403434f856a) (w 0x6fc39681bc86fb 0xeae0088b968727 0x3a1c330813103a9 0x7562e7896f20ea)) (q (w 0x2d1a1e7c0111969 0x4460386a905ca 0xbfc1a389f485cb 0x11ec09b80d08833) (w 0x3460a58ded19de 0x41c403d835706fd 0xd5e4518257187e 0x11ec240814b1001))) (q (q (w 0x219c55185ba86ff 0xfa41ac86068973 0x1306608879886b3 0x9f2266c011194d) (w 0x2d42269c3e509c6 0x96c36d84d58fda 0x18742ee425b89a6 0xd663dd835889bf)) (q (w 0x1aea271c3e905d5 0x406c17545078022 0x9342ee45119112 0x145e48c8b508a2b) (w 0x138e42c84e310c5 0x2c343a8848716a1 0x95c068454f89a6 0x157c1ed40d18ff2)))) (q (q (q (w 0x289418f83350afe 0x4407489e10836 0xab437040e9918e 0xf6e29384da866b) (w 0x106e0e1817b00e9 0xd1a2afc6311115 0x22f485889f5056a 0x2621a3c2ff10c6)) (q (w 0x440e240998bd6 0x1d3c7fd838e838b 0xaee15d812d0db6 0x2d14243864302a5) (w 0x2a8c25c82f507fa 0x121c7ec41539086 0x121c61b438f8f76 0xfa42da8e71161a))) (q (q (w 0x218c0a9885c87fb 0x116c3eb873910ce 0x22a437d884c82a7 0x16361c680088973) (w 0xa342ce8fe30c55 0x1b6c3db87d3086a 0x3f43e582af0562 0x56c0aa88c0886b)) (q (w 0x14a434e85dd086a 0x6660cc83a482ab 0x98418086c50c0e 0x1ed2130c56904ba) (w 0xe741aa8d95090e 0xd121cec5050882 0xfba1d2c71304c2 0x442f785330cd6))))) (q (q (q (q (w 0x173c60d8b7087df 0x1d622cec7d90022 0x178c738847b09a2 0x167620f859c8b77) (w 0x14822f2c49914f9 0xe3e22d85b5071e 0x269447789d92099 0x15f42f6855b0fb6)) (q (w 0x1d044a2873c8a43 0x73e0e783088ab7 0x10aa184cb4110b1 0x11ec1da442b802e) (w 0x73e12981ce8bd7 0x1f8a303ccff0cb1 0x8fa311c91f1956 0x1ad211fc011092e))) (q (q (w 0x125c4b346438d66 0xf2a32bc3190636 0x196626884ef171a 0x16fc65f85670339) (w 0x2b3c3298135055a 0x11ec0e586590356 0x6762e286b51aa6 0x22cc0c3819b20e9)) (q (w 0x246422041879156 0x104c2498b308337 0x125c5e946598022 0x171435989f2892f) (w 0x269a330c011083e 0x4420f85c50d66 0xab48408b8c8d67 0x1b061a28713049a)))) (q (q (q (w 0x2602362c2f3115d 0xe7c04646cb8c7a 0x2f7a1cfc45b0f76 0x445988a9d07f2) (w 0x2a8467586a48d9b 0x1894314863d07f2 0x40c4aa83fa8e43 0xfee0088b648207)) (q (w 0x10ba396c49b0f4d 0x10be008814b0926 0x168a249c63516d5 0x222239ec1371a42) (w 0x18f433a40d581aa 0x1c7430788548ea3 0x183e4eb884f10a2 0x11cc67f8bc31539))) (q (q (w 0x1976008831b0cba 0x442f2444d889a 0xc7c19984991216 0x1f9445743338022) (w 0x179626885048933 0x2fb201fc03f1451 0x2e741eb47a98022 0x217c51485670642)) (q (w 0x442f78be7189a 0x1ede3b6800887af 0x78c06384b10531 0x7b2063c2ff0dc6) (w 0x31c09689fb2116 0x1cd42d085c306f2 0x4ec23087ab13ae 0x141209dc84d0282))))))) (q (q (q (q (q (q (w 0x406c2f241eda036 0xde624085b48533 0x39c2258d0b30e55 0x444d345c39cfe) (w 0x159c2528d048bcb 0x19a42f2868107f2 0x12f4260840c8d03 0x1da43e786810c7a)) (q (w 0x1b341a686d5062e 0x39c423d84371872 0x218c5f3872b0612 0x1f2c17b89450ec6) (w 0x114423087ab01fa 0xfc749434d8022 0x10363a48330807f 0x200215fd01b057d))) (q (q (w 0x1a7a25ec5bb021a 0x1ae45d7809f02d2 0x4fc193900702f2 0x1e7c17f87230b26) (w 0x134437844c181fa 0x25c42db80af15c6 0x44041841f0a66 0x1b560e0801e8b6f)) (q (w 0x295a395d0b30e4d 0x16fc1b78a3b152a 0x149c2998e930c56 0x1eac0bd8083083e) (w 0x7e23a4c01108c2 0x120c17d41f982da 0x1e5c40142fb9002 0x1fdc3fd81e9101e)))) (q (q (q (w 0x23323b4c2ff0dc6 0x2d7a3cbc47b0296 0x17ec5f547c989ce 0x1c442948e93212e) (w 0x1eac07e879f05fe 0x201440487d188c2 0x1fec29b88070ae6 0x270c00445738f52)) (q (w 0x132440280f1022e 0x19d431283f90a52 0xf8c2688aa10c7a 0x65475383b50882) (w 0x201c3fd81e90ae6 0x1ea407e87cb024a 0x24b2078c011071a 0x33c4af80911956))) (q (q (w 0x45e008838d18c2 0x18f422084d11541 0x14a43e886251436 0x45c0ca8547100a) (w 0x201c07887fb03d2 0x1ea407e87cb024a 0x38fc06b8c6081e3 0x2ec208bc72b1c82)) (q (w 0x1c240a58a9d0c7a 0x7a417d80fd0f96 0x23c23d81170ff6 0x201c17b894501e2) (w 0x3c609181250f52 0x45e40785c10f91 0xbee0048011067d 0xcfe008838d0842))))) (q (q (q (q (w 0xcfc2b9c47b0ce5 0x22f450d85aa867f 0x1fec19f87f7022e 0x116c07887e10ed2) (w 0x48c09287a9100e 0x14fc128879c81e3 0xfe433a86290c9a 0xc5c19087cf08e2)) (q (w 0x209c4f5848d09f2 0x3904466828707fa 0x7a434384e5194e 0x1fec71f8ea711a6) (w 0x1d8c34685932196 0xbfc39182f7128a 0x3f43e5845b0f76 0x11ec282843709a2))) (q (q (w 0x946008901b076a 0xc8400480bd1015 0x123427284f90842 0x20b472583b3050e) (w 0x164c42c9111102a 0x4423d843709a2 0x19d431e876a867f 0x1084644847307f2)) (q (w 0x4414381250086 0x286c086880487fb 0x12ac1fe88011d5e 0x11ec26889450b26) (w 0x94419f81e9194e 0x14141da82f70ec6 0x3c409281232036 0x48c2828ee90022)))) (q (q (q (w 0x39e2086c0f12036 0x1f0a128c7f70dfa 0x2432e84770676 0x94465384211912) (w 0x134486690cf050e 0x196c3b4850508f6 0x49408680110ce6 0x436078901b0246)) (q (w 0x130a19fc0110e41 0x4060f48c610202 0x48c09284b11c7e 0x43428283b5100e) (w 0x20c21fec0f12036 0x201c09188590202 0x3c480d810d0a0a 0xd361a683b288e3))) (q (q (w 0xdbc2cc890d0995 0x123437c87550662 0x437441b881f09ca 0xbdc3b1833f0a52) (w 0x10dc26880fd0f96 0x181a198c01103d2 0x20d489687990642 0x179219fc01108f6)) (q (w 0x2004314863d07f2 0x226c1b38529176a 0xcc419f8903103a 0x25143b1834d03d2) (w 0x141407e87cb05ee 0x1c32198c3b508f6 0x7a40bd84c30f7e 0x1234206433f8022)))))) (q (q (q (q (q (w 0x20441b9835106ce 0xbdc4a28763106a 0x200a1a6c3b50a0a 0x1fec19f834d1206) (w 0x48c09283310a72 0x43428284d1100e 0x11c41fe80f12036 0x218c19f89168663)) (q (w 0x134440381230662 0x3c480d810d0a0a 0x1b3418d86508663 0x20dc25285290ace) (w 0x18f4340433f9082 0x14a418b86250f9e 0x139441488af091a 0x3f43e5833f0c5a))) (q (q (w 0x94432d847b086e 0x141486683b5219e 0x159c252880e862f 0x2547ac824d0d12) (w 0x10c400480f509ea 0x7a41288421062e 0x196c3b490cd219e 0xed423d83310ff6)) (q (w 0x406c09181250a0a 0x1c8c17b8763100e 0x4408680f105fe 0x3a9c2dd8e4081e3) (w 0xbdc1da89452196 0x4943fd87f70d0e 0x3c43d4901b0246 0xa6432940f59012)))) (q (q (q (w 0x3d452486bb0236 0x3c402187a9099a 0x15a446c40f58022 0x436402880d0fea) (w 0x20ec45e88d30b55 0x3284319410d821a 0x1f8427382b90b56 0x1d645a6425188b6)) (q (w 0x196c282847b09a2 0x48c5f6901b0ce6 0x4407880f5024a 0x39041fc8efe81eb) (w 0x11ec75380830692 0x2014253880c862f 0x1fdc17b8785062e 0x3d429980430ff6))) (q (q (w 0x3c43468123024a 0x494091810d1012 0x240c2db8e40821b 0x42cc75388d31c7e) (w 0xbdc1da89452196 0x49409185972036 0x3d440380f10086 0x1f8408b410d821a)) (q (w 0x3f24450411788b6 0x17ac4d14331929a 0x165c35d901b0a92 0x10c0d083310a66) (w 0x44078810d01ea 0x45e08b87f6821b 0x137450d8083113d 0x45c41d88bd0b56))))) (q (q (q (q (w 0x1f8409281230ff6 0xbfc22d87850dc6 0x686021853305ee 0x227a08bc1170ff5) (w 0x18b426e901b0a8e 0x1f8408b883b117a 0x116c3fd87850dc6 0x68409182f705fe)) (q (w 0x3c407a8807021a 0x3d60088cb501e3 0x43633991310dc9 0x229208bc2f7128a) (w 0x20020d0c8290782 0xc3c25d433f842a 0x219c8598259080e 0xc3e078805b102a))) (q (q (w 0x244c5a581a31019 0x68e17f871102f6 0x38e4753830f100a 0x17bc07a880700b6) (w 0xf5a187c12501e2 0x21a4416862d07c6 0xd2607e879f0086 0x425c39a81c10fd1)) (q (w 0x130c24c817b17d6 0x17bc403834903d2 0xbfc388812301e2 0x3d418780fd0f3e) (w 0x20b485985aa8693 0x38445af434d90d2 0x39e471f866509ce 0x1c445f581a30382)))) (q (q (q (w 0xd3422d87e105fe 0x23342d588ae8347 0x17bc40381a3106e 0xc3c091812501e2) (w 0x80c20a41a381ea 0x4d43b681d10bbe 0x1ebc5dd8043203a 0x137440141d188f6)) (q (w 0x744101c80f0fee 0x2d34220850507c6 0x1f841a481a31dae 0xbfc22d87850dc6) (w 0x3c42f7880705ee 0x3d41878123024a 0x74600884788347 0x24c2187c01107bd))) (q (q (w 0x4426743498022 0xd4600883e0869b 0x47a1d9c01107b9 0x44239411f8022) (w 0xf5e00884c88783 0x2b421eec0111501 0x4459543df8022 0xff60088b2c87c3)) (q (w 0x32b2206c011179d 0x446e044158022 0x10de0088dc68843 0x1492238c01117b1) (w 0x4475844738022 0x29600880a488ef 0x3af223cc01116dd 0x445a3448d8022))))))))) (q (q (q (q (q (q (q (q (w 0x129600891008933 0x12a253c0111d15 0x44017404b8022 0x9960088264805f) (w 0x1f1a258c0110f45 0x444f044c98022 0x89600882248997 0xe1a1e2c0110789)) (q (w 0x442ba43878022 0x13760088a26899f 0x23920c4c0110311 0x4447b44e58022) (w 0x13e60088a0489eb 0x3e2292c011145d 0x4431b40f98022 0x20600880808a7f))) (q (q (w 0x19e22a3c0111375 0x4458745758022 0xc1600883048b33 0x1d2a2dbc01113dd) (w 0x4401a45df8022 0x131e00884c6806b 0xd922f2c011193d 0x4448443658022)) (q (w 0xec600883b08bd7 0x20fa06fc01101bd 0x4418a46078022 0x460088294862b) (w 0x25143728101100d 0x16c3fb87fb05ee 0x3d4092812301e2 0x2f7459e88188203)))) (q (q (q (w 0x1aac0678334852b 0xa541fc84f907ae 0xc5c34180831002 0x13443fd87f70202) (w 0x1ddc3c289450dca 0x14cc403804305ee 0x48c09280f50346 0x36a080c0f100b6)) (q (w 0x14a424b862907f2 0xa5623d8837225a 0x1b8c14982b9101d 0x7a414a81e905fe) (w 0xa5607e87cb0ce6 0x1f8417f86e30405 0xcfa101c7fb08b6 0x5ec14a82030106))) (q (q (w 0x1e144a287fb021a 0x494091810105ee 0x3c402185330346 0x3902080c0f5100e) (w 0x3b5c34141a39dae 0x1fdc37284d90346 0x49402d82f7128a 0x3c408085ed0246)) (q (w 0x1e1476b820280b7 0x16c40385ed05ee 0x48c07a810101e2 0x21429e85a280b7) (w 0x2c7c51440f185de 0x4062c18d0681eb 0x68e1fc84d107ad 0x16e021805b0ff1))))) (q (q (q (q (w 0x1ab2101c3210e79 0x16c3fe42958a6a 0x54e02d81528573 0xbfc25c87231235) (w 0x8ac0a981e90456 0x54e14a868d0572 0x3401e86e700c9 0x1adc489823902ea)) (q (w 0xefc0e58915027e 0x1c441bd873903d2 0x22ec45682ff0e46 0x16c0a9886710f2) (w 0x2cfc1c7886a80cb 0x54e02d887110ea 0x406c404838f0ffd 0x1a342c9822b0972))) (q (q (w 0x194346859302a6 0x19629a80d9101a 0x54e406830d0571 0x1ee240857100f5) (w 0x54c15c88fb02e1 0x23415682b6852b 0x393449d81c107e6 0x3f43cf85430ace)) (q (w 0xab404642b7915a 0x167400b81c10d56 0x401c2b388011c9a 0x173c07e879f0a86) (w 0x22b45f282b71112 0x19411582b9052a 0x1960a981870a4e 0x24ec26883e3059d)))) (q (q (q (w 0x168c31e85671472 0x1a7214ac48108ba 0x8ac40d42b7856a 0xe0424a8332859f) (w 0x203c15b87fa862f 0x19615c825700ca 0x203215bcca50d39 0x354078406580ca)) (q (w 0x1ddc17f87231032 0xad43ea40d585ee 0x1a1463d847681e3 0xa0460a43338d12) (w 0x1acc00b433596c6 0xab4567433f8c46 0x13cc48f438189a2 0x147219ac3351966))) (q (q (w 0x4fc11c86b9013e 0x6b21ebc28d071f 0x217c35b8913007a 0xac41c7852a835b) (w 0xd1410781ad03d2 0x1ce40e58713039e 0xbfc391871108b6 0x37e21f9c0fd0f96)) (q (w 0xd14156824d2102 0x2b3a23bc5c50e26 0xd14156824d16ee 0xccc40044958e26) (w 0x8e423d809d049a 0x4fc2da8e710466 0x21d44358b3f03d2 0x1e2402d885710e2)))))) (q (q (q (q (q (w 0x1d8c17f872308b6 0x27607e87cb05ee 0x159c1bb81990c05 0x116c3dd868d1222) (w 0x20020ccc20f0396 0x73c1a2819907e6 0x1a3433489e90e26 0x66604e845b0e72)) (q (w 0x1b42199c49b0665 0xccc40086b9013e 0x5e412682551046 0x23443ce823902ea) (w 0x22a4431870b110a 0x1c44115809d0332 0x3f43e582ff0e46 0x21c4260886a813b))) (q (q (w 0x2dca0ccc05b10ae 0x1c4c24a82ad0baa 0xccc07a88a88667 0x149c19f88010332) (w 0x8ac3d4809d1492 0x19407e879f0b26 0x644382817e813b 0x8cc11b803d001a)) (q (w 0x4fc35b89130f3a 0xabc09c852a801b 0x217c0f482b10f3a 0x360e582c5001a) (w 0x1c4c0e7824f0359 0x215c431867b0396 0x1c4422d873900b6 0x159c6e2403d85fe)))) (q (q (q (w 0xc841fc85450cea 0x8e404a880b0782 0x3f43cf82ff0e46 0x4e640080f58936) (w 0x22bc1f98829027e 0xd1431889e9049a 0x7a422d87390cd2 0x6b615a87de82ff)) (q (w 0x16c3fe817f117a 0x1942c9803d013a 0xcce2dd8800858b 0x22f444584bd0b69) (w 0x116c3c48593115e 0x125625582f70ec6 0x1e2445e85c31115 0x17c1a844ab88b6))) (q (q (w 0xa6c51486b70642 0x12f607e879f115e 0xe2c29387fd035a 0x27402d85f30d5a) (w 0x21aa0d6c593007a 0xb1443a81990666 0x6b422d878900b6 0x2004057872c8333)) (q (w 0x22a444288230982 0x12540cc86311272 0xf4162809d035a 0x12f2032c59300ca) (w 0x14bc4008095062e 0xa343a2838f0472 0x73c0ba824f1052 0x6e41a289e90e26))))) (q (q (q (q (w 0x22bc45e829b027e 0x1c4422d87390b26 0x6662f982ff0e46 0x135c21c83550a11) (w 0x227c280873102da 0x18c415a89f511fe 0x1f8439c87fd0332 0x1cc4437419988b6)) (q (w 0x1a6a0d6c87b167e 0x93c26984d70b92 0x221444f81c3038e 0x12ac31889f511fe) (w 0xf40328199035a 0x16c22d87390f12 0xf6162809d0b26 0x5b2032c25101b9))) (q (q (w 0x1f8439c84d70696 0x94c1eb409d88b6 0x2342ee8913041e 0x37617f87230e22) (w 0x666659849320b5 0xc7a01ec3cf0079 0xb166558bd30cb2 0xc5e4fa854d1051)) (q (w 0x1ae404f80010a2d 0x1204197400189a6 0x406c77485048667 0x21d41bc886a8697) (w 0x251c03d437990f2 0x2c743a9407b82e2 0xad43a187230dc6 0xe3e6da8b028717)))) (q (q (q (w 0x40665981010d11 0xe7a01ec4cd0079 0x218c42c83090396 0x157c442430990ae) (w 0x73c127836287af 0xc221b1c3450e26 0xc6c109430980b6 0xc6e1fb88a88427)) (q (w 0x27f437b81eb18b5 0x6e40c8800f07ef 0x15b42a5824f0726 0x218c33d813f0ad2) (w 0x2f9c626886110ae 0x1ce4115805b10be 0x1e7c17f871108b6 0x125601e80fd0f96))) (q (q (w 0x315c5f585fb1d25 0x21c443a887303b6 0x93409c44ab8456 0x3441083f3027e) (w 0x116c39c88b1114e 0x12ac3e581e90e46 0x1e7c23087ab092a 0xf417f871101fa)) (q (w 0x27a445a866900b6 0x116c39c88b10df6 0x11843d584950956 0xbfc38880fd0f3e) (w 0x1e72006c05b007a 0x130c09f8beb0602 0x41f44ee413983d2 0x4b409e85bf2116))))))) (q (q (q (q (q (q (w 0xd140e781b904d2 0x22a425c89a90396 0xab415782b10272 0x340bd8c610986) (w 0x16c24a81e90956 0x116c3dd87390456 0x1e7c17f87230e22 0xf423087ab01fa)) (q (w 0x12ac42b400d8d1a 0x1e7c17f871100b6 0xf423087ab01fa 0x17c1ec885887e7) (w 0xc841b783c307c6 0x28a45778b870726 0x21844318869027e 0x116c3dd885f17ce))) (q (q (w 0x3f43cf82ff0e22 0xfcc01e84610f56 0x5fc28743c3801a 0x1ce4115805b1162) (w 0x341f9803d08b6 0x4e4362417f8786 0x5fc1ecc1e902f6 0x1c8c1f9800d0786)) (q (w 0x3402006c2ff0e22 0x11ec48c90351a9a 0x20040ca885d065e 0xc241df85f50a26) (w 0x4041cd831d0a72 0x218c48a8aa3049a 0x16c42b845b0e72 0x1704160826882ff)))) (q (q (q (w 0x20540bf8869032b 0x1c4c37d89e9049e 0x218c0e581cf122a 0x8ac02d886110ae) (w 0x1ce400685390a6e 0x5fe01e845b0f76 0x24542e681211fe1 0xacc22d87390396)) (q (w 0x22ea171c22b05c6 0x22c2171c2e3061a 0x7a422d873906c6 0x1a9a186c0fd0f96) (w 0x16fc36880770ea2 0x1b64134813d0076 0x73c48a81b9123a 0x116c3dd87390396))) (q (q (w 0x31840bd82ff0e22 0x130c15882af055a 0x10a4265407783d2 0x2022134c2d7039f) (w 0xb8c334830d00ee 0x16c15c868d0a72 0x360bf803d001a 0x1de4588631116d)) (q (w 0x1b8c3318121062d 0x7a40bd82f30536 0x3415c807700b6 0x3601e82ff02fe) (w 0x2534198821b1629 0x3401e822b02ff 0xb5e1db814a8537 0x16fc4a286130ca5))))) (q (q (q (q (w 0xb8e2a586df0e82 0x2dcc26885bf09f5 0xb8e17182ad159e 0x1f8476886990ac5) (w 0x116c1f683eb04a6 0x72c29183450e26 0x1afa179c5c10df6 0x165c299430d8356)) (q (w 0xc5e01e81530536 0x21ba197c2e30d81 0x117c1b9847b0d6a 0x15da1b1c87510d6) (w 0xd8c0cb830b045e 0xab465481df062e 0xe843298b7309a2 0x1b8c3d58e930b7e))) (q (q (w 0xbfc230862b0e72 0x14cc403817b08b6 0x1a340a9829b0a4e 0x1fec006803d00b6) (w 0x32440341df901e 0x340a988090cd2 0xf43fd82b903be 0x32610182ee801b)) (q (w 0x28a058c0b105ed 0x1b6420386e90902 0xb3c17a82b10382 0xbfc39189290026) (w 0x4e00681e9089e 0x217c164813f1241 0x54e7b7879c8147 0x1a74346822b0146)))) (q (q (q (w 0x70c17f872304ae 0x3fc15c82f5038e 0x3a423881ce8147 0x8ac068880106ae) (w 0xb92068c5390bf2 0xe546fd40e9982e 0x3a44008357118e 0x422c368803901a2)) (q (w 0x4b45a180cf00de 0x25409e81b11b26 0x1fec1578f590f3a 0x25142fc80a30a72) (w 0x116c3eb805b10ee 0x71c0e182ff0e46 0x3434e82ad05ea 0xf429b82b904ae))) (q (q (w 0x27f41ce87348147 0x1b6c2b780151ff6 0x31343c1807103c2 0x24a44308be7105a) (w 0x26a409f879d046e 0x342fc803d0456 0xbfc39182570d3a 0x11843d580fd0f3e)) (q (w 0x1c617a81c70386 0x4a068c2bb1059 0xabc7ac8c6100de 0x122c1bf871f01a2) (w 0x101c403848f090e 0xf405180710bda 0x251412b869d0d1a 0xbfc391805b10ee)))))) (q (q (q (q (q (w 0x71c0e181c1001a 0xfba009c2b905ea 0xf4c24088010106 0xae412b800d0456) (w 0x1be009803d0a66 0x1ffc40187b30d55 0x8ac0418017100e 0x12041e94071807a)) (q (w 0x1bc03888010147 0x11843d5803d0a66 0x1a7400987fb055a 0x3a4a037c2b904ae) (w 0x1864403835b1b4e 0x3f5c81e85bf0afe 0x13c43fd806f0bda 0x70423087ab007a))) (q (q (w 0x3434e82ad05ea 0x1c600982b904ae 0x254a031c0630ead 0x34415988390e92) (w 0xdfc7eb871f0b7e 0x122c400806f0bda 0x1c41e980a3090e 0x70c0e382ad0026)) (q (w 0x1a744a287ab0382 0x16c43b846105ea 0x95c006803d0456 0x18a009c80d0572) (w 0x130c6c981e7045e 0x93c17f8711011a 0x3a4c0ee83da80c7 0x1a9415685bf0986)))) (q (q (q (w 0x8ac0a9406f8d52 0x15ea038c2ff0e46 0x70c48940d19876 0x32ac0fb40e982ee) (w 0x176c50b81610202 0x15742008e89034e 0x177207fc57d0bda 0xb72080c3b5064a)) (q (w 0x4fc01f412d8cc2 0x21cc43881db02f6 0x3f423087ab0f3e 0x1c603887fa807f) (w 0x37436883010081 0x3d4400809f0d72 0x4e411c882102ea 0x1b8c3918711027e))) (q (q (w 0x95412681e905fe 0x130c09089a88083 0x95402088a7103e 0x16c0f4803f00e2) (w 0x4c3fd868d007a 0x2dcc3049084807f 0xcc410d82190a0e 0x8ac299803f129a)) (q (w 0xfe009800d007a 0x1eac439804700dd 0x11ec126810108c2 0x14dc2e289a3210a) (w 0x1fec01f857d01fe 0x3401e822b00b6 0x1041c540138026 0xf6445b850f114e))))) (q (q (q (q (w 0x8ac02d87fb0ffa 0x1c8c388845b0e72 0xfe01e801305fe 0x8dc15e81c71611) (w 0x1ce421685dd0466 0x10617f872308b6 0xebc31786cb07f9 0xc641f886170b7e)) (q (w 0xc9c0fc40478332 0x376009880e80e3 0x116c39c822b01e2 0x2e42078c2b90ff6) (w 0x66a07ac5ef144a 0x134c0bc800105a6 0x229c44186db027e 0x1ddc17f87230f12))) (q (q (w 0x27d40e381c305ee 0x116c39c88ff049e 0x18f416986328003 0x77411886db09b6) (w 0x200407a80010986 0x14cc115808304c6 0x3417b87770f12 0x1f8415a803f01e2)) (q (w 0x93c4fa81c70386 0x116c39c80dd11fe 0xae43fd803d0026 0x17bc02388208003) (w 0xec04e8064808f 0x8bc6c987570dda 0x11c37084c303ce 0x1f8415a82ff0e22)))) (q (q (q (w 0x9344fa81c11272 0x116c39c88ff049e 0x11e04e889c8077 0x11c031809d10fd) (w 0xad447f80010076 0xfc00680f101ba 0x1fec01e845b0e72 0x32404240018572)) (q (w 0x1ddc17f872304b2 0x2e841e6403b85ee 0x704367880e807f 0x1fec74985bf1cf6) (w 0x149c40384610f56 0x4c006822b1326 0xae40788001007a 0xc52006c7f90003))) (q (q (w 0x15ac08e40138032 0x170426b873102da 0x218c42f886910ba 0x116c3f087bb10c2) (w 0x58c18c842e807b 0x19618e821280c7 0x1cea041c6310749 0x2fc4938aa5010e)) (q (w 0x22c404188a6810b 0x20e22d87bb10c2 0xed2064c2650019 0x11ec262879107c6) (w 0x30445c81af14ea 0x6e206ec0bb0892 0x3652078c3450486 0x1cd417083110f6a)))))))) (q (q (q (q (q (q (w 0x77407888a90636 0xa5c49282b50562 0x1c3c1d187fb02f6 0x20c06e880105e2) (w 0x1c4417b89450f52 0x3f43cf82ff0dc6 0x3405d8449019e 0x3c206ec0c90572)) (q (w 0x287c45a892503ba 0xae406e88671176 0x32405d8449019e 0x343d482ff0e22) (w 0x33c0ee892481bb 0x2fc49380f5954a 0x3d607a811e8203 0x22d208ec05f16c1))) (q (q (w 0x2b6c14440838106 0x20ec1a381450242 0xacc078824b048e 0x5ec49286e103ba) (w 0x16c17f87110ff6 0x2ec04185330002 0x32405d8449019e 0x343d480dd0572)) (q (w 0x3ac08285b88107 0x1bd43ee84d901ae 0xbdc4a286ef0566 0x20a064c45b0e72) (w 0xabc2e54083946e 0xbfc38983450e22 0x25447e40dd8396 0x3ae03387bd061e)))) (q (q (q (w 0x11da041c5970105 0x1714450824d16f6 0x19a4431803d068a 0x33fa01ec5330106) (w 0x354c18641058dd6 0x83c0ca41398b8a 0x36b471187e2827b 0x7fc212822682a7)) (q (w 0x58e00d838d0012 0x2e520bac2ad0e0d 0x30ca082c163020a 0x2bfc7f28d530bc2) (w 0x58e13c85c52102 0xeca023c047116d 0xad420c4179973a 0xdbc6fd884a832b))) (q (q (w 0x15dc315882b0276 0x1c7442781cb0dea 0x211442889d70c1e 0x255a09dc00100b6) (w 0x2440b838d0906 0x200404a80b5015a 0x21cc08e810101ea 0xbdc3bb801b00b6)) (q (w 0x66e04182ff0e22 0x17c00480b50b6d 0x3e4c09b8e6b0726 0xe344048345049a) (w 0x1c4409d86c30036 0x20020d3c08305fe 0xa3402f8057010a 0x39ac0dc83930c7a))))) (q (q (q (q (w 0x1c4c1268f93026e 0x4ec361801b068a 0x69c04182ff0e22 0x10d40cb8d62810b) (w 0x55c1d080c7049a 0xc6c39a862b02aa 0x22a444f90b11162 0x1eac0cd81a7010a)) (q (w 0xbfc07e84610f3e 0x1fec3d4813b0cd2 0x3bb2042c68d0106 0xfac45290d50282) (w 0x1ddc31881b901ba 0x251452d82ff0e22 0x286c0b640c785ee 0xe34063889f117a))) (q (q (w 0x2d405680090072 0x40407a8801012a 0x1c4403b811d02f6 0x402d82ff0336) (w 0x1fec3d4813b0036 0x2152042c0850106 0x2f46c340c78c62 0x1d9c3db40dd80d2)) (q (w 0x215207ac3e308f6 0x210c428863102fe 0x20c000805b108a 0x4763d48533010a) (w 0x24bc24d80e10251 0x28405f8009062a 0x20c00d805b020a 0x6c2c6803c8143)))) (q (q (q (w 0x47404280830572 0x43543c3403d8f52 0x19c1c681010242 0xf400480770c62) (w 0xd1c38985910036 0x28404182b90002 0x2143d48533023a 0xd14126867700b6)) (q (w 0x28400082b9068e 0x2143d48533023a 0x17c63484b2807b 0x1de1a2879b049a) (w 0xbfa01ec5970079 0x1de0e580b500ee 0x5e201eca370079 0x160c11f40838bde))) (q (q (w 0x200401e82be810b 0xd1454c83768143 0x311c13041018396 0x11ec348829f1416) (w 0x129c89383f91016 0x3f43e5879f0e26 0x116c3dd868f03ba 0xd141268249026e)) (q (w 0xfa45c64105817e 0x16f450f82eb09c6 0x38447585590aae 0x1ac41cc896900a6) (w 0x5cc1038131020a 0x4dc49381b918d2 0x1c443cd824900be 0x1c4c17f824d0d1e)))))) (q (q (q (q (q (w 0x2fc01e805b068a 0x14e15c81cb001a 0x1b0c47580e50b21 0x4c405f805b224e) (w 0xd640708b8c820b 0x41429c83990612 0x21c0dc82070322 0x9241238927026e)) (q (w 0x1c4c3cd824d00be 0x1c4415c81cb068a 0xf402d845b05fe 0x14c334800d017e) (w 0x10843be867e80a7 0x2e6c42c408792f2 0x2e343804105807a 0x16c42c8fc5020a))) (q (q (w 0x484256411d807a 0x2b44be824906d6 0x11ec241881704f2 0x2cfc2da83790a0a) (w 0x3401e805b10d6 0x28209dc0531002 0xac439240a180a6 0x57410788d70906)) (q (w 0x1c4c2da82eb06ee 0x405083e9068a 0x4ec0e580531002 0x72c175839e8143) (w 0x9a4084414187d2 0x25405680e11d76 0x91c0b281450012 0x37c10386451f26)))) (q (q (q (w 0x21641eb8b8d0d86 0x93401e805b10ee 0x200438982ad068a 0x15b439482668213) (w 0xddc1b3839f1232 0x83c1d483e90b6a 0x72c22d83450e26 0x133408285d882af)) (q (w 0x216408482b10a72 0x2514388820f02ae 0x21dc17f83450e26 0x4ec0e580a10cd2) (w 0x402d80531002 0x14e404800d007a 0x2fc02f8a670f35 0x1a442da8aa68143))) (q (q (w 0x409c54741098bba 0xcdc4ed413b84fe 0x129c5c5847b049a 0x59605f841f0f4e) (w 0x202c090847b0211 0x934493810b177e 0x16c17f83450142 0x5940e580bf007a)) (q (w 0x14c00682650572 0x13441e54109807a 0x39429983fb0b22 0x129c29d88f308f6) (w 0x1acc20f87a7152e 0xf425a80bf00b6 0x5962fb85068217 0x72c0858949067e))))) (q (q (w 0x16c00681090572 0x21e2084c03d00a6 0x16c42b8b3f046a 0x406c0c6410b807a) (w 0x222444084810ad2 0x217c2b4818c82db 0x2ca20bcc8670b2a 0xfa40bc83e92026)) (q (w 0x200401e810b02da 0xcbc1eb410b8212 0x14c01e805b10b2 0x21dc4a2815682db) (w 0x5b40abc00100b6 0x200408586690572 0x1098212 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(6,1523894),(7,517972787932028935),(8,11843796068308227907606),(9,5132066196407472388682942389018738),(11,995415378846400626),(12,14161666199),(13,136903090692231),(15,126456051400746),(18,9187564034427402395801),(19,623996741244247920398138277975),(21,139102583791803),(22,139104395567159),(23,126456119214201),(24,846820508149536170096974290966),(25,1058467423098429554),(26,534855084482549830733255590036),(27,75264524655616365983866994),(29,71939609207816428970237977),(30,1695930),(31,309518863618569940569451634728),(32,309519466605542054806906306598),(33,1581239),(35,76171514168232512049389627),(36,1121499123834839191),(37,8080637777418975797363),(40,8080520683831348519046),(41,16107651187),(43,70730646931578211273465906),(44,569518312129322200471960215577),(45,1581242),(46,8486470663288825004182),(49,1121523315238363278),(50,9335174029561348972757),(55,109417121826624500352770107),(56,4612199485415663263823),(57,9187577556224219463794),(58,1072090530805345312993221902378),(59,932345738045562945),(61,42041724016743238526868041573736054839),(63,954879131560116373),(64,102816619053134),(65,76171219020335036124225678),(66,1121523315976626377),(67,76472638732913461467144326),(68,981901281160552563),(70,4362567728),(71,193528677498968),(72,118211392782471),(76,9335137998015014060238),(78,1121465032799428667),(80,130875075378818474029736001),(81,1139477232017219640),(82,102814606057614),(83,1540279456911474758),(84,8486470661086244921458),(88,48384350765078),(96,8043748803868984664179),(99,9297978730408564973622),(100,50032141623325),(104,36271907132028932963270696),(106,5030547658945445563152518718357559),(108,76473708761182573218447475),(109,8486475169637500305608),(110,130856313806983),(111,113261979869331),(115,626472622282310626644432740504),(116,11142315362309909176365),(117,103371939164092411459338327),(120,91280651690958685014073386),(122,71032324934629956917076049),(124,1053962723153895571),(126,420),(127,9335174030110903517366),(128,1121515062055010369),(129,12987588811662686134360),(130,128655343337515),(131,72544146400066922349740170),(132,131956831895665),(134,1585405623943790744),(136,1121499123834781831),(139,138555109376152),(140,8855256894083166822423),(141,131407546204387),(142,70730204065627241917718576),(143,10335993998),(149,1139513521673158810),(150,9335174030109829611634),(156,76473745609626475140718706),(157,5132066197616545773225917474340978),(158,61147023404446352143336132103339712560),(160,62129252720705),(161,311),(165,127008090284239),(166,76171182131349937166835826),(168,6936818045460558168178),(169,76473745551076383328977010),(170,60150082125198666234387639801687269432),(171,6862729289503483748417),(175,76473450475217251531636851),(177,76473745609606132430741618),(178,131957100691662),(179,9298276030114432434290),(180,886458763679773548575596142614),(181,9335106449725260710060),(183,193522435817501),(184,96723400707168341942870071),(186,851216066922496014),(195,1139543212648317114),(196,8634062632473752592499),(199,138555109376087),(202,4612199464522995908650),(203,4575283464425156542513),(204,9187564028380088311922),(206,2821383227237477818195854805459272006954917947),(207,66497856833793073716871316),(208,846827157241300861127171432503),(209,120406858768467),(210,16175128795),(212,9335110950026084720754),(213,1139547609687761010),(214,9298239996920776360000),(218,981902925864427635),(219,1558296054712647706),(220,1360149214235279398),(221,166029477363726),(222,166029477330958),(223,166029074677774),(226,136354878382214),(230,3357663241523519758358),(232,118211594469526),(233,76473745632143375913828466),(234,76473708761182570936762483),(236,8338910223695779127410),(237,8634112159971199967296),(242,21542699088),(246,16107815004),(247,50583642456090),(248,69521204589647310141726870),(249,34456636623030742931537938),(252,4612199477169258881094),(254,102816619585650),(256,102816350888050),(258,819754100241612915),(260,1558296054712647754),(261,1035945572240769113),(262,9187564034978500583605),(264,66196621656182437750923407),(266,138548935327831),(272,8043298386725267234895),(274,1053963273782313099),(276,1080983771161493533),(278,7932942225992777425031),(281,1396146674501828646),(283,1396146674501730326),(284,1396146124410372118),(286,104581233963612967367802962),(290,1121499123901980838),(296,1121497470674100253),(301,871547569503648999651615768601),(303,4362412057),(305,1121520566727778418),(306,1117024664419754118),(309,824258247879999602),(311,8855401038960740999249),(312,5111761497233136021713511474987086),(313,70730646652354481600380956),(318,23623073872),(320,1121515066619011186),(323,129207382007947),(327,8634062630277010899082),(328,9298086840439994327101),(329,1414163272303001642),(330,9335137998007966556216),(331,1414163272302936090),(332,16107937998),(336,11437274089914821189654),(347,138542827659320),(348,1523776),(354,5111783787106052186673450977951859),(355,15772475607),(363,1040449725651345522),(367,1540278906820018198),(369,9335173960283995103297),(371,1117012564825276509),(372,76473745587108477003858034),(373,66528037437505),(374,9187460449436949430387),(376,193522167414871),(377,4612199490914496290871),(378,66524816007216),(379,428),(380,9150666050928169631809),(381,972895730904744074),(382,8486484171882576412759),(383,432),(385,12987624847057311547472),(386,76171477238713925323776114),(387,175926223011888),(391,1071971074416623758),(401,76473745627640326176055410),(404,103375480398456633684475911),(406,7018293144695921571928420030791706),(409,4464630035876059734094),(410,9335174026807401980018),(412,5302231054),(415,76473745627646373356224626),(418,7583834168),(420,118211527385238),(421,131956026753180),(422,120410617757850),(423,4612199487613142786102),(424,1071970524325265550),(430,134704738541683),(431,9187559539076192723097),(432,8486466157489234174016),(434,623992510040907897224212086940),(436,136897050124345),(438,579421832738861276574572347418),(440,1585405623944298648),(442,225331988959514929963320098822),(445,3383355),(446,1360215734286073870),(448,1139547602573566013),(451,990912328303599755),(452,16175194339),(454,14698537099),(455,4827795387311366682592779825135730),(459,9335043393282626437235),(460,1040432681274458250),(463,36271944012010681358884912),(467,1116998272919207993),(469,1974503),(470,995415378242396298),(472,9150580474289180573846),(473,1071971074416656526),(474,720976),(478,1035930730914562195),(480,118761685926038),(482,1071971074416402571),(483,594276206220710150237466394638),(484,34760565381073707878440974),(485,414379548592275504),(487,1974507),(488,12987588809460038893660),(490,119854485659731),(494,118211594215559),(495,120410617782426),(496,118761685926023),(506,35738154885145),(507,4125806661722910745488932868929089597750968326),(511,76473745654661923538010226),(513,12987588811659330584664),(517,869297544567668850),(518,1040449725516931207),(519,34457559077345613054541842),(520,130305953980587),(522,1040450275608289415),(523,106394327545145124940087408),(525,1072090532354894333733052530737),(526,626465971271593633750669525106),(527,120410953375858),(529,1017931725836279922),(531,11437526317885521584153),(533,76473745551076932749303922),(534,175926223011896),(536,127008090284167),(539,972895730300936330),(541,1116992773280178230),(544,753752),(545,68725584314442),(546,1441220604597829661),(548,113809789468807),(549,963876435344416907),(550,267915723487197954048095905206639392147542422250250278),(551,30790016974870),(555,100948589850123809736286222),(556,544983387359035417),(557,413),(558,66528238829624),(560,416),(561,424),(562,481935743771099215),(563,596759038729620380977033912376),(564,4243215057748501389391),(565,9187406396345615261711),(567,9335038892432046751883),(569,128107534688406),(570,14020966716625669070901),(571,76473745551075277307519041),(572,1058466323049701515),(582,1135022565288525917),(584,36271058496239748420042776),(585,1121513417552896114),(587,9298280541962410467443),(588,9150688560678224183411),(592,869298094323687600),(593,1441220608355999797),(594,9150553451042148909206),(595,69521167673662056447795350),(599,517972787932479526),(600,8080583716077814079510),(602,9187514494833447780466),(603,36574249208860684530696198),(605,1139514067938369561),(609,58827899101234),(611,8117553800061971415155),(612,569518312461471699435135221875),(613,1139531116342124698),(614,1925351),(615,1035949424760234190),(617,193522435743821),(618,15054128499940607492121),(622,118761685377159),(623,1116998272918495280),(624,94909310897845370985340978),(626,579422134970316159343226077299),(628,6174736449),(634,1035946125621125267),(639,9298140883638609731611),(640,68727262109756),(641,1585405623943790679),(642,753744),(643,238),(645,4243233078744013463607),(646,70730241089747271422132338),(648,9150666037727788122177),(650,12415672368),(653,91284894117785883143143462),(655,563016481593065532),(656,75264524642109967228846272),(658,126457663119507),(662,4612194984015260409921),(664,129208120270962),(666,15436898419),(667,15705333875),(669,75263971167721363864731762),(671,986372986695770134),(675,8855509131402803724430),(677,175929444278332),(678,35737819283481),(679,1837662170403250255),(681,134155586912370),(685,176488529477712),(688,517972787932512298),(689,8389361752),(697,16913211548),(698,846779544618819726),(699,3221569574),(700,36271648864101102147436584),(704,134154512908402),(708,563013732679901276),(709,138548934615101),(711,5111783787106347388627873710063731),(712,1135012671697158205),(715,1892559),(716,8080637785666051260531),(717,1058466322848104590),(719,118209513709706),(721,66527433523256),(722,13577366650333239771216),(725,8389328925),(730,7584022607),(731,74053569468954403721560179),(732,23623073880),(738,139104933027954),(739,32989308665882),(744,139104664330354),(745,517964540790104090),(750,4362534960),(751,7969961816579030245514),(753,193521630511183),(754,1121523315238314134),(755,76473561092630749182853276),(756,5111761503278835184085114667237548),(757,1139531115805499549),(766,1121499123834757255),(768,69521130518900802700566599),(770,1657386792527724592),(771,990912328974418034),(774,120409073827982),(776,1020135438933372122259253633049),(778,8633918484298045898866),(782,136352328237113),(783,1693419988130267192),(784,134704335839346),(787,463919145969901590),(792,68727060570171),(793,1711436585662906428),(794,136905641074802),(796,986406529451376754),(797,1121523864993980569),(800,8043748803866770071667),(801,9335174024612539981938),(802,69520097645399546329890931),(803,75264155635162102235725938),(804,1035945567945613334),(805,103366643572850),(807,396364601333694486),(809,1139547610761887858),(810,842273746773524594),(811,9187519000632232583282),(815,284753715012866985705361981446),(821,1139534964968824946),(823,4132543599405718667321),(824,4462655056206179551408873255616652),(825,16912711768),(826,63779392602162),(831,120960977551514),(833,14631010392),(837,124259646742642),(839,118209782366265),(842,579421832443650278667359617050),(843,1121520566459342962),(846,4362567736),(847,47834259308566),(848,4169450593402942357552),(856,1040433780785995891),(858,9335174024612539990130),(859,56628540211214),(862,31133049948876931300982798),(867,9003029041347177382002),(868,16106659896),(873,896319142465953906),(874,126456052457514),(875,222652312666118),(877,224853617901608),(878,3449143),(881,3547451),(888,12987624852554333225052),(889,68723839049754),(890,35738087718941),(894,68727060684829),(895,9335043359741347110937),(897,164380478373928),(900,9187460451637516640371),(901,1080990366620844071),(903,8120885328),(904,3547439),(905,7583834172),(906,1139547609419415666),(907,1117012564825006160),(908,111834272426527470155358258),(909,623994626214584615929455706284),(910,1053944579600334891),(913,3547447),(915,981886983817855034),(919,1139516821147631786),(920,8389353552),(921,14020088512500852293692),(923,9335106446426457194643),(925,69520097640877802478682227),(929,3547457),(931,3099395317538511470598),(934,1139531114798792861),(935,222656742391880),(941,1017933926738862194),(942,3383631),(943,968376736503914610),(944,3481935),(951,3383639),(952,6863013045421294633075),(953,9335174021861613166706),(954,120960977551547),(955,3514711),(957,69521352181640139468365958),(959,3416411),(960,693632411631820823),(961,70730646787462470421659686),(962,3514715),(969,14295900366),(971,9150553448289477115993),(973,15975704609032015052814),(975,3449191),(976,3481959),(978,9335043406478376927403),(980,1925327),(981,3416427),(982,3481963),(983,1121528812863496361),(984,7121285479051029528691),(988,1121528811319795827),(992,2398324453952576495638),(993,623997044287575771271648575603),(994,120409141239978),(997,3449203),(998,9150454358104304099480),(1002,1441288232414748732),(1006,1441187618846343197),(1007,16106659900),(1009,1139547609688113266),(1011,16107700284),(1013,1049465170840576134),(1015,1053945679448522924),(1016,1121520564580032626),(1017,126457998663827),(1029,118761685827734),(1042,963884132261617799),(1054,1053968768856645702),(1060,120409074057386),(1069,8338914727844826472562),(1083,3506368),(1091,7505070978810781986970028349177906),(1098,1441220607819128861),(1104,1139547610090717298),(1119,1035946124346056851),(1122,846779546632380530),(1124,1396198901304148006),(1125,37480943641132247355310118),(1126,1117019161626460249),(1127,463918595677175822),(1129,1117024659184681049),(1130,8080516178031825715357),(1133,1396172513092231190),(1134,1117012018828288152),(1135,71032952232058840738758770),(1136,3383599),(1137,115461137539186),(1139,1139547609352282265),(1141,8043748798918967836787),(1142,56628540162062),(1145,968390482211733654),(1146,1121528813870252205),(1148,69520097640877802478755955),(1152,69521020050158875686649971),(1155,972895730301067417),(1159,129205167079563),(1162,175929444278328),(1163,1080983767806247005),(1167,9335174026811630264434),(1169,113812808974422),(1171,118209782169742),(1172,11437526296992653131814),(1173,194071386136632),(1175,113809789468811),(1177,968376736571383955),(1178,12415672380),(1179,139104596893867),(1183,623997044287575753677314777203),(1185,56826413437437135541125235),(1186,3514721),(1188,76171182054774999942119472),(1189,9334894775044209459368),(1190,1139547610090455154),(1191,3383643),(1194,193522435842136),(1196,120410617757883),(1197,1121523313090437255),(1200,1099002568590942322),(1201,3481903),(1202,113809252540550),(1204,14698111110),(1205,3383607),(1209,3449175),(1210,842273745968218226),(1212,139103053766856),(1215,3416445),(1218,1139543211641364653),(1219,869297544769192109),(1220,1139516821147631770),(1223,12765664862997775466522),(1225,76171514199766513923932342),(1227,12550627462),(1228,8670811987839701573747),(1230,1099002566443196530),(1233,1139547610493419634),(1236,8486340029205837258813),(1238,9298212941231439749181),(1239,968376736504135827),(1240,981890282352779328),(1243,6936818046562150465651),(1244,11807051246232075247672),(1246,3481969),(1250,128657021952147),(1253,6936818044912748806259),(1254,4612167953620597448730),(1256,1139543211641249949),(1259,8634112154473641828406),(1263,7084369463005371957271),(1265,9150404799263056519191),(1268,1441214007528054809),(1269,14429642890),(1270,842274297670320242),(1274,68723839295536),(1275,1053945129088532618),(1276,136355885326525),(1283,12282159242),(1287,856730678146176996341057290266),(1288,121508921319576),(1289,103916399558813),(1296,120960977617083),(1297,851280397144834163),(1300,1612345298024710199),(1301,76473708626048742719709299),(1304,33853797224871844670505009),(1306,1139513522344231051),(1307,1974479),(1310,9298280536463375671411),(1311,1121511768487010418),(1312,76471457997153916479946886),(1316,9335174026812032729202),(1318,8486344548204063932530),(1319,1103481976277581939),(1320,103367400792108542871592982),(1322,986406527370879090),(1325,12987642854854590390352),(1327,5111736710019457214804648511569964),(1329,1139544860908855483),(1331,16107700273),(1332,14020088508102268911676),(1334,100617193595030),(1336,113810661916807),(1337,129205234262155),(1338,837770147146031219),(1339,8670816494190054449266),(1340,13577366650333239574576),(1341,34457669766817254566592539),(1347,1049459124130234482),(1351,9335174018562608398450),(1352,1116998273120706712),(1353,1062978718233084019),(1355,986406526230118514),(1360,9335151511563212128460),(1362,1035928531555762310),(1364,1099006964489412722),(1366,869297544030929050),(1368,139104060383445),(1371,9150512907648506642489),(1372,1035911480870232088),(1378,9335110971468977643707),(1383,1139547609687883890),(1394,1139531664151781490),(1396,1121520564311597170),(1397,120409141239986),(1398,8338910223695174844530),(1400,1121502422705283248),(1401,9335174026812368273522),(1405,1558314196654440474),(1408,950359589014364275),(1410,12618036865563303231567),(1413,1085494518957400233),(1414,193522167308361),(1418,9335174029561348718773),(1419,100616656593031),(1425,193530154303580),(1426,121510397894811),(1427,1085498914386649202),(1431,9298212941231439978587),(1433,139100771664029),(1434,8486186877130685997079),(1435,1035929081647349928),(1437,136901614297260),(1438,846820506821127387566534443087),(1439,1080977173152145472),(1446,138553096110173),(1450,139100771729565),(1451,626472923849565622568469332082),(1460,12684501057),(1462,9187537010630480781426),(1465,1139547610761625714),(1467,76473745564587181741637746),(1471,98416425255046),(1473,1139547609419292786),(1477,118211594363033),(1478,7600923335263932358715),(1481,1044962120431878259),(1482,76473745587107379573063794),(1484,1121528812863414441),(1488,1842040971433844776),(1489,1581110),(1490,8634098644228005576842),(1491,8043645190834743615543),(1494,1121528813870399654),(1497,508957340729876536),(1503,981886983818403975),(1506,100615380738099),(1507,1139540462862344379),(1512,109412029908202684592807978),(1514,9298280537012527595635),(1522,1117019163639873575),(1523,8634112156672665083962),(1527,76473745650166570851860680),(1532,6899902032168378056819),(1537,121510062309576),(1539,139103053611165),(1541,1499200),(1542,14020088509751939129436),(1543,1612416773058781282),(1546,9335174016363585175666),(1551,118211191816345),(1553,7342801794834034060705374474338346),(1555,7018253522754801600073995938955290),(1557,100949254013981303954333769),(1562,1085496717980950733),(1571,108203325485551235583762470),(1572,134702188298408),(1575,9335106446426121650314),(1576,1139516821147566234),(1585,136354006147224),(1593,8486321976872633163830),(1605,139100906021032),(1612,1139544862318362829),(1621,136903762043084),(1625,136903761952921),(1631,1139547610493149365),(1632,1139539913106481325),(1649,842273747645841542),(1650,842273747646120104),(1658,1121530462130856089),(1663,9335174029561080512725),(1665,1121528814004134022),(1669,1121530463204868153),(1673,76473708738656327737770163),(1679,121510599155912),(1726,16107610289),(1729,1071983720074961031),(1733,83022993629238),(1740,222105711312945),(1742,1139531114798727325),(1766,6899906535768877908119),(1775,4612104892779514462257),(1776,8781690634857772138630),(1784,8523413693780991590534),(1788,9335151499467107565724),(1789,139102919409821),(1795,101167352037514),(1809,995415378779332754),(1820,1949911),(1823,1116978479696125980),(1824,1117012564556595289),(1836,9335151511563211866284),(1837,118210855911559),(1848,193521630543951),(1849,12765628834750780792858),(1851,1139516821147680944),(1865,1630362445917470779),(1875,136353804386393),(1879,963883580156223566),(1887,1080977172481056822),(1889,119311374590104),(1898,13208337187767973437495),(1899,1949915),(1900,103916131229846),(1903,9298194954321929101383),(1905,101167351849095),(1912,1121523862846480534),(1923,103366643605651),(1929,15973703895),(1954,76169411027718040785748122),(1961,15973671119),(1971,1035941176207327271),(1975,15436529703),(1977,15703957547),(1980,9298239962829606625341),(1983,1121523315305357481),(1986,4169256924874063159318),(1993,6863017558368784269427),(2045,224306613780509),(2050,3283912300072813297704),(2054,1121528813870096557),(2055,85770296107069),(2057,16643727447),(2058,15089999668772650590265),(2061,16107814993),(2062,963872585039945786),(2063,102816485367922),(2067,9187577548526832779416),(2070,83568722632727),(2071,10201276503),(2081,139104126632042),(2091,138542827675677),(2109,1121530463137374361),(2123,13208386729564038815799),(2131,9335151511563211907253),(2159,9298240005716868702286),(2168,1135035761441079339),(2198,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2571237 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c54b840d12d1 0xae401e85108217 0x42429c82b90282 0x42e05f810a82db) (w 0x47431881391115 0x4e60e5803d10b2 0x5c09c82e31291 0x72c006810b058e)) (q (w 0xf402d816d0572 0x31a085c0530212 0x4421884705c6 0x5b415c8053007a) (w 0x16e4126892a818f 0x58c26890271d5e 0x17140ce811d0272 0x216426686311116))) (q (q (w 0x14c084803d00b6 0x5b415c81cb0216 0x19a40ab4053818e 0x200415c816d00a6) (w 0x2062029c8090216 0x1ffa063c8890dfe 0x2f142e34109807a 0x1fdc15980d70fba)) (q (w 0xa43b840d79006 0x2fc27a88eb0992 0x377c399410b807a 0x4764fa84a3056a) (w 0x126c01281f10491 0x134c26a413984f2 0x58e3c4837082af 0x9740cb416d88b6)))) (q (q (q (w 0x37ec41587dd0dea 0x2f441d0836f1096 0x213c38e8e930b42 0x47442a80d913ae) (w 0x1e243f087ad161a 0x214c1bd84630e72 0x21144218847109a 0x14d4029800100b6)) (q (w 0x24041e040d9807a 0x19cc400847b183e 0x30d40568121031e 0x36429a8053030e) (w 0x5e647c811e823b 0x37c406802f0176 0x251408e810d01ca 0x14c02d818710ee))) (q (q (w 0x47606c803d0a6a 0xacc3ee8bc50525 0x1ce4403817b0fee 0x5fe17f86e308b6) (w 0x1fec0bf80e502f1 0xbc00280bb0572 0x47606c811d101a 0x2004406848105f9)) (q (w 0xf406c811d0216 0x17c09b837c81b3 0x1c4405f89270ee2 0x3640d28052823b) (w 0x39040648e3e82f3 0xf8c30887f482ff 0x4744008ea70e1e 0x4843fd83cf101a))))) (q (q (q (q (w 0xf406f800901c2 0x3435880530bda 0xbfc22d82b901b2 0x5fc05680d681b3) (w 0x1a0c3fd845b0e72 0xae4006817901b2 0x2074528881e81af 0x1ddc01840d99032)) (q (w 0x300c338403185ee 0x4d447a900d0f26 0x51c08f8ef1008a 0x1dc4070857d0bca) (w 0x14c05f80090e76 0x1922022c03d01be 0x2544008109205e 0x11401e80df0e76))) (q (q (w 0x35c02981210756 0x40bc1104045801a 0x200408480e1900a 0x47c09080e50216) (w 0x11435880bb11f2 0x11601e800d01be 0x21fa084c1551071 0xf442c88310192)) (q (w 0x2cdc10f86448193 0x4760298b990d0a 0x16620aac3cf00a5 0x16da0bcc34d0fe6) (w 0x2f9c314417f86ba 0x93412381dd0b8e 0x5fc64c85910d3a 0x202c1fc84bf1956)))) (q (q (q (w 0x249c01483dd019e 0x13d447c873b0ee2 0x114029805b017e 0x35c07e87cb001a) (w 0x78c0cb417f807a 0x3a4c26185610742 0x220c08286f50a52 0x21644408831171a)) (q (w 0xf423187ad00b6 0x17740d88560820b 0x3e4c0bc824d06de 0x159c53a8cbf12d2) (w 0xc9c3c18541026e 0x1e8442f8be710c2 0x20da0c3c80108c6 0x116c39c87dd0212))) (q (q (w 0x1d1a084c4630f5a 0x233c204843300c2 0x78c36d4061960a 0x23426181c70386) (w 0x26a441b88a71ff6 0x131c1b7832900c2 0xed426883a307ce 0xbdc3bb87610882)) (q (w 0x47423d880108c6 0x4140c38109049a 0xae433485f90d1a 0x222a030c05302aa) (w 0x22ba082c8310b56 0x2b4313881f04b6 0x61e1268249012a 0x22bc45b8edf095d)))))) (q (q (q (q (q (w 0x20dc1938272831b 0x4dc0c685ab031f 0x47423d8105030e 0x1a740e381c3049a) (w 0x20040308591011a 0x116c3c4805b02fe 0x340aa82b9007a 0xc2030c0d7008a)) (q (w 0x474124847b012a 0x40743934105807a 0x17e412682790212 0x1382084c66900a6) (w 0x254159824703ba 0x4dc3938031031e 0x1b8c08e810508f6 0x1642082c03d05fe))) (q (q (w 0x934084869d0d1a 0x42c40080c9020a 0x16c0aa82b900c2 0xeac00680d7008a) (w 0x1c035404580a6 0x3261d5805280c3 0xd840638b051009 0x16c17b8777014e)) (q (w 0xfe47538801007a 0x11427784cb0c0e 0x2a5a053c0e50242 0x93477140c7817e) (w 0x13c3fd82b70012 0x134404a867f023e 0x31c40084410a7e 0xf406f804501ca)))) (q (q (q (w 0x1140638ea70572 0x29c00680e50242 0xacc20d86f4814f 0x43fb87fb100e) (w 0xae41e782ff008a 0x410a053c0a700a6 0x92c31086a500de 0x4d458b8145094a)) (q (w 0x20343fd866b005e 0x141c57289d10712 0x118c3d680530bf2 0xf402280a7002e) (w 0x58a063c00d017e 0x31c22d80d78242 0x2efc72d40c7814e 0x202c1fc823d005e))) (q (q (w 0x1e14341847b0782 0x29c06380bf05ee 0x51462440c7801a 0x1fec4e88e0700de) (w 0xc268824d100e 0x1e2401782f10146 0x200423187ad08b6 0xe2457683cf0572)) (q (w 0xf402980df0a0e 0x31c022800d014e 0x116c05380d7101a 0x35e809868280df) (w 0x31c40080a700de 0x43c414b406f8192 0x29e02d859109fe 0x31e21683810b71))))) (q (q (q (q (w 0x2fc20f853b094d 0x13a40d18b048193 0xf442c901d10be 0x41617b87771002) (w 0x13bc547827716ad 0x3dcc0ca410995d2 0x4141e78001101e 0x39409081090572)) (q (w 0xe2401e83ab0192 0x1bc00680531dae 0x9e408240e5808a 0x228427584bf16ee) (w 0xe2406482b905d2 0x3402983ab1dae 0x39401e804500de 0x70c23a9004820b))) (q (q (w 0x139c2d584d302b2 0x1644434869d011a 0x16c42c882d020a 0xe2406488010572) (w 0x1e2439c803d0756 0x3476b845b0fc2 0x3940378053008a 0x1f748968440820b)) (q (w 0x13ac5bb824d04f2 0x32415c82e909a2 0x1ce401e83ab0712 0x1140068ed708b6) (w 0x414072806f00a6 0x487880748193 0xae40298045079e 0x5ec128883880eb)))) (q (q (q (w 0x9340e18075032a 0x3242c8869d011a 0x16c17f80e5020a 0x11415c83cf0002) (w 0x203a03ac05300de 0xae40968803013a 0x11401e805300ea 0x54c450409d80de)) (q (w 0x5ec0ca880e8193 0x1fec04e80c9008e 0xae41e780010a66 0x114029806f00ea) (w 0xeac006803d01be 0xda4280409d80a6 0x217439388690d3a 0x164403a82b900de))) (q (q (w 0x4072072c05b013a 0x11ec09685c519ea 0x27403a872701ca 0xf4029806f001a) (w 0x1a2c5ca40e5808a 0x171428385e70712 0xdc01e805b025a 0x14c0378045079e)) (q (w 0xd3c023400d801a 0x1b8c072800d014e 0xf3c000809d05fe 0xae40378053008a) (w 0x36145800180ea 0x13bc26584111a25 0x3b416d85eb0e9a 0x7d400040378002))))))) (q (q (q (q (q (q (w 0x11680f8000807b 0x2023c2cb0001 0x60c000405385aa 0x1be0c2800080b7) (w 0x203ac0fb0001 0x3cc000409d81ee 0x39614e8000814f 0x2071c0e30001)) (q (w 0xa8c00040ed81de 0x3ce153800081df 0x207bc2a90001 0xb6c00040fb854a) (w 0x4261558000820b 0x2085c1fd0001 0xb34000411d85a2 0x556100800082a7))) (q (q (w 0x20acc1fb0001 0xb6400041638302 0x5fe4cb800082f7 0x20c0c9870001) (w 0x271400041838caa 0x61e5628000830b 0x20c6ccc10001 0x2f1c000418f8ee6)) (q (w 0x65e3f88000832b 0x20cdc7b10001 0x313c000419d98a2 0x6963e280008347) (w 0x20d3ce770001 0x250c00040a5814a 0x6c65568000835f 0x20e7cd9d0001)))) (q (q (q (w 0x11e400041df99ca 0x79e4ce800083c7 0x146a0f4c9ed0001 0x28fc00041f1801a) (w 0x7de53b800083eb 0x20fdc72f0001 0x322c00041fd9552 0x806509800083ff)) (q (w 0x2025c04b0001 0x24cc0004203917e 0x83e1de8000840f 0x2109c3870001) (w 0x39c00042199482 0x86e7a2800081cf 0x2110c9f70001 0x26bc00042278c2a))) (q (q (w 0x8c64db80008457 0x211ac9cb0001 0x298c000423d921e 0x90e5108000847f) (w 0x2124c8d50001 0x8b400042518eea 0x96639b8000845b 0x212eca350001)) (q (w 0x1fbc00042619666 0x3e607c800084cf 0x2134cf070001 0x26640004273964e) (w 0xa2e539800084ff 0x2146c9590001 0x1f3400040818102 0xa5e2fe80008527))))) (q (q (q (q (w 0x2122c2450001 0x15d400040498092 0xa764ba80008537 0x20a8c1510001) (w 0x2d54000429f97f2 0xa9657580008547 0x2153c6d30001 0x293400042a98846)) (q (w 0xabe20580008557 0x2158c9890001 0x76400042b3930a 0xad6412800083b3) (w 0x2015c02b0001 0x1d7c000415f82be 0x6a60d48000856f 0x215cc8490001))) (q (q (w 0x5ac000405180a2 0xaee2ef800082d7 0x215ecce30001 0x373400041118222) (w 0xb1e3068000857f 0x2095c12b0001 0x53400042c99296 0xb2e4628000829b)) (q (w 0x2166c64b0001 0x340f9400188de 0x36006804083e7 0x4146fd84ef0f49) (w 0x22f4379883a8083 0xc1400442cf90ea 0x892168c41f10b6 0x107c16886670d16)))) (q (q (q (w 0x1102112c75b12c2 0x2152168c801205e 0xb4e75f884b0e62 0x211a0f6cb4d03d9) (w 0xb56426884b17a2 0x8a611485b51061 0x2261e08cff0111 0x228c43782570145)) (q (w 0x20c607830e85b3 0x13642e940838a52 0xb762e9880285b7 0x22244358ab70145) (w 0xb8e26c8e7285c3 0x2244446887d1066 0x21fc16d883085cb 0xba63008eae85b7))) (q (q (w 0xbbe400869f0a7e 0x162020c041039d 0x36606c80598906 0x81217ecc2310e5) (w 0x213a182ca230942 0x5cc07942d585aa 0x134416e4309855a 0x263c1b98b2e8617)) (q (w 0x273443d430d8ba6 0x21cc435886f105e 0x8be11787f88623 0xed471f84d91c81) (w 0x3dbc0df43158a0a 0x64438181f0837f 0x78412782328323 0x7c646584ae83c3)))))) (q (q (q (q (q (w 0x342012c2830049 0x1adc476815b02ee 0x94c0c881b881a3 0x56e0e58713122a) (w 0x4cc0b5821f214d 0x118c4b181ba8323 0x11e0238af0843f 0x87a0b4c16905bd)) (q (w 0x5741fb425380be 0x3c0d982f50bba 0x3f43cf90970f96 0x4fc0f081f102ee) (w 0x1b5a007c2ff0e46 0x24a411b81eb002a 0x72c6cc80d104ae 0x1c440f0800f037a))) (q (q (w 0x7c40be82ff0e46 0x3f43cf909706a6 0x2a4a007c13f095e 0x3ea00ac39100de) (w 0x11c182813502a6 0x66c0b9821f0382 0xdc0e740d181f2 0x9dc0a38244806f)) (q (w 0x175c1d68a9282bb 0x5de088805b031a 0x3ca0becba109a9 0xa1c03a80150d46) (w 0x16c095401580de 0x8ac2ac81d080eb 0x4f205cc0b9030a 0x116c1a287130f76)))) (q (q (q (w 0x5241a18b928257 0x4ae0958882827b 0x18ec05985511015 0x14c58a40b38936) (w 0x96c0be869c80a7 0x5f617b894509a6 0x71c12d8ba10859 0x1e240abc1570386)) (q (w 0x377c28f418d8e72 0x2c34518861f0602 0x116c3eb82f7128a 0x18fc17f87430946) (w 0x23480a85dc839f 0xbdc4a2854f039e 0x53c098893e839f 0x7861a2824d048a))) (q (q (w 0x2f520f5c23b01ed 0x914681814f0262 0xe3415e8220829f 0x2413480f0843f) (w 0x1c4c15680ef02e6 0x8ae40480f1857a 0x8ee45189551185 0x91212dc1630311)) (q (w 0x4140ea426984f2 0xf0423d822883ab 0xa0e0d18b7f1602 0xa1e43589b11ce1) (w 0x81407d82ad0e26 0xbdc4a28283000e 0x23aa141c4cd00a6 0x1c4c1e342f58686))))) (q (q (q (q (w 0x17c07d82ad1012 0x2dc02e811f0116 0x11ec1148402862f 0x25140bf80bd0112) (w 0x11ec080408985ee 0x84c18f41018b6a 0x3e403289790012 0x194141880880cb)) (q (w 0x20042668537010a 0x1410281a280cb 0x133402980650006 0xd0c05e88ea80cb) (w 0x84e04e80ed02fe 0x44c5f783bb0d55 0x414603820500fa 0x21410980650546))) (q (q (w 0x133402985371002 0x244ad812880cb 0x57412e84cd04b2 0x4f4083841480fb) (w 0x97440080b90012 0x1334283806502ba 0x21618b829e80cb 0x984042809d0111)) (q (w 0x299c400801f02e6 0x1bc0da8008810b 0x249c09482610082 0x141c2fb852506be) (w 0x224c080886c80df 0x38c094408990fa 0x214044835f00de 0x1f9a032d01b00ca)))) (q (q (q (w 0x1be10280fb055a 0x2160358b7f023d 0x1bc00381a3000a 0x20241cf82da80df) (w 0x33c04e80e30d2a 0x226533901b00de 0x1240b98253023d 0x133403e81a304c2)) (q (w 0xe6203ec15d04ba 0x27407686950a2a 0x974533807d019e 0x1334029808902ba) (w 0x1f603286690a72 0x3ec044c17302e9 0x5cc12940b98572 0x4a2080c0f30536))) (q (q (w 0x1ac00482a3014a 0x5cc00f4107810a 0x41c0028113853e 0x14c037410784fe) (w 0x1be533807d020e 0x1bc04e80e30695 0xaf42d8810880df 0x21d200ac01502f2)) (q (w 0x1c441158107850e 0x5417b82ff128a 0x5dc0bf413d8bee 0x4f20bac0a7013a) (w 0x1f7c083413d8432 0x4f414582ad020a 0x17dc00a82f7128a 0x5403a8110802b)))))))) (q (q (q (q (q (q (q (w 0x1bc28385f702ea 0x56032845100fa 0x19643586fd10f5 0xa7c10281330315) (w 0x2dc08f406f8442 0x9fc03ac06b0012 0x18141cf90de80fb 0x116c3dd88090ffa)) (q (w 0x14e4334901b14ce 0x882082c4cd002a 0x9bc0814107810a 0x1ddc16981a114b6) (w 0x212081c801128a 0x5cc14f8109000e 0x2165338105003e 0x14089ca670225))) (q (q (w 0xa42042c105010a 0xb3c4a287131ce2 0x38c5a681ad05ee 0x4ce067809d020b) (w 0x21d2042c015010a 0x249c02f80a1078e 0x77a09ec2ff017e 0xab407980fb02c6)) (q (w 0x1d0c53387fd060e 0x2140ae800905fe 0x26e4032882e82eb 0x2d406f8247049a) (w 0x1ff2032c1591012 0x47c533805f0f36 0x1940ba80b58176 0x21400a82ff0e86)))) (q (q (q (w 0x1ff40f0880880cb 0x2d400a808500ca 0x9a2032c08505fe 0x4cc03240858166) (w 0x25940314015802a 0xc841ea869e80c7 0xe3404a85371bc2 0x2004004892f04fe)) (q (w 0x18e00a85f500c6 0x402032c05f0171 0x1ff40e5808d055a 0x18e031808d9012) (w 0x159429b85b3053d 0xd04538806906a2 0x5403185f5000a 0x208c44a881080c7))) (q (q (w 0x1a64dc82551052 0x18e04680630225 0x174a046c0bd0c81 0x15a059c86f1362) (w 0x5cc31e8577045e 0xab41338235126e 0x2cc53387df0d92 0x141c02985f5040a)) (q (w 0x3b407180cf0f52 0x2740bf808d1002 0x20d202bc01500c6 0x174c38988a50586) (w 0x15c5a682cf0166 0x33c00a808d1002 0x18c0bf809d01c6 0x6e40b980f680af))))) (q (q (q (q (w 0x91449781370482 0x1dc156824d0012 0x1c4400d8713068a 0x543fe880905fe) (w 0x15c00d817f00ae 0x9fc0044015802a 0x15e0b9829e8037 0x18e003806b0149)) (q (w 0x2963fe8a6709bd 0x2d660580b3802a 0x1c44156805101e1 0x2cc05a82ff0e26) (w 0xccc43e40b99012 0x14e40a0888910fe 0x2cc00a813d04ca 0x2e640480b9016a))) (q (q (w 0xaf42cd81cb00c9 0x1961c6821f1012 0x22050c0a1124d 0x3ac491407780ee) (w 0xf8c29c85f5061e 0x2b475383b504ca 0x28403b892f00ce 0x5417b82ff0eee)) (q (w 0x1de05980b50172 0x224c13285390665 0x1dc05088bb113e 0x2e41df806505fe) (w 0x1960598015016a 0x6ec15681730349 0x1de3a187110a96 0x299c02f879b05fd)))) (q (q (q (w 0x19405d811f0ffa 0x26c428240658166 0x145411640a1967e 0xbac38b8896816b) (w 0x240e580b52036 0x28405980a701da 0x54032809d01c6 0x227c48b84b68143)) (q (w 0x33c05088851176 0x2400580e3013a 0x5403280a701da 0x2c06082b48017) (w 0x29c04e80ed0012 0xb12005c0b300ca 0x3c4c2f6804109da 0x47c0578129002b))) (q (q (w 0x154026859904a2 0x196005829f0012 0x197a050c0ff1325 0x28a440b82390656) (w 0x1e7c43881db027e 0x21bc17f80fd0e46 0x207a059c84510d6 0x206205ac89b039a)) (q (w 0x208205ccf670542 0x8dc5d3825517a2 0xb5405c80b5027e 0x11843d582ff0e46) (w 0x9fc0598057016b 0x132404a80af0072 0x2413f85370142 0x18ca01cc0650016)))))) (q (q (q (q (q (w 0x201a059c63d201e 0xb543ff88050a16 0x14dc29080570183 0x11843d5800904fe) (w 0x2c03280391002 0x15e035811e8073 0x362a032c007016e 0x114c757820b02d2)) (q (w 0x200404a82ef0a7e 0xbfc39182f70eee 0x15a035c0fd0f3e 0x3e4266806b000e) (w 0x15e01c806500c6 0x101426b83750411 0x20a404f83e708d2 0x204c40c881f103a))) (q (q (w 0x1ddc02c80d914b6 0x1ae17b89450f0a 0x204c40f850b1041 0x3f43e5888700b2) (w 0x68c035409f9002 0x14dc050809f03ba 0x1944008057079e 0xe4003806d00c6)) (q (w 0x17b46f040398016 0x10ec46d88cc80af 0xbfc39180950882 0x134405783a700ae) (w 0x94408f853708da 0x13413f8599069a 0x2c14f800900aa 0x27e1d5800a80af)))) (q (q (q (w 0x47c04a80af0169 0x240b9804d05fa 0x11843d5801b053e 0x2d604f803900ae) (w 0x47c061812101ad 0x15c14f8009009a 0x15e05a88010072 0x90c156808b0549)) (q (w 0x1d0c26889df085a 0xe9c17f84410a7e 0xe40328ea71002 0xb9a045c05700c6) (w 0x9c220829503aa 0x3a9c40083a70116 0x18c01c800b00ca 0x15c003810700ae))) (q (q (w 0x15e02f81be8073 0x9a045c3cf0015 0x1ba013c8011d4e 0xe400280030116) (w 0xdc409085028073 0xd24239861a816b 0x1dec0438a6d0d46 0x21e1d580bf124e)) (q (w 0x3a9c017853f112d 0xae404a80ad0092 0x21c0258189023e 0x24028800102f6) (w 0x3b8a000c3ab01f2 0x47c15d81290196 0x400180bb09ca 0x3e401c800b0082))))) (q (q (q (q (w 0x19b424840018116 0x1a7433985050872 0x4a41cd80c50cea 0x134408781dd09fa) (w 0xae415683f90826 0x134028834d04a2 0x249c6058009009e 0x2002017c0f908a2)) (q (w 0x2b40248ea70a7e 0x15408f82b9012a 0xbc27285990096 0x67c124402f81f2) (w 0xa5c08880150402 0x11cc536871a802b 0x237425482891522 0x4a403f801518c6))) (q (q (w 0x104c01e8ee30196 0x1394110811f0576 0xbc00180bb051e 0xe400580f90002) (w 0x2fc26440018116 0x22440f8888e802b 0x25415f803102e6 0x984341402f826e)) (q (w 0x914017811f009a 0x1a345cc827708f6 0x540e283ab04ba 0x561d582590012) (w 0x23ac07e87cb0e31 0x88408f81dd0046 0xeac00a80030176 0x7ac5ea401584b2)))) (q (q (q (w 0x1340948ef10402 0x5740428bad0afa 0x2fc49384c90012 0xbe493800b00c2) (w 0x203c40681cf0ffd 0x302c05f84c90a72 0x4d476c80f68063 0x81c5488b0b0316)) (q (w 0x1c0ac80630406 0x17e405f802f0062 0x22c00080150a6e 0x163a003c00b0072) (w 0x58c084402f8bda 0xc60248a07026a 0x221c020c0e11001 0xc4552827903ba))) (q (q (w 0x9b413b80fd0f96 0x5429b802f029e 0x2c01c808b0002 0x2d44004031800e) (w 0x1c01882f7128a 0xe40458001002a 0x1043ff40078016 0xc629b802f04d2)) (q (w 0xf22020c5ed1b05 0x21f4446888f169a 0xdc405a88070242 0xc402082f7128a) (w 0x17c011802111d6 0x1c00280bb023e 0x22c29b8001002a 0x20f2000c00b0072))))))) (q (q (q (q (q (q (w 0x28dc00540078642 0x882000c001002b 0x1ba010c38d16fe 0xc9c0b44023800a) (w 0x3b404e82f48063 0x10637988348073 0xe5a01cc0bd0071 0x1f5415682670616)) (q (w 0xdb417f8743005a 0xbdc3c28801065a 0xe440085030093 0x33c05082f7128a) (w 0x5fc04e80ed01c6 0x22c29b800b0002 0x21bc61388728097 0x14a4007404d90d6))) (q (q (w 0x37e2007c821103e 0x99c5278397099e 0xb400783f5055a 0xb8c427404f8d1a) (w 0x146423882b1096 0x13c01288e70269 0x2f941194025805a 0xab413384bb03ba)) (q (w 0x1c8c1d3800f0d3a 0xd2007c68d05fe 0x8c45158131043a 0xab423d8267046a) (w 0x38c00787d50d06 0x2f404e82ff0e86 0x9401680a70316 0x144026817f01da)))) (q (q (q (w 0x27407182f70f0a 0x7bc020400f819e 0x941fc83e0804b 0x2d34507844108f6) (w 0x1e14026817f001e 0x33c04e80e305ee 0x6cc19c874e801f 0x1a74183824f1b32)) (q (w 0x226a012c2ff0e86 0x159c2688ed50ba6 0x99c1188689072e 0x11fc23e8025055a) (w 0xb6c060868308f6 0x11843d580fd0f3e 0x5cc0288049005a 0x11843d588010182))) (q (q (w 0x9617b8785009a 0x2d34507830d0081 0x3c40082db004a 0x12c17b8785009a) (w 0x38c067800b0116 0x3e000809d01da 0x28ac3548b8b0761 0xf4072822d0932)) (q (w 0x27447580290496 0x2fc07680a70012 0x9409c8128804b 0x9605f80e30016) (w 0x283c73984451069 0x1e143a18291135a 0xc4417b82ff0d3a 0x8b41268025169a))))) (q (q (q (q (w 0x38c05380cf0012 0x3c000809d01da 0xb92012c09f0116 0xa617b878505ba) (w 0xb9438b85190d05 0x44401ac2f70f0a 0xa42688b4d0566 0x3c045802502fe)) (q (w 0x27407180cf0016 0x1f2000c0150002 0x48c10a400b8086 0x4007c8010056) (w 0x10c00d80630016 0x814158400b8002 0x4d200ac0430322 0x28f400dc1d7008e))) (q (q (w 0x15414c8250804b 0xf6000819b0012 0x6a012c1630049 0x5b451e80250362) (w 0x2c00a803d00ea 0x6e1d58001024a 0x9600d800b02c9 0x67418281730da9)) (q (w 0x11a01ec04302be 0x240b1813508d6 0x106021819b01a2 0x4d400f81c1008d) (w 0x11e021817302c6 0x203c06d847b0ac5 0x6c409a827b05da 0x240918b4d008e)))) (q (q (q (w 0xf424b87b90082 0x400d800b004a 0x2514091810c8083 0xf4020800105ee) (w 0x494005801b004a 0x2200dc0650002 0x2d32012c19b04b6 0x406c0818505024e)) (q (w 0xf602182f70056 0x10c0178125004d 0x4012802b0a6e 0x16409287f4805f) (w 0x2004012803d005e 0x400580430036 0x40c050806a804b 0x1b403180f9004e))) (q (q (w 0xac40082f7004a 0x10c00585370036 0x61c339400b8002 0x6e26e847b1956) (w 0x6bc1898d7d0409 0x96021811d0562 0x7b44a2801b0219 0x14d4091802505ee)) (q (w 0x1bc05e811f099a 0x2c09280050006 0x1bc1e780010086 0x1400180010086) (w 0x4092800f0016 0xd2a002c17f0007 0x27429a80e30132 0x2e00280030072)))))) (q (q (q (q (q (w 0x38c00583cf03d9 0x23aa005c003013a 0xe405e800b000e 0x27407680010086) (w 0x2072002c0050006 0xa2003c5d300b2 0x2d340928007099a 0x38c002802b1002)) (q (w 0x10c00180cf013a 0x163d480038002 0xa6a003ca370029 0x6740b9800700ae) (w 0xbfc3888003023a 0x47a003c0010086 0xe3401080090422 0x11343e1400b8122))) (q (q (w 0x2514047847b100a 0x1e7c17f872305ee 0x1fe47b7870901fa 0x311c40640158086) (w 0x54047879711a6 0x1e7c17b89451ede 0x2c021880701fa 0x10c29b8df1000e)) (q (w 0x2440918005024a 0x83200ac0010006 0x19c09a83b30706 0x17bc1e281b10bde) (w 0x141423d83e30012 0x2d343dc80910882 0x37c4003800b0246 0x24400280430a6e)))) (q (q (q (w 0x6e00080150006 0x1e5c1f189650105 0x3f43cf84410a0a 0x2d3400a801b0bde) (w 0x1c00588070246 0x24402185371be2 0x40018005024a 0x14142ff9096802b)) (q (w 0x1fe47b781bd100a 0x1e7c17f87111012 0x17c51b8b4d01fa 0x5409180b7023e) (w 0x201c6f880070016 0x10c04880050a6e 0x5fa003c0030002 0xc003809d011a))) (q (q (w 0x10c225892e800f 0xc0038009002b 0x1234168401b8002 0x140158123030a) (w 0x400d8125000e 0x10c00280150046 0xe00380030002 0x20d440e848302dd)) (q (w 0x116c2e98789114a 0x2740718b4d024a 0xac4008003019e 0x1a72000c001000e) (w 0x1612680038b16 0x7d42d48b2501ed 0x7fc14286a7008a 0x171438a8b830fc6))))) (q (q (q (q (w 0x55c45740079492 0x8dc4b5818c802b 0xc440f401b8f82 0x1e7c4b986dd04aa) (w 0x17740e1800c8043 0x962e2813a8047 0x27aa013c0010c85 0x27420f8a9703c6)) (q (w 0x2cec50382aa8053 0x42c11e81a9099a 0x281c14e402f8002 0xa2a018c001013a) (w 0x22201cc9eb16d2 0x47c07d810900be 0x1060678104807b 0x72c02e8b6d0079))) (q (q (w 0x426687fd1012 0x20243fe80390082 0x401484cd067e 0xd345b682b88073) (w 0x194c13084f7013a 0x46c2d78ec31562 0x141c52480070b5a 0x1c4c3fe400795e6)) (q (w 0x193a022c2a5055a 0xfa42418f8518e6 0x774023c8010fea 0x11604a87fd008a) (w 0x202200dc2550035 0x115c2f14045808a 0x1d9440083e9008e 0x7740e580770f2a)))) (q (q (q (w 0xb1c02f81cb007a 0x6c45e403d813a 0x214441181190e16 0x20043fe8045007a) (w 0x26c00889e88037 0x20644238eaf110a 0x1ff404e84cd0036 0x401c80071002)) (q (w 0xc642c288de8023 0x17c402d85e9026a 0x5341c78531032e 0x245201ec5f10a62) (w 0xbfc3c687430042 0x1ff41f482d314b6 0xb4c35e8b348043 0x25408f805f07d2))) (q (q (w 0x863fe81cb0042 0x208c08c81cd113d 0x863fe802110a2 0x82022ceaf04e1) (w 0xf402280218082 0xe440080070022 0x133417c40078002 0x1a82003c0070ffa)) (q (w 0x16fc35482ad2036 0x171401381d3002e 0x4600088090396 0x347c31a8d0b1765) (w 0x2a1c1ef831f09a2 0x107c31c86570c0e 0x245201cc001013a 0xb4a01ec3e90ab6))))))))) (q (q (q (q (q (q (q (w 0x14b440e404184aa 0xf402088291042 0x1c00888090072 0x406c53c40398ffa) (w 0x220c4f4873f137a 0xe440c88471116 0x20240e580070022 0x43c0d240118ffa)) (q (w 0x14341ef805506ca 0x27420f86390c0e 0x1c00881648073 0x25141a283d08023) (w 0x2a8421684d10e82 0x2e0c72c8ec3055a 0x941268285025e 0x43fe85c500a6))) (q (q (w 0xe7a01ec0070022 0x222a020c1cb07d2 0x1060e580410256 0x153412f81c302f9) (w 0x22144288823117a 0x14e400d8020808b 0x19a401e80450082 0x4440087fd000e)) (q (w 0x222c17988828023 0xf402287f90022 0x1e00387fd0002 0x1c1d383450ff9) (w 0x25c0f940079012 0x201409f82370466 0x153412f83f50386 0xbfc391800104aa)))) (q (q (q (w 0x2bec1f38a7a8023 0xdcc39889550886 0x20a4410881d09a6 0xbdc3c487850022) (w 0x6e228800108b6 0xeac25a80390ff2 0x8600083cf025a 0x8440c8011108d)) (q (w 0x1e2406340218756 0x2cf43bc876f0e86 0xa141fc8b8308f6 0x200401288a1049a) (w 0x1ce43c48014804b 0x26c22d854d0c4e 0x19bc00640158906 0x151426980e908fa))) (q (q (w 0x2514388879f03f2 0xbfc07e8327027e 0x20a4410881f05ee 0x1c200ac001002a) (w 0x204c42688550906 0xe242fc8025002a 0xf3c400850704e6 0x41d587fd0042)) (q (w 0x50c05c4025800e 0x9440c88470136 0xeac3fe80211002 0x4fc0064021800e) (w 0x1a74414881f0582 0x69452a850c801b 0xeac0034025813a 0x113c04a88f2807b))))) (q (q (q (q (w 0x99c2ed81dd0c42 0xb433586ab0d52 0x4440c40418002 0x5c29980410036) (w 0x434e82ad004a 0x1ff401e83cf0ff2 0x4601083a7000e 0x10f4349821714bd)) (q (w 0x168c17881c30746 0x1a742ee870f08ba 0x6e22d87890476 0x4a201ec3cf000d) (w 0x222201bc021006e 0xdc00a888101aa 0x1c2fc87fd0756 0xf40108801074e))) (q (q (w 0x278a00ac7f90022 0x99c0ee844f0146 0xde016869d055a 0x20644148b0d007d) (w 0x17b411d803b0b46 0x6c3c481c70a72 0xdc22d869d0bba 0xf400a87f90bf2)) (q (w 0xe9c00888011d4e 0x1e3fe80070042 0x113c119809b1571 0x1c8c016826703ba) (w 0x2844128401185fe 0xc415c82a500aa 0x5600080070216 0xb2447081730371)))) (q (q (q (w 0x245409b81450e72 0x13d440480090306 0x42c11e80bf0d1e 0x6e26680010352) (w 0x238c2d48e230d5d 0xa2416481ff0446 0x60c123820f028a 0x6c0ec8a0704ca)) (q (w 0x8f40d4802f099a 0x4003810b0ffa 0x58420e401b802a 0x60c12380ed174a) (w 0x42c15b80bf0442 0x105a010c001000e 0xb61a2845b0f12 0x7a4165814703fd))) (q (q (w 0x764299802d049a 0x1ff4151801b0042 0x5400080070216 0x9345a68bb28037) (w 0x202414e824701c6 0x4040810b017e 0x25147388416805b 0x9345a689b90e82)) (q (w 0x42c14e824701c6 0x6c01680010102 0xbe3fe8007002a 0x141c2aa893503d1) (w 0x281c156823d0a66 0x76401780bb02a2 0x42c3fe801b005a 0x6e00a8001000e)))))) (q (q (q (q (q (w 0xa9402a89f90cfd 0x63c04e80310572 0x8429981e703b2 0x1c08583cf0756) (w 0x19f421b40218002 0x2e9415381e702ce 0x60c12380ed0012 0x42c15b80bf0442)) (q (w 0xe24283402d8002 0xf3c016801503b2 0x4003801b0042 0x208a00ac597000f) (w 0x3dbc12a824f02b6 0xbfc39c87110d92 0x2043fc859308b6 0x1c00a8001077e))) (q (q (w 0x2200dc3cf0ffa 0x8604e838d0892 0x324404869708ed 0x22840fe80190042) (w 0x451b85330b8a 0x1f7c18485768043 0x1a40718f6f14ce 0x451b83bf0102)) (q (w 0x1ff4010845b0e72 0x1fe400a801b000e 0x1c00083bf0102 0x251421383028037) (w 0x1ce43a083e312d6 0x173c406817108ce 0x1ec41340219002 0x173c4008ea70042)))) (q (q (q (w 0x5400d83a71c72 0x1ff400083bf0102 0xe9c36480070be6 0x1c1df80810036) (w 0x2043fc87fd0002 0x860008007077e 0x20400d83a70d91 0x1ff40008007077e)) (q (w 0x1a741568010805b 0xb42f78e391002 0xefc040801b074e 0x843fe8001000e) (w 0xefc04087f9002a 0x230a008c001000e 0x860008be50046 0x1ff436485ef1ea5))) (q (q (w 0xefc040801b074e 0x7ca011c0070002 0x121422c80b100f2 0x200400680010136) (w 0x17740e181c70046 0x6c1d380210d3a 0x400383bf0102 0x1fe400a80110ffa)) (q (w 0x400383bf0102 0x2b3c0138016800f 0x12ec456400d8002 0xa4c0b54011903e) (w 0x6041334015800e 0x8e411b81dd049a 0x107c1ef86468037 0x90a010c0010cae))))) (q (q (q (q (w 0x1cc27e82b90c42 0x16b41c285b104c6 0x12c417482de8047 0x9f43c4876f205a) (w 0xa3426883f92036 0x48c04e802304a2 0x41e785070be6 0x1c02188010056)) (q (w 0x45431081d08047 0x6740fd80090676 0x17542d385d1063e 0xb34355828b047e) (w 0x1c283811d0066 0x7b2013c0010052 0x1334091833f0052 0x400383cf0f52))) (q (q (w 0xac01181ec805b 0x13343d483cf005a 0xc52011c0070246 0xa4091844101ea) (w 0x42f980dd000e 0x9c1e78b4d03da 0x1c00081230052 0x3c00340238046)) (q (w 0x32011c023004f 0x3628385f5023a 0x6c2010c09d0041 0x10c4113813502c6) (w 0xa600082af1efe 0x1ffc2bc8c2b1005 0x169410b81930392 0x203c5348c0d14f2)))) (q (q (q (w 0x1d744de897f2036 0x16e43c4878f0f16 0x19a4403802908f6 0x202428385f50a72) (w 0x48c0108b4d0756 0x6dc4014029801a 0x2f41a181d107f2 0x2c8c3c4894f0012)) (q (w 0xa406780a701da 0x2d341d585070bea 0x3c00681230042 0x37e2006c0070046) (w 0x1a5c08e85c512c2 0x27400580388043 0x34c207400b8002 0x1fd423289cd0912))) (q (q (w 0xa61aa83e51006 0x6c00484dd0f01 0x4d40a981b102c6 0x1fdc01488191ece) (w 0x1b7423d87af101e 0x10c07e85050882 0xaa42288197100e 0x8434b800b169a)) (q (w 0x141c2fb81230a66 0x8c0068001000e 0xa40db887e8037 0xf8450787f707f2) (w 0x11040bf877f08f6 0x33c22884610a0a 0x2c5a688070036 0x3429980210d2e))))))) (q (q (q (q (q (w 0x400381230046 0x18f42c4880e8037 0x89c49780190aa6 0x2d3429988070122) (w 0x6600088090246 0xaa4220847b05f5 0x14cc00c80a70002 0x28dc00cc123169a)) (q (w 0x1a5c010800b0036 0x14cc00380010246 0x1c0078023001a 0x47424686f08017) (w 0x3604e8025083e 0x48c006901b0629 0x4003845b0f12 0x167c0338546801b))) (q (q (w 0x10fc0e884470b02 0x17d40a5833d05ae 0x3e00083ab001a 0x4012811d0449) (w 0x9340d3401b8086 0x4740ca80410c16 0x6c00b81170a0e 0x14cc0038123001a)) (q (w 0x4011800b001e 0x129409f88c8801b 0x19ac00881dd0c42 0x1b7408e801501ce) (w 0x2c007853301fa 0x1c0068a370046 0x89400c40118002 0x14cc0068a370022)))) (q (q (q (w 0x2c0218001001e 0x2e8c01380070046 0x175c5b94007800e 0xa045c18c1503fe) (w 0xc8c005c0070002 0x2252006c0070002 0xcd2007c4e703ca 0x2a3a008c0070002)) (q (w 0x1714659907b09d6 0x1c00080530d6a 0x127c2c389a2802b 0x1c00088a107fe) (w 0x126c009842a8033 0x253445081550192 0x21c2009c0070002 0x8e409f8be504ae))) (q (q (w 0x6e07e86dd089e 0x1c4a010c0ab0891 0x32cc4d14023a0ae 0x3245b985490772) (w 0x4d421581ab02f6 0x14c83d81fd0bea 0x1c00a85c50a0e 0x8411340158002)) (q (w 0x8c3fb4021871a 0x543fe80070242 0x560528809099a 0x1c000809d0041) (w 0x561d580148043 0xab453383cb0ff9 0x127448f8df909a2 0x34005847b1966))))) (q (q (q (q (w 0x42e280070022 0x17dc01080128017 0x54283800b0a66 0x3609080068017) (w 0x1fda005c00b0149 0x203c00780070242 0x2024005901b0ffa 0xbcc420400f8f52)) (q (w 0x44d687f90046 0x1f7c0068f790fbe 0x2e007800b0ffa 0x3e00080190191) (w 0x4843fe861d0005 0xf3c0054011800e 0x17140fe800e8027 0x1faa007c001025a))) (q (q (w 0x1434480cd003a 0x2a440580930ffa 0x2bc090849b096a 0x3c0008197000e) (w 0x2c00980150a66 0x18842b98684800b 0x6604e821b07be 0x124c5a680b30d8d)) (q (w 0x9344bf81990032 0x1c3fe800308c2 0x144078001032e 0x2c0098533001e) (w 0xe0038121002a 0x99c2ed862111e5 0x37e400b82b30d56 0x1ff43ea82ad004a)))) (q (q (q (w 0x2bc33582ff0e86 0x4c29980070002 0x3400580150006 0xc04051880c800b) (w 0xbfc3a187d5003e 0xd422a8464801f 0x6c403868305b2 0x3bc06781dd00a2)) (q (w 0x3c0b981a501e6 0x1dfc3a187d5055a 0x1ff4170846105fe 0x4c00680051002) (w 0xc00880150006 0x1ff2001c00b146e 0x14cc0fb82ad0d3a 0x524065890703b2))) (q (q (w 0x9d40048135054e 0x29c04e80ed049a 0x60c14e824704d6 0x4001810b015a) (w 0x4940034001800e 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h79 h80 h87 h95 h112 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u23 := (R (R (R Z3900 u8 8) u72 72) u87 87)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3907 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1280,Z2070,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1439,(R u48 Z2229 48),(R (R Z3118 u123 123) u128 128)⟩,⟨Z681,Z1617,(R u63 (R u48 Z2385 48) 63),Z3506⟩,⟨Z1057,Z1881,Z2680,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1325 82),Z2103,Z2932⟩,⟨⟨(R Z533 u15 15),Z4130,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1490,(R Z2270 u112 112),Z3222⟩,⟨(R u80 (R u79 Z804 79) 80),Z1746,(R u48 (R Z2459 u16 16) 48),Z3578⟩,⟨(R u82 Z1109 82),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3789⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1381,(R u98 Z2148 98),Z2968⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1515,Z2311,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u23 Z936 23),Z1791,(R (R Z2615 u55 55) u59 59),Z3618⟩,⟨Z1182,Z1965,Z2755,Z3830⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4060,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1412,Z2197,(R Z3013 u114 114)⟩,⟨(R u79 Z646 79),Z1541,(R u48 Z2342 48),Z3337⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),(R Z2644 u123 123),Z3684⟩,⟨Z1239,Z2010,Z2799,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3914 u8 8) u72 72),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1290 18),Z2080,Z2886⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1446,(R u48 Z2236 48),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u80 Z701 80),(R Z1631 u16 16),(R u63 Z2396 63),Z3538⟩,⟨(R (R Z1071 u81 81) u87 87),Z1888,Z2691,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1337,(R Z2114 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,(R Z1498 u125 125),(R Z2275 u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z1764,Z2499,Z3587⟩,⟨(R u82 Z1119 82),(R u34 Z1922 34),Z2733,Z3801⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2158 98),(R Z2989 u50 50)⟩,⟨(R u80 Z597 80),Z1525,(R Z2325 u125 125),(R u63 Z3271 63)⟩,⟨Z963,(R Z1795 u97 97),Z2621,Z3633⟩,⟨(R u23 Z1189 23),(R Z1983 u55 55),(R Z2776 u50 50),Z3835⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4064,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1421,Z2205,Z3071⟩,⟨Z651,Z1547,Z2361,Z3422⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),Z2652,Z3697⟩,⟨Z1248,(R u48 Z2019 48),(R Z2805 u114 114),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1302 18),(R Z2089 u33 33),(R Z2906 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4119,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1464,Z2247,Z3195⟩,⟨Z716,(R u80 Z1649 80),(R u127 (R u79 Z2424 79) 127),Z3543⟩,⟨(R u18 Z1081 18),Z1898,(R Z2699 u114 114),Z3762⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3949,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1344,(R u34 Z2119 34),Z2958⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1502,Z2294,(R u63 Z3235 63)⟩,⟨(R u82 Z907 82),(R Z1770 u33 33),Z2525,Z3595⟩,⟨(R u23 Z1130 23),(R u98 Z1938 98),Z2742,Z3810⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1397,Z2170,Z2994⟩,⟨Z624,Z1530,Z2329,Z3317⟩,⟨(R (R Z969 u81 81) u87 87),(R u34 Z1801 34),Z2630,Z3641⟩,⟨Z1223,Z1989,Z2782,Z3848⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4073,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1426,Z2218,(R Z3092 u59 59)⟩,⟨(R u79 Z657 79),Z1552,Z2374,Z3458⟩,⟨Z1021,Z1854,Z2656,Z3718⟩,⟨(R Z1259 u17 17),Z2040,(R u127 Z2843 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3928,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1316 82),Z2096,(R Z2910 u128 128)⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,(R Z1473 u61 61),Z2258,(R Z3200 u61 61)⟩,⟨(R u80 (R u79 Z754 79) 80),(R u98 Z1735 98),(R u48 Z2446 48),Z3561⟩,⟨(R u18 Z1094 18),(R Z1904 u97 97),Z2719,Z3774⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,(R Z1367 u59 59),(R u34 Z2131 34),(R Z2962 u123 123)⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,Z1510,(R Z2302 u61 61),(R u127 Z3260 127)⟩,⟨(R u23 Z922 23),Z1780,Z2594,Z3614⟩,⟨(R (R u23 Z1151 23) u55 55),(R u98 Z1948 98),(R Z2750 u125 125),Z3823⟩⟩,⟨⟨⟨Z281,Z4053,Z281,Z281⟩,Z1404,(R Z2191 u59 59),Z3003⟩,⟨Z637,Z1535,(R u48 Z2333 48),Z3327⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),Z2639,Z3665⟩,⟨(R (R Z1232 u72 72) u87 87),Z2006,Z2789,Z3860⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4077,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1430,(R Z2222 u123 123),Z3111⟩,⟨Z663,(R u63 Z1566 63),(R Z2378 u112 112),Z3493⟩,⟨(R u23 Z1037 23),Z1872,(R Z2671 u50 50),Z3724⟩,⟨Z1268,Z2064,Z2859,(R (R Z3901 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3908 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1282 u81 81),Z2074,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1440,(R u48 Z2230 48),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z694 u16 16),Z1628,(R u63 (R u48 Z2388 48) 63),Z3517⟩,⟨Z1058,Z1882,Z2681,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1329 82),Z2106,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z534 u15 15),Z4131,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1495 u95 95) u125 125),(R Z2271 u112 112),Z3223⟩,⟨(R u80 (R u79 Z806 79) 80),Z1751,(R u48 (R Z2460 u16 16) 48),Z3579⟩,⟨(R u82 Z1113 82),(R u34 Z1916 34),Z2727,Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1388 u95 95),(R u98 Z2151 98),Z2969⟩,⟨⟨Z562,Z4167,Z562,Z562⟩,Z1516,Z2313,(R u63 Z3268 63)⟩,⟨(R Z941 u17 17),Z1792,(R (R Z2616 u55 55) u59 59),Z3619⟩,⟨(R u23 Z1184 23),Z1971,Z2757,Z3831⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4061,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1413,Z2198,(R Z3015 u114 114)⟩,⟨(R u79 Z647 79),Z1542,(R u48 Z2343 48),Z3339⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),(R Z2645 u123 123),Z3686⟩,⟨Z1242,Z2011,(R Z2800 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3915 u8 8) u72 72),Z88,Z88⟩,(R u18 Z1293 18),Z2083,Z2889⟩,⟨⟨(R u65 Z452 65),Z4113,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1447,(R u48 Z2240 48),(R Z3123 u128 128)⟩,⟨Z707,(R Z1632 u16 16),(R u63 Z2399 63),Z3539⟩,⟨(R (R Z1072 u81 81) u87 87),Z1892,Z2693,Z3759⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,Z1341,(R Z2115 u97 97),Z2946⟩,⟨⟨(R u79 Z543 79),Z4155,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1499 u95 95) u125 125),Z2276,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u18 Z890 18),Z1765,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3589⟩,⟨(R u82 Z1120 82),(R u98 Z1932 98),Z2736,Z3803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2160 98),(R Z2990 u50 50)⟩,⟨(R u80 Z610 80),Z1527,(R Z2326 u125 125),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R (R Z964 u81 81) u87 87),(R Z1796 u97 97),Z2623,Z3635⟩,⟨(R u23 Z1191 23),(R Z1984 u55 55),(R Z2778 u50 50),Z3837⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),Z4067,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1423,Z2209,Z3085⟩,⟨Z652,Z1549,Z2363,Z3432⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2653,Z3704⟩,⟨Z1251,(R u48 Z2025 48),(R u127 Z2834 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1303 18),Z2091,(R Z2907 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4120,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1469 u61 61),Z2252,Z3196⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),(R u127 Z2425 127),Z3553⟩,⟨(R u18 Z1087 18),(R Z1900 u97 97),Z2700,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3950,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R Z1363 u59 59),(R u34 Z2122 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z548,Z4159,Z548,Z548⟩,Z1503,(R Z2297 u61 61),(R u63 Z3236 63)⟩,⟨(R u82 Z910 82),Z1777,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3596⟩,⟨(R u23 Z1132 23),(R u98 Z1942 98),Z2745,Z3813⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1399,Z2172,Z2995⟩,⟨Z625,Z1532,(R u48 Z2330 48),Z3318⟩,⟨Z970,(R u34 Z1802 34),Z2632,Z3642⟩,⟨Z1226,Z1997,Z2783,Z3849⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4074,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1427,(R Z2219 u123 123),(R Z3093 u59 59)⟩,⟨(R u79 Z658 79),(R u63 Z1557 63),Z2375,Z3488⟩,⟨Z1023,Z1866,Z2664,Z3719⟩,⟨(R Z1260 u17 17),Z2043,(R u127 Z2846 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1319 82),Z2097,(R Z2911 u128 128)⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,Z1478,Z2259,(R Z3201 u61 61)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1736 98),(R u48 Z2456 48),Z3572⟩,⟨(R u82 Z1103 82),Z1905,(R (R Z2721 u55 55) u61 61),Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1369,(R u34 Z2132 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u79 Z555 79),Z4163,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1512,Z2303,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u23 Z924 23),Z1781,Z2597,Z3615⟩,⟨(R (R u23 Z1153 23) u55 55),(R u98 Z1950 98),(R Z2751 u125 125),Z3826⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4054,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1406,(R Z2193 u59 59),Z3004⟩,⟨Z638,Z1536,Z2337,Z3328⟩,⟨(R u18 Z983 18),(R u98 Z1826 98),(R Z2641 u123 123),Z3670⟩,⟨(R (R Z1233 u72 72) u87 87),Z2007,Z2793,Z3861⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1433,Z2223,Z3112⟩,⟨Z664,(R u63 (R u23 Z1568 23) 63),(R Z2379 u112 112),Z3495⟩,⟨(R u23 Z1038 23),(R Z1875 u33 33),(R Z2673 u50 50),Z3726⟩,⟨Z1273,Z2065,Z2872,(R (R Z3902 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3912 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1285 u81 81),Z2076,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1441,Z2233,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z695 u16 16),(R Z1629 u16 16),(R u63 (R u48 Z2390 48) 63),Z3524⟩,⟨Z1069,Z1886,Z2682,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1331 82),Z2109,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z539 79),Z4132,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1496 u95 95) u125 125),(R Z2272 u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z809 79) 80),Z1754,(R u48 (R Z2461 u16 16) 48),Z3582⟩,⟨(R u82 Z1114 82),(R u34 Z1917 34),Z2729,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2154 98),Z2977⟩,⟨Z565,Z1519,Z2320,(R u63 Z3269 63)⟩,⟨Z951,(R Z1793 u97 97),(R (R Z2619 u55 55) u59 59),Z3620⟩,⟨(R u23 Z1186 23),(R Z1979 u55 55),Z2767,Z3832⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u15 15),Z4062,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,Z1415,Z2200,(R Z3016 u114 114)⟩,⟨(R u79 Z648 79),Z1545,(R u48 Z2344 48),Z3341⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R Z2646 u123 123),Z3688⟩,⟨Z1245,(R u48 Z2013 48),(R Z2802 u114 114),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3916 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1297 18),(R Z2086 u33 33),Z2891⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,Z1452,(R u48 Z2241 48),Z3177⟩,⟨(R u80 Z710 80),(R u80 Z1644 80),(R u127 Z2420 127),Z3540⟩,⟨(R (R Z1075 u81 81) u87 87),Z1893,(R Z2696 u114 114),Z3760⟩⟩,⟨⟨⟨Z176,Z3945,Z176,Z176⟩,Z1342,(R Z2116 u97 97),Z2947⟩,⟨⟨(R u79 Z544 79),Z4156,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1500,Z2281,(R Z3228 u125 125)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1766,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3591⟩,⟨(R u82 Z1121 82),(R u98 Z1936 98),Z2738,Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1394,(R u98 Z2161 98),(R Z2991 u50 50)⟩,⟨Z615,Z1528,(R Z2327 u125 125),(R u63 Z3273 63)⟩,⟨(R (R Z965 u81 81) u87 87),Z1799,Z2626,Z3637⟩,⟨Z1197,Z1987,(R Z2779 u50 50),Z3840⟩⟩,⟨⟨⟨Z406,Z4068,Z406,Z406⟩,Z1424,Z2211,Z3087⟩,⟨Z654,Z1550,Z2364,Z3441⟩,⟨(R u82 Z1011 82),Z1850,Z2654,Z3706⟩,⟨Z1254,(R u48 Z2028 48),(R u127 Z2837 127),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1305 18),Z2093,Z2908⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R Z1470 u61 61),Z2253,(R Z3198 u61 61)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1723 34),(R u127 (R u79 Z2427 79) 127),Z3559⟩,⟨(R u18 Z1088 18),(R Z1901 u97 97),Z2706,Z3764⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3951,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1364 u59 59),(R u34 Z2125 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1504,(R Z2299 u61 61),(R u63 Z3246 63)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3602⟩,⟨(R u23 Z1137 23),(R u98 Z1943 98),(R Z2747 u125 125),Z3816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1400,Z2174,Z2997⟩,⟨Z626,Z1533,(R u48 Z2331 48),Z3324⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),Z2633,Z3644⟩,⟨(R (R Z1229 u72 72) u87 87),Z2003,Z2787,Z3854⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4075,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1428,(R Z2220 u123 123),(R Z3094 u59 59)⟩,⟨(R u79 Z659 79),(R u63 Z1560 63),(R Z2376 u112 112),Z3489⟩,⟨(R u23 Z1025 23),Z1867,Z2665,Z3721⟩,⟨Z1262,(R (R Z2059 u72 72) u112 112),(R u127 Z2849 127),(R (R Z3895 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1322 82),Z2100,Z2912⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1479,Z2265,Z3220⟩,⟨(R u80 (R u79 Z757 79) 80),(R u98 Z1739 98),(R u48 (R Z2457 u16 16) 48),Z3574⟩,⟨(R u82 Z1107 82),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3786⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3958,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1370,(R u34 Z2134 34),Z2965⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1513,Z2307,(R u63 Z3265 63)⟩,⟨(R u23 Z934 23),Z1789,Z2604,Z3616⟩,⟨(R (R u23 Z1154 23) u55 55),Z1955,(R Z2752 u125 125),Z3827⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4055,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1407,(R Z2195 u59 59),Z3007⟩,⟨(R Z640 u15 15),Z1539,Z2339,Z3333⟩,⟨(R u18 Z985 18),(R u98 Z1827 98),(R Z2642 u123 123),Z3680⟩,⟨Z1235,Z2008,Z2794,Z3866⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,(R u48 Z2224 48),Z3113⟩,⟨Z669,(R u63 (R u23 Z1571 23) 63),(R Z2381 u112 112),Z3496⟩,⟨(R u23 Z1039 23),(R Z1877 u33 33),Z2678,Z3733⟩,⟨Z1274,Z2067,Z2875,(R (R Z3903 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3913 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1286 u81 81),Z2077,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1444,(R u48 Z2235 48),(R Z3121 u123 123)⟩,⟨(R u80 Z698 80),(R Z1630 u16 16),(R u63 Z2394 63),Z3536⟩,⟨(R (R Z1070 u81 81) u87 87),Z1887,Z2690,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1332 82),(R Z2112 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z541,Z4153,Z541,Z541⟩,(R (R Z1497 u95 95) u125 125),(R Z2274 u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 Z815 80),Z1763,Z2488,Z3585⟩,⟨(R u82 Z1115 82),(R u34 Z1918 34),Z2730,Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4038,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2157 98),Z2978⟩,⟨(R Z588 u16 16),Z1520,(R Z2323 u125 125),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z952,(R Z1794 u97 97),(R (R Z2620 u55 55) u59 59),Z3632⟩,⟨(R u23 Z1187 23),(R Z1982 u55 55),Z2768,Z3833⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4063,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1418,Z2201,(R Z3017 u114 114)⟩,⟨Z650,Z1546,(R u48 Z2345 48),Z3382⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),Z2647,Z3690⟩,⟨Z1247,(R u48 Z2016 48),(R Z2804 u114 114),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3917 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1299 18),(R Z2088 u33 33),Z2898⟩,⟨⟨(R Z507 u66 66),Z4118,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1455,(R u48 Z2242 48),Z3194⟩,⟨(R u80 Z713 80),(R u80 Z1646 80),(R u127 Z2422 127),Z3542⟩,⟨Z1076,Z1894,(R Z2697 u114 114),Z3761⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,Z1343,Z2117,Z2948⟩,⟨⟨(R u79 Z545 79),Z4157,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1501,Z2285,(R Z3229 u128 128)⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3593⟩,⟨Z1126,(R u98 Z1937 98),Z2739,Z3808⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1395,(R u98 Z2163 98),Z2992⟩,⟨Z618,Z1529,(R Z2328 u125 125),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z1800 34),Z2627,Z3639⟩,⟨Z1200,Z1988,Z2781,Z3847⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1425,(R Z2217 u123 123),Z3091⟩,⟨(R u79 Z656 79),Z1551,Z2365,Z3456⟩,⟨(R u82 Z1012 82),Z1852,Z2655,Z3716⟩,⟨(R Z1256 u17 17),(R Z2034 u8 8),(R u127 Z2840 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3925,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1306 18),Z2094,(R Z2909 u128 128)⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,(R Z1471 u61 61),Z2257,(R Z3199 u61 61)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u79 Z2428 79) 127),Z3560⟩,⟨(R u18 Z1089 18),(R Z1903 u97 97),Z2710,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3955,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R Z1366 u59 59),(R u34 Z2128 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u79 Z551 79),Z4161,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1507,(R Z2300 u61 61),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z917,Z1779,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3613⟩,⟨(R u23 Z1146 23),(R u98 Z1944 98),(R Z2748 u125 125),Z3817⟩⟩,⟨⟨⟨Z244,Z4050,Z244,Z244⟩,Z1401,Z2179,Z2998⟩,⟨Z628,Z1534,(R u48 Z2332 48),Z3325⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),Z2636,Z3661⟩,⟨(R (R Z1231 u72 72) u87 87),Z2005,Z2788,Z3858⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1429,(R Z2221 u123 123),(R Z3096 u59 59)⟩,⟨(R u79 Z660 79),(R u63 (R u23 Z1562 23) 63),(R Z2377 u112 112),Z3491⟩,⟨(R u23 Z1027 23),Z1868,(R Z2670 u50 50),Z3722⟩,⟨Z1265,(R (R Z2063 u72 72) u112 112),(R Z2855 u87 87),(R (R Z3896 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1323 82),Z2102,Z2922⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1481,Z2269,Z3221⟩,⟨(R (R u79 Z776 79) u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 (R Z2458 u16 16) 48),Z3575⟩,⟨(R u82 Z1108 82),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1375,(R u98 Z2145 98),Z2966⟩,⟨⟨(R u79 Z557 79),Z4165,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1514,Z2309,(R u63 Z3266 63)⟩,⟨(R u23 Z935 23),Z1790,Z2610,Z3617⟩,⟨(R (R u23 Z1155 23) u55 55),Z1958,Z2753,Z3829⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1411,(R Z2196 u59 59),Z3010⟩,⟨(R u79 Z645 79),Z1540,(R u48 Z2341 48),Z3335⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2643,Z3682⟩,⟨Z1236,Z2009,Z2795,Z3868⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1438,(R u48 Z2228 48),Z3117⟩,⟨Z671,Z1606,Z2382,Z3498⟩,⟨(R Z1048 u17 17),Z1880,Z2679,Z3735⟩,⟨Z1277,Z2068,Z2878,(R (R Z3906 u8 8) u72 72)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
