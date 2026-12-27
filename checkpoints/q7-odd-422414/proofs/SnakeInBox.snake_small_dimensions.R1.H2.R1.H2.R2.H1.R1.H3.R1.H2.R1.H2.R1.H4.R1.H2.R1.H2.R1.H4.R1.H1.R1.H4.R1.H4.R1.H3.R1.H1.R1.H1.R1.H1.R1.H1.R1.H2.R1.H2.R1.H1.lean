import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115288670369) (lf 8121147495) (lf 1138823)) (node (lf 14161240211) (lf 1712209) (lf 133050571571216) (lf 14161240211)) (node (lf 123708011454617) (lf 136903762026649) (lf 128655746220096) (lf 123708011454617)) (node (lf 16174686353) (lf 136905372803273) (lf 16174686353) (lf 16174686353))) (node (node (lf 10268844169) (lf 127008023109831) (lf 136905641238713) (lf 10268844169)) (node (lf 963853893275631750) (lf 132506252353681) (lf 102265050841116) (lf 963853893275631750)) (node (lf 127005875364007) (lf 15101305045) (lf 126458870415456) (lf 127005875364007)) (node (lf 100617327796375) (lf 1062978719843958954) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 85771571798154) (lf 15638012041) (lf 15906611389) (lf 85771571798154)) (node (lf 3959660571) (lf 14832836821) (lf 1917034) (lf 3959660571)) (node (lf 102816082649227) (lf 15101305041) (lf 102816082649227) (lf 102816082649227)) (node (lf 136901614297241) (lf 7449927727) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 927837190347636870) (lf 15906611405) (lf 8657838145) (lf 927837190347636870)) (node (lf 35736342732825) (lf 972895731106496662) (lf 131953610063926) (lf 35736342732825)) (node (lf 96768768688270) (lf 128108608643271) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826842) (lf 4501537041969656250418) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 10134560903) (lf 106115221553312) (lf 7986896983) (lf 10134560903)) (node (lf 116558434312338) (lf 62128917192721) (lf 100065759117336) (lf 116558434312338)) (node (lf 1008911880453062808) (lf 136903761928345) (lf 123159127523406) (lf 1008911880453062808)) (node (lf 63225878470707) (lf 1117024664621465800) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 9597722763) (lf 1035941177416278150) (lf 136905574121656) (lf 9597722763)) (node (lf 1253401) (lf 8855446076609906966672) (lf 128653330300956) (lf 1253401)) (node (lf 1515687) (lf 14832738461) (lf 136354475212896) (lf 1515687)) (node (lf 101167352037526) (lf 132507057873101) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43433863553039) (lf 129206509478091) (lf 15839494332) (lf 43433863553039)) (node (lf 88521223397525) (lf 14832803989) (lf 105564793733166) (lf 88521223397525)) (node (lf 102266259726474) (lf 15101206689) (lf 102266259726474) (lf 102266259726474)) (node (lf 16711622809) (lf 4722875450107926216752) (lf 16711622809) (lf 16711622809))) (node (node (lf 7674638247921714299016) (lf 1695823) (lf 83572547584016) (lf 7674638247921714299016)) (node (lf 53330676293661) (lf 66526426882073) (lf 113262180548666) (lf 53330676293661)) (node (lf 35737416622097) (lf 127558852821158) (lf 35737416622097) (lf 35737416622097)) (node (lf 35738222026781) (lf 133605898215603) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 13355835527) (lf 1745101) (lf 7986667575) (lf 13355835527)) (node (lf 100615582834835) (lf 114912858284177) (lf 117657945423896) (lf 100615582834835)) (node (lf 56628540203047) (lf 8255152203) (lf 133054732320846) (lf 56628540203047)) (node (lf 133603213598867) (lf 4501501009324950503466) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 10403045515) (lf 14027399367) (lf 1007731) (lf 10403045515)) (node (lf 119309428007061) (lf 133605092925651) (lf 1425454) (lf 119309428007061)) (node (lf 1450121) (lf 1761487) (lf 136354877866086) (lf 1450121)) (node (lf 66524816023607) (lf 7584211051) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 113809185431687) (lf 6241755211) (lf 1007727) (lf 113809185431687)) (node (lf 103914386186381) (lf 531473140380483606) (lf 128654538260526) (lf 103914386186381)) (node (lf 61026184060967) (lf 133606435250403) (lf 61026184060967) (lf 61026184060967)) (node (lf 549472143847866394) (lf 132506990739664) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 10134659219) (lf 495439394686681102) (lf 100065222246416) (lf 10134659219)) (node (lf 88521223381137) (lf 119311441764505) (lf 128655343566906) (lf 88521223381137)) (node (lf 12953460911) (lf 1908841) (lf 12953460911) (lf 12953460911)) (node (lf 12953559197) (lf 133605831098546) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 7305658333200028598407) (lf 127007486189767) (lf 4722911483303528562744) (lf 7305658333200028598407)) (node (lf 118209782161559) (lf 132505178579089) (lf 131951596797976) (lf 118209782161559)) (node (lf 12282290311) (lf 67075712827418) (lf 128657222615126) (lf 12282290311)) (node (lf 531455546046693414) (lf 129207851638955) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 13624369291) (lf 14564335817) (lf 1007675) (lf 13624369291)) (node (lf 7969822190145161576596) (lf 14564368595) (lf 1687630) (lf 7969822190145161576596)) (node (lf 1908873) (lf 576514084792107040) (lf 133057014022256) (lf 1908873)) (node (lf 106115288719513) (lf 7449960551) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 783705509597364358) (lf 13758980237) (lf 8658034785) (lf 783705509597364358)) (node (lf 8117414157133615939732) (lf 14564384919) (lf 117659958689846) (lf 8117414157133615939732)) (node (lf 495421800352890894) (lf 61029808136231) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 103916399648923) (lf 1085497268139327664) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10403111059) (lf 14027448463) (lf 123154966773776) (lf 10403111059)) (node (lf 123705863938193) (lf 119311441666201) (lf 113262583201856) (lf 123705863938193)) (node (lf 132504104607919) (lf 16175145191) (lf 132504104607919) (lf 132504104607919)) (node (lf 576496490458316832) (lf 16443662549) (lf 576496490458316832) (lf 576496490458316832))))) (node (node (node (node (lf 1204359) (lf 106115490054320) (lf 8121147479) (lf 1204359)) (node (lf 14161436819) (lf 62128917192783) (lf 136349106503696) (lf 14161436819)) (node (lf 123708011454609) (lf 136904298930377) (lf 131954281152576) (lf 123708011454609)) (node (lf 132504104607889) (lf 16712081641) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 110511187435657) (lf 127007486173319) (lf 136905641107641) (lf 110511187435657)) (node (lf 963870386017198226) (lf 8855446076609906966728) (lf 105563585773596) (lf 963870386017198226)) (node (lf 127005338427527) (lf 15101305037) (lf 128657893703776) (lf 127005338427527)) (node (lf 828762948696850582) (lf 129207784521898) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 112159850864778) (lf 8560262142083443769480) (lf 16376496348) (lf 112159850864778)) (node (lf 102814874558611) (lf 16443449557) (lf 1966192) (lf 102814874558611)) (node (lf 129205167055019) (lf 15101304993) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953526425) (lf 7449731119) (lf 12953526425) (lf 12953526425))) (node (node (lf 114909770817679) (lf 14832738445) (lf 3195205) (lf 114909770817679)) (node (lf 53328528777241) (lf 1777753) (lf 133053121708086) (lf 53328528777241)) (node (lf 96768768655502) (lf 128108608643239) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643761306) (lf 134706483716307) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13355786375) (lf 178126521466952) (lf 7986896951) (lf 13355786375)) (node (lf 116558702747794) (lf 132505178595533) (lf 102264782405656) (lf 116558702747794)) (node (lf 1008911880453062800) (lf 9150593986187843240136) (lf 126457662455886) (lf 1008911880453062800)) (node (lf 102816619585683) (lf 1925227) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10403029131) (lf 1035945575462789254) (lf 136905573990584) (lf 10403029131)) (node (lf 88520954929289) (lf 8855446076609906933904) (lf 131951865233436) (lf 88520954929289)) (node (lf 1368201) (lf 1008927826794610844) (lf 128658296356966) (lf 1368201)) (node (lf 100617260679318) (lf 15906726093) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96216999387275) (lf 129206375243915) (lf 1056891) (lf 96216999387275)) (node (lf 103914654638235) (lf 16443416725) (lf 113261375242286) (lf 103914654638235)) (node (lf 128654538793098) (lf 1013430876934635680) (lf 128654538793098) (lf 128654538793098)) (node (lf 1116998273120780440) (lf 4722875450107926020144) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 7674638256168252850316) (lf 495439944778072134) (lf 85771570872336) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 66526963769369) (lf 117660227125306) (lf 53328528744465)) (node (lf 62126769446959) (lf 1044962122311188646) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187741) (lf 134156727894226) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11208417415) (lf 14228750536) (lf 2039929) (lf 11208417415)) (node (lf 118207768879251) (lf 132505178595473) (lf 123155503644696) (lf 118207768879251)) (node (lf 12282355879) (lf 67076383981642) (lf 136353267253326) (lf 12282355879)) (node (lf 102266796662930) (lf 4501501008774590709802) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 11476787339) (lf 14564270279) (lf 8255332411) (lf 11476787339)) (node (lf 119309428072601) (lf 133604958691475) (lf 1490998) (lf 119309428072601)) (node (lf 1908913) (lf 15034138830) (lf 131957099724906) (lf 1908913)) (node (lf 66524279136281) (lf 7584211047) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 113811198713999) (lf 14027432139) (lf 974959) (lf 113811198713999)) (node (lf 103914654638229) (lf 531473140380385302) (lf 131953073193006) (lf 103914654638229)) (node (lf 495422350444281894) (lf 15705358563) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 549472143847800858) (lf 132506990739632) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 10403094675) (lf 14027448523) (lf 102264245534736) (lf 10403094675)) (node (lf 106113677893785) (lf 123709622509769) (lf 131953878499386) (lf 106113677893785)) (node (lf 11879702673) (lf 66528037642343) (lf 11879702673) (lf 11879702673)) (node (lf 105565801365660) (lf 2007157) (lf 105565801365660) (lf 105565801365660)))) (node (node (node (lf 84122371432583) (lf 127008023060679) (lf 4722911483303528431672) (lf 84122371432583)) (node (lf 118209782145171) (lf 132506252353737) (lf 136349643374616) (lf 118209782145171)) (node (lf 15503646887) (lf 1810525) (lf 131955757547606) (lf 15503646887)) (node (lf 531455546046693398) (lf 129758144512202) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 13624500363) (lf 15638077641) (lf 16443613405) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 14832804051) (lf 1753174) (lf 7969822186296669536392)) (node (lf 1044936280432230536) (lf 576514084792041504) (lf 136355548954736) (lf 1044936280432230536)) (node (lf 136902151184567) (lf 7449960527) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 927820697673220230) (lf 14832771277) (lf 8658034753) (lf 927820697673220230)) (node (lf 8117414155484147122316) (lf 14430134471) (lf 123157516910646) (lf 8117414155484147122316)) (node (lf 96218744414351) (lf 4353927054535982596166) (lf 96218744414351) (lf 96218744414351)) (node (lf 103916399583387) (lf 1990771) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12013723795) (lf 13893197967) (lf 126453501706256) (lf 12013723795)) (node (lf 123708011454621) (lf 136903762043033) (lf 117660629778496) (lf 123708011454621)) (node (lf 132503030849681) (lf 136904835915977) (lf 132503030849681) (lf 132503030849681)) (node (lf 576496490458251296) (lf 16712114389) (lf 576496490458251296) (lf 576496490458251296))))) (node (node (node (node (lf 1204363) (lf 106115490054304) (lf 8121147447) (lf 1204363)) (node (lf 86321931657363) (lf 53331750412305) (lf 85772107743256) (lf 86321931657363)) (node (lf 864779649611399312) (lf 123709622395033) (lf 133053792796736) (lf 864779649611399312)) (node (lf 1080969475564880016) (lf 16175145161) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 13490069641) (lf 127008023044231) (lf 136904835801273) (lf 13490069641)) (node (lf 963870386017198214) (lf 8265082710607389065360) (lf 113260167282716) (lf 963870386017198214)) (node (lf 127005875298439) (lf 15101304989) (lf 131956428636256) (lf 127005875298439)) (node (lf 101167352135846) (lf 1941613) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 112160656171146) (lf 1663051) (lf 16376496316) (lf 112160656171146)) (node (lf 102814874558603) (lf 14564368533) (lf 1982578) (lf 102814874558603)) (node (lf 129204361715851) (lf 15101272273) (lf 129204361715851) (lf 129204361715851)) (node (lf 16711688377) (lf 1974385) (lf 16711688377) (lf 16711688377))) (node (node (lf 6493974569610265067656) (lf 15906480269) (lf 3211609) (lf 6493974569610265067656)) (node (lf 35736342732817) (lf 66526963769431) (lf 136351656640566) (lf 35736342732817)) (node (lf 96218677297294) (lf 127008828350631) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816283967642) (lf 134706483716275) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 7986798679) (lf 10134610055)) (node (lf 1237015) (lf 114912858316945) (lf 105563317338136) (lf 1237015)) (node (lf 1008911880453030032) (lf 8265118743802991411352) (lf 128656685744206) (lf 1008911880453030032)) (node (lf 133603213631667) (lf 4501501009324950700106) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11476770955) (lf 1035945575865442438) (lf 136904768684216) (lf 11476770955)) (node (lf 119307817394327) (lf 1728595) (lf 133051376877596) (lf 119307817394327)) (node (lf 1908903) (lf 1843415) (lf 131956831289446) (lf 1908903)) (node (lf 1515577) (lf 16175177933) (lf 1515577) (lf 1515577))) (node (node (lf 113809185431691) (lf 129206509461643) (lf 1056879) (lf 113809185431691)) (node (lf 121506840682651) (lf 1761367) (lf 123156980039726) (lf 121506840682651)) (node (lf 128655344099466) (lf 1859683) (lf 128655344099466) (lf 128655344099466)) (node (lf 1531963) (lf 4722875450107657584688) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 495439944778072078) (lf 1179664) (lf 7674638256168252850312)) (node (lf 53330676293657) (lf 103972048106303450790821912) (lf 123157785346106) (lf 53330676293657)) (node (lf 62125695688721) (lf 127558852591782) (lf 62125695688721) (lf 62125695688721)) (node (lf 12953559227) (lf 134156727894194) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 13355901063) (lf 1630279) (lf 66528440164409) (lf 13355901063)) (node (lf 100615582834823) (lf 132506252353741) (lf 126454038577176) (lf 100615582834823)) (node (lf 11745419399) (lf 67076383981594) (lf 123159664394326) (lf 11745419399)) (node (lf 133053122240658) (lf 130307900334251) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 13624270987) (lf 15638012103) (lf 1007723) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 133605092909203) (lf 1523770) (lf 6789122479188201341064)) (node (lf 1515657) (lf 1843297) (lf 133056611369066) (lf 1515657)) (node (lf 66524816023577) (lf 7584211023) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 113811198697611) (lf 14832738507) (lf 70376932425838) (lf 113811198697611)) (node (lf 121508719763613) (lf 14564384979) (lf 105565330604086) (lf 121508719763613)) (node (lf 495422350444281870) (lf 16242229475) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 549471593488007194) (lf 132506990543024) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 12013707411) (lf 14027448519) (lf 105562780467216) (lf 12013707411)) (node (lf 123705863938201) (lf 136904298930391) (lf 133053390143546) (lf 123705863938201)) (node (lf 16174686383) (lf 136905372803303) (lf 16174686383) (lf 16174686383)) (node (lf 1581121) (lf 16712114419) (lf 1581121) (lf 1581121)))) (node (node (node (lf 10268778631) (lf 118210990497927) (lf 4722911483302723125304) (lf 10268778631)) (node (lf 118209782145159) (lf 123709085524113) (lf 1277980) (lf 118209782145159)) (node (lf 15503515783) (lf 6510321749) (lf 133055269191766) (lf 15503515783)) (node (lf 531455546046595094) (lf 129758144512170) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 86321394720907) (lf 15638143177) (lf 16443613373) (lf 86321394720907)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 1835104) (lf 7969822190145161576584)) (node (lf 1400875) (lf 576514084523606048) (lf 136355683172466) (lf 1400875)) (node (lf 12416639129) (lf 7449960495) (lf 12416639129) (lf 12416639129))) (node (node (lf 927837190414786698) (lf 15906513101) (lf 8657969249) (lf 927837190414786698)) (node (lf 8117414157133615890572) (lf 14430134423) (lf 126456051843126) (lf 8117414157133615890572)) (node (lf 792729753094504590) (lf 4353927054535982366758) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102816351084699) (lf 4501537042520553046066) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14161207443) (lf 13893165199) (lf 128652524994576) (lf 14161207443)) (node (lf 106113677861009) (lf 136904298930389) (lf 123158187999296) (lf 106113677861009)) (node (lf 12953460881) (lf 16712016103) (lf 12953460881) (lf 12953460881)) (node (lf 576496490189815840) (lf 136355885498580) (lf 576496490189815840) (lf 576496490189815840))))) (node (node (node (node (lf 9799024774) (lf 106115489988768) (lf 7986896999) (lf 9799024774)) (node (lf 117108525703317) (lf 62127843434513) (lf 1245208) (lf 117108525703317)) (node (lf 1008894837687255184) (lf 136904298930329) (lf 136352327729216) (lf 1008894837687255184)) (node (lf 1466419) (lf 16712016073) (lf 1466419) (lf 1466419))) (node (node (lf 13490135177) (lf 963883583378350214) (lf 136905574121688) (lf 13490135177)) (node (lf 963870385950048390) (lf 8855378520966094717072) (lf 123155772080156) (lf 963870385950048390)) (node (lf 1450151) (lf 14832803997) (lf 133055940280416) (lf 1450151)) (node (lf 101167352135830) (lf 16175177963) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1171471) (lf 7181295691) (lf 16376365244) (lf 1171471)) (node (lf 85772310036618) (lf 16443482325) (lf 2031736) (lf 85772310036618)) (node (lf 129205167022219) (lf 15101272225) (lf 129205167022219) (lf 129205167022219)) (node (lf 136902151184537) (lf 62129856716849) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 7674566190327676371080) (lf 8707854109071898132620) (lf 3219847) (lf 7674566190327676371080)) (node (lf 53328528777233) (lf 53332287348761) (lf 105565599039546) (lf 53328528777233)) (node (lf 1450033) (lf 127558852821190) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 134706483585203) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 1745097) (lf 7986798647) (lf 11208351879)) (node (lf 47832447000599) (lf 132505178595529) (lf 113259898847256) (lf 47832447000599)) (node (lf 1368103) (lf 9150593986187708924056) (lf 131955220676686) (lf 1368103)) (node (lf 133602945163411) (lf 4501501009324950700074) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624254603) (lf 5973286983) (lf 8255332459) (lf 13624254603)) (node (lf 101715631349909) (lf 7718232147) (lf 136349911810076) (lf 101715631349909)) (node (lf 1515697) (lf 1843407) (lf 133056342933606) (lf 1515697)) (node (lf 35737953558553) (lf 131957302051020) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 96216999387271) (lf 113263389532298) (lf 1007735) (lf 96216999387271)) (node (lf 121506572230805) (lf 531473140380483654) (lf 126455514972206) (lf 121506572230805)) (node (lf 1433647) (lf 63229100089443) (lf 1433647) (lf 1433647)) (node (lf 549472143847866410) (lf 132507057660081) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 7674638256168252833928) (lf 495439944778039310) (lf 95667175669776) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 136903762043093) (lf 126456320278586) (lf 53330676293649)) (node (lf 62126769446929) (lf 127008761233574) (lf 62126769446929) (lf 62126769446929)) (node (lf 12685107357) (lf 134156727763122) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13356032135) (lf 56630687948871) (lf 4722911483303528562776) (lf 13356032135)) (node (lf 118207768879239) (lf 123709085556881) (lf 128653061865496) (lf 118207768879239)) (node (lf 15503581351) (lf 67076383916058) (lf 126458199326806) (lf 15503581351)) (node (lf 133053390676114) (lf 130307900137643) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 11476885643) (lf 13490512009) (lf 8255266875) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 117661972979858) (lf 1572928) (lf 7969714099905612644488)) (node (lf 1908921) (lf 576514084792107088) (lf 136355146301546) (lf 1908921)) (node (lf 12953526455) (lf 7584210991) (lf 12953526455) (lf 12953526455))) (node (node (lf 113811198697607) (lf 15906480331) (lf 8658034801) (lf 113811198697607)) (node (lf 121508719730837) (lf 14564384967) (lf 113261912113206) (lf 121508719730837)) (node (lf 495422350444249102) (lf 16242262243) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 103916399648939) (lf 132506722107568) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14161191059) (lf 114912858267791) (lf 113259361976336) (lf 14161191059)) (node (lf 106113677893777) (lf 136903762043081) (lf 136351925076026) (lf 106113677893777)) (node (lf 106114751783057) (lf 132506789404873) (lf 106114751783057) (lf 106114751783057)) (node (lf 576496490458316848) (lf 136905641320661) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 13490004103) (lf 127007083520135) (lf 136905641238745) (lf 13490004103)) (node (lf 819738705199775878) (lf 132505178546321) (lf 100066027552796) (lf 819738705199775878)) (node (lf 100617059360903) (lf 6510321693) (lf 136353804124246) (lf 100617059360903)) (node (lf 101717107957911) (lf 129758144315562) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 112710479126669) (lf 14564270217) (lf 16443482301) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 14295916693) (lf 1884262) (lf 7969822190145161560200)) (node (lf 58827831894059) (lf 15101305049) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711622839) (lf 7449927759) (lf 16711622839) (lf 16711622839))) (node (node (lf 927837190414786694) (lf 14027432077) (lf 8657969217) (lf 927837190414786694)) (node (lf 1318945) (lf 14430036119) (lf 128655075131446) (lf 1318945)) (node (lf 96768768688294) (lf 4353927053985891008550) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826858) (lf 4501537042520552914994) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013756563) (lf 936862535504150670) (lf 131951059927056) (lf 12013756563)) (node (lf 123705863905425) (lf 123709622493337) (lf 126456722931776) (lf 123705863905425)) (node (lf 16174817457) (lf 15638257865) (lf 16174817457) (lf 16174817457)) (node (lf 106115557105825) (lf 8121147507) (lf 106115557105825) (lf 106115557105825))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fe0b6816f0991 0x14fc237816b08e9 0xecc1da850a88df 0x150611c82128a7f) (w 0x133a2a1c40106b5 0x134a2a2c52d076e 0x15162a283b30782 0x12622a3c2eb0929)) (q (w 0x152629d852505d6 0x14822a5c03300b1 0xd9a2a3c5310a8e 0xbe4109454d86a2) (w 0x154621c84548a9f 0x154e261828908d9 0x6ac2aac129034d 0x10041d984548aaf))) (q (q (w 0x156e0d881988ab3 0xa4614682910425 0xcf22aec14302c9 0xf8c1cd455f8502) (w 0x158e0b581fc8ac3 0x12d22b2c31f0955 0x145a2b3c4b10286 0x14b22b4c4010806)) (q (w 0x147a2b5c3b10772 0x15a62b48531081a 0x15b6201841109c9 0x15b428f840509b1) (w 0x100420284dc8adf 0x139420785308ae3 0x4fc0aa45318ae2 0x15ce0c880068ae3)))) (q (q (q (w 0x10721aec37306b9 0xd41cf457586e6 0xe9c1e8457782c2 0x15ee17d842c8af3) (w 0xe6a2bec3f507dd 0x5fc104457f874e 0x12f423084b68b03 0x161607a80f30b07)) (q (w 0x161e19183210425 0x742178c2f10a9d 0x101426b454f830e 0x104426a45898a26) (w 0x104425d458b89f6 0x100c27b458d8966 0x100c263458f89d6 0x101426345918976))) (q (q (w 0xed425c45938966 0x1540b245958986 0xc40b245978282 0x166e1fa842a8b33) (w 0x7822cec12d0859 0xdc0ef459f83da 0x50c0af45a183c2 0x16961d683d08b47)) (q (w 0x141a2d3c143073d 0x14a22d4c4d5080a 0x14122d5c4db080a 0x161a2d6c4fb0812) (w 0x109a2d7c4c30536 0x116426345b187ea 0x117429445b3897a 0x116428345b588ae))))) (q (q (q (q (w 0x116c29445b789fa 0xdb22dbc5b708c2 0x10b22dcc11706f2 0x35c04545bb8266) (w 0x10e427840d78592 0x9bc25c45bd886a 0x130c1d884c08b7f 0x170e090836c8b83)) (q (w 0x171625f83bf0971 0x171e25c83bb0981 0x165e25a8597000d 0x132626483c309f1) (w 0x16660a0859903c5 0x1cc16480cf0115 0x13141a784c0819f 0xd3e0a081608593))) (q (q (w 0x14ca2e4c12d07ad 0x58a2e5c3b90766 0x101c28e45cd82e2 0x116429d45cf881a) (w 0x69a2dac5b50a4a 0xf5a2e8c0910316 0x134a2e9c239047a 0x13422eac533077a)) (q (w 0x17562ea83b70762 0x133626683bd0a45 0x175e09e818703bd 0x22a20cc3710831) (w 0x6cc0ce42c5858a 0x176e0b381fa8bb3 0x7e22eec1870335 0x43c0ce45df83ce)))) (q (q (q (w 0x178e0b381fc8bc3 0x17960d781b10935 0x84a2f3c1b30835 0xe41d1428f851e) (w 0xd41d145e9806e 0x6c40fe45eb8066 0x17be0f481f88bdb 0x110a2f8c14302c1)) (q (w 0x6c425b45f3874e 0x17de02381548beb 0xff22fcc3a50795 0x4440ab45fb8586) (w 0x17fe09381608bfb 0xeba300c1b70405 0x5cc0b143cf879e 0x18161d284488c07))) (q (q (w 0x662303c37707a1 0x7b42234609830e 0x8dc11a813a8c17 0x134c0b4847e8c1b) (w 0x18460a7816b0c1f 0x141a307c46f0c1d 0x4cc1ea46138366 0xc0c109461587a2)) (q (w 0xf261b983c88c2f 0x186621381370855 0x186e103812f0409 0x6aa14dc29b0425) (w 0x6340f2461d831a 0x188616184428c3f 0x84a311c387084d 0x8cc1134625804a)))))) (q (q (q (q (q (w 0x18a6144833c8c4f 0xfaa315c18d0aad 0x112c0fc462d858e 0x18c617383388c5f) (w 0xbdc213444b8896 0x6341f84633870e 0x18de1ff84548c6b 0x18e611d823106d9)) (q (w 0x7e231dc3e707f9 0x117c22a463d88b6 0x19060bf83d28c7f 0x84a321c0f30409) (w 0x185a322c30505fe 0xa5414d461785fa 0x191e12383928537 0x10761b982eb0839))) (q (q (w 0x11522ffc5ff02c9 0x100422a46498786 0x19360c683ec8c97 0xd9c327c12d06dd) (w 0x194e04782d28ca3 0x186232ac2e905a5 0xce21fbc3f705de 0xde41b44657863e)) (q (w 0xfe41f546598236 0x197617583388cb7 0x115232fc17d0411 0xce2330c3bf081a) (w 0x70c32f46638636 0x19960d6863c8cbf 0x464333c1bd0351 0x7ac3214669812a)))) (q (q (q (w 0x190a336c1c30cd7 0xdcc2a1466f83e2 0x19c607681f88a87 0x15ca339c2810675) (w 0x70c1044675828e 0x179e17485e68cef 0xf2a33cc17f0405 0x8ac13f467b8506)) (q (w 0xeac109422b8662 0x19fe17482ce8cfb 0xcda340c12f0351 0x9141d146838506) (w 0xda4094842c8d0b 0x46c1b4468786fa 0x5c113468986fa 0x1a361b3868b86d2))) (q (q (w 0x64a347c22306dd 0xdd4213469183ae 0x1a4e076833c884f 0x115234ac3f50885) (w 0x115c20b46978a8a 0xf4220bc3730802 0xd1c10246998706 0xc46188826c8d37)) (q (w 0xc5a34ec2e30671 0x186234fc4390182 0xec12746a18582 0x110a351c39d0736) (w 0x110a352c3f90642 0xdd41e846a78b0e 0x1aae0d781fc8d53 0x1ab60d380130349))))) (q (q (q (q (w 0x183a357c0750115 0x1174314460f83ea 0x1ace23083388d63 0x194a20ec4590839) (w 0x104422a46b585ce 0x119c231820a8d6f 0x118e15e863a8417 0x156a1e7c25d079d)) (q (w 0x100420e4467880a 0x156e20886b4883b 0xc4a31dc43508a9 0x9841ea4313848e) (w 0x1ae61d686148d6b 0x31a35dc0370295 0x1afe0f086bd806e 0xb42360c14b03c9))) (q (q (w 0xaec31646c3811e 0xfb415e83f08c5b 0x1b161dd863a857b 0xada363c1b503f1) (w 0x4940d446c98106 0x1b3609b81a88d97 0x11522f1c5e307a9 0x70c10246cf880a)) (q (w 0x78435d81de8da3 0x1b4e08d861c8d77 0x1b561ba85db07ad 0x115236bc1ed0891) (w 0x27400346d9886e 0x49c0d246db8136 0x1b7e20584548dbb 0x1152370c0c10629)))) (q (q (q (w 0x10c431b46e38862 0x1b960f784468c6f 0x1a373c3b508a9 0x177c22346e9801e) (w 0x1bb60dc85808dd7 0x7f2377c42f08a9 0x91c13546f1835a 0xfec30c46f38776)) (q (w 0x115237bc2fd0deb 0xebc22146f98812 0x6e432146fb87f6 0x1bfe1fe84428dfb) (w 0x1852380c0e90d65 0x1c0e351839b04a6 0x1c1619383290425 0x10e437347078892))) (q (q (w 0x199e08d86668e13 0x1bfc310c2c10c41 0x86c1bb83668e17 0x1c3e0c182068e1b) (w 0xf42388c20d0d45 0xf4a389c2350462 0xf5a38ac3d50476 0xeb410947178306)) (q (w 0x1c6e1a8839a8e33 0xfaa2edc5db07a5 0x153238ec3f90562 0x46c0d4471f86fe) (w 0x96612c80668e43 0x2ea391c1bd034d 0x8d41b447258d5e 0xa0c19e423586de))))))) (q (q (q (q (q (q (w 0x1ca60f681e28e4f 0x1cae1f7843f03c1 0x694396c1ad03f1 0xe9c2b085f28e5f) (w 0x1c6c12a86a28ac3 0x874109473186a2 0x8e411e85788e67 0x1cde0d9841c8e6b)) (q (w 0x187238fc21b0e3d 0x3140f147398aaa 0x69239ec1470e77 0xddc2bc473f831a) (w 0xefc1dd84cf09a2 0x2fc038808a899f 0x1abc39544d1817a 0x5406382b7016e))) (q (q (w 0x90c11680010006 0x9b2011c20f0046 0x133c269472b848e 0x60c10444cf876a) (w 0x1b5633986d489a7 0x6aa3a0c2830675 0xea41cd4743832e 0xbdc17782128e8b)) (q (w 0xc24180821285df 0xb0412d85408e8f 0x1d26097842c8a83 0x1fc0ca474b87a6) (w 0x6aa3a6c1df03c6 0x6fc216474f8316 0x1d2a3a9c37d0ea3 0x2f23a5c3a70706)))) (q (q (q (w 0xa6c2bc47558042 0x10941b181a88eaf 0x109616b836686c7 0x10a23acc0ed0d65) (w 0xfd430c475b837e 0x1b2e04a86ca8ebb 0xfb23afc18d03c1 0xb3a364c3eb0d92)) (q (w 0x9241094761855e 0x1b0e17386c28ec7 0x1bfa37dc6fb0425 0xc2a37fc2130756) (w 0xc2e1d387350c42 0xcaa3a2c2490e89 0x6ec1024765841e 0x1b460f686d08ecf))) (q (q (w 0x84a145c28b051d 0xa3e1d387350c42 0x19023b4c12f07ad 0x6440f2476b86f2) (w 0x1dbe092868e8edb 0x1dc6092822306d9 0xda23b9c12706d9 0x7242164775824e)) (q (w 0x1d6a3bcc37d0eef 0x1ae4109475b86fa 0x1dee10883ae8d73 0x11523bec2af05a1) (w 0x15cc0f0477f8ad2 0x1bfe2c386fe8f03 0x714214843d0405 0x107c1e8478382fe))))) (q (q (q (q (w 0x19023c2c3ad0886 0x1a3c1c3830f06 0x137a3c3c01300fa 0x6d42724789886a) (w 0x1e36171833c8f17 0xcf23c7c14303c9 0x1974244479185ce 0x1e560b581fa8f27)) (q (w 0xfaa380c31f0e01 0x58a161c2c30572 0x5ec0b04797809e 0x1e6e1a882c28f33) (w 0x16923cec10b0169 0x45c1b445a586ea 0x1e860a681648f3f 0x58a3d1c37907ad))) (q (q (w 0x95c12747a582f6 0x7823d3c3a3073a 0x30c06c47a98322 0x118422a47ab83de) (w 0x1ebe08b815e8f5b 0x1ec60f1807f03bd 0x1df23d9c2610c29 0x91c18b477d8812)) (q (w 0x1ede073849c8f6b 0x55a1c7c13f071d 0xd341c947b9821e 0x17862f0836e8f77) (w 0x1a3dec13f0725 0x64c1f847bf80f6 0x1f0e09081a88f83 0xdba3e2c21b0ca1)))) (q (q (q (w 0x5241d147c7844a 0x1f2e11e836c8f93 0x11143e6c2610655 0xfb40ec87cf888e) (w 0x1f4e0b586aa8fa3 0x1f56007801106dd 0xf5a3ebc10f02b1 0x174c10947d9826e)) (q (w 0x1f7608781528fb7 0xe822ecc08f0bb1 0x110c22282550d22 0xbbc36443a18756) (w 0xfb41f580830742 0xfd430c82c307ea 0xe7412b83a28743 0x1a46024846c84af))) (q (q (w 0xa1c1e647df8972 0x1f8e22e87268fc3 0x10a2361c4110d85 0x1ec400347e5825e) (w 0x57c01886e88fcf 0x78c3d886e982c2 0x111416383fc8fd3 0xa1419d47eb8892)) (q (w 0x1fbe11180188fdb 0xdba3f8c235044d 0xd441b447f386a2 0x4bc094815e8feb) (w 0x1fe615d82b68fef 0x576097812902b9 0xa2614282890a1d 0xf5a3fdc41d0a05)))))) (q (q (q (q (q (w 0x107427947fd8536 0x13b418f84a08fff 0x20061d383d28943 0x1112401c11f0355) (w 0x124137480587ea 0x1b412f8044900f 0xb1405a425f80ca 0x9841d742c5817a)) (q (w 0x202e03980b49013 0xe8a406c1430f4d 0x50c3fb480f8286 0x204e0e282089023) (w 0x20563d4808107dd 0x20262228809088d 0x1e5a40bc1ed040d 0x5040038819822a))) (q (q (w 0x13c02580069037 0x84a40dc81b02c2 0x58a14bc297053a 0x1efc40ec00d0026) (w 0x20860d481a5103f 0x1c1412d85870655 0x48425f4823858e 0x20961de83b90962)) (q (w 0xf32413c12d0851 0x83415543cd876e 0x84415242a98552 0x10440e084b28557) (w 0x532414c4bb0b22 0x1fdc415c1630066 0xf22416c12f0252 0x80a1e4c3c102d6)))) (q (q (q (w 0x10c4262482f83da 0x20ce09383d69063 0x112241ac46103f9 0x1b82411c4451046) (w 0x1d6425b46e18872 0x4bc1ec4837890e 0x188c216843b1073 0xf142c385af0606)) (q (w 0x4bc1e945af8706 0xe0c30c842d0876 0x7140e488368c47 0xb8c2d784bd0636) (w 0x20de230833c8b5f 0x16bc214843b07a1 0x16be1c186230a82 0x19c2311c1c5105d))) (q (q (w 0x12dc243867188c2 0x6b40e281c903ce 0x20ee1c18429088e 0xd640878369097d) (w 0x23c22a819d05a6 0x10bc25d8487035e 0x13041ab82ef0e8e 0x131417183a7075a)) (q (w 0x176a41ec4b308c2 0x79c0f7849d01d2 0x176e230883d0892 0x7ec0b3855f07b1) (w 0x79c0f7849d01d2 0xf721ecc4610892 0x12fc0c383dd8592 0x1f6c0938369034a))))) (q (q (q (q (w 0xeb42608357085e 0xf642628383074e 0x176c21183f305c6 0x16bc41d83f507f6) (w 0xb640d443d98706 0x12fc25d84b30236 0x176e20384090816 0x12dc3edc17f105d)) (q (w 0x108c26285db07b2 0xf662d7883b07ea 0x12f430b82950f09 0x11521ecc5af07b2) (w 0xf5c1b4828b0b8a 0x102c3fe84bd08c2 0xd5c25b84b3085e 0x7140df812f098a))) (q (q (w 0x13041fa83fb0252 0xf643a58619085a 0x6241ee43d98706 0x6fc1b484b3097e) (w 0x1d2c21683570252 0x131421983f30706 0x176e1ec84b507ea 0x102c21681bf0965)) (q (w 0xe0c1fa84c50bb6 0x118435545db8c32 0x71433884b68d57 0x121c25e8429035a) (w 0x79c1d687470c2e 0xe3a338c4470886 0x12fc25883b90592 0x20cc1b483a502ea)))) (q (q (q (w 0xfd41ab83d107ae 0x15e426084370ce2 0x3bc41b42c9896a 0x10a41fd829b097a) (w 0x5fc097846d096e 0xb2414082e30302 0x12dc2308692871f 0x12f41fd8429038a)) (q (w 0x1d1c30b8213090e 0xb8c1c783d3075a 0xf6416482390502 0xb262d783830bb6) (w 0x16521c7c29f0425 0x8cc2a643d18662 0x1a241d043d9847a 0xdf41b445af86a2))) (q (q (w 0x9241d5871a8bb7 0x115c1db84548ce3 0x12c421c83a70986 0xe8c33a8145096a) (w 0xacc003824d0e36 0x58a126c351057a 0x196a159c3690266 0x16443388213049a)) (q (w 0x88c10c85af098e 0x154210cc3510442 0x130c1e884c708ae 0xda411a8379044e) (w 0x8641a88149022e 0x1122110c4b50076 0x164c110424d8e62 0x64a110c003031e)))))))) (q (q (q (q (q (q (q (w 0x1a3400a80170d9a 0x884003821f044a 0x8861a882190076 0x86411081d70499) (w 0xc15b4221872e 0xad4003424d844e 0x1c4412643d1844a 0x8841f882bd07a2)) (q (w 0x8641a883970076 0x1a434882708443 0x93c12285eb005e 0x165409381170962) (w 0x8c411b8235074e 0xe7410c84b9042a 0x9361a8822104ae 0x93c000871d044d))) (q (q (w 0x88412b824d0426 0x1c72110c21906a2 0x88438d867d06a2 0x2ec33f8486849b) (w 0xfac09b82ad057e 0x5433e879b07f2 0x164434682270016 0x8541a8824d0976)) (q (w 0x88438d84c70432 0x1f7c0b38068849b 0x12c41e1815902a6 0x12e42f58145005a) (w 0x8c411083a3027a 0x8d40878219046e 0x121a016c351049a 0x1e1c03b80bb0bce)))) (q (q (q (w 0x12cc3e4819107e2 0x115c094811b022e 0xd4438d83a70986 0xb400386c907e6) (w 0x8dc11a84bb0b22 0x83c119821b043e 0xd442638221049a 0xc6c224402d8b5e)) (q (w 0xb4327854c80ef 0x10b4263402d86a2 0x124a0acc2e305ca 0x14a210cc2e505d2) (w 0x86610c849b05ce 0x87e28a82eb0921 0x5c4110c1b70411 0x83c10882a6849b))) (q (q (w 0x86410f851e84e3 0x87e18f86e08433 0x80a019c03302bd 0x1ec0cb42a782e2) (w 0x44c15fc1a9034a 0xf460b882088747 0x2f22d7c1130351 0x15da327c01d012e)) (q (w 0xcc0b14577828a 0x196e13280428067 0x36406e84490056 0x19fe01684c48ce3) (w 0x10041ff8691897e 0x4cc09681628d27 0x1c4608b83528d9b 0x1e160e381eb0409))))) (q (q (q (q (w 0x1f2623680ef0979 0xc6c302c6050795 0x20de2b784549067 0x7ea2b8c3bd0ae1) (w 0x7cc224483b81d2 0x834108830c907b 0x21063e484b6907f 0x1e12421c0fd0cbd)) (q (w 0xf0c267478581e6 0x200e04e8802899f 0x1d02422c4090ec1 0xed43f0474188ba) (w 0xf2622b83c88fc3 0x1b9a2f3c4110bcd 0x116436346e788ba 0x211e22c833c8d8f))) (q (q (w 0x17822f1c45b0bc5 0x402f45e1880a 0xc052405d80ba 0x64440a405f8146) (w 0x29622f87d28147 0x158a363c0ed0d8d 0x118436a47d388be 0x205620486ee8dab)) (q (w 0x201e10b8285100d 0x150a3a1c11f0e85 0xe9c27045438766 0x15341a8868a9093) (w 0x1a2e415815e8a9b 0x340d4484b8226 0x213e1c1842c909b 0xfc2413c3f5104d)))) (q (q (q (w 0x40c23648518102 0x214e1418287097a 0xe741cd803b0291 0x215609382be8077) (w 0x142242bc3750851 0xc6242cc479050e 0x1fc41b7485b855e 0x217603c80c68fe3)) (q (w 0x11242fc1130065 0xc4394486184ca 0x2196089815e90c7 0x1b5a433c07903c1) (w 0x5fc3004869874e 0x21ae04c81a68c03 0xa9a436c003018d 0xe4063486f838a))) (q (q (w 0x1fa201cc7b103c6 0x1d0426147b18286 0x21ce0c681de90e3 0x63439f8013034d) (w 0x21de3f0846c90eb 0x3403c8031000d 0x195632a84ba90f3 0x20243f5877b07f9)) (q (w 0xd4c112836c8ef7 0x21f60b8882e90f7 0x21fe1fd82c10855 0x10b21eec3dd097d) (w 0x5f40834881870e 0x22161c382129107 0x10b2426c00f1099 0x189a11cc23b0472)))))) (q (q (q (q (q (w 0x5bc3f0462785b2 0x221e18380a08fc3 0x12e2444c5eb0ab9 0x11b243bc37310ee) (w 0x4840d2416d82da 0x2236093882e9117 0x12e2447c3b3097d 0xb9419c4891842e)) (q (w 0x225601684c09127 0x4041044897898a 0x6f42d748998386 0xf5c1d682a48b5f) (w 0xef4295489b87a6 0x10f4320489d8782 0x190633c83830852 0xe4233cc3f50851))) (q (q (w 0xe4621b813f077a 0x77a44fc2470a11 0x7b422248a183da 0x10cc21784f09147) (w 0x229622c8636885f 0x11a2453c45908a9 0x10a073c0e701c6 0x37606e80d90056)) (q (w 0x135a454c0c10939 0xf5a395c4df0e56 0x49c0b248ab8526 0x22be09e8152915b) (w 0x22c60498097000d 0x1472459c3c108a9 0x140a45ac40b0822 0x1432237c61108de)))) (q (q (q (w 0x19a308c3c3077a 0x81a45bc06b0262 0x6341f748b982ee 0x13dc0a185369177) (w 0x9ba45ec439086a 0x58a10bc217077e 0x3bc0fd48bf822a 0x23061ed82be81df)) (q (w 0x1a347c1230d1d 0x8d410948c38186 0x23160d687d2846b 0xd3a463c14502c1) (w 0x1f543f8434f8096 0x1e8602b87a08fab 0xd442edc1170bb5 0x926124839e8fe3))) (q (q (w 0x23261f882bd056d 0x1eba33bc0f30ced 0x5c433b482b9056 0x232e09e81d28cef) (w 0x2002466c10f08cd 0xfcc20c48cf86f2 0x234622d84548833 0x7f2469c12d0d15)) (q (w 0x4cc1b448d588be 0x23661dc851691af 0xeb41c187470859 0xe043fe48db8392) (w 0x237e1f985f291bb 0x20b2470c3f5088d 0x19e2471c1371002 0x98410948e586fa))))) (q (q (q (q (w 0x7da473c3d50ba6 0xfec145415182a2 0x20e041819291d3 0x111a475c3a70fd5) (w 0xe9c1ea48ed87f2 0xd441fc823491df 0x239e16088e6846b 0x82e105846505d9)) (q (w 0x7ea176c299071d 0xcc40f438f88c2 0x119609087c3034a 0x238a40fc27902c5) (w 0xcc41048e382ea 0x1472478c1131043 0x24400348f387fe 0x23de21c87ac91eb))) (q (q (w 0x58a47cc1330cf1 0xa7c30348fb8226 0x8d61d582348c0f 0xf5a47ec10f115d) (w 0x1a2247fc377053e 0x5ac1c7490186ae 0x240e1b983cc871f 0xf4a303c6070e0d)) (q (w 0xe141094707826e 0x15ac2e5852a920b 0x172e0d881f88ad7 0x14f2483c1b1093d) (w 0x36a484c4030812 0x5a42f6465b8cb6 0x243608f88209217 0x22aa39dc1410e75)))) (q (q (q (w 0xef440a48ab86f2 0x243e1c184e0902b 0x223a488c38307ad 0x223e2e084c3005a) (w 0x102429786cb000d 0x1542ff4913881a 0x245e30781fa922b 0x138a48cc74109c1)) (q (w 0x14ca271c4110812 0xb42e2491b8e82 0x1b54261491d8b8e 0x1b561e083b7097e) (w 0x206248fc7ed08e1 0x15c0b2481982e6 0x148442b85249243 0xf7c1e083b707e6))) (q (q (w 0x149c20482af08aa 0xda2491c187031a 0xec4287492587ca 0xa0c23f49278776) (w 0x6a2144c28908ee 0xf042854929825a 0xdf41b6492b8786 0x35406681e0925b)) (q (w 0x104420684dc81ab 0x6be0d7862e89bb 0x10a4160823d0619 0xdf42a2462f8856) (w 0x6041eb492f8706 0x1382498c2930706 0x1222499c4d70fc6 0x1232244c5e50f16))))))) (q (q (q (q (q (q (w 0x121a2f2c5e50c26 0x184422a4613811e 0x23ea49ac4b10f17 0x1a040b148fb82e6) (w 0x23840ca49378226 0x24e60f780c3019a 0x24ee03f875d0329 0x52c06d83ab0085)) (q (w 0x11240ca8005010a 0xe1c0ac404391c2 0x18ec26041598392 0x10c0ac8704927b) (w 0x5660f780f103c6 0x654357807b0175 0x72430c859b07f6 0x24e40ac493f8042))) (q (q (w 0x56449f810a82b3 0xd843e8415985c6 0x1d8426283f50cf2 0xa34115827f042a) (w 0x2cc000804d0e8e 0x42c01c83090602 0x1fc49c893b018e 0x1b22059c1dd03b2)) (q (w 0x1f3440241d987ea 0xeac124422b91c2 0x10a146c7470493 0x3c40f781e30cc6) (w 0x195c24e466381be 0x37c05986630ec3 0x104425940b382b2 0x10b2059c4bd0166)))) (q (q (q (w 0xeac3a381c9110a 0x112422383fb0296 0x7bc06a81df0b42 0x840e480ba82b3) (w 0x31c03c866380e6 0x1f3617181e10b42 0x1f4621884350a69 0x15141ce888588aa)) (q (w 0x18643bc843d06aa 0xe6a49dc1db1262 0x22c05d47638ec6 0x400280a71283) (w 0xd541c387630296 0x1de421683fb087a 0x79401081c90c32 0xcc43e6875d1276))) (q (q (w 0x1d7427147cd85c6 0x12f23e6c2e30f9a 0x56408587cd0ec2 0xf7a059c0df0166) (w 0x11520acc2af0862 0x1cf400343df913a 0x24bc22a87618fa2 0x6340f785d10cd2)) (q (w 0x13123e6c1c1085a 0xb8c3e6415982b2 0x149c2188922913b 0x227644e80b29247) (w 0x103420487530a5d 0x2cc0c682e3113a 0x1a5c2af83d6913b 0x46409681270ec2))))) (q (q (q (q (w 0x1f3405681a90e42 0x7bc0e085d101be 0x6344914721831a 0x14bc39e89008ec3) (w 0x174420684091226 0x1d823e6c18d0382 0x22740e084b10e42 0x1c8605981ef0f9a)) (q (w 0x56621583f302b1 0x69c0d280ad0b39 0x2cc0e08721034f 0x102434e81588e43) (w 0x12f424e84c5063e 0x70406f8187031a 0x7040d387210166 0xeb422440b38166))) (q (q (w 0x140a0acc7050426 0x69e230845d1262 0x13f422f89310a49 0x2cc2c2810b034e) (w 0x69e1e085fc8167 0x2ce19880b30975 0x11b22fec2730bc5 0x12cc390c4c71216)) (q (w 0x37c07884b70ec3 0x1f3625880b30b6e 0x131c24e82e50cad 0x16dc06f87cd113b) (w 0xe9c29b47cd8166 0xedc1de89018a76 0x14f629e843108aa 0x244e23f83a708f9)))) (q (q (q (w 0xef426183a70981 0x10c422a8923876e 0x7bc497c7eb098a 0x2112498c9090962) (w 0x24c444e4845842a 0x16dc06f87cd031a 0xb9435847cd8166 0x120435885389263)) (q (w 0x250e0d885629277 0xb9449186371275 0xe5446489090a7a 0x1124061814b074e) (w 0x7bc0f081df0b42 0x12c406f80f101aa 0xa4c0c088ee8a7b 0xedc1de84c30982))) (q (q (w 0x14f406f889c9277 0x2cc2db83310f9a 0x14f621a85228167 0x12ea059c0b30979) (w 0x782059c0b30662 0x6041e940438086 0x1c9c26147cd8706 0x5ac33d472785c6)) (q (w 0xb243ca84c28cf7 0x251e0598332928b 0xeac3a34949859a 0xc041be86c906a6) (w 0xfd40e486190cf2 0xedc1d3850e9297 0xcea4a6c3c30c22 0x10d4286494f8512)))))) (q (q (q (q (q (w 0x1f3646d87cc92a3 0x254e289890b08ed 0x25561e183b70a1d 0x255e24181b108e1) (w 0x13124acc38507ad 0x102437146ef8dde 0x83c2e9894092b7 0x60446749419136)) (q (w 0x18441e089550a16 0x1b14260495d8786 0x135c36f851092bf 0x258623781548dbf) (w 0x31a4b1c2cb0d5d 0x8a417049658062 0x135c4a984f892cf 0x18443a5895492a7))) (q (q (w 0x25ae1fa842692d3 0x69c205850b0a22 0xe9c402496d88aa 0x10c44a8851112df) (w 0x20cc4a7496d92da 0x25a44b682890a1e 0x135c27c847702d2 0x7bc25887df01be)) (q (w 0x11ec4b584809067 0x201223dc40f0816 0x10c421a84811226 0xf0c3f6847b08aa) (w 0x247c258894f078a 0x25a63f6847488f7 0x10e0f7804303c5 0x1aec09e83a712c1)))) (q (q (q (w 0x1124021893903be 0x20cc1e1847b0636 0xbec08587df03de 0x12c405980df128e) (w 0x15e420c84448087 0x10d4140847d1226 0x10141e284550676 0x247c3f684830362)) (q (w 0x253c4b483c303de 0x106625889530962 0x19ec12385ed1201 0xf0c142816904da) (w 0x18ec489447b874a 0x6c420285630fdb 0x11241e1847b0906 0x19ec424447b8636))) (q (q (w 0xa141d283c30e56 0xc6c224847b08e2 0xa14188845488e3 0xf0c23884750b52) (w 0x1f7c0f789530832 0x10c25880df0216 0x1d2c28040438166 0xa14024826d048e)) (q (w 0x13e423a850305f6 0x16dc230845d09f6 0x25240598043089a 0x25bc29140438962) (w 0xc4621884350a4e 0x102c290896b0a4d 0xc461888455034e 0x14943f083710eed))))) (q (q (q (q (w 0x142402483c30622 0x1c52024c47902d2 0x112438283810e92 0x12422f852511b6) (w 0x13f425880b305f6 0x145408581ef09b6 0x14a2024c9490086 0x11e402485b71216)) (q (w 0x37c02184fd09b6 0x10c436f40438962 0x7242cd40498a22 0xbec4ae80490623) (w 0x31c04986628093 0xbec49f85a103c2 0x113620586e28833 0x1412238c4e10a72))) (q (q (w 0x11c43ca84d5089a 0x1d740e4857b0706 0x1241e1841903ce 0x3c406f833305f6) (w 0x11743e685028093 0x12625e804908c2 0x142c22487310fd5 0x106630883c1129a)) (q (w 0xcac0c0829911dd 0xe9c2248445058e 0x106422a8951089b 0x135c289840501e2) (w 0x6c42b1850f0bbe 0x37c26b84f90a26 0x113426044718b6e 0x158c2618455086a)))) (q (q (q (w 0x12cc26385930362 0x16dc25b84b10786 0x12cc2e584c6889b 0x11340f384b708eb) (w 0x124238844d8b6e 0x37c258804301e2 0x26449440438166 0x11c60e080498af6)) (q (w 0x70405980490665 0x4f43eb40498086 0x21aa23cc8730c3a 0x18dc0d68511031a) (w 0x11dc0b4841903fa 0x82a20cc4b10a26 0xcf41178251063a 0xa14137826d0676))) (q (q (w 0x82e1e185290906 0x1fac14284150fd9 0x21ac0c6833b0672 0x8be1e181fd035a) (w 0x1202128c09908f1 0xf1411781690c6e 0x10641e18251129e 0x8a2117c4b10fbe)) (q (w 0xb8410780170236 0x6a423185fb07fa 0x111c0de809910d6 0x1f7c128822f0636) (w 0x12c40f784190786 0x7bc20c820b097a 0x16dc02180df0152 0x251c3ef810b0092))))))))) (q (q (q (q (q (q (q (q (w 0x82e4a484b10166 0x1c8c0c686370a09 0x2cc10584c90a0e 0x251c04c80490b6e) (w 0x634391420b8086 0x257431b8511045f 0x94604c84b10a26 0x6a2117c099045d)) (q (w 0x9b60de81810b92 0x131c11788a50989 0x2cc12883c3097a 0x251c02485b70962) (w 0x130a021c20b0086 0x2ce1db80498592 0x12d4208843908aa 0x12c408585850966))) (q (q (w 0x1152105c0430976 0x7a418f84610daa 0x127425a84110872 0x82c07884bd0966) (w 0x10c25d84b101be 0x8be0b580488417 0x12c406f85b70ec1 0x7a42e542518416)) (q (w 0x127426384b3096a 0x82c12880f10b6e 0x82e25b804301be 0xdd442b88e90af1) (w 0xef427984ef09e2 0x24a2128c3b70782 0x13d42cd8679015a 0x70412884550862)))) (q (q (q (w 0xc041b186c884a3 0xfd42cd8679015a 0x103420484ef09ea 0xccc0e084bb04a2) (w 0x94602184b10416 0x9be2cd82e30d61 0x12413786f90989 0x1312137c0df08da)) (q (w 0x115417184090b36 0x9bc078849d0e02 0x12fa137c4390166 0x704137431d912e) (w 0x12c425d820b04a2 0x4cc2bc4251897a 0x46c15f426f91de 0xf162de845486c7))) (q (q (w 0x11240f3866506c5 0x130401683390636 0xf041de8923097e 0x11541fec4c705ca) (w 0x37c25a85910872 0x82c02184bb0962 0xf0c2a8420b84a2 0x82e10584bc84a3)) (q (w 0x12f220ac12707a5 0x82e25b820b08c2 0x6a220cc7b90351 0x55c0fe810f035a) (w 0x127c20284ae82af 0x109c2b184c288c7 0x13142cd83f5035a 0x69c22a84bf0816))))) (q (q (q (q (w 0x11de0b483c308c2 0xbec23b84710965 0x12c419884b90872 0x11840ab4477896a) (w 0x12cc04c81690786 0x5a423b84c70bda 0x118406f846d0fbe 0x12c419884b9097a)) (q (w 0x1220abc20b0086 0x12e424e831f0e82 0x153c43544778662 0x11d423cc1f9035a) (w 0x127445481e908ee 0x118421c815701e2 0x10c06f84bd096a 0x1a021c4b70416))) (q (q (w 0x55e0c688750b42 0x82e2cd83010455 0x25402881250fdd 0x314461422b8036) (w 0x11d6000886c818b 0x11de2a283510ba9 0x10b42cd812d057d 0x120609581a888f7)) (q (w 0x187224fc75d0a71 0x1d52264c87311fa 0xf0c3d644f1837a 0x144622d89428a0b) (w 0x1a28ac1811155 0x1e52293c5a10d5a 0xa64178454f88be 0x15e617d87788ac7)))) (q (q (q (w 0x264278856304d9 0x4dc094836884db 0x47608e87c689e3 0x158e26d86cf0a51) (w 0x20122c2c64b0a41 0x1b8c26245c99296 0x104405985c90bab 0xef431d45c98976)) (q (w 0x18222fdc4110bdb 0x22bc0ef46098362 0x12fc1e081110c12 0x130425d8411005a) (w 0x130c30384be8c13 0x181e1db83c11246 0x17ec30484c50c6e 0x20d407487c9093a))) (q (q (w 0x12ec2e484c70362 0x184444245c988c2 0x12cc2e484b08bf7 0xeac3a386188b93) (w 0x12d2304c3f5100a 0x63426245c98b92 0x12ec20485270cc7 0x147a332c1c10ba2)) (q (w 0x1bba28fc90911e6 0x63435d467b831a 0x1ab440a84c48d5b 0x1b5625d84610982) (w 0x63426280b30dc5 0x19940e085d10a4e 0x1c8c04a88f48a4f 0x1996439818d028e)))))) (q (q (q (q (q (w 0x1b542938591125e 0x172425a84b108c2 0x130421a85048a4f 0x12fa2e4c3310972) (w 0x15e620785930af2 0x1a422e4c4b30b92 0x1752348c40f0816 0xcc425c83c30c12)) (q (w 0x141236ac4b30d22 0x175c23346df8d22 0xb425f811102a6 0x131c36f8431098a) (w 0x118425985c90daa 0xcc425c83c3096a 0xffc26484c482a7 0x70424080bc88cf))) (q (q (w 0x1412240c09905f6 0x10d424084c708ce 0x12e41e184b50982 0x1152233c0990662) (w 0x10c424084c70d26 0x54c2338665098a 0xcc425a84b90786 0x10c25884610a4e)) (q (w 0x11842f684c082a7 0x119e25984bb0822 0x208a240c1c9109d 0x119c47783a7053e) (w 0x5ac0b384c308da 0x119e258815302d2 0x208a264c4350a65 0x200447783a70476)))) (q (q (q (w 0x1aec1de867a8477 0x199447545058982 0x130c11785910a0a 0x1184233816b096a) (w 0x24f2233c1530962 0x8bc2c9823b0786 0x5ac261816708c2 0x11b413683310972)) (q (w 0x5ac0b484670986 0x54e02184b102a6 0x12ba077c46101dd 0x6c4289423b920e) (w 0x21c05f446789ae 0x145c20784d8895f 0xc4426344dd89ba 0x10c417182e5098a))) (q (q (w 0xc7c1db84550d66 0x12ec24e84c301d2 0x20ec24e431188c2 0x1d74256450588c2) (w 0x118424f879501d2 0x7bc188449f8862 0x118411d81f68623 0x1d0211dc4611076)) (q (w 0x3a42e544ad863e 0x1184259849d098e 0x7bc0f3823a8a4f 0x8ee25883110592) (w 0x2182188c4350981 0xf54037806d0052 0x79c0f785268b93 0x12d4258823b045e))))) (q (q (q (q (w 0xdf4214422f82a6 0x22d411dc3f50392 0x136411d84e28a4f 0x8bc26e856f0a4e) (w 0xb2424f8454845f 0x12e41e1846105f6 0x5a4077423b8662 0x3a411d844d08da)) (q (w 0x12e40f381ef093a 0x12cc2bc84b10662 0x3be0a9822f096a 0x127407484611289) (w 0x842af85c8845f 0x5ac0b484c308da 0x131c172850502ce 0x12ec24e80e9045e))) (q (q (w 0x12c40f781e708c2 0x8be25a81530086 0x6a4095869d0179 0x1274074831f037a) (w 0x8bc04c84b503de 0x3bc0a9804308c2 0x145c204852e81df 0x239426241538b9e)) (q (w 0x20a42068409097e 0x12fa117c4bb0b22 0x131211dc4c70802 0x115426084330c12) (w 0x10ce23080b30db2 0x118430388410e41 0x17ba226c8f70966 0x6c4226849d01d2)))) (q (q (q (w 0x11842598433098e 0x1292219c0ef0962 0xabc1f0444d81d2 0x181c24e43e18312) (w 0x2cc1fe80e90f92 0x12ec25888f708c2 0x10ce21980ef039a 0x6c40c481510331)) (q (w 0xff449d87c882a3 0xb426281510966 0x12e425f84c1098e 0xf0c1e083bd0166) (w 0x23dc0f381cd08c2 0x12c407784bb0866 0xfac04183ec82a3 0xcc412884b88107))) (q (q (w 0x3bc258846102a2 0x20a0ccc22f02a3 0x4fc12383f50f76 0x1a4420584c1098a) (w 0x114c0e684b30b26 0x94619884b9089e 0x5a4261826d08d9 0x1f740d4426d82d6)) (q (w 0x9b40de813f0132 0x131c34984c108a6 0x664128847104a2 0x10c25880ef02a2) (w 0x3be1c186788087 0xe940ef83e50889 0xd5c1c9838d027a 0xe9c3814151869a))))))) (q (q (q (q (q (q (w 0x10e02184bc8333 0x94610983ab0ec5 0x12da12bc67504ad 0xf9421440438086) (w 0xe3618f84a284db 0xe4e1b382e31089 0x13141fec40b0965 0x13d421b85348867)) (q (w 0x1e0c261442f885e 0x7c40e1864288e3 0x12c421985fa893f 0x14160e1882e8947) (w 0x11c622e84710b65 0x1f6a251c0430946 0x128c25e45278386 0x15e61fa80828947))) (q (q (w 0x14c425886110789 0x172625183530af2 0x172e295880708f9 0x10dc277880708e5) (w 0x16cc2e445cb8b96 0x15e625183530af2 0x24d22e4c1c711c9 0x128c02185c90b26)) (q (w 0x4cc3ba45798af2 0x13dc21b85368b93 0x173c0e3859a8b9f 0x15e22e7c2e305ca) (w 0x11c602184710b7a 0x14aa2bcc4350a6d 0xf341b985d7886a 0x184422a84c90af2)))) (q (q (q (w 0x14c40b382890962 0x3f4293882f11f2 0x10c25184710da2 0x20241f285c886e7) (w 0x7b441783730d76 0x10c25184710a4e 0x5b60b684c286e7 0xdce02181c306e5)) (q (w 0x16d40e387850415 0x11c40f683730a4e 0x71e25e84a30086 0x16f43c585710b1d) (w 0x19e43ef85b50982 0x49c0d482bf0132 0x59c376865f0266 0x11521b9c1b90412))) (q (q (w 0x1c9443543cd8a3e 0x16cc1e644718132 0x226c10785d308e2 0x184415f812d0256) (w 0x12c41b980fd0f06 0x71c02181b90cde 0xde4055813a879b 0x2502055c11b0cce)) (q (w 0x6a40c7812d0256 0x1dfa251c09910d6 0x18441e684a30b66 0x2ac33780fd0f06) (w 0x10c0dc84b106e6 0x172c27543cd838e 0x10bc21b84a309d2 0x130430880ab079a))))) (q (q (q (q (w 0x19bc258837301fa 0x5fc02181c70372 0x1e3423d43cd8086 0x164422a44a381be) (w 0x13ac2e7833c8ae3 0x18442b8842f086e 0xa2425180df0982 0x12c41b980fd079a)) (q (w 0x10be0e380430372 0x11c403a871d032d 0xd4c19e82e30176 0x21ac0d4811b0256) (w 0xf34144842f0132 0x19bc1b980df01fa 0x10c25881c70372 0xdce22e84c2832f))) (q (q (w 0x134a0cbc3cd032e 0x1edc23643cd81fa 0x106404c8332885f 0x8140b380fd0fbe) (w 0x12c430881ed105e 0x65c02181c70372 0x154425a40fd897a 0x14c40e3c5b3032f)) (q (w 0x5fc3c1880106f2 0x11c634884b28833 0x1066021841901f9 0x1152251c4390969) (w 0xdcc25180fd08e2 0xf0c25c44198832 0x106625e84b10832 0x135c2898405114d)))) (q (q (q (w 0x1064293804288e3 0x10640f6804289a7 0x130c256849c89af 0x37c33584bd0972) (w 0x24c425d44ad840a 0x149e26184c708da 0x134c0e184d70959 0x131a20cc0430832)) (q (w 0x128c256c4bf0c96 0x15ec40085b512aa 0x6a43338127025a 0x6e407e83330132) (w 0x3f602184190962 0x6e404c888d0351 0x10c20c80fd0666 0x1066198883681fb))) (q (q (w 0x134e33c84e308a9 0xdf426bc4dd08a9 0x128c0e1833109a6 0x12ec021878306e6) (w 0x1272269c0fd0662 0x29c05d457b863e 0x17cc000800501ae 0xd541cf83f90292)) (q (w 0xec09c82730516 0xc2c467880111de 0x1062053c331074e 0x80c05385bd0b66) (w 0x3f402181c302fe 0x128c20c40d789a6 0x3f426980d70b6a 0xdcc27185d481af)))))) (q (q (q (q (q (w 0x22d422e86e28617 0xc2c26c851b0a3a 0x7b433783310416 0xc2e19885268417) (w 0x20bc0bf820b085e 0x210c0e1866f01ae 0x12c206bc0fd0086 0x29c10140b38166)) (q (w 0x130c0e1817f105e 0x12c41de83b70982 0x10c07e80d70166 0x7b40ab40a7897a) (w 0x2ce25188310ba2 0xf3421787831139 0x31a06bc1b90cde 0x22ca0abc1e10b42))) (q (q (w 0x35c27585170872 0x82405585690b66 0x5fc3c184b1105e 0x29c0dc80fd0662) (w 0x2cc22a40ab8086 0x2ce0dc8331045e 0x2cc06bc3b70985 0x3f40558043014e)) (q (w 0x12f425880ab06e6 0x29e31784468087 0x2ae24c80ed0a05 0x2ce218843909e9) (w 0x14ea076c0ed090d 0x1a1a07ec4e1080a 0xfd43ad41b9884a 0x16b427f84030a0e)))) (q (q (q (w 0x5f4103420b881a 0x18a4236422f81ee 0x190410284c301ee 0x121c25d82e70376) (w 0xc2a1b9c33103e2 0xdcc0f8822f0c02 0x8be19a814f0086 0x7c411780df0c35)) (q (w 0xdf433c82be845f 0x220c102430b8236 0x15ec31843738406 0x53c02184bb090e) (w 0xf3619a822f0662 0x106624380e30939 0x53c021822f079a 0xe9c3b5422f866a))) (q (q (w 0x80c0c18106879b 0x6dc1024425840a 0x12da26cc0df09a7 0xbac289422f845e) (w 0x10c1b944e3891e 0xf0c3b5850a86e7 0x13ae4aa894d0782 0x195a27ac4350f69)) (q (w 0x6ec28bc4c705d6 0xcd41b9451d890e 0x127428b848686e7 0x145e19a814f0086) (w 0x145c320872708f5 0x127428e837303da 0xcd40a780430972 0xcd40a780430832))))) (q (q (q (q (w 0x145e17584f686e7 0xa1424182eb08d1 0x11a619c833b09c6 0x10b422485f90a91) (w 0xcf419d82e30636 0x59c0bf81330512 0x6dc102820301ee 0x7c419a814f0086)) (q (w 0x7c426c84eb06e6 0x8be11784b706e6 0x39c24280eb08d5 0xdce03a808881cf) (w 0x204a242c5170915 0x152226cc17d01ee 0xce419d84e30506 0x3ac24344eb866a))) (q (q (w 0x6dc2c040eb88da 0x123c07184a48a2f 0x126407184aa8a3b 0x149e3a0850281c7) (w 0xc322a4c0f70e1d 0x19e42cd82c3070e 0x1606006861c8af7 0x163e27b87ff09dd)) (q (w 0x235a2cdc0150c4d 0x7d411745ad8236 0x163e2c7848a8b93 0x6e2237c14f08dd) (w 0x1ec43341b986fa 0x82e166820a8b97 0x2372166c4050bb1 0x6fc23d45cf841e)))) (q (q (q (w 0xc2e0df830a88f7 0x106a1f0c43107c1 0xe2c0a8441b88b2 0xf8620883e082a3) (w 0x11aa155c20f0555 0x5f4110446b863e 0x174644884be8443 0x1312239c43908e5)) (q (w 0x176625d84098812 0x11522f6c8550411 0x44c2d140b38166 0x17e60c580068bdf) (w 0x14fc29683bf0a1d 0x13022fdc4550a7f 0xee42974607904a 0x236428c452f8a6a))) (q (q (w 0x10be21784bc8a33 0x148229ac2e5082d 0x6dc1b145598ab2 0x6dc0b8846486c7) (w 0x189e1dd850a8c13 0x130c2638417097d 0x131c43b84be882f 0x10e427746298986)) (q (w 0x18a60b6862889df 0x10de27684370a45 0x134a318c0c109e9 0x12c46344d383da) (w 0x190e0da87d28c83 0x107232bc0ed096d 0xa0c379441d836a 0x62c2aa874e8cbf)))))))) (q (q (q (q (q (q (q (w 0x44c0ae873e8aab 0x6340a081e50062 0x122c0da858e82bb 0x199621a85008b1f) (w 0x2d2333c5f903c1 0xfba078c08501e2 0xf1c0fe42b18562 0x12721e3c455067a)) (q (w 0x199a335c4b701d2 0x2440d1466783de 0x19be0ba885e8347 0x2ea33dc17510c9) (w 0x14aa11bc233046e 0x1894121452b8c4e 0xefc2864625870a 0x13021dfc52b0772))) (q (q (w 0x372295c4bf0772 0x1fc42840dd821a 0x130427a84b8821b 0x130c32184868c4f) (w 0x1a4609781628c87 0x1a4e10683ab0d4d 0x1d4234ec60f0de1 0xfe415846a7870e)) (q (w 0x1ace15a83f08563 0x184c25d46d1831e 0x73e0f381ce8c27 0x17fa36ac48903f9) (w 0x101426f46d98282 0x17962f284d489bf 0x1b7e49383b50a65 0x13d626088a909e9)))) (q (q (q (w 0x1b12376c95f0971 0x10042854405880a 0x103c36246ef8a26 0x1be623484bc8de7) (w 0x14da075c0eb0979 0x63c00344df89be 0x96c35a418f809e 0x1ad612d87b28a6f)) (q (w 0x1c06001807b12cd 0x143649386df0a19 0x18c425546df88aa 0x172425946318a66) (w 0x12fc25e816d034e 0x7142dd8812834f 0x1c8e200852c8e43 0x1152189c3130981))) (q (q (w 0x70c1e847258b12 0x1c9e0e683c487a3 0x118a18ac8a90629 0x118e2d585a901d2) (w 0x148c253889f0d3d 0x3f43a085aa894f 0x1a7e33584bc8b53 0x1c9a395c5b70e4d)) (q (w 0x123a3aac5b7123a 0x16240f486c708f2 0x16dc27c8513094a 0x2642d74479865a) (w 0x11e23adc043094b 0xc6c3aa84bd09ea 0x22a419681cd0b7a 0x13d6196875a88f3))))) (q (q (q (q (w 0x1cae48e832d0e55 0x162419c84f509c5 0x1d56196831b0a12 0x170c1a687bd0961) (w 0x91c10d83770e1a 0x114c26085930e0a 0x1d5425e831b10e2 0x14ea2e1c32d0b6e)) (q (w 0x170c11d47238e46 0x7342de84790e56 0xcb42db86ec88f3 0x1cae0bd87148b87) (w 0x164a3aac32d0979 0x170c3aa865709ea 0xe9c38a447988f2 0x98438e832a8b87))) (q (q (w 0x1d9238ac73106a2 0xa0c261475b841a 0x19cc30a47618972 0x17ec339c31b074e) (w 0x16dc19a87150872 0x1d042964763866a 0x1d0429d47658802 0x1d8c37786730eca)) (q (w 0xcd42db831b0e2a 0xc9c38f82128ce7 0x11e43aa86730652 0x24ac0ba84b08e3f) (w 0xcd42db85c30aa2 0x10e419a85b70bf6 0xca419382130476 0x1c7c23c87550ce6)))) (q (q (q (w 0x19ce1d3872a8bf7 0x13d438fc43b0105 0x12b2395c73106a2 0x19cc39587638a7e) (w 0x1d5432b84a30086 0x1a7c19483270426 0x17ec19685b71082 0x140a23cc1cd08f2)) (q (w 0x11e22fdc45d08c2 0x16f418a46738eba 0x115c2614315839a 0x150c25f472b898e) (w 0x16d44aa85508a87 0xb841b2868a8ecb 0x18b4158819300f6 0xcb40bc85370656))) (q (q (w 0x1c9e2c987268eeb 0x1dd425886110b66 0xfc23bac1cd065a 0x1dd41a987c10e02) (w 0x1dd6196875b039a 0x10bc02185b30df1 0xcac29b818302f2 0x19cc18d87750576)) (q (w 0x1c040c9442f865a 0x1ad419582bb0562 0x1d6c0e6842f0e2a 0x1434393442f865a) (w 0x16d42a847018b6a 0x1c5429f87278a62 0x10bc3bac32d0e02 0x3dc07986f8885f)))))) (q (q (q (q (q (w 0xc6c0bc820701be 0x19cc21781f1065a 0x1dde21d83ee81e7 0x4c04f807b0ed6) (w 0xddc10d82e106da 0xb821bbc32d0086 0xfc421d807b0e26 0xddc1a983eb0f82)) (q (w 0xc4c25c47138e0a 0xc6c0798713055a 0x7342de842f0ce6 0x3aa079c32d0b66) (w 0x13ac189c0df1172 0x3cc38047138b6a 0x5fc2e140f3865a 0x142438485248ed7))) (q (q (w 0x1c262da831b0e26 0xc6c38487130b55 0x1c143b5832d0cee 0xd4438f470983e2) (w 0x12c43b285310e62 0x1dac19681cd0e12 0x10bc07987098e0a 0x18241a940f38ce6)) (q (w 0x5e429b832b0c5a 0x16cc2e4442f865a 0x10bc2588537897a 0x22a40e8442f865a) (w 0x1c7e0c381d18872 0xcac41182b103ce 0x10bc35a83a70c2a 0x13aa217c32d0eb6)))) (q (q (q (w 0xcb42da84bd0832 0x12f23b2c4a50636 0x1d943bfc4b1045e 0x10bc19685b503ea) (w 0x1802217c67301e6 0x19cc21780f303e2 0x1d963b587048c03 0x1bf418d87130979)) (q (w 0x10bc0f8832d01e6 0x7d43bf86010ce6 0x18042da80f30ce6 0x18243b140f3865a) (w 0x3ca217c4390b6a 0xbcc2c340f38eba 0x113622684f885e7 0x180627c8759091d))) (q (q (w 0x1b9c28180e90955 0x1562255c339089a 0x1a0c07e455987b2 0xbcc25346098b12) (w 0x12f2179c0f30636 0xa3a179c2f3064a 0x1c542c246738d6a 0xed42da85290872)) (q (w 0xcb428486730a4a 0x1c122c2c0f305e6 0x16d429285850ab2 0xbcc19685290ce6) (w 0x239a179c43901e6 0xc3c23c804302f2 0xb04195825b0eb6 0x1566179833501e6))))) (q (q (q (q (w 0x156402184a50e01 0x3cc160875b061e 0x3aa2acc2f3066a 0xc6c19c80df0e1e) (w 0x16cc19a81f105c6 0x1564179833501e6 0x156419482f108f2 0x182422a458581e6)) (q (w 0xcd42da850d0872 0x8bc38984b08c13 0xbc42c285b50c12 0xc6c2ac832903e2) (w 0x11e40fa80f305c6 0x1dd22acc2f3066a 0xc3c35a8043094a 0x3cc160875b0656))) (q (q (w 0x12c2252c2f3066a 0x16d4384822f085e 0x15642528329051e 0x7d407982f3066a) (w 0xbd425342f388f2 0xfac1568314885f 0xfd418d86a906a6 0xb04195826104b6)) (q (w 0xc5607982f305ea 0xcdc22682830155 0xb8c18a85fb0672 0x3cc179842f05f6) (w 0x147419c40ab8636 0xcdc14180e2862b 0x143a071c3150672 0x1e0c071845d0c62)))) (q (q (q (w 0xb8c18d842f0156 0x1c1407982f305f6 0x2ae07982f305ee 0x10e41cf88a91195) (w 0x1f3c130825503ce 0xfd417a82c10656 0x1c1405580f305e6 0x2ae07982f305ee)) (q (w 0x12dc24380e10939 0x1f7c237815481c3 0x2ae05584b481c7 0x1b52079c73b0f01) (w 0x138c300415582ce 0x48c3cb42f38a12 0xc562b986c085ef 0xcde092809d0c39))) (q (q (w 0x21cc3af80371185 0x148437984da885f 0x12240fb444d8a46 0x3f63f180fc83ef) (w 0x22ec08d82dd0c39 0x11e608b892c88df 0x1296112812306dd 0x129e39d88c301e5)) (q (w 0x7e40b381e70fd1 0xaec16388ba89c7 0x14b408884e08577 0xb1e16386188a1f) (w 0x140228ec6330e09 0x9842f145598d8a 0x21ec2b9458584b6 0x1fa40a0811706f2))))))) (q (q (q (q (q (q (w 0x7f40fc816703ce 0x1614195862d0562 0x162445386110996 0x254427c851308ce) (w 0x2ac34f85b70a12 0x164c4af4467865a 0x119e233832d0b6e 0x11c2265c0330ae5)) (q (w 0x1434238c50912a2 0x18062db86c48b0b 0x1b1429987410a45 0x148a299c5b70636) (w 0x14cc36284a901d2 0x15e422a45338b6e 0x16dc29985588c13 0x14cc23185a88a67))) (q (q (w 0x119c196831b0b0a 0x12a4074850088c7 0x96c3ad86b881d3 0x118c1a9871d0656) (w 0x16dc2264467865a 0x12a4362891a8953 0x14ce29885b70a03 0x16dc36280e90951)) (q (w 0x119c23885330a62 0xc6c1968463077e 0x118e196871481d3 0x39624e80e508d9) (w 0x119e28887410a51 0x1902254c91909b5 0x169c155824f02f6 0x192299c3a70c2a)))) (q (q (q (w 0x4e4127802f006a 0x10c400839f0212 0xac4299818103ae 0x1854411832b0556) (w 0xbe3ad83a70d6a 0x50c0d884e303f9 0x119c2614035898e 0x16dc18d80350962)) (q (w 0xc6c25c802f0952 0x1a7c19680e90156 0xbc2934035865a 0x1a7c27e84f90636) (w 0xcb407480ab006a 0x14a42888524805f 0x12941bf887a806b 0x3a60f784a70246))) (q (q (w 0x5a447f863b08f9 0x12240fe861102ce 0x137c123815082d3 0x18443868169089e) (w 0x544275803482a3 0x13943c984da806b 0x12c402182f3006a 0xd62db81ef01d2)) (q (w 0x14244a888a70a25 0xa0419d844c82a3 0xc6c1c2817507ae 0x5442db850102d3) (w 0x1c1401a8531077e 0xc6c055802f064a 0x1304298860082a3 0xd40a8804305e6))))) (q (q (q (q (w 0x2ac38283250636 0x20642534035805e 0x3b425e415183de 0x21040a8804301db) (w 0xbc0558325006a 0x90c17c86d4806b 0x4cc09882a91082 0x8741d3816702e6)) (q (w 0x50c25385a70fd2 0x170a0a8c5b703de 0x13ac25e415582aa 0x10c076815503fb) (w 0xd439e824f02a2 0xc942db83290636 0xbc05581ef0e0a 0x10d424b402f896e))) (q (q (w 0x3b62da84ea806b 0x5460f686bf1141 0x16cc25c84690899 0x9ac12384c082ab) (w 0x58c258861108e2 0xdb41408063042a 0x8041bc81290e2e 0x186c0f68425020e)) (q (w 0x13aa031c32d03da 0x16d430d84bd01be 0xbc0f6831b00c6 0x7f2031c32d0156) (w 0x96c06f86b90b6a 0xd4c38e832b0c36 0xbc0f6831b00c6 0x18e196875b0156)))) (q (q (q (w 0x18c02181710a09 0x18e19680ab005e 0x12e42d9832d02d1 0x1c1419680e90626) (w 0x2ac01781ed00c6 0xddc0bf85d281d3 0x55438680d507d2 0x3a430d80df01ee)) (q (w 0x18c382832d0636 0x3a6055802f03da 0x186c06f80f70df1 0xcb418d80e90b6a) (w 0x2ac01781ed00c6 0xbc05580630cda 0xe9c411861480c7 0x50c0b887e881d3))) (q (q (w 0x172c4b3415583da 0x5441878475056a 0x5a60f682b103c2 0xc413082a300d1) (w 0xe4063802b073e 0xae3ad81ed0e52 0xe61f283951145 0xcac12a82610735)) (q (w 0x4d401540698e3a 0xe4083817d105e 0x7b40b481910c36 0x10c19680690eb6) (w 0x1d6c23180e902aa 0xcb4055802f03da 0x35430d402b80c6 0x4b400c406983da)))))) (q (q (q (q (q (w 0xfac16a82dd0486 0x17401c86a30876 0x33407b87290552 0x15cc30d821d003e) (w 0x1c14194832d00d2 0x5540f6873d0eca 0x2ac01780630056 0xae09788f8803f)) (q (w 0x253a017c2c1058d 0x19e201cc5fb01ce 0x12f2031c3831072 0x4bc09a806f0072) (w 0xd4c084837d0cf2 0x18c30c82d507d6 0xcac220825b04c6 0xfd418d802f0f9e))) (q (q (w 0xbec30c402f865a 0xbe00f83f5005e 0x75c30c82d50af9 0xcac2208255073e) (w 0x1a8419683f50f9e 0x7c1fa80ab005e 0x9841778618805f 0xfd4055802f1146)) (q (w 0x7c1fa851d003e 0x1d7c35e8872803f 0xbe368864d087e 0xde3af803710e5) (w 0x4840ae86db0c39 0x168421f846e8073 0x26c0634063831a 0xe403183150da6)))) (q (q (q (w 0xd4c0174039866e 0xbe00f80ab0072 0x21cc01b88030295 0x63401781ef085e) (w 0x18aa017c01f0156 0x9541cf81470db6 0x7c15d832b04c2 0x46430e4039865a)) (q (w 0xe40f7842f013a 0x7e00f802f0156 0xc0c2e783810e91 0xeb437a8212805f) (w 0xeb434c40398d32 0xbe01780390c2e 0xbe01786f70535 0x12ca01cc7190d29))) (q (q (w 0x85416940638c26 0x2ae0cd84b280d3 0x57a066c3470855 0xa542d240d5825a) (w 0x41e09783a281cf 0x42600080050141 0xd2a0b4c3fb084d 0x18fa0fec0ff0c8a)) (q (w 0x1a9c2c34201876e 0x47c2ae421d867e 0x96e02a800684ab 0x8bc27e42619242) (w 0xe0c3f283d6845f 0x87e157821e84c7 0x83410882950d71 0xa56482875684d7))))) (q (q (q (q (w 0x131a151c24710b5 0x117c261845b005e 0x1862155c583096e 0x1da215dc263068a) (w 0xe4425842c78706 0x123404784d485a7 0xbee24485e485e7 0x1a32189c29b0d51)) (q (w 0x1d2c1ab431586ea 0xca61c185b10d0e 0x10b20b4c1690625 0xaac22a42c7858e) (w 0xb1e1c182c68627 0xb1e16386f50515 0xcae1cd82530d45 0x157219bc1bf11e1))) (q (q (w 0xd9411882270022 0xdde081881686cb 0x1cc4190843b0d91 0xdfe1a8832d065e) (w 0x12e2125c24b073d 0x45c444439b865e 0x50c19783510f4e 0x10963ea82b28747)) (q (w 0x10b2213c6930c2d 0x109c21544358d36 0xaac2ec86ec884f 0x11360a98454887f) (w 0x1b2227c29307a9 0x1ba00dc04f0036 0x10a201fc03f0532 0xa660978127124a)))) (q (q (q (w 0xc32214c011044d 0xdf42d8445b8086 0x406080804288bf 0x50c08b88d70f5d) (w 0x119e091892088c7 0x58c1eb827706d5 0x9de0ba8379022e 0x9d6096827507ad)) (q (w 0x182c1f780a30ff1 0xf4c2e987188147 0x16c41f7812f0572 0x11a61fa83830cf2) (w 0x16e40b186390851 0xa8c26244298e22 0x7e2151c4b90982 0xe9c41e446f85f6))) (q (q (w 0x11f60f8861a88e3 0x2082252c3510f4d 0x12a60898171036e 0x137e3a9859b08f1) (w 0x138e15585c108a9 0x194a275c2ab0ae1 0xa3c3a542e985d2 0x140620384c489f3)) (q (w 0x1b403780290089 0x94e12982588053 0x50c0b081270ab9 0x1ebc1aa880c84b3) (w 0x50c0b980530096 0x1fc4b2451184b2 0xbfc18286fe80ff 0xc161cb827e85ff)))))))))) (q (q (q (q (w 0x5f42a5886300b1 0x57a02cc00d0c46 0x1640b8886f03ae 0x140422a40598342) (w 0x221c22d4397897e 0x15ac2ea450185b2 0x16b4155817502a6 0x157448685cd06ae)) (q (w 0x27442681a1031a 0xf7a28ec19f0bf2 0xaac0c284b10e6a 0x14ce2e484bc8a4f) (w 0x130c2a5c45d0979 0x14ce25885330ab3 0x54c29385718f06 0x60415586968a4f))) (q (q (w 0x4ec418852702fa 0x8f41b68153047a 0x2404e81a1031a 0x17e40cf851d002a) (w 0x2202293c19f1102 0x67c10685270c2e 0xaac0a988848a4f 0x16160a983128b07)) (q (w 0x7b441781330869 0xd5c3448584886b 0xe7449683548b37 0x84c1d5844903ae) (w 0x25542cd842707f6 0x161c01784350962 0x67c00a809d0342 0x17e40c68831065e)))) (w 0x2cdc5270a3a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(13,62870636662092568835793031),(15,133605495595214),(17,181855382048789458900420213348846143520070603411497105),(20,62871669684264296399380616),(21,16712097969),(22,16309379303),(23,16712081633),(25,96768768655499),(26,128653062004760),(27,1094478076094898315),(28,9187573055922724569288),(29,1062978719843827886),(31,72845344589573134576918664),(33,15033811097),(36,2039920),(44,75262753556496865658331279),(46,113261375783055),(47,117659959230615),(49,117659959230487),(52,896281202939060246),(59,15839232093),(63,98416760938639),(65,1099011914909302966),(81,73753441077988638246527154),(82,4169256924873861890073),(83,75264635291042613279785112),(85,819720007125975062),(89,1089973372995944558),(98,102814874558598),(102,1121530462734844065),(103,14832328853),(106,128104917229738),(107,16107036719),(110,4543804506497560939118584090755216),(112,105563586494497),(113,72543150100206419492331562),(114,85771571175457),(115,1121528813870391501),(116,132506923368636),(117,123155504037921),(118,614090803299794664214959456288),(119,136905507086520),(120,55616380669045303061651592),(121,73449180359629785277874310),(126,614090801749876318618602037280),(128,106114550341785),(131,1089973376687415471),(132,117657945956491),(134,133605830647955),(142,127008761372807),(168,869297544366358674),(169,133056343752823),(170,129205569806511),(171,846779546229506194),(172,1085484071852146845),(174,1094477526070583435),(180,9187564045975429062872),(182,131951059410991),(199,73448995856160250357997706),(203,102263172284526),(204,132506923581646),(209,6789226075724599992467),(211,594280740356620992052514381838),(215,4538191809097368862745),(220,136904701657303),(227,1117015865373409390),(231,851247403742150698),(232,85765933981746),(236,1121529913046384852),(251,74960116115567355575631920),(254,8302025739450220486801),(256,549504033309073455),(261,864791741755744320),(267,463918595744325646),(268,1117015867252736089),(270,136904298963127),(271,517967289300508701),(272,106115154313361),(277,8523328107792261324935),(279,8265006136764238659631),(282,9039999101135031689382),(283,7416487435122425118868),(284,136903225057464),(285,16644882551),(292,129206509478058),(293,1062978718434410635),(294,106115154436256),(296,1058470171474780360),(297,7564079388915934544008),(298,8670811988390866698375),(299,73450914529229594131062918),(300,129205167054990),(301,932341339932188806),(303,53198639723788536736989320),(304,7637740269920173834383),(305,136905574195408),(309,16175079629),(310,9187573050975391776947),(311,16175161552),(312,1080981022584717456),(314,1085481323005870247),(315,1085494518957596847),(324,1080977169931051089),(325,132505379938511),(326,9187537013930693312665),(327,132506923507916),(328,116562259992721),(330,1085496717913784524),(331,123709286916241),(332,9187573050975660171441),(333,132506252378321),(337,8929278087246113333274),(339,106115490054319),(340,1080987069898670224),(341,1572993),(344,133605092925618),(345,1040455770481934478),(349,136905574195425),(350,133605831123122),(351,1089973376754573478),(353,133605831155925),(354,55616491363022193669849224),(355,136905372664015),(356,2040049),(358,544983387358937113),(361,783685715971620923),(372,4464643538427195088921),(374,132505379938449),(375,136903762043084),(376,119311441690777),(377,7084369463005371957271),(379,1040428282691068039),(381,1116998272919207993),(383,9150675060877478797465),(386,71637525718743957326094478),(389,136904701329591),(392,1917051),(393,105561304514670),(394,75264524642109967228846280),(398,7651278950),(404,136905372786904),(405,1062978719844016334),(411,136901480022191),(423,842269899086766219),(430,36574359983911165934223398),(433,1089998116370202807),(434,4766938253770728806273945974562991),(441,116560246276245),(443,1013416031581241489),(447,1094503917571285213),(454,864776896872423488),(455,4169401045560368422944),(456,486447588594638895),(457,8560329705974532038743),(459,1089997562251788398),(461,1843278),(464,1121529913650462902),(465,8966176092743968186543),(479,128658297176175),(482,1053944575976980590),(483,2596450522304480526742089292513312),(484,4464621031976145002543),(486,132506923622593),(487,130307833077937),(488,106114617442457),(492,1094503917571219657),(494,599233709660623286797800988722),(495,8634112124787297796143),(496,517967839056322615),(507,136905506873557),(510,12214788211),(514,576527279938199607),(516,16241320023),(522,132506990739623),(523,1117024664419205208),(524,85772108308513),(525,4464643554371925901368),(526,4464621029226963279897),(530,8523413693231168610470),(531,1121530463406268600),(532,4888640140242279998579472374038703),(535,8965964399369407144070),(537,16241836151),(538,1121520015226921144),(539,1053965470590263392),(543,1089999767047094464),(549,4538335941879778246681),(550,8929260077246053302382),(551,1085497266461343889),(557,8265118743802991411374),(559,136905507004632),(561,1058472921193210031),(562,1040432681274704047),(563,1040445325121503367),(564,136905507086514),(565,702640713217318928),(567,614076294640189578897095360544),(568,8892389110399601426588),(569,102264246067216),(570,10470252679),(571,1094506666081501295),(572,136904701427887),(573,136903694696631),(574,12953321629),(576,136905372663961),(578,9150422813660022513722),(580,1116992773347090489),(591,12953297049),(592,1008908581582118970),(593,1523835),(594,8966176092742692978826),(595,8965964399368870273158),(596,12953510063),(597,39881018525341956346688527943133266008),(598,1117019160016011374),(599,65289853400915678606860424),(612,131957099815024),(613,73449143430113391803678854),(614,1053965469784858720),(615,936859235089506383),(616,65289816507427531120648328),(617,106115422937248),(619,8486466144290800091246),(620,136902150955153),(622,126458199982199),(623,9187518993483259306135),(625,1080992566315270262),(629,1117010368217956462),(631,126456320450662),(632,15503999161),(634,14429905049),(636,136905372819660),(640,616559731612153773378461909126),(642,106115422879897),(646,131957100494959),(647,8855473083357954695207),(648,1090000314990715025),(650,132506654990481),(651,132504104657056),(652,1053968771004096598),(654,6899906540717217079434),(655,136355683942519),(659,75263048704402045011157130),(661,15705358447),(663,1089999768120082543),(664,136354878374007),(665,1080987068824740014),(666,4464634545523806445655),(667,1117015865843703855),(670,128657893843040),(671,131956832059503),(672,14832836817),(673,1035894442332799046),(674,131956831797359),(675,9150621011629736509529),(676,1085473625686122641),(677,15033442417),(678,73450914556265487358607560),(679,508942496047685664),(680,70376663924795),(681,131951059804241),(682,102816619348115),(683,12282380438),(684,16107962497),(685,436896997308817433),(686,1058448728514674830),(687,941322697374892064),(688,8966203116540420317386),(689,74961665777177539824697440),(690,1080949679992873053),(691,129204092354606),(692,136354878636151),(693,131957100691567),(694,136351656632407),(695,136353804632183),(696,1121519465471074478),(697,1094477525801844870),(698,38690090871220856651710520),(699,1062978716488294539),(700,136355146326136),(701,75264598406567164418392216),(702,136905506832562),(703,132506923581642),(704,8965959893569615552647),(705,8929278100446427742318),(706,8929260077250348269678),(707,15101305032),(708,1117005969500332110),(709,963875885588340800),(710,14362787959),(711,5030631862444568748921137721253946),(712,16644751479),(713,16644489335),(714,16107815023),(715,7637740267719808303162),(716,846779546028261515),(717,75263934148117583069634698),(718,136903694680231),(719,106115422896282),(720,103366643826827),(721,1058448728581857446),(723,1062978718233223343),(725,1117015865104982112),(727,100617059246230),(728,136905507012824),(729,16644833409),(730,136355549806721),(732,132506654916783),(733,136903694680241),(734,15704998011),(735,927802001747132430),(736,16108044399),(738,15436726383),(739,15705161839),(741,103366643605651),(742,106114617491598),(744,126457662332999),(745,132505715417264),(746,133049497862254),(747,128658296496230),(748,16242098295),(749,136904701657263),(750,806209208243904534),(751,851250702679736352),(752,69823804902845401987997718),(753,72846488431799445993488416),(755,4722911482202070376473),(756,129207784136843),(757,129207784038539),(758,8929093428670436401312),(759,1058448729051627695),(760,1058448728581857422),(761,134156593750236),(762,105561236906039),(763,644075223075119146),(764,842273747645841542),(766,596758433196776899387612135456),(767,11745443982),(769,96218408689806),(770,66497856631099201493270576),(771,128655142740079),(772,9150638973249540505710),(773,134155184119995),(774,905332938857906342),(775,1080959577744744497),(776,128656685785135),(778,16175169744),(779,136904298930380),(780,16712106200),(781,12953551008),(782,1094477526070509718),(783,1094477526070542490),(784,15839469781),(785,136902151200944),(786,596752388752168830615831494801),(787,128656685629466),(788,74962256289203563074158639),(789,133603213631638),(791,75264635291046463315312792),(793,136905573982409),(794,1094498968359362743),(795,70376865292398),(796,127007620407462),(798,544971293066723360),(800,1058442681200550027),(801,8855121769048761032736),(802,123709622419609),(803,4501501008774590750762),(804,576527830432210991),(805,576527830633791591),(806,1099011914909311159),(807,7969961814928219381895),(808,15503999174),(810,7895751463978483785750),(811,105563317608481),(812,132506655146167),(813,586850076478031976435410927754),(814,4722911471757045268505),(815,508965588275159110),(816,576527829425643599),(817,102816619585650),(818,128655746359360),(819,6899906528621179781254),(820,12282175623),(821,105563586043937),(822,106115422724249),(823,132503433502859),(824,8117414157133615890576),(826,8966176068551625236614),(827,106114617417881),(828,136905507012792),(829,132503433502890),(830,130307900211400),(831,15772475506),(832,100617193570454),(834,129207784259659),(835,136904701657304),(837,1053944579198673062),(839,1040455772629491847),(840,101716570980494),(842,136905507045596),(846,72542375255890531606601760),(847,123158188490785),(849,1062978719843991756),(850,133606502310101),(853,3578961114515223347225),(854,8966171565502290649262),(855,116560246309013),(856,508960090112655377),(857,1094498968694833299),(859,576527829895405623),(860,132505379930312),(861,1053945679448522926),(865,436896998114123801),(866,70376663900239),(867,544988885588344857),(868,1099011914909532372),(869,1040432681274515591),(870,15637799054),(871,576527830633791543),(874,74960116115567355575533600),(875,129757137608891),(876,102816082411659),(877,118209782145162),(878,101167352135857),(879,8855491110951678066806),(880,50583038287901),(881,70376663965806),(882,134155184070813),(884,792729753094414482),(885,9003001970261389410336),(886,128656685924470),(887,1117019165250478158),(888,833236304170188832),(893,9187559541275551695048),(895,9150675060877478756552),(897,1085497268340801742),(898,14832697501),(899,132506990354608),(901,1117025764334338265),(902,1085494518957662409),(904,128658095595687),(909,1094504467595583690),(910,133605831139541),(911,98416760160315),(912,136903694753952),(913,1117024664419229808),(914,74961001694390886280839246),(915,74962256289213461228798011),(917,16644964481),(918,833236304170287136),(919,55314924035927436593430560),(921,968390481809039495),(923,4464621029226963197977),(924,1094477526070608022),(925,846779546028187787),(926,1058449279075721355),(927,1094477526137757862),(928,508960090381475872),(929,73146875099735434166681735),(930,1085496717980852429),(931,136903761952921),(934,1089974476467519658),(935,842273746773524627),(936,136904768684215),(937,136904701575351),(938,1761376),(939,1085496718383653076),(942,16712098008),(943,1094478076094898330),(944,131955220553809),(947,1121502422705299616),(950,1094477525197996179),(951,1040455772629557383),(952,1044962121035997319),(953,127558852591793),(955,1094505016411701426),(956,136904701575321),(957,1117025764602888380),(958,63227824889878),(961,16712081601),(963,116009685147786),(964,128655075270710),(967,1058448728716075162),(968,4722803379867624931353),(972,1085463728873414798),(973,1094503917571219669),(974,4543735175809403536546901261418632),(975,127558852821167),(976,70729798237268071574225031),(977,132506654998704),(978,1085463728604979342),(979,1058470171071824010),(980,1094478076094660755),(981,8117409653533988520083),(984,1058449279075877039),(991,98416425255046),(992,8966135548799832473746),(993,1040432681274695830),(994,127008761372873),(996,123154966519841),(997,1040450824424702118),(1000,16242262139),(1001,508942495779250208),(1002,8523413693231168536719),(1004,132505111306416),(1007,113259361722383),(1009,508960090113040416),(1011,846779545692487814),(1012,846779546095444138),(1013,136355684122812),(1016,1121529913650503855),(1017,1094503917571063974),(1018,1094503917638443174),(1019,12416573610),(1021,594269251760900024081905549337),(1022,1085495068646342832),(1024,132506923630768),(1028,134156526633148),(1029,55616491358518594042486920),(1030,8670987641421523443850),(1031,1058470170803527855),(1032,129205167136943),(1033,136902151110816),(1036,11745239175),(1037,842269899086774417),(1038,96768768532615),(1039,941366133386502310),(1040,828762948562706598),(1043,136905506619559),(1044,117660160565367),(1045,8634116660276386717862),(1046,128655344214191),(1047,106115422945456),(1048,1982587),(1050,436884901741330464),(1051,9150548930944343949422),(1055,1008925627905581208),(1056,123158188392481),(1057,12953264273),(1059,544988887132012576),(1061,1053944579668443311),(1065,869283246352506959),(1067,1121530463808970936),(1068,8265069165717538734161),(1070,85772310077578),(1072,130302598029450),(1076,1085496717578084539),(1081,1094478076094898346),(1082,1094477526137757831),(1084,10403111055),(1085,8634121186418619629703),(1086,106115422945455),(1087,136904030462136),(1092,8670987630975357599883),(1093,1040432681274720431),(1094,106115422945447),(1095,16309420143),(1097,4722911471757045719072),(1098,16309346410),(1100,123708011577497),(1108,10469466139),(1110,97318524502158),(1112,118207768879242),(1113,576527830432407599),(1115,936836693155233932),(1116,869298093920878737),(1117,1099011913835569335),(1118,1116988926331936888),(1119,96768768458887),(1120,837770698042949747),(1122,833228057832972320),(1124,1094498968627724434),(1126,752167662586880050),(1127,132506923622576),(1128,549505682912428097),(1129,1053970418393022639),(1130,508942495779258400),(1135,132506923532405),(1136,136905506914492),(1137,132503634911407),(1142,133605428469948),(1143,132506923434160),(1146,824242854582894726),(1148,136905506619569),(1149,100617059180686),(1153,38690090848697359412887599),(1154,132506789249228),(1159,1121524412534620214),(1160,136905372598448),(1162,113811198918795),(1163,72541969292404120854429728),(1166,16309141615),(1169,15905710127),(1172,128105454166166),(1174,136904701427878),(1177,72543150055144583219036192),(1179,100617059221646),(1182,128651451351150),(1190,130305953226799),(1192,128656685883470),(1194,131955220668463),(1195,9150404794861318774800),(1196,132505111437488),(1197,70376462598231),(1199,128651451351119),(1201,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a2d2c6570979 0x17e404e81531062 0x15c415545a9831a 0x15c62d4859b0a3a) (w 0x21fc1fd860b0625 0x20c40a9835504a2 0x15c40cf85270666 0x166c2fc809d031a)) (q (w 0x15143a284f884a3 0x6341aa851d04a2 0x17e404e83330ae2 0x24b428e84b10b36) (w 0x9462fc80150342 0x102428ec8310625 0xbbc3a380a08a4f 0x1406108850085df))) (q (q (w 0x1bea28dc77d0a35 0x107c22d862f0422 0x5040d08164883f 0x176c1cb445b84a2) (w 0x143422d80590556 0x63441882c906ae 0xb7c23c835480b3 0x9440d0818d1112)) (q (w 0x94400080a100b2 0x16ea02cc4b10316 0x7b44178767015a 0x160a056c059033e) (w 0x137c1aa853f1112 0x26416481a1031a 0x2b4258825100b2 0x26620485d480b3)))) (q (q (q (w 0x4177820d0a01 0xaac4188396815b 0x6343a98133105e 0x10b4164805912aa) (w 0x1640a780ad033e 0xdba02cc18b04a2 0x216429240ad85be 0x19442042898512)) (q (w 0xcc4050406581be 0x42cc82ef8086 0x13143e883dc872f 0x164197839687bb) (w 0x6860c581a104a2 0x6840eb891505dd 0x94402c832f0002 0x50c1ce40598316))) (q (q (w 0x9462e580068343 0xafa1cbc331003d 0x14ca1cec1270056 0x12c429b87830952) (w 0x1cb439f445b8952 0x14060f6876689bf 0x116a299c6170859 0x1640d445378736)) (q (w 0x5c00a861c8ae3 0x3e0078580802b 0x6922c0c9050ff9 0x62c0d145718ae2) (w 0x4640df85708317 0xde01b82508347 0x12da128c1f9096d 0x116c15540e581ca))))) (q (q (q (q (w 0x166e1fa83ea8b07 0xd72117c583045d 0xcbc177435d8766 0xbfe18382fe85df) (w 0x18922d4c4571205 0xde414c420f841e 0xf1e23083c68533 0x12aa059c1cd0165)) (q (w 0x1cac31444618556 0x7e00f80228957 0x83a011c40106b9 0x15c45f420f853e) (w 0xd761068388853f 0xb322d6c37d06a5 0x7b405141118222 0x16de20d853c8147))) (q (q (w 0x12ca2ddc05d0031 0x1f8c25e45c38bea 0x115c23f45c98986 0x5fc47744578906) (w 0x12d223fc45b0692 0x12a441784b10722 0x91c1ea83a5036e 0x11fc260817f0a6e)) (q (w 0x65a1c8c45b0692 0x9a42ca81b7105e 0x1cac19685910a6e 0x181223fc45b0722) (w 0x165423f816703fe 0x14dc261885304d2 0x116c1c8872b0686 0x145a110c22103ff)))) (q (q (q (w 0x934258439183fe 0x12fc2e88022849b 0x8e25d84c70986 0x17b223fc1ff09a5) (w 0x6de0db847f03fe 0x14dc23f85bd0c91 0xcb41c8872b0b22 0xcb42c8448388b6)) (q (w 0x4f434244a988b6 0xa1c2d484be89a7 0x131c261889502da 0xe2c0db83910a6e) (w 0x11cc22a416d8906 0x11fc1c8816d08ae 0x88425485370786 0x14da0b6c1ff049a))) (q (q (w 0x22342b841b790a6 0x8860b681bb03ff 0x9360b681bb0739 0x6de29b81b7042d) (w 0x140410bc24d0411 0x6de0b681bb036e 0xd8a143c1130961 0x12fc1b1c37d0cf2)) (q (w 0x8860b681bb0442 0x20bc0b681bb06c5 0x6de0db822086c7 0x152c0db832d0975) (w 0xafc1fa80cc836f 0xa1a066c16d0376 0x9a408180cd0fbe 0x6ec10b85830a6e)))))) (q (q (q (q (q (w 0x6ec0db81ff02da 0x2ca0dbc4c302da 0x1d4417a84b502a6 0x20bc0668827025a) (w 0x5b40db81bb0412 0x2ce29b82690a7e 0x934066c1270ae1 0x2ce0b681bb0166)) (q (w 0x9340b681bb0199 0x5b40dd80b306c6 0x103425d40b388b6 0x1e0c05940cd897e) (w 0x197426340b382da 0x1d0402484bd0b66 0x127418f84b9097a 0x121c25e8419097a))) (q (q (w 0x9620b6c32d0662 0x24720dbc80d0bd6 0xac410941bb8662 0x1a2c01983ad0ae6) (w 0x45c1e9821b044a 0x7fe1bc81750b72 0x38210bc3a90e05 0x78a10dc0df01b2)) (q (w 0x2ea110c7a70bd2 0x2c00880170d22 0x1fa2005c09705c2 0x9360a08599024e) (w 0x9a624581b509ed 0x195c20c81eb0c35 0x4cc26541eb81be 0xda2143c1170f3e)))) (q (q (q (w 0xafe1d68379082a 0x254417ac2eb0fc5 0xd8e01a85790992 0x1c7412b87c50425) (w 0xbac367893284af 0x197c24c4391898e 0x129a1cec497091e 0xe441ce43a983de)) (q (w 0x16d41b18651042a 0x6340dd832d0662 0x1c3415f8212881b 0x7ac38e8257081a) (w 0xa1c02141b98372 0xcb425e832d0372 0xb6c328411d823a 0x47608e81b987e2))) (q (q (w 0xb6c0c9811b06dd 0x95e0dc811d056a 0x13c408d80ad0351 0x37c1048656815b) (w 0x16f42b1839d0722 0x2ec01682878b6a 0xfd41bc81330272 0x4dc1b7821506d2)) (q (w 0xcc41b4836f05ae 0x1ec03a81bb065a 0x6e408e80ad0f82 0x10520dcc25707d6) (w 0x1c3410983ad06f2 0x8542528286857f 0x45c1b380430292 0xafc278812d024e))))) (q (q (q (q (w 0xcb419883f50372 0x141f5871d0376 0x47412b80ad0f82 0x258c359808a815b) (w 0xad40c883f0823b 0x6e609386808293 0x95e001800500b5 0xa1e04480750d65)) (q (w 0x3ce06980c901e5 0xcb429885b30789 0x2b404183f50376 0x2cc2de8312857f) (w 0xd9e0dd80ad0476 0xe4610982ed12b1 0x166c1cec2d508f5 0x131a15fc2bf06ce))) (q (q (w 0x6c429d43678b86 0x1c9a1e2c4e10a06 0x12d419681bb015a 0x14a42008550881b) (w 0x15d220ac52109da 0x13cc2738269090a 0x9a605985b50aa2 0x142c29685470fc5)) (q (w 0x16d420a865704d2 0x151c19e42698166 0x1c8c37784010506 0x16d420a865704d2) (w 0x66427a84c70166 0x6ec206832d0662 0xcc415f8199015a 0x166c1ce83a084d3)))) (q (q (q (w 0x1862134c2bf04d2 0xa0e1fa859b05aa 0x14ec28380a50935 0x8408542bf89ca) (w 0x10c3fb80bb0172 0x7bc0eb808b02da 0xcb41f684470c16 0x9a40a4871d072e)) (q (w 0x22b437440b985ba 0xc60f280c70062 0xc441cec1bb0625 0x9a41968043036e) (w 0x19b40a843a18662 0xf9c13481490742 0x1fec24641518172 0xe8627e84ff0a0e))) (q (q (w 0xeb4109820f01b9 0x121c17a84c281bb 0x12e4107c4bd098e 0xbd40f584bc85eb) (w 0x7ae0f7844901ba 0x131c24387370985 0xbd625e84bf0966 0x5c409381310b75)) (q (w 0x12e42d9895e8803 0x80c09b82f51002 0x7ac30d80f70802 0x5b40f785a1000e) (w 0xcb42988151050e 0xcc4056871d072e 0xb7414182690292 0x1ce405c83e705b6))))))) (q (q (q (q (q (q (w 0x9a416e80b907ce 0xbb411882a48173 0x5461e983d7075a 0x75c0e587f70085) (w 0x132a0f5c4490dae 0xcb402180af0016 0x882057c3f104d2 0x8a410683af028e)) (q (w 0x2bc17a41478002 0x18d414180ad065a 0x81c0e540af84d2 0x4434880af0086) (w 0xcb40a881470ae6 0xa0c19880ad0e3a 0x10f4134863507e2 0xcb417a40af87d6))) (q (q (w 0x13020e5c283015a 0x12cc2d984c7080a 0x25c0e581990972 0x9a431a8331065a) (w 0x1c05782e10506 0x27a0e5c2690292 0x72c00085990086 0x7ac21e80af05c2)) (q (w 0xcb40978129026e 0xfc41418149072e 0x9a405c863507d6 0x4c408584d0815f) (w 0xcc0f781ed02e6 0x1a0e5c0430b32 0x42a103c2690292 0x7b40b084d10096)))) (q (q (q (w 0x934093812b03de 0x25c10381410396 0x9a438e832d0086 0x7bc0b64097815e) (w 0x3741ae83ae8397 0x3760a581e310ba 0x130a0a5c7d30a49 0x86c118c3a10fa6)) (q (w 0x3740cc822103ba 0xbec25881cb0892 0xcb441781630276 0xa0c1f88331072e) (w 0xa1c16f80af015a 0x3400980010e3a 0x18d404b809f0012 0x37613481490172))) (q (q (w 0x86c1d088350295 0xcb40cc822103ba 0xa1c1348331015a 0xe5c25881670e3a) (w 0x14f2152c28305f6 0x37c16dc45506c6 0x1ae41328185116e 0xa941e782430426)) (q (w 0x1c740dd832d0556 0x2b414185310662 0x69a0c2c3970892 0x5fc0be85b50fbe) (w 0xa0c198832d030a 0x2400682df015a 0x52431a8097013e 0x12c406e813304d2))))) (q (q (q (q (w 0x9a40e580b907e2 0x3ac16d4009812e 0x17340ba81730556 0x3406e8009036e) (w 0xcb404b809f0026 0x14c40a483310376 0xa0c13480b90c6a 0xe140a84009815a)) (q (w 0x361d681750426 0x14c4009c2ab1279 0xeac3998674812f 0x9a4198871d0442) (w 0xbd204fc3970892 0x27c04b820302fe 0xfc40dd832d0396 0x2b414182690c6a))) (q (q (w 0x2e400482e1015e 0x1e240d88834813f 0x1154332853d0af2 0x58c06f80dd82ce) (w 0x15cc00b80110c9e 0xe5c224800d028e 0x2b431a85310376 0x10c43e82ab036e)) (q (w 0x24170832d013e 0xa0c05c83f1015e 0x3638e833104d2 0x47411b800b0451) (w 0x27c021800d03de 0xfac057800905c2 0x2b438e832d0172 0x1e72004c2690662)))) (q (q (q (w 0x57c0b0812b0096 0x4c40b9879c8017 0x2c08a8206801b 0x7b416c800d02be) (w 0x75c38e81ef023a 0x18d41f5843d03d6 0xa0c00482d507e2 0x10c196839704d2)) (q (w 0x9a419681ef02da 0x3612680c68017 0x14ea00bc5b708a9 0x5c28985290fc6) (w 0xeb408580b5035a 0x45400c82f1009e 0xaac34f8207003a 0xb6417181bb065a))) (q (q (w 0xa0c29883f305ae 0xcc40db83970892 0x50438e83eb023a 0xb5431a800d03c6) (w 0x2c05681490012 0x70c153400d84d2 0xaac29880dc802f 0x2c406d409f9082)) (q (w 0x27c3f4813b03ba 0x13c1d682650712 0x7408a801905e2 0x5c006873b040e) (w 0x2b40dd832d05f2 0xfc416b82d90506 0x112400482d50c6a 0x9a40db83970016)))))) (q (q (q (q (q (w 0x5d42e9400d8662 0x34187820d075e 0x1c741968331036e 0x1124004828304d2) (w 0xafa006c3970016 0x5e17d85310836 0x52a027c643098d 0xbec10d83a1002e)) (q (w 0x5b200bc4b10086 0x4a400c805d01ee 0x77400b861b0406 0x174c1d782210cea) (w 0xb5c16c82e30662 0x9a431a83eb07e6 0xe5c0058449015a 0x83414382d507e2))) (q (q (w 0x34021830f047e 0x2419682830e3a 0x19d42fb8018802f 0x12c41d78221027a) (w 0x25a02ec12702ce 0x5c02e828f02fe 0x10c187820d047e 0x18d40058449001a)) (q (w 0xb5416c82d707e2 0x6ec1cb832d0012 0x9a419880ad0e3a 0x16242a840098506) (w 0x2344263400b89d2 0x3625184b70b26 0x23ec36d818f0355 0x1a5400640178226)))) (q (q (q (w 0xe5c0af8143072a 0x190400480170376 0x24c078405d82e6 0xaac0dd81968127) (w 0x4b409486790a62 0x5c004835100ba 0x12e200bc1730c82 0x8a417082e30b92)) (q (w 0x10f42d3824f041a 0x1db41f7869f10ba 0x1ec40a1857303de 0x1740968801002e) (w 0xad41a8832d0662 0x19040048819000e 0xe5406a401782e6 0x235202ec3d507ae))) (q (q (w 0x19f204bc4b706ce 0xfd434a83f70c66 0x130c0b78097013f 0x21041cb84b708da) (w 0xe5c04f4097865a 0x25e00b8096813f 0x44c2f7812f0e7d 0x694099826c815b)) (q (w 0x2be08981bf066e 0xaac0dd84390959 0x13da058c00906a2 0x2bc25b80b10b1e) (w 0x25c27a80ad097a 0x25e196800906a2 0x19ec41083950e0d 0x22f2057c1750226))))) (q (q (q (q (w 0x158417082e3108e 0xcb44208397073a 0x16c40e8011097a 0x57c01981630732) (w 0xd44298832d0662 0x2c409688008163 0x2404b8175015e 0x17404f8281002e)) (q (w 0x5e004809702ea 0xbec2d282ab04a1 0x20041c280e903ce 0x17600b832d0086) (w 0x69404bc3e50be5 0xe5c400812d026e 0x1b7202ec05d0012 0x12da04bc12f012e))) (q (q (w 0x11240f382ab03ee 0x1740b38097074e 0xcb40218009072e 0x8c202ec09f002e) (w 0x241a8809f05f6 0x5c02185a50962 0x131a04bc05d065a 0x12fc2618487083a)) (q (w 0x241a8809f097a 0x25c117805d0086 0x5e00b84b1065a 0x6b411782ab0dd5) (w 0x6a41f2884b0962 0xe5c0dc81ab0c3a 0x2400b83530236 0x17619684f50b4a)))) (q (q (q (w 0x111c0f3838f0985 0x12c41f284bd045e 0x4cc09b8033034a 0xb7c36d836d06f2) (w 0x13d408d85a500ba 0x5c1a98397065a 0x294243405d8012 0xcb42d284b30986)) (q (w 0x10b204bc4b700ba 0x341be847905ae 0x25c25880a5905a 0x2400b83530376) (w 0x24c003409780ba 0x5cc17b80210066 0x25c05280428163 0x5c1a981bb065a))) (q (q (w 0x169204bc05d0012 0xcb4420869f0162 0x1f8c2b240a5822e 0x2c407e84608163) (w 0x16ac46885288163 0xb8c39284b70162 0xad4049836105c2 0x84003813b0622)) (q (w 0x6ec196833105ee 0x22c4052805d0556 0x5c1a981170066 0x42c16240b18012) (w 0x35619e85088173 0x132206dc0fd0b55 0x36c189853d0fc6 0x35614482ab01aa)))))))) (q (q (q (q (q (q (q (w 0x3241f480d303c1 0xb8c32782e10176 0x89400e80b901aa 0x22c4058805b04ae) (w 0xcb4198803302c6 0x45c04b805d0376 0x2400b8353014a 0x2ec079810a803b)) (q (w 0x21ec16f82d7017a 0x4cc098817306da 0x45c04b832d003a 0x76004801706a6) (w 0xaac07686d50719 0x4cc43d83a9097a 0x45c04b805d02ce 0x2400b8353014a))) (q (q (w 0x2c6198832d003a 0xb841f186e502d9 0x58c02d8225103a 0xe5c19880b10066) (w 0x5c1a98117012e 0x5b2058c01d0012 0x25c0b982f70752 0x74004801706a6)) (q (w 0x2c417180d4803b 0xcb419880a5003a 0x5c1a9805d0376 0x191c44a401d8012) (w 0x4f418880978972 0x6ec198801d0fee 0x2400b8353069a 0x11e416b845e803b)))) (q (q (q (w 0x2400e801706a6 0x12cc3558486803b 0x169425e84b702d6 0x10c25884c3065a) (w 0x76196805d003a 0x1b94052c3e50d75 0x10c1cb816d03de 0x241a9801d03fe)) (q (w 0x174a058c32d002e 0x11a419480390532 0x6ec1cb800d07ee 0xd4c02e801d0162) (w 0x292006c0170012 0x25a00bc60b03da 0x16f444a84b5027e 0xd4c0ff84b1002e))) (q (q (w 0xd340dd83970662 0x71a00ec00d0012 0x14c40dd839710d2 0xd44059832d0f06) (w 0x760068009003a 0xe61a987111055 0x43c22a835f09dd 0xb8410982150c1a)) (q (w 0x99c1f183f905e2 0xe6445880410886 0x6ec1cb8145072a 0x210c1548677069a) (w 0x14c400e85b50662 0x20bc01c8351013e 0xcb402181710386 0x10600680b30012))))) (q (q (q (q (w 0xfbc12182dd046d 0x10f4109808b05e2 0x64c2bb82b10756 0x4ac08a825700b6) (w 0x1040af8161025a 0xaa4101882f0072 0x210c0e181710cee 0x2419683310086)) (q (w 0x10600e800d0166 0xbd202ec1f102d9 0x27c00e832d0082 0x34059800906a2) (w 0x21ec253816c8117 0x5c43888203026e 0x341cb81ed002e 0x26004808b0082))) (q (q (w 0x2a045c1710071 0x186c2da80df041e 0x2402e80b311c2 0x6ec1cb832d0662) (w 0x26020801d001a 0x1efc0a2826102c9 0x1f0c44581210122 0x45c0ba813a8017)) (q (w 0x7601384d0801b 0x10606f83d11081 0x131a02ec1751221 0x74204bc487036a) (w 0x10ba04fc49d03d2 0x3aa052c1ef10ea 0x7bc07040418082 0x1ec418840b183da)))) (q (q (q (w 0x202a05cc1730162 0x206c418876d10f2 0x53c2f885670fee 0x128c0e6817301be) (w 0x128c05c83110042 0x78416583728173 0x30c40d40bb81b2 0x38419286e50176)) (q (w 0x37c05888b90b4a 0x218422440c982e6 0xd143fb806f03b6 0x1cc05b80b5067e) (w 0x1401080c300f2 0x1ec43d4843e80df 0x75c3fb80b480e7 0x115203dc07b00ea))) (q (q (w 0x163422a40b59052 0x2d60ad80b50316 0x171c05a81ef04bd 0x1cc03d878f03ca) (w 0xcb440d800500de 0x5cc44c832f0556 0x14c37640738042 0x2dc219854100da)) (q (w 0x172c1d486670f56 0x1cec00180c3010a 0x1a7c40d81ef0f62 0x1cc01081730556) (w 0x141406f80b90192 0x12ea039c1730192 0xdec2d8407b8cc2 0x3342c885870606)))))) (q (q (q (q (q (w 0x2d610084b0810b 0x2e618182390695 0x1ea064c1f50a4d 0x742c3407b8e56) (w 0xc8419281c30c8a 0x199422a401d8646 0x4f43bb839e81a7 0x74c0c38245098a)) (q (w 0xc5c15682af0c4e 0x1b8406081e9013e 0x127425a84b70946 0xcbc25d809f8636) (w 0x1a8a060c325065a 0xd6c1a686c90876 0x174425f80cd06e2 0xc84192837f003e))) (q (q (w 0xcfc1a183410646 0x24742c3832d0976 0x21422a401f865e 0xcbc48e801f0622) (w 0xa200fc2ab065a 0x11542ca84cf02f6 0x161c00f88310812 0xcbc06084bb0972)) (q (w 0xd041918325065a 0x55a00fc2ab0686 0x1fc0ef40298b96 0x33c0f0407f83c6) (w 0x2aa042c0b70d5e 0x2340148187033e 0x134441481ad010a 0xaac26881ad0bbe)))) (q (q (q (w 0x12ec04f84b701ca 0xd0c190832d065e 0x7e192801f067e 0x7400f80270b0d) (w 0x1cac22a401d8686 0x18542518595003f 0x1c8430d844103da 0xcbc1a080b30b1a)) (q (w 0x9e1968343067e 0x322042c32d0bb1 0x12dc37682950b2a 0xcb419780850976) (w 0x9c15583230642 0x2b432184b0810b 0x27c1918321052a 0x38425b821d098e))) (q (q (w 0x9c19684bb003a 0xaac376832f064a 0x121a04fc32f004e 0x16c205bc0630caa) (w 0x174405b40c1870e 0x131c04f86ed06fe 0xaac19f80c10b22 0xcb425d801d004e)) (q (w 0x760428587065e 0x46c15b807d0c39 0x6bc01a40279176 0x55a01ac6650f12) (w 0x162a014c0290aaa 0xd540cc40858416 0xa5c0fe409f877e 0x12c408b8234816f))))) (q (q (q (q (w 0xf5a060c3c30a7e 0xde43cf81750852 0x32630883bf0962 0x1642067c2a103f9) (w 0x171a06ac58d0616 0x74197859508e2 0x35606a80cc81b3 0xcb406a84a30625)) (q (w 0x171206cc0d901b7 0x3762ca85c7079a 0x12ec251832f0545 0x134c18c40e9865a) (w 0xcb425d82af03aa 0xd341f040ed8312 0x12ec25180e901da 0x12cc25a84c5065a))) (q (q (w 0x36425a88a90166 0x3b614d826e81d3 0x204a078c3a70d4a 0xd1c330872b0056) (w 0x3c419784b90976 0xcb4251802d097e 0x3cc3ae807a81e7 0x128c19784b9065a)) (q (w 0xb6078802d097e 0x20c1d2808b05a5 0x130425a80b30886 0x7c14d861480f7) (w 0xcb406a84a3087a 0x1602045c32f01ba 0x1b14395817f075a 0xcb406a832f0972)))) (q (q (q (w 0x22c00e84490982 0x91c03d83f507f2 0x12e4074802d0982 0xb606c801d065e) (w 0xec03dc1170849 0x185c3ae403b86a2 0x3660bf87a28117 0xf0c0cc80af0961)) (q (w 0x115425c85950b8e 0x102425980b30556 0xcb425d832f1062 0x3760598312815f) (w 0x128c06a84b3123a 0x2be057832d065e 0x1ea06ac0fb08f9 0x253429f84b106a2))) (q (q (w 0xea03dc4430be6 0x1ec1cd853f0182 0x3b4197832d003a 0xcb4197807b07f2) (w 0x324286403b803a 0xcb4197803b0183 0x1a541d5808a8077 0xaac2a8408b803a)) (q (w 0xe9c352829481d3 0x35401d80e881db 0x12ec0578411005a 0x237c2f340e9865a) (w 0x121c26385950b8e 0x7419782ab0a3a 0xcb425d80af0822 0x3c601680d501d2))))))) (q (q (q (q (q (q (w 0x58c29f83950fa9 0x12c441688e30fee 0x4a428e812f129a 0x19f2079c4bb0822) (w 0x7422480f107f6 0x3ee208851c81ef 0x3ec2868315077d 0x12ec19780f706ae)) (q (w 0x35407480af065a 0x3ea07bc02d01e2 0x14cc1c0837b0a7e 0x112407980f7041a) (w 0xcb425d801d065e 0xb406a80e9015e 0xcbc2ca40f781e2 0x39c30b816881fb))) (q (q (w 0x10f407d80fd013e 0xcb425d832f01ee 0x3c406a80e9015e 0x215c04f40e7805a) (w 0x39c22180f301fa 0xb407880d5003a 0xcbc19680af01d2 0x20c406a82ab08aa)) (q (w 0x12ec057841101d2 0x2be25a802d065a 0x36c073c02d093e 0x12ba01dc03b01b7) (w 0x1d5c385812f0262 0x3241bc83a7119e 0xcb419780db013e 0xb405780f5003a)))) (q (q (q (w 0x4dc1b640db8076 0x206405f822701d3 0x1bfc04382710042 0xbfc08b834b0c72) (w 0x143429f89550962 0x3d400e832d065e 0x36c01d802d015e 0x39c155883108aa)) (q (w 0xcb425d803b0812 0x84c0e480b88077 0xc1c1a5844904ba 0xfec01680af01ea) (w 0x2e601d801d088e 0xd5206dc43d0c31 0x36c36f832b0ef2 0x128c07382ab065e))) (q (q (w 0x7401d83070696 0xb405c80af01ea 0x120419684bb0812 0x1d74057803b060e) (w 0xb6057803b060e 0x120421a853f0b09 0xcb419781c90ef2 0x10b201dc831005a)) (q (w 0x1d3402c81bf1252 0x14fc226405983be 0x10b4057c37d0706 0x36e15588310173) (w 0x65400280750cb5 0x2ec07c80db037e 0x38a03ac61903ba 0x143404c40bb8786))))) (q (q (q (q (w 0xe6c05d84b10286 0xcbc338834907ae 0xaac01681ef003a 0xa5c1a540bb827a) (w 0x4bc25d80bb01f2 0x78406180890842 0x354224805900ea 0xec0f7832f065a)) (q (w 0xb430c83fb0eba 0x35415580b9003a 0x1d74418832d065e 0xcb419780ae80b3) (w 0x12c203ac2ab1062 0x149c28689550a22 0xcbc1a4810507ae 0x10b4097832d0976))) (q (q (w 0xdb41b284b08113 0x143429f89550d0e 0xcb425d832f0a4e 0xd2c164842d0252) (w 0x1d7401d80750112 0xee02c801d005a 0x143202cc1c50869 0x163418940758cfa)) (q (w 0x1d404c808b006a 0xaec25d81e70162 0x108c0df8443088e 0xaac00e832d065e) (w 0xbf4183802d00b2 0x109c2d640358606 0xcb41fa81d90cf2 0x92c008805a8113)))) (q (q (q (w 0x45c0b2851108f2 0x46c2b840118286 0xcb404c84ba8117 0x22401680590556) (w 0x12c204cc2fd006a 0x255403a82130022 0xcbc04c850d0a7e 0xd40448303005a)) (q (w 0x16401d802f05fa 0x5d44674011805a 0xcbc04f80c9005f 0xe6c1e184b1065a) (w 0x90a01ac32f0b2a 0xa740128067068e 0x147c418801e804b 0xee01a832d0022))) (q (q (w 0x186c10183490fb1 0x20c4189803b02fe 0xd419680110a3e 0x38406780e48077) (w 0xec0f6831280b3 0xcb428f8831005a 0xc4a01ac011006a 0xd4076832f0192)) (q (w 0xee01681ed065a 0x19e2b786590ad1 0xd407683110075 0xee196801100ce) (w 0xaac27d808501a5 0x216064845480cf 0x15bc0c6811b0e5d 0xd4c0338311010a)))))) (q (q (q (q (q (w 0x3b406480590076 0xd4008832d065e 0xaac00e81ef03ce 0xee135802d03da) (w 0x1cfa02cc015044d 0x8a033c11b01d2 0x1cb40d28023821e 0xcbc0c6805900ce)) (q (w 0x79202cc20d065a 0x1c2b9815b00de 0x3fc1a7881904be 0x5bc2a789570962) (w 0x7e40fd83c505f6 0x7bc0f380350022 0x4ac01d81ed0556 0xaac02c802d024e))) (q (q (w 0x4401a81e703da 0xf12037c03b005a 0x21615581f90a9e 0x57c018817304ad) (w 0x15740d0814307ca 0x1bc04284b1127a 0x164402c832f0a7e 0x7b4155803b0886)) (q (w 0xd40f381ef003a 0x1be196802d0022 0xe8c044c50d1279 0x2142584099865e) (w 0xaac02c806f0132 0xb40f6803b0b22 0xcb4008803503ce 0x4b43ea825280b3)))) (q (q (q (w 0x8342a6871b06a2 0x39401080df0026 0x12c420b83c301c2 0x1cc196839b065e) (w 0x39414b834b05c6 0xcb42c8805901be 0x7b40f780350022 0xfcc108803b005a)) (q (w 0x7b425b801d0886 0x15bc49e4059805a 0x1d43648353004e 0x84402c83ab087a) (w 0x44196832f041a 0xb40f682ab006a 0x8c39f40278076 0x187c23a80a1037a))) (q (q (w 0x22ec1a8839500fa 0xcbc0c6864d0aae 0x17442a14023865a 0x6dc1a684c3098e) (w 0xcbc04284b10746 0x9c1d780230976 0x7bc0f6803b087a 0xb4008803503ce)) (q (w 0x1e1c1f74023865a 0x1fdc0af8573017a 0x840a1834f1032 0xf2c0b3816b0962) (w 0x19140fe82810986 0x8c06f80e101ca 0xe9421e83af00f6 0x7bc01a832d065e))))) (q (q (q (q (w 0xb40f682ab003a 0x392011c0270076 0x22202cc0e1016e 0xec2c882ab065e) (w 0xcb4008802d03da 0x4dc01284aa80df 0x21443a8015001e 0x11d4022878f0962)) (q (w 0x1cb2007c32f0002 0x9430740758556 0x1d439f812d03f6 0x155c084804500c2) (w 0xaac196832f015a 0x3c11682ab08de 0xc2007c32f065a 0x245c0a1825904ae))) (q (q (w 0xd441f2800f016e 0x164109806f0d46 0xcbc01184430d4a 0x7bc0f380350022) (w 0xb40f682ab003a 0x7b425b80270076 0x5f41bb400f805a 0x1cac3674023805a)) (q (w 0x131c10181370ffa 0x12c41b484aa804b 0x5fc0b88127002e 0xcbc18880250266) (w 0x111c01183f90022 0x740168035001e 0xcb419780c10966 0x225425540178166)))) (q (q (q (w 0xe2c43481550962 0x441978023002e 0x5e00e802d006a 0x225426183c9097d) (w 0x6340144023898e 0x50c01184b0804b 0x5c25b838b074e 0xd40078449074a)) (q (w 0x8e00e802d0022 0x8c0ef83e50441 0x3c223802d065e 0x4a00ec035003a) (w 0xcbc060832d0ade 0xcb40088017003a 0x4e40c80068023 0x294217812f1039))) (q (q (w 0x6342ab86ad004a 0xd4007801d0022 0x704365400f805a 0x5e19388ec8023) (w 0x1e3a00ec00f0665 0x2441840238ae6 0x1e6c1ec8212804b 0xa617386b0804f)) (q (w 0x1692016c0b3096d 0xb9442340318166 0x2cc197822e806b 0x11602b82548077) (w 0x47c02b869110e9 0x6409a81a880b3 0x1be059884080c3 0x88c3b7806706ad))))))))) (q (q (q (q (q (q (q (q (w 0x19c2b483de80cf 0xc4405982ab0962 0x1df428c40758346 0xc4443a80dd0a5e) (w 0x1bc404682190ad2 0x24dc0b380b30556 0x16ba03dc11f02c6 0xd5a03dc07b012a)) (q (w 0x15c03d876f00b2 0x1bc01681a300ea 0x35c22a4059865e 0x12c405982ab06f2) (w 0x1dc4022851f1062 0x16409282230fe6 0x15c41ba869c80eb 0xaac092877100ea))) (q (q (w 0x114037802d0166 0x137a03ac32f00b2 0x1ee05982ab03ce 0x12c41ca83d3009d) (w 0x13c03d8872809f 0xc0c688c90232 0x21d402181a3025e 0xcbc0378059008a)) (q (w 0x22cc25f404f805a 0x2cc155883100df 0x4dc027407b8ad2 0x1d40d1807b10ea) (w 0x11602c80450962 0x32c068812f00d5 0xe6430f8873018e 0x144001800104fe)))) (q (q (q (w 0x52a00ac01510ea 0x541408293067a 0x2324018821906a6 0x6341978043035a) (w 0xb405982ab10ea 0x5625880450006 0x5600a807b0961 0x80428a851b0a71)) (q (w 0x8643f988310a3e 0x184046832f00ce 0x5409282230456 0x114028802d0962) (w 0x56022805111f6 0x19e408340458346 0x58c0228133025e 0x10c027c057023e))) (q (q (w 0x11425180dc80a3 0x1861ba877080b3 0x1e8420f40678986 0xdec09b832f0d96) (w 0x18419880450ee2 0x88c09287f30002 0x6941f2842a8003 0x2314000876f024a)) (q (w 0xc402784b1005a 0xcbc033833100a2 0x102402780b48003 0xb425180010976) (w 0x1842618331008a 0xc600187428003 0x2cc155815300dd 0x12c402284a30002))))) (q (q (q (q (w 0xcc40df80ef009e 0xcc4066805880a3 0x402885450002 0x4198804e8003) (w 0x13e139826e8003 0x52028c43909d9 0x600084a30662 0x155200ac07d0c55)) (q (w 0x25c31e405980f2 0xec2d283f5098e 0x1e3c04881e70962 0x22ec02c862b0ebe) (w 0x634188832f0166 0x5741774015802a 0x400a80070c56 0x1b62000c4a31062))) (q (q (w 0x9041b6401580aa 0xc604a80308077 0x102c02ac0090989 0x60c1d3844e80b3) (w 0x19e17583c680c3 0x1192037c1330ee5 0x234c1eb407582ea 0x126c3c1849880f3)) (q (w 0x16fa03dc45908ba 0x5442dc83bf0ba2 0xf5c3fe82810516 0x12ec05183f9026e) (w 0x77402382030012 0x11e0f687b10fd2 0x2cc2b785c1003d 0x11c1888203038a)))) (q (q (q (w 0x7e00481ed0f62 0x7c2cf81870155 0x80c0e2856f035a 0x24059806303da) (w 0x7b4101812902c6 0x5c40f682030386 0x4a440f83d68013 0x1dec0f68203026e)) (q (w 0x2cc311874d0286 0x740f6800902e2 0x121c01484c28013 0x3c25e401f88da) (w 0x7b430d80df003e 0x188c0be84bb0f06 0x131c08884be803f 0x2425884870966))) (q (q (w 0xa605984bb003e 0x11e24c808f09c1 0x1aea03ec0b30965 0x22646780858bba) (w 0xdaa042c1ad0109 0x1d343f5839500d2 0x4a409b80850fea 0x2cc0f6817d0406)) (q (w 0x12ec081821900c6 0x2cc00f856f0012 0x222034c07d0052 0x7b40bf8203035a) (w 0x1f4059856f0012 0x362042c01f0052 0x23c249807b0abe 0x7c25d8219010a)))))) (q (q (q (q (q (w 0x3c06f807d0052 0x12f42a988468053 0x11ac19c407b898e 0x37c03d407d8d62) (w 0x7c007821900d2 0x7e0f6861b0052 0x7b40e181010409 0x16ca00fc01f0012)) (q (w 0x156400782ab0f06 0x18c3be4029801e 0x1ee014883680d3 0x1822042c02908a9) (w 0x3c34f40898052 0x25609b80be811b 0xcd420c84d901d5 0x27e0b984648133))) (q (q (w 0x28602180530665 0x1ada051c02909ad 0xa436740a58052 0x2b61f684c48157) (w 0x1312057c3ef0989 0x15cc26240b186a2 0x2de1ed8356816b 0xce205cc0290679)) (q (w 0xfd426240bb8052 0x30e1fc84c48183 0x1312064c0290675 0xa40fc40cb8322) (w 0x33e1ed8354819b 0x1b12068c61d0989 0xaf426240d38052 0x35e014863681ab)))) (q (q (q (w 0x131206cc6c90989 0x1ea426240db8586 0x38639f84c481bb 0x1312071c6790989) (w 0x232426240e591c2 0x3a63f884c481cf 0x1312076c88f0989 0x11dc26240ef8afa)) (q (w 0x3ce1ed851e81e3 0x131207ac3db02a5 0xa432540838106 0x3e62bd84c481ef) (w 0x131207dc8270989 0xac26240fd821a 0x3fe014895a8057 0x1e42080c1d90989))) (q (q (w 0xa437141038052 0x41e0148892820b 0x1312084c3db1061 0xf6c3e84037806e) (w 0x4361ed83dc8217 0x1312087c3db0bb1 0x1d7426241118752 0x5e00b84c48227)) (q (w 0xc2013c0270989 0x8c262403187b6 0xa6014807c8047 0x43203ec8f90989) (w 0x212086c4bf080e 0x102c04241158216 0x46e1de84b08233 0x2ea08ec31f020d))))) (q (q (q (q (w 0x2e208fc4ed0942 0x2843d2412585c6 0x464259412b8086 0x4d625180848233) (w 0x12f209bc2330f95 0xf4003413b8832 0x6e0bd801b00d6 0x21209fc143016d)) (q (w 0x4fc34741418762 0x134003413f88ce 0x25c033404d9082 0x29425d4067898e) (w 0x5163a28216814b 0x14920a3c4370109 0x20bc0a341418282 0x5e429185210772))) (q (q (w 0x51e05987830b56 0x51c41781170d15 0x14220a3c82d02f2 0x51c004833101a6) (w 0x2cc3c185ab0a46 0x104402a84ba81a7 0x45402a41478816 0x2cc26d81470012)) (q (w 0x148c06985250762 0x2cc05284da8013 0x10dc29185250762 0x148a052c0d30012) (w 0x136c02c84370282 0x29406980090166 0x46c1e0831c8013 0xc400540598962)))) (q (q (q (w 0x104c25b85c3012e 0x7c09a4031835a 0xecc05984b3081e 0x128a04bc4c3097e) (w 0x1cc3e440a5803e 0x34e058846280e7 0x31a08ac17502c5 0x45c08a40c781fa)) (q (w 0x45602a833281fb 0x37c0e2807d0411 0x4d400785a4826b 0x284026805a826b) (w 0x10c0198163103a 0x2fc05e8071001e 0x167421681390266 0x72406f80550e42))) (q (q (w 0xa440364033826a 0x1040b9802100a6 0xc1c02180df022a 0xce09a80330602) (w 0x38c18085ad01b1 0x72402a81130182 0x72436680e28083 0x25c0f9404d8086)) (q (w 0xe5422284430e0a 0xc240af85a30202 0x44c06080fb0602 0x724026827900ba) (w 0x104074811500aa 0x106007802b0086 0xc3415c871f01dd 0xb8c1c381e7023e))))))) (q (q (q (q (q (q (w 0x29c03e882f03e2 0xcc08980c101c6 0x154020800f038a 0x3e42d680e2809b) (w 0xa0405c84bc80b7 0xc3416086fb04c6 0x20fc1718033026e 0x16c09480c10226)) (q (w 0x16e02a8041001e 0x17602a80db0201 0x44c02e805b06a5 0x12341c6844a80b7) (w 0x128c37280cd09fa 0x12ec26e80f1010a 0xcc0d681bf0fee 0x304013828f009a))) (q (q (w 0x154020800f107e 0x17402d8621072a 0x44c16080e503ce 0x12640d7890e80db) (w 0x128c33184b70a9e 0x3940f3804d0066 0x12c407180ef0582 0xac03680fb02be)) (q (w 0x104007883f051e 0x174310839500aa 0x1c608982b900b6 0x28c117854f0985) (w 0x57c25880f100e2 0xe540f3806d01f6 0xcc160862101ca 0x9c015805d009a)))) (q (q (q (w 0x3c41f805b051e 0xae08980550082 0x143c27080470339 0xab40c380ee808f) (w 0xbcc26a82d10336 0x137425d80470fa6 0x3b4042404780aa 0x12c440884a300bb)) (q (w 0x6b40df84dd008e 0xac186823d01c6 0x20fc02d828f004e 0xcc02a811305c6) (w 0x9e026800f0082 0x203c12c827b036d 0xce09685708057 0x212020c40305d1))) (q (q (w 0x164c27140478806 0x15607a8084809b 0x82202dc5950109 0x1522036c1790fb2) (w 0x58c029859503e2 0x45c2e2407182ee 0x1b6149806c80fb 0x45c25f83b30986)) (q (w 0x3ac09d807100fa 0x2a419a80df0b4a 0x12e403084c280e3 0x2a42d280eb0982) (w 0x12c41db83c30236 0xf42030c33500e2 0x254400407181be 0x19ac01f8087051e))))) (q (q (q (q (w 0x195c19a88410042 0xfc1c8817501be 0x210432b866b0042 0xfe19a80df02ea) (w 0xa143b0818108d9 0x12f419884b90192 0x49c460407d865a 0x1dc043c1ef025e)) (q (w 0x25625e831f093a 0xdb40c3873d0219 0xb7c0d288c1000e 0x49c099809b013a) (w 0xcb419881150372 0x1274043844707e6 0xcc408a84bd063e 0x4bc196807d0636))) (q (q (w 0x4cc00684b080fb 0x16541e1812f0262 0x1f41fe80850b8a 0xcc425c8025022a) (w 0x233c2ca400d865a 0x12f203ec5c50b8e 0x11ea043c32d024a 0x1d84043842d0066)) (q (w 0x12f419882c9037e 0xffc4684033865a 0xcc408a8033098e 0x1f408c832d004a) (w 0xcb408a8025001a 0x2cc08c40338662 0x233c2e3407d822a 0xff402d807d0b8a)))) (q (q (q (w 0x45401984b70166 0x3419680250662 0xc2c0df808a801b 0x16e11d80848067) (w 0x4e02180131081 0xf4025802100c9 0x21040b9869f1082 0xf441968043001a)) (q (w 0xcb4021800d01be 0x19603880428097 0x12c00980210125 0xcb403288410d3e) (w 0xfc2604013801a 0x12e41da83bb0986 0x45403280d70043 0xcb400687550086))) (q (q (w 0x70408c403f8662 0x4c010803f098e 0xcc408a804300ca 0x1d540068025065a) (w 0x121c03080aa8027 0x26405984b3098e 0x343aa80130b4a 0x212006c32d004a)) (q (w 0x3400f40138766 0x9610a80408043 0x3424382e70975 0x3cc082403f897a) (w 0x3c01f404b801a 0x1c600684ba807f 0x40c1d382810bc5 0x21e01f877c80fb)))))) (q (q (q (q (q (w 0x22e1d38095119d 0x22c05b860706dd 0xabc08382cf042a 0x15fc1d385fc8117) (w 0xccc04580cf0a56 0x130c05984b7001a 0x114425b8067036a 0x3407984c70166)) (q (w 0x19e01f804b00e2 0x165a038c08700e1 0x1304303811b0e9e 0x21e0068045039a) (w 0x1c2033c0670979 0x19e006806700c6 0x12c03380610979 0x400684ea8097))) (q (q (w 0x6059804b022a 0x130c02c882d00e9 0xfc22983c70cfe 0x1f2033c451036a) (w 0x130c2958071836a 0x114c1e3800d0976 0xfc0338451036a 0x12c00084c7005a)) (q (w 0x1b1c0f38036805b 0x340228071010e 0x3408a84bb01da 0x131c059802d096e) (w 0x212000c04b0002 0x425e402d8a7a 0x1ea000c0b30b4a 0xde2518001001a)))) (q (q (q (w 0x1b32033c0b10bc1 0x1ee477880104f2 0x12fc02083590599 0x3425d84b30cfe) (w 0xdc000804b098e 0x1642dc852a8083 0x12cc2ad82150b82 0x4025800d0976)) (q (w 0xbd201bc041006e 0x1c42ad821500ce 0x12c03184c70966 0x4244800d0976) (w 0x1662b680888083 0x12ec02c8311008d 0x11e0208001001a 0x88c00c803b02b1))) (q (q (w 0x44400b80570246 0x12c200bc49d03de 0x3b42f180171246 0x14ac18f80b90502) (w 0x45402f84c70176 0xdc006804b007e 0x11c02080010912 0x3400f84b6802f)) (q (w 0x19a00bc017006e 0x5c25e4019804a 0x21405285a4802f 0x3400084bb0ada) (w 0x1692012c01700c2 0xde0068051003e 0xecc258806d0a49 0x64290403b8782))))) (q (q (q (q (w 0x4542d280eb0076 0x23c01b808501be 0x12cc01285290366 0x425d856d002e) (w 0x169200cc04b001a 0x6401684cd0012 0x12ec2b68017004a 0x121c007800d0002)) (q (w 0x2600683328003 0x43a00bc0330001 0x200cc105001a 0x3400e4025804e) (w 0x5c36184b2803b 0x7419784bd055e 0x15200bc00d0976 0xecc024401d801a))) (q (q (w 0x5c21884bf003a 0x1a200bc0250002 0x1244000803f0066 0x13e2012c017001a) (w 0x641dc8497028a 0x9424a80cf0002 0xecc07f402d802e 0x34248802d0932)) (q (w 0x9c00b8025092a 0x5e3bc80018002 0x1f9a012c05311f5 0x159c09f81ef0e76) (w 0x130a016c14f096a 0x73401883c7005e 0x2ec18f849d005a 0x114c22880010086)))) (q (q (q (w 0xb9400484b70032 0xb625e800d0976 0xb405b82770b81 0x640008043098e) (w 0xa3400b402d8012 0x4021814f0ace 0x704008800a805f 0x5c016400b8002)) (q (w 0x4f40e780768023 0x1d1c05d82490756 0x12cc0c4801105c6 0x4021802f0016) (w 0x2425e801908a2 0xdd41c94011805a 0x4405b85c1058e 0x3400484bb005a))) (q (q (w 0xd342ed40118032 0x1e6413a8304802f 0x5ec149812b089e 0x40218053001a) (w 0xd3446682b2805b 0x94259818907c2 0x12dc03984b5098e 0x2104000804300a6)) (q (w 0x3400884bb0012 0x341f084ba804b 0x9400b800b0966 0x12dc03984b50012) (w 0x2e00880010086 0x584035803d0299 0x171c0bd829300a6 0x12dc039800b0b82)))))))) (q (q (q (q (q (w 0x4406f869f1082 0x2e00080430032 0x33c004804f0afd 0xf1c26140098016) (w 0x130a008c4b706ce 0x3407a84bf0026 0x2600580090212 0x2c004810b0039)) (q (w 0x5e0ba80788027 0x24005852b0025 0x6c002814c8013 0x1600087990526) (w 0x2004c00f0011 0x87c24e400b80ca 0x12ec25e8677096a 0x4021800d0012))) (q (q (w 0x3c0068009003e 0x40de80748013 0x19a433788f48027 0x16e200cc0010b5e) (w 0xa2a00dc0fd04fa 0xe400b80830186 0x5e004817500f6 0x4021802d0009)) (q (w 0x27c2a98034800b 0x40218013037a 0x131c25e800d0976 0x4c00d80108027) (w 0x2408a80010086 0x131c17285910946 0x4625e800d0976 0x64009c0ed01ed)))) (q (q (q (w 0x2425184c7097e 0x4425f8013002e 0x2408a80010086 0x172008c4c70946) (w 0x23442080a1000a 0x42c8801101be 0x128c0048115001a 0x10a002c009004e)) (q (w 0x2408a80010036 0x131c08e849c8023 0x402184bd0cee 0x14005800d0976) (w 0x96a002c009004e 0x38406886910122 0x40068121008a 0x284301400b8012))) (q (q (w 0x4e0008043001a 0x45400580d30099 0x440008043000a 0xb94014400b8012) (w 0x4c00584c90af2 0x34c00684bb022e 0x440008043000a 0xa7a005c009011a)) (q (w 0x2c088822300de 0x40218009022a 0x24013400b800a 0x10f4057400b8016) (w 0x8c05a85a70102 0x15c13d807f000e 0x241a9814304b2 0x10f430a4011802a))))) (q (q (q (w 0x37406a80ad0516 0x5d414f80070196 0x212009c009002a 0x31c009856b0622) (w 0x45400a80110056 0x1400080430012 0x9c005800d0ad2 0x31401140118012)) (q (w 0x4e1a9825900ae 0x175c26485350af1 0x12ec40483f300b6 0x17fc0eb856b001a) (w 0x1c14f805702ea 0xac013800d01ce 0x4408a80150026 0x10c00480050016))) (q (w 0xc08840078002 0x140088009000e 0x8425e80010086 0xf000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1649,(R u63 Z3023 63),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z2011,Z3915,(R u65 Z450 65)⟩,⟨Z822,Z2265,Z4074,Z822⟩,⟨(R u84 Z1227 84),Z2690,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1789,Z3112,(R u84 Z184 84)⟩,⟨(R Z560 u79 79),Z2057,Z3945,(R Z560 u79 79)⟩,⟨Z961,(R u126 Z2367 126),Z4135,Z961⟩,⟨Z1381,(R Z2751 u125 125),Z1381,Z1381⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u98 Z1841 98),(R u126 Z3223 126),(R (R Z294 u66 66) u86 86)⟩,⟨(R u45 Z628 45),(R u98 Z2154 98),(R (R Z3976 u15 15) u79 79),(R u45 Z628 45)⟩,⟨Z1063,(R u111 Z2463 111),Z1063,Z1063⟩,⟨Z1430,(R u63 Z2824 63),Z1430,Z1430⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1948 98),(R u63 Z3274 63),(R Z352 u79 79)⟩,⟨Z789,(R Z2220 u123 123),Z4046,Z789⟩,⟨(R (R Z1179 u95 95) u119 119),Z2623,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2938 u185 185),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3030 63),(R u65 Z116 65)⟩,⟨(R (R Z509 u66 66) u90 90),Z2031,Z3923,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z826 u79 79),Z2269,Z4105,(R Z826 u79 79)⟩,⟨Z1248,(R Z2694 u114 114),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z221 65),(R Z1795 u97 97),(R (R Z3119 u123 123) u128 128),(R u65 Z221 65)⟩,⟨Z565,Z2061,Z3956,Z565⟩,⟨(R u84 (R u82 Z998 82) 84),(R u126 Z2375 126),Z4139,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2782,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z310,Z1881,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z310⟩,⟨Z698,(R u98 Z2161 98),Z4019,Z698⟩,⟨(R (R Z1070 u81 81) u86 86),(R u111 Z2470 111),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),(R Z2881 u184 184),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z402,Z1958,Z3895,Z402⟩,⟨Z793,Z2233,Z4053,Z793⟩,⟨Z1190,(R (R Z2642 u119 119) u123 123),Z1190,Z1190⟩,⟨Z1503,Z2958,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1739 98),(R u63 Z3037 63),(R u65 Z127 65)⟩,⟨Z541,Z2044,Z3929,Z541⟩,⟨Z935,(R u45 Z2284 45),Z4111,Z935⟩,⟨Z1280,(R Z2724 u181 181),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),(R u63 (R u45 Z3136 45) 63),(R u65 Z231 65)⟩,⟨Z607,Z2093,(R (R Z3963 u15 15) u79 79),Z607⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u127 (R u111 Z2425 111) 127),Z4156,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1401,(R u63 Z2808 63),Z1401,Z1401⟩⟩,⟨⟨Z333,(R u34 Z1910 34),(R u63 Z3238 63),Z333⟩,⟨Z705,(R (R Z2193 u47 47) u171 171),Z4029,Z705⟩,⟨Z1136,Z2525,Z1136,Z1136⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z2906 u119 119) u128 128),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1984 u47 47) u167 167),Z3901,(R u65 Z434 65)⟩,⟨Z814,Z2253,Z4060,Z814⟩,⟨(R u84 Z1213 84),Z2647,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z1542 126),(R (R Z2964 u123 123) u125 125),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨Z139,Z1778,(R Z3093 u188 188),Z139⟩,⟨Z548,Z2053,Z3936,Z548⟩,⟨(R u84 Z951 84),(R (R (R u45 Z2302 45) u47 47) u173 173),Z4119,(R u84 Z951 84)⟩,⟨(R (R Z1363 u31 31) u155 155),Z2745,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),(R u63 (R u45 Z3140 45) 63),(R u65 Z238 65)⟩,⟨Z614,(R u98 Z2145 98),(R (R Z3969 u15 15) u79 79),Z614⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2458 u47 47) u176 176),Z4162,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1426,(R u63 Z2817 63),Z1426,Z1426⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1938 98),(R u63 Z3270 63),(R Z347 u79 79)⟩,⟨Z720,(R u111 Z2203 111),Z4039,Z720⟩,⟨(R (R Z1155 u31 31) u151 151),Z2613,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1479,(R Z2911 u128 128),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z443 65),(R u111 Z1993 111),Z3909,(R u65 Z443 65)⟩,⟨Z818,Z2258,Z4067,Z818⟩,⟨Z1217,(R u84 Z2680 84),Z1217,Z1217⟩,⟨(R (R Z1629 u31 31) u160 160),(R u126 Z2997 126),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3024 63),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z2019,Z3916,(R u65 Z452 65)⟩,⟨Z823,Z2266,Z4075,Z823⟩,⟨Z1228,(R u84 Z2691 84),Z1228,Z1228⟩⟩,⟨⟨Z185,Z1791,Z3113,Z185⟩,⟨(R Z561 u79 79),Z2058,Z3946,(R Z561 u79 79)⟩,⟨Z962,(R u126 Z2369 126),Z4136,Z962⟩,⟨(R Z1388 u95 95),(R (R Z2752 u119 119) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1850,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨Z650,(R u98 Z2157 98),(R (R Z3977 u15 15) u79 79),Z650⟩,⟨Z1064,(R u111 Z2465 111),Z1064,Z1064⟩,⟨(R u84 Z1437 84),(R u63 Z2826 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨Z388,(R u98 Z1949 98),Z3633,Z388⟩,⟨Z790,Z2223,Z4047,Z790⟩,⟨(R (R Z1180 u95 95) u119 119),Z2624,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2946,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3031 63),(R u65 Z118 65)⟩,⟨(R (R Z510 u66 66) u90 90),Z2040,Z3924,(R (R Z510 u66 66) u90 90)⟩,⟨(R Z827 u79 79),Z2270,Z4108,(R Z827 u79 79)⟩,⟨Z1273,Z2700,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z225 65),(R Z1796 u97 97),(R (R Z3120 u123 123) u128 128),(R u65 Z225 65)⟩,⟨Z596,Z2062,Z3957,Z596⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2377 u109 109),Z4153,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u126 Z2787 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z1888,(R u63 Z3232 63),Z329⟩,⟨Z700,(R u98 Z2163 98),Z4022,Z700⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2487 u128 128),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1443 u90 90),(R Z2883 u184 184),(R Z1443 u90 90),(R Z1443 u90 90)⟩⟩,⟨⟨Z403,(R (R Z1979 u47 47) u167 167),Z3896,Z403⟩,⟨Z795,Z2242,Z4054,Z795⟩,⟨Z1191,(R Z2643 u119 119),Z1191,Z1191⟩,⟨Z1529,(R (R Z2959 u123 123) u125 125),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,(R u65 Z128 65)⟩,⟨Z542,Z2047,Z3931,Z542⟩,⟨(R u84 Z948 84),(R (R (R u45 Z2297 45) u47 47) u173 173),Z4112,(R u84 Z948 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2726 u181 181),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),(R u63 Z3137 63),(R u65 Z232 65)⟩,⟨Z610,Z2100,(R (R Z3964 u15 15) u79 79),Z610⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4158,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1404,(R u63 Z2811 63),Z1404,Z1404⟩⟩,⟨⟨Z336,(R u98 Z1932 98),(R u63 Z3241 63),Z336⟩,⟨Z709,(R (R Z2195 u47 47) u171 171),Z4030,Z709⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R Z2907 u119 119) u128 128),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z437 65),(R u111 Z1986 111),Z3902,(R u65 Z437 65)⟩,⟨Z815,Z2254,Z4061,Z815⟩,⟨(R u84 Z1214 84),Z2652,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1547 u86 86) u90 90),Z2965,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨Z172,Z1780,(R Z3094 u188 188),Z172⟩,⟨Z554,Z2054,Z3938,Z554⟩,⟨(R u84 Z952 84),Z2329,Z4120,(R u84 Z952 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R Z2747 u119 119) u125 125),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),(R u126 Z3220 126),(R u65 Z239 65)⟩,⟨Z615,(R u98 Z2148 98),(R (R Z3970 u15 15) u79 79),Z615⟩,⟨(R u84 Z1021 84),(R (R Z2459 u47 47) u176 176),Z4163,(R u84 Z1021 84)⟩,⟨Z1427,(R u63 Z2820 63),Z1427,Z1427⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1942 98),(R u63 Z3271 63),(R Z348 u79 79)⟩,⟨Z722,(R u111 Z2207 111),Z4041,Z722⟩,⟨Z1167,(R Z2615 u179 179),Z1167,Z1167⟩,⟨Z1481,Z2912,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z446 65),(R u111 Z1999 111),Z3912,(R u65 Z446 65)⟩,⟨Z819,Z2259,Z4068,Z819⟩,⟨Z1218,Z2681,Z1218,Z1218⟩,⟨(R (R Z1630 u31 31) u160 160),(R u126 Z3003 126),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1655 u95 95) u128 128),(R u63 Z3025 63),(R u65 Z28 65)⟩,⟨Z486,Z2020,Z3918,Z486⟩,⟨(R Z824 u79 79),Z2267,Z4076,(R Z824 u79 79)⟩,⟨(R Z1232 u86 86),(R u84 Z2692 84),(R Z1232 u86 86),(R Z1232 u86 86)⟩⟩,⟨⟨(R u84 Z186 84),Z1792,Z3117,(R u84 Z186 84)⟩,⟨(R Z563 u79 79),Z2059,Z3949,(R Z563 u79 79)⟩,⟨Z963,(R u126 Z2371 126),Z4137,Z963⟩,⟨(R (R Z1389 u95 95) u123 123),Z2753,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1852,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z298 u66 66) u86 86)⟩,⟨Z652,(R u98 Z2158 98),(R (R Z3978 u15 15) u79 79),Z652⟩,⟨Z1065,(R u111 Z2466 111),Z1065,Z1065⟩,⟨(R u84 Z1438 84),Z2859,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z400,(R u98 Z1950 98),Z3726,Z400⟩,⟨Z791,Z2229,Z4048,Z791⟩,⟨(R (R Z1181 u95 95) u119 119),Z2636,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2947,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),(R u63 Z3035 63),(R u65 Z125 65)⟩,⟨Z512,Z2041,Z3925,Z512⟩,⟨(R Z828 u79 79),Z2271,Z4109,(R Z828 u79 79)⟩,⟨Z1274,(R Z2721 u181 181),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z226 65),(R Z1798 u97 97),(R (R Z3122 u123 123) u128 128),(R u65 Z226 65)⟩,⟨Z598,Z2064,Z3958,Z598⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u127 (R u111 Z2414 111) 127),Z4154,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1394,(R u126 Z2793 126),Z1394,Z1394⟩⟩,⟨⟨Z330,Z1894,(R u63 Z3234 63),Z330⟩,⟨Z701,Z2170,Z4025,Z701⟩,⟨(R (R Z1074 u81 81) u86 86),Z2488,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1447,(R Z2884 u184 184),Z1447,Z1447⟩⟩,⟨⟨Z404,(R (R Z1982 u47 47) u167 167),(R (R Z3897 u15 15) u79 79),Z404⟩,⟨Z796,Z2247,Z4056,Z796⟩,⟨Z1192,(R (R Z2645 u119 119) u123 123),Z1192,Z1192⟩,⟨(R u126 Z1530 126),(R (R Z2960 u123 123) u125 125),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1746,Z3081,(R u65 Z129 65)⟩,⟨Z546,Z2051,Z3934,Z546⟩,⟨(R u84 Z949 84),(R (R (R u45 Z2299 45) u47 47) u173 173),Z4115,(R u84 Z949 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2733,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),(R u63 (R u45 Z3138 45) 63),(R u65 Z233 65)⟩,⟨Z612,Z2106,(R (R Z3965 u15 15) u79 79),Z612⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2435,Z4159,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1413,(R u63 Z2814 63),Z1413,Z1413⟩⟩,⟨⟨Z342,(R u98 Z1936 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z342⟩,⟨Z713,(R u111 Z2197 111),Z4035,Z713⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R Z1473 u31 31) u157 157),(R (R Z2909 u119 119) u128 128),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z440 65),(R u111 Z1989 111),Z3903,(R u65 Z440 65)⟩,⟨Z816,Z2255,Z4062,Z816⟩,⟨(R u84 Z1215 84),Z2678,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1606,(R u126 Z2992 126),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z1781,(R Z3096 u188 188),(R u84 Z175 84)⟩,⟨Z558,Z2055,(R (R Z3940 u15 15) u79 79),Z558⟩,⟨(R u84 Z953 84),(R u45 Z2330 45),Z4121,(R u84 Z953 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2748 u119 119) u125 125),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z275,(R u98 Z1839 98),(R u126 Z3221 126),Z275⟩,⟨Z616,(R u98 Z2151 98),(R (R Z3972 u15 15) u79 79),Z616⟩,⟨Z1023,(R (R Z2460 u47 47) u176 176),Z4165,Z1023⟩,⟨(R u84 Z1428 84),(R u63 Z2821 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1943 98),(R u63 Z3272 63),(R Z350 u79 79)⟩,⟨Z723,(R u111 Z2209 111),Z4044,Z723⟩,⟨(R Z1176 u95 95),(R Z2619 u179 179),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1490,(R Z2934 u185 185),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z447 65),(R u111 Z2002 111),Z3913,(R u65 Z447 65)⟩,⟨Z820,Z2261,Z4070,Z820⟩,⟨(R u84 Z1225 84),(R u84 Z2682 84),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1631 u31 31) u160 160),(R (R Z3015 u90 90) u114 114),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1656 u95 95) u128 128),(R u63 Z3029 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z498,Z2021,(R (R Z3919 u15 15) u79 79),Z498⟩,⟨(R Z825 u79 79),Z2268,Z4077,(R Z825 u79 79)⟩,⟨Z1235,(R u84 Z2693 84),Z1235,Z1235⟩⟩,⟨⟨(R u84 Z187 84),(R Z1794 u97 97),(R (R Z3118 u123 123) u128 128),(R u84 Z187 84)⟩,⟨(R Z564 u79 79),Z2060,Z3952,(R Z564 u79 79)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u126 Z2374 126),Z4138,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z2781 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u45 Z1866 45),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z300⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2160 98),(R (R Z3979 u15 15) u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨Z1069,(R u111 Z2468 111),Z1069,Z1069⟩,⟨Z1439,Z2869,Z1439,Z1439⟩⟩,⟨⟨Z401,Z1955,Z3868,Z401⟩,⟨Z792,Z2230,Z4050,Z792⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z1182,Z1182⟩,⟨Z1500,Z2948,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1736 98),(R u63 Z3036 63),(R u65 Z126 65)⟩,⟨Z522,Z2043,Z3928,Z522⟩,⟨Z917,Z2275,Z4110,Z917⟩,⟨Z1277,(R Z2722 u181 181),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1801 34),(R u63 Z3135 63),(R u65 Z227 65)⟩,⟨Z603,(R u45 Z2076 45),Z3959,Z603⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u127 (R u111 Z2416 111) 127),Z4155,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1400,(R (R Z2802 u86 86) u114 114),Z1400,Z1400⟩⟩,⟨⟨Z332,(R (R Z1900 u97 97) u109 109),(R u63 Z3237 63),Z332⟩,⟨Z704,(R (R Z2191 u47 47) u171 171),Z4028,Z704⟩,⟨Z1129,Z2499,Z1129,Z1129⟩,⟨(R (R Z1469 u31 31) u157 157),Z2901,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z405,(R (R Z1983 u47 47) u167 167),Z3900,Z405⟩,⟨Z797,Z2252,Z4059,Z797⟩,⟨Z1202,(R (R Z2646 u119 119) u123 123),Z1202,Z1202⟩,⟨(R u126 Z1536 126),(R (R Z2961 u123 123) u125 125),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1763,(R Z3092 u188 188),(R u65 Z130 65)⟩,⟨Z547,Z2052,Z3935,Z547⟩,⟨(R u84 Z950 84),(R (R (R u45 Z2300 45) u47 47) u173 173),Z4118,(R u84 Z950 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2736,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1829 98),(R u63 Z3139 63),(R u65 Z237 65)⟩,⟨Z613,(R (R Z2112 u97 97) u109 109),(R (R Z3966 u15 15) u79 79),Z613⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2456 u47 47) u176 176),Z4160,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u84 Z1425 84),(R u63 Z2815 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨Z345,(R u98 Z1937 98),(R u63 Z3269 63),Z345⟩,⟨Z716,(R u111 Z2201 111),Z4038,Z716⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1478,(R (R Z2910 u119 119) u128 128),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z441 65),Z1991,Z3906,(R u65 Z441 65)⟩,⟨Z817,Z2257,Z4063,Z817⟩,⟨Z1216,Z2679,Z1216,Z1216⟩,⟨(R (R Z1628 u31 31) u160 160),Z2994,(R (R Z1628 u31 31) u160 160),(R (R Z1628 u31 31) u160 160)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z1782,Z3111,(R u84 Z177 84)⟩,⟨(R Z559 u79 79),Z2056,Z3944,(R Z559 u79 79)⟩,⟨Z960,(R u45 Z2333 45),Z4122,Z960⟩,⟨Z1370,(R (R Z2750 u119 119) u125 125),Z1370,Z1370⟩⟩,⟨⟨Z288,(R u98 Z1840 98),(R u126 Z3222 126),Z288⟩,⟨Z617,(R u98 Z2152 98),(R (R Z3975 u15 15) u79 79),Z617⟩,⟨Z1038,(R u111 Z2462 111),Z1038,Z1038⟩,⟨(R u84 Z1429 84),(R u63 Z2823 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1944 98),(R u63 Z3273 63),(R Z351 u79 79)⟩,⟨Z777,(R u111 Z2214 111),Z4045,Z777⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2620 u179 179),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2935 u185 185),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2007 u119 119),Z3914,(R u65 Z449 65)⟩,⟨Z821,Z2262,Z4073,Z821⟩,⟨(R u84 Z1226 84),(R u84 Z2683 84),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1646,(R u63 Z3019 63),Z1646,Z1646⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
