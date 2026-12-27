import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2563618 : Store4 := (node (node (node (node (node (lf 90119) (lf 103916399583387) (lf 1711436585662906428) (lf 16912449614)) (node (lf 12013756563) (lf 99740291233316286277107722) (lf 3195211) (lf 12013756563)) (node (lf 53328528793629) (lf 53332287348809) (lf 9664225296) (lf 53328528793629)) (node (lf 12685025453) (lf 13060808269526108487714) (lf 16241279011) (lf 12685025453))) (node (node (lf 11208351879) (lf 68723839311901) (lf 3514795) (lf 133055940280416)) (node (lf 100615582834835) (lf 1504246261309063182) (lf 3375457) (lf 100615582834835)) (node (lf 123705863905425) (lf 1558295504352788506) (lf 10201251864) (lf 123705863905425)) (node (lf 62126769446929) (lf 1630362445917470794) (lf 16912449582) (lf 62126769446929))) (node (node (lf 11476885643) (lf 811075) (lf 3260709) (lf 11476885643)) (node (lf 50029859676187) (lf 123709085556881) (lf 3457387) (lf 50029859676187)) (node (lf 100616656707719) (lf 123709890977997) (lf 10469851164) (lf 100616656707719)) (node (lf 7852204085) (lf 7852679267) (lf 12482953274) (lf 7852204085))) (node (node (lf 43433863667727) (lf 5973286983) (lf 3359035) (lf 43433863667727)) (node (lf 1286173) (lf 14832804051) (lf 3342711) (lf 1286173)) (node (lf 90067113590792198824411146) (lf 9298167940976811344028) (lf 868382) (lf 90067113590792198824411146)) (node (lf 12282380438) (lf 16980549813) (lf 16912449600) (lf 12282380438)))) (node (node (node (lf 1138823) (lf 103366643761306) (lf 139104597410012) (lf 868438)) (node (lf 117108525703317) (lf 6241787981) (lf 3408207) (lf 117108525703317)) (node (lf 35736342749201) (lf 15101272277) (lf 123154966773776) (lf 35736342749201)) (node (lf 1360113478899417126) (lf 893029) (lf 12214255662) (lf 1360113478899417126))) (node (node (lf 84122371432583) (lf 139100906021037) (lf 3457297) (lf 16912449637)) (node (lf 88520954929301) (lf 53331750412365) (lf 3514795) (lf 88520954929301)) (node (lf 417827) (lf 120960977551514) (lf 10201464856) (lf 417827)) (node (lf 102816619602099) (lf 1941613) (lf 12214452278) (lf 102816619602099))) (node (node (lf 86321394720907) (lf 630857) (lf 3211559) (lf 86321394720907)) (node (lf 32437673615371) (lf 50033618231379) (lf 3285391) (lf 32437673615371)) (node (lf 3825541159) (lf 121510733455517) (lf 286750) (lf 3825541159)) (node (lf 16443154611) (lf 134156727894226) (lf 12483117114) (lf 16443154611))) (node (node (lf 6493974569610265067656) (lf 7047159881) (lf 3350935) (lf 6493974569610265067656)) (node (lf 103914654638235) (lf 16443482325) (lf 3375485) (lf 103914654638235)) (node (lf 1417261) (lf 1585320401323098192) (lf 376867) (lf 1417261)) (node (lf 35737953558569) (lf 942135) (lf 15033172035) (lf 35737953558569)))) (node (node (node (lf 1335443) (lf 35738222026797) (lf 1139544861982818492) (lf 123159932829786)) (node (lf 17044108140563) (lf 15906480331) (lf 3293521) (lf 17044108140563)) (node (lf 35736342732817) (lf 123709622395033) (lf 138548129792016) (lf 35736342732817)) (node (lf 1450033) (lf 1908903) (lf 639022) (lf 1450033))) (node (node (lf 2885804043) (lf 1135011022027194524) (lf 3408159) (lf 16912449648)) (node (lf 119307817394325) (lf 62128917192783) (lf 3309923) (lf 119307817394325)) (node (lf 1466531) (lf 68725987057755) (lf 100066027552796) (lf 1466531)) (node (lf 133603213631667) (lf 110016824868412175078228012) (lf 12214640694) (lf 133603213631667))) (node (node (lf 112711552966797) (lf 1745101) (lf 3359023) (lf 112711552966797)) (node (lf 120407060603027) (lf 133055135768722) (lf 3482023) (lf 120407060603027)) (node (lf 7046897705) (lf 139103322218709) (lf 12482723870) (lf 7046897705)) (node (lf 3825655859) (lf 2007157) (lf 548928) (lf 3825655859))) (node (node (lf 1812127763) (lf 15638143177) (lf 3506497) (lf 1812127763)) (node (lf 17044242358287) (lf 5973401623) (lf 3383707) (lf 17044242358287)) (node (lf 3288702989) (lf 123709890961569) (lf 12483584058) (lf 3288702989)) (node (lf 11511025036863824265240) (lf 16376463576) (lf 16912449603) (lf 11511025036863824265240)))) (node (node (node (lf 4764852231) (lf 35738221977629) (lf 3293443) (lf 138553095848026)) (node (lf 47830836371475) (lf 14832738445) (lf 3473755) (lf 47830836371475)) (node (lf 53330676293649) (lf 1794139) (lf 100065759117336) (lf 53330676293649)) (node (lf 62126769446959) (lf 1621353596925313064) (lf 827438) (lf 62126769446959))) (node (node (lf 10403029131) (lf 1441187618644951072) (lf 3522847) (lf 10403029131)) (node (lf 1269787) (lf 62127843418129) (lf 3309929) (lf 1269787)) (node (lf 1482925) (lf 68725987057741) (lf 10469621788) (lf 1482925)) (node (lf 4094074931) (lf 1657386792527921200) (lf 138550679928886) (lf 4094074931))) (node (node (lf 43432789794827) (lf 47834057990151) (lf 3522863) (lf 43432789794827)) (node (lf 120409073868947) (lf 5973385237) (lf 3309941) (lf 120409073868947)) (node (lf 58827026571307) (lf 139103322218653) (lf 704542) (lf 58827026571307)) (node (lf 3691405335) (lf 16443662549) (lf 15033172032) (lf 3691405335))) (node (node (lf 10134659219) (lf 58829174300683) (lf 3227973) (lf 10134659219)) (node (lf 1318945) (lf 12617969311018801217558) (lf 9664053264) (lf 1318945)) (node (lf 11879686315) (lf 123709823778976) (lf 14630469667) (lf 11879686315)) (node (lf 1414163272302936090) (lf 1900760) (lf 827470) (lf 1414163272302936090))))) (node (node (node (node (lf 155655) (lf 102816351084699) (lf 1711436585126035516) (lf 14630469718)) (node (lf 14161240211) (lf 120410282221707) (lf 3244363) (lf 14161240211)) (node (lf 18144022437905) (lf 53332287348761) (lf 9664315408) (lf 18144022437905)) (node (lf 12684992653) (lf 16242204834) (lf 16241680498) (lf 12684992653))) (node (node (lf 11208417415) (lf 103916399665309) (lf 3547567) (lf 138553498501216)) (node (lf 100615582834823) (lf 1504246261309030414) (lf 3408225) (lf 100615582834823)) (node (lf 88521156264080) (lf 120410684874907) (lf 119856968712216) (lf 88521156264080)) (node (lf 11879678120) (lf 1630362445917470762) (lf 102266795671606) (lf 11879678120))) (node (node (lf 13624369291) (lf 598083) (lf 3309861) (lf 13624369291)) (node (lf 50031738724379) (lf 123709085524113) (lf 3506539) (lf 50031738724379)) (node (lf 12282306727) (lf 139103322218715) (lf 10469900316) (lf 12282306727)) (node (lf 7852236853) (lf 7852679219) (lf 119859250413626) (lf 7852236853))) (node (node (lf 9597698182) (lf 4899528713) (lf 3391803) (lf 9597698182)) (node (lf 85835946946058649289785356) (lf 16443416787) (lf 3449251) (lf 85835946946058649289785356)) (node (lf 90068884532266470469812234) (lf 9298167940976811278492) (lf 917534) (lf 90068884532266470469812234)) (node (lf 100617260679318) (lf 16443416757) (lf 639043) (lf 100617260679318)))) (node (node (node (lf 1335431) (lf 102816283967642) (lf 139104597409980) (lf 917590)) (node (lf 954862087250813074) (lf 5436448781) (lf 3457359) (lf 954862087250813074)) (node (lf 53328528793617) (lf 123709622493337) (lf 9664544784) (lf 53328528793617)) (node (lf 1360113478899417102) (lf 958565) (lf 12482723886) (lf 1360113478899417102))) (node (node (lf 110511187435657) (lf 139100906021021) (lf 3375389) (lf 917610)) (node (lf 119307280507029) (lf 62127843434573) (lf 3539297) (lf 119307280507029)) (node (lf 811043) (lf 120410617757850) (lf 133051108442136) (lf 811043)) (node (lf 133602945179827) (lf 68727060930667) (lf 12214517814) (lf 133602945179827))) (node (node (lf 112709673787531) (lf 696393) (lf 3162411) (lf 112709673787531)) (node (lf 50029859659787) (lf 133605361361107) (lf 3375473) (lf 50029859659787)) (node (lf 7046766631) (lf 139103053766861) (lf 1335326) (lf 7046766631)) (node (lf 16443220149) (lf 134156727894194) (lf 12483166266) (lf 16443220149))) (node (node (lf 7674638247921714299016) (lf 14564270279) (lf 3375425) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 16443416725) (lf 3391869) (lf 6936696433977169445004)) (node (lf 4094009387) (lf 1585320401323098144) (lf 1335342) (lf 4094009387)) (node (lf 35737953558553) (lf 712759) (lf 868419) (lf 35737953558553)))) (node (node (node (lf 89070240874630) (lf 35738222026781) (lf 1139544861982818492) (lf 14630559834)) (node (lf 30238650343447) (lf 14832771277) (lf 3424599) (lf 30238650343447)) (node (lf 53330676293661) (lf 15101272217) (lf 85772107743256) (lf 53330676293661)) (node (lf 35737416622125) (lf 1859751) (lf 704558) (lf 35737416622125))) (node (node (lf 5033287691) (lf 1441187618913452080) (lf 3440927) (lf 138554706460786)) (node (lf 972865490711134356) (lf 53331750412305) (lf 3342691) (lf 972865490711134356)) (node (lf 1859747) (lf 53332555816989) (lf 102265050841116) (lf 1859747)) (node (lf 133602945163411) (lf 139104127393965) (lf 12214681654) (lf 133602945163411))) (node (node (lf 25840603766799) (lf 14228750536) (lf 3408175) (lf 25840603766799)) (node (lf 102814874558603) (lf 1744981) (lf 3506545) (lf 102814874558603)) (node (lf 15637749927) (lf 123709890928797) (lf 524318) (lf 15637749927)) (node (lf 3825655847) (lf 68727329415253) (lf 639040) (lf 3825655847))) (node (node (lf 3422740499) (lf 8560262142083443769480) (lf 3522881) (lf 3422740499)) (node (lf 1288047087694594070) (lf 5839151175) (lf 83572547584016) (lf 1288047087694594070)) (node (lf 7315267629) (lf 123709890896033) (lf 1335360) (lf 7315267629)) (node (lf 1531963) (lf 1999080) (lf 704590) (lf 1531963)))) (node (node (node (lf 2617434119) (lf 68723839311925) (lf 3326211) (lf 15033213024)) (node (lf 30238650327047) (lf 44535523139655) (lf 3539291) (lf 30238650327047)) (node (lf 88521223381137) (lf 1558296054712647754) (lf 102264782405656) (lf 88521223381137)) (node (lf 62125695688721) (lf 1908937) (lf 868398) (lf 62125695688721))) (node (node (lf 11476770955) (lf 581699) (lf 3178789) (lf 11476770955)) (node (lf 17044376608787) (lf 62128917192777) (lf 3342697) (lf 17044376608787)) (node (lf 98967590600866) (lf 68725987057693) (lf 10469687324) (lf 98967590600866)) (node (lf 7852171315) (lf 1657386792527724592) (lf 12482773050) (lf 7852171315))) (node (node (lf 43433863536651) (lf 13423403142) (lf 3162419) (lf 43433863536651)) (node (lf 120409073868939) (lf 7852499029) (lf 3342709) (lf 120409073868939)) (node (lf 58827831877675) (lf 139103053717661) (lf 14630469662) (lf 58827831877675)) (node (lf 3691307031) (lf 16443662517) (lf 868416) (lf 3691307031))) (node (node (lf 10403111059) (lf 58829979607051) (lf 3293509) (lf 10403111059)) (node (lf 18144022470681) (lf 1777753) (lf 100065222246416) (lf 18144022470681)) (node (lf 12684992683) (lf 123709555343520) (lf 15033720928) (lf 12684992683)) (node (lf 1414162721943142426) (lf 2072701) (lf 868430) (lf 1414162721943142426))))) (node (node (node (node (lf 548871) (lf 103366643826858) (lf 139104664527069) (lf 15033172054)) (node (lf 14161436819) (lf 13691871370) (lf 3342667) (lf 14161436819)) (node (lf 35736342749209) (lf 53332287332377) (lf 9664380944) (lf 35736342749209)) (node (lf 15906349229) (lf 827491) (lf 16912449571) (lf 15906349229))) (node (node (lf 13355901063) (lf 139100906021045) (lf 3383707) (lf 917605)) (node (lf 83573018345606) (lf 1504245711217672206) (lf 3473761) (lf 83573018345606)) (node (lf 319523) (lf 120960977617098) (lf 123155503644696) (lf 319523)) (node (lf 1466419) (lf 1630362445917274154) (lf 12214337590) (lf 1466419))) (node (node (lf 13624500363) (lf 630851) (lf 3326245) (lf 13624500363)) (node (lf 32437673615379) (lf 114912656949392) (lf 3539307) (lf 32437673615379)) (node (lf 12282290311) (lf 123709890977949) (lf 133051376877596) (lf 12282290311)) (node (lf 12685058227) (lf 134706483716275) (lf 123157785346106) (lf 12685058227))) (node (node (lf 1187857) (lf 5973352521) (lf 3473723) (lf 1187857)) (node (lf 85837127663781805736280084) (lf 16443449557) (lf 3187075) (lf 85837127663781805736280084)) (node (lf 102815948431499) (lf 1843297) (lf 16241279006) (lf 102815948431499)) (node (lf 12282282134) (lf 1135041812513849524) (lf 704579) (lf 12282282134)))) (node (node (node (lf 1204363) (lf 1548349) (lf 139104597278908) (lf 16241279062)) (node (lf 954862087519248530) (lf 14027432139) (lf 3490127) (lf 954862087519248530)) (node (lf 53330676293663) (lf 14564368537) (lf 9664593936) (lf 53330676293663)) (node (lf 1360113478899384334) (lf 1908963) (lf 524334) (lf 1360113478899384334))) (node (node (lf 1138699) (lf 139100905971869) (lf 3391773) (lf 16912449642)) (node (lf 119307817394327) (lf 53331750412361) (lf 3162467) (lf 119307817394327)) (node (lf 1368227) (lf 1810525) (lf 10469228572) (lf 1368227)) (node (lf 133603213615283) (lf 62129722712141) (lf 119858981978166) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 11953940565911115726914) (lf 3244331) (lf 95118293049483)) (node (lf 50031738740763) (lf 133605361344659) (lf 3408241) (lf 50031738740763)) (node (lf 3825606697) (lf 121510733389981) (lf 376862) (lf 3825606697)) (node (lf 16443154581) (lf 134156727763122) (lf 133053390143546) (lf 16443154581))) (node (node (lf 7674638256168252850316) (lf 14564335817) (lf 3408193) (lf 7674638256168252850316)) (node (lf 8117414157133615939724) (lf 5973401683) (lf 3416479) (lf 8117414157133615939724)) (node (lf 7315234859) (lf 1585320401323032608) (lf 12214255651) (lf 7315234859)) (node (lf 35737953542169) (lf 205616325509174) (lf 917571) (lf 35737953542169)))) (node (node (node (lf 1105927) (lf 68723839311931) (lf 3162371) (lf 14630600794)) (node (lf 47830836387863) (lf 15906513101) (lf 3359067) (lf 47830836387863)) (node (lf 35736342700049) (lf 14564270233) (lf 10200793112) (lf 35736342700049)) (node (lf 35737416622121) (lf 127558517047462) (lf 14630469678) (lf 35737416622121))) (node (node (lf 2885902347) (lf 1441187618913452064) (lf 3473695) (lf 2885902347)) (node (lf 972865490711134344) (lf 62127843434513) (lf 3178857) (lf 972865490711134344)) (node (lf 368681) (lf 68725718605853) (lf 10469507100) (lf 368681)) (node (lf 8929061900174174208146) (lf 15906472108) (lf 12214730806) (lf 8929061900174174208146))) (node (node (lf 43432789811215) (lf 1630279) (lf 3457327) (lf 43432789811215)) (node (lf 120407060603019) (lf 6241853525) (lf 3539313) (lf 120407060603019)) (node (lf 15637815465) (lf 139103322218701) (lf 548894) (lf 15637815465)) (node (lf 3825655831) (lf 13724904574675183108148) (lf 704576) (lf 3825655831))) (node (node (lf 3422773267) (lf 1663051) (lf 3178821) (lf 3422773267)) (node (lf 1288047087694594062) (lf 5839151127) (lf 85771570872336) (lf 1288047087694594062)) (node (lf 7315365933) (lf 123709823844560) (lf 1335374) (lf 7315365933)) (node (lf 1414163272303001642) (lf 1999064) (lf 14630469710) (lf 1414163272303001642)))) (node (node (node (lf 10134560903) (lf 35738221912093) (lf 3350935) (lf 15033253984)) (node (lf 47830836371463) (lf 44535523139599) (lf 3244381) (lf 47830836371463)) (node (lf 123705863938201) (lf 1558296054712647706) (lf 10201071640) (lf 123705863938201)) (node (lf 62126769446957) (lf 1908905) (lf 917550) (lf 62126769446957))) (node (node (lf 10403045515) (lf 614467) (lf 3195173) (lf 10403045515)) (node (lf 17044376608779) (lf 62127843385361) (lf 3359083) (lf 17044376608779)) (node (lf 1368103) (lf 105180088500219139439820828) (lf 119857237147676) (lf 1368103)) (node (lf 4094107701) (lf 1657386792259289136) (lf 12482797626) (lf 4094107701))) (node (node (lf 43432789794823) (lf 1646665) (lf 3326259) (lf 43432789794823)) (node (lf 837755303000948874) (lf 7852433429) (lf 3211639) (lf 837755303000948874)) (node (lf 58827831894059) (lf 139103053652125) (lf 15033171998) (lf 58827831894059)) (node (lf 100617327796375) (lf 139104664576181) (lf 917568) (lf 100617327796375))) (node (node (lf 12013723795) (lf 99739700883462732043010058) (lf 3342661) (lf 12013723795)) (node (lf 18144022470673) (lf 53332287348821) (lf 102264245534736) (lf 18144022470673)) (node (lf 11611234445) (lf 1013430876934635680) (lf 917539) (lf 11611234445)) (node (lf 103916399648939) (lf 1711436585663037532) (lf 917582) (lf 103916399648939))))) (node (node (node (node (lf 9518817198302440800262) (lf 103366643826842) (lf 139104664395965) (lf 827478)) (node (lf 15944596496403) (lf 1679437) (lf 3359055) (lf 15944596496403)) (node (lf 53328528793625) (lf 53332287234073) (lf 119856431841296) (lf 53328528793625)) (node (lf 8707709976289488486540) (lf 860261) (lf 16912769148) (lf 8707709976289488486540))) (node (node (lf 1122313) (lf 103916399599773) (lf 3293453) (lf 16241279077)) (node (lf 1253401) (lf 1712209) (lf 3490145) (lf 1253401)) (node (lf 352291) (lf 120960977617050) (lf 10201374744) (lf 352291)) (node (lf 92487031301390908245950482) (lf 1630361895557480490) (lf 12214362166) (lf 92487031301390908245950482))) (node (node (lf 9887797121270329483274) (lf 696387) (lf 3162407) (lf 9887797121270329483274)) (node (lf 50029859659795) (lf 1728595) (lf 3342701) (lf 50029859659795)) (node (lf 3288670247) (lf 139103053766869) (lf 138548935098396) (lf 3288670247)) (node (lf 12148170901) (lf 134706483585203) (lf 12483076154) (lf 12148170901))) (node (node (lf 82209907429036952849072136) (lf 7047094345) (lf 3522875) (lf 82209907429036952849072136)) (node (lf 85837127663781805736280076) (lf 14564368533) (lf 3219847) (lf 85837127663781805736280076)) (node (lf 94569476931722) (lf 53332555800657) (lf 16912449566) (lf 94569476931722)) (node (lf 100617260679318) (lf 942167) (lf 14630469699) (lf 100617260679318)))) (node (node (node (lf 1335435) (lf 35738222026805) (lf 139104060407996) (lf 16912449622)) (node (lf 1237015) (lf 14832738507) (lf 3539279) (lf 1237015)) (node (lf 35736342732825) (lf 15101272265) (lf 133050571571216) (lf 35736342732825)) (node (lf 1360112928808026126) (lf 15638225063) (lf 548910) (lf 1360112928808026126))) (node (node (lf 1812062219) (lf 139100905906333) (lf 3359007) (lf 16241279088)) (node (lf 119307280507017) (lf 62127843434569) (lf 3195235) (lf 119307280507017)) (node (lf 1400995) (lf 53332555817037) (lf 10469359644) (lf 1400995)) (node (lf 102816619585683) (lf 68727060930637) (lf 123157516910646) (lf 102816619585683))) (node (node (lf 112710479126669) (lf 1679561) (lf 3326251) (lf 112710479126669)) (node (lf 102814874558611) (lf 119860996235410) (lf 3457393) (lf 102814874558611)) (node (lf 7046832169) (lf 139103053766813) (lf 12214255646) (lf 7046832169)) (node (lf 1499191) (lf 133605831098546) (lf 138550948364346) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 15638077641) (lf 3473729) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 5973401671) (lf 3539325) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 1585320401054597152) (lf 12482723875) (lf 4094042157)) (node (lf 35737953443865) (lf 16443580633) (lf 16241279043) (lf 35737953443865)))) (node (node (node (lf 2617368583) (lf 68723570860061) (lf 3187075) (lf 14630649946)) (node (lf 47832447000599) (lf 15906611405) (lf 3391835) (lf 47832447000599)) (node (lf 53330676293657) (lf 1008925627771322520) (lf 10200924184) (lf 53330676293657)) (node (lf 35737416622097) (lf 1908841) (lf 15033172014) (lf 35737416622097))) (node (node (lf 5033385995) (lf 1441187618913386528) (lf 3490079) (lf 5033385995)) (node (lf 972865490711117960) (lf 62128917192781) (lf 3211625) (lf 972865490711117960)) (node (lf 10773348927599370633250) (lf 68725987057749) (lf 10469531676) (lf 10773348927599370633250)) (node (lf 3825639475) (lf 1657386792527921232) (lf 133053121708086) (lf 3825639475))) (node (node (lf 43433863553039) (lf 47834058006599) (lf 3506479) (lf 43433863553039)) (node (lf 120409073885339) (lf 7852466261) (lf 3277173) (lf 120409073885339)) (node (lf 1400875) (lf 123709890863261) (lf 639006) (lf 1400875)) (node (lf 3691405351) (lf 16980549875) (lf 14630469696) (lf 3691405351))) (node (node (lf 5570256915) (lf 58829979639883) (lf 3195205) (lf 5570256915)) (node (lf 1288047087694561294) (lf 5839052823) (lf 9663922192) (lf 1288047087694561294)) (node (lf 7315234829) (lf 123709823844512) (lf 704547) (lf 7315234829)) (node (lf 1414163272303001626) (lf 16376463576) (lf 15033172046) (lf 1414163272303001626)))) (node (node (node (lf 10134610055) (lf 68723839311917) (lf 3482023) (lf 15033303136)) (node (lf 47832447049751) (lf 1504246261309063238) (lf 3318163) (lf 47832447049751)) (node (lf 123705863938193) (lf 1558296054712582170) (lf 10201186328) (lf 123705863938193)) (node (lf 62126769446953) (lf 59930564976683) (lf 16241279022) (lf 62126769446953))) (node (node (lf 11476787339) (lf 680003) (lf 3227941) (lf 11476787339)) (node (lf 32437673631771) (lf 101553310987325458780586000) (lf 3391851) (lf 32437673631771)) (node (lf 10846928731713944436742) (lf 123709890978005) (lf 123155772080156) (lf 10846928731713944436742)) (node (lf 3825639445) (lf 1990771) (lf 12482887738) (lf 3825639445))) (node (node (lf 43433863536647) (lf 5436416071) (lf 3211577) (lf 43433863536647)) (node (lf 981870491076804746) (lf 14564368595) (lf 3252619) (lf 981870491076804746)) (node (lf 58827831861259) (lf 8265136760400524181660) (lf 827422) (lf 58827831861259)) (node (lf 12282380454) (lf 16980549845) (lf 16241279040) (lf 12282380454))) (node (node (lf 14161207443) (lf 99740291179273090748661770) (lf 3162443) (lf 14161207443)) (node (lf 35736342749213) (lf 48934106603545) (lf 9664200720) (lf 35736342749213)) (node (lf 15906218155) (lf 1859683) (lf 1335408) (lf 15906218155)) (node (lf 103916399648923) (lf 1711436585663037500) (lf 16241279054) (lf 103916399648923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16321d8c3890761 0x13fa31ac19b0342 0x18de31a84f90332 0x94a31cc2b1053d) (w 0x13c4217463b84da 0x11aa31ec46b085f 0x18f411b463f89e2 0x190e06680f28c83)) (q (w 0x11c2239c42308e5 0x191621b82390842 0x1142323c0cd0b89 0x4341b7464989e2) (w 0x193621784a08c97 0x13c4230464f81ee 0x11ec24f844288c3 0x194e1268651826e))) (q (q (w 0x18ea32ac63f08a1 0x13c4265463b851a 0x10e621184388caf 0x8e232cc6490995) (w 0xccc2a1465b8332 0x134421a465d8c2e 0x84c2a1465f88aa 0x198e06680f48cc3)) (q (w 0x5740c54665821a 0x19a62a685510ccf 0x142608681090a11 0x69c21d84e508b5) (w 0x197c07a445b826e 0x19b6230846a8cd7 0x175c2ec83430bc1 0x107c22a818c8cdf)))) (q (q (q (w 0x18ea338c0f7086a 0xc9c1bb837905be 0x137c23c463b8652 0xcf619e824d093a) (w 0x127611b863d01ed 0x183a31ec3eb0b49 0x129a339c5b907d6 0x19de23886758952)) (q (w 0x1344245467986da 0x1094228818c8917 0x19ee11b845188d6 0x128421284870545) (w 0x1236254848c8cfb 0x19341b6467f88ae 0x13ac276846c8d03 0x108423882368d07))) (q (q (w 0x13c424a4685894e 0x118a344c4a10d0f 0x1a2e218846389da 0x16b2346c68709d1) (w 0x4a347c60307d6 0x15ec00945738ae6 0x15c62b880128af7 0xd461aa835104a5)) (q (w 0x1594348c3e70ab1 0x115620f84548d27 0x124a34ac1a503ed 0x108c26a449389c6) (w 0x18f42ea44e3877a 0x153c1f585588c7b 0x1a6621184588d2f 0x13aa34dc34b04a5))))) (q (q (q (q (w 0x108421b44eb89da 0x54e0a9813a8843 0x4dc22f84e70879 0x1a7623a824c886f) (w 0x11122c3c5870275 0x194220ec137083a 0xfd20dfc24d037e 0x1946189844587ae)) (q (w 0xfd41fc83db02a5 0x1041024153825a 0xf9c2ef469f840e 0xf9c31046a18baa) (w 0xf2a352c6050d47 0x13c424346a787ae 0x125a355c4a10d53 0x122c21a46ad89da))) (q (q (w 0x1ac607b82a30d5f 0x1ace10a82130a8d 0x1ad62a282130b99 0x1ade29782210b41) (w 0x7c2322c64501ed 0x15ac0094437886e 0x15d62ba80128ad7 0x184235cc41f099d)) (q (w 0x1aee29f8623066a 0x7e2278c4f10979 0x12f235ec21702ba 0x12f61d183b90cae) (w 0xc9c195828f0509 0x1b0627884e88d7f 0x10ec361c4e50829 0x8da362c137000e)))) (q (q (q (w 0x1a363c18b0caa 0x133220ac417082a 0x13b4229441789d6 0x1b2e33681f88d93) (w 0x13a2211c42308cd 0x84c2e9446788c2 0x121e32b84868d9b 0x107e267841f08dd)) (q (w 0x13021a3c3470d35 0x5741d244c189a2 0x195e27684be899f 0x12fa32cc6590315) (w 0x139423f44bf8d92 0x11fe126827d08ea 0x1a6e2ce81970a19 0x18dc34d46c98332))) (q (q (w 0x1b3e1d584028d37 0x94a368c3ab0775 0x85c29a46d38682 0x1b5e18782528dab) (w 0x1b4a36cc15d0b75 0xe5c1fc433f867e 0x116627184588da7 0x109621284e90805)) (q (w 0x93400386c308e9 0x1b0e0d881e689c7 0xa4e1bd829306ed 0x96a36dc1b10415) (w 0x1a141b5426b84d6 0xd8412883628d0b 0xd8e25484d286c3 0x1032254c1b103c1)))))) (q (q (q (q (q (w 0x14c27d46dd8686 0x19341b546df8b12 0xa3c19346e181e6 0x25407946e38656) (w 0x1b9e0d883ce8dcb 0x3d2374c4ed0861 0x1a2c0fc46eb8d16 0x1bbe05f86e50ddb)) (q (w 0xa12378c1850811 0x10e19383250086 0x1252379c2210469 0xe82212c31b084a) (w 0x1ba424b46f58756 0xc441858252892f 0xc2618486d68dd3 0x1b5e13b80c1063d))) (q (q (w 0x1bde0e481cb0409 0x3d437cc64d06dd 0xace02a82b30df7 0xc7a37ec0bf01e5) (w 0x1a241b546ff8662 0xd8c2534689863a 0xa8435780f686c7 0x1c06089858c894f)) (q (w 0x14ba381c6f901e5 0x11f412647058456 0x163410a858a88fb 0x193632680f28e0f) (w 0x1c261db836306d1 0x11d2385c2b10775 0x11d612684ad09ca 0xfe2386c07f03c1)))) (q (q (q (w 0x11e4126470f873a 0xf2c04282ce88f3 0xedc20b83fc8e23 0x1c561eb84088e27) (w 0x13e238bc0cd03f5 0xa9c15a8379023e 0xf6c0d583cc8e33 0x1c6e1e883fc8357)) (q (w 0xdb223dc47b0499 0x1c142c546ab8d56 0xdba382c0cd0182 0xc341fa467d8cfa) (w 0xcae06d832a8e3b 0x125611a863f0929 0x6d231fc05501e9 0x4cc1c141b58262))) (q (q (w 0x59e09781668707 0x9fa140c23d0501 0x8f413e427f847a 0x58e093816284fb) (w 0xf521ccc3870731 0x4a40d343d58716 0x5860938160834f 0xe0209fc125027d)) (q (w 0x4a422d412b8256 0x106620c80068703 0x4da003c41b000d 0x10f409b441b8876) (w 0x10f621f81368877 0x4da21fc441026d 0x11dc12641378886 0x110626e83ec849b))))) (q (q (q (q (w 0x10b21f6c4e107d9 0x1344214442d89da 0x110e27284ac8853 0x112a223c4e5088d) (w 0x139c257444b89ca 0x11de273848088b7 0x93221dc4e70875 0x137c21e424d89ce)) (q (w 0x11e626f8478887b 0x109a21fc4c9087d 0x127c2484427893e 0x106624f84188903) (w 0x113a23dc49f08f5 0x11a422e444f88d2 0x1e234800688bb 0x4a096c12d0025))) (q (q (w 0x4bc00941338266 0x4c60988012825f 0x4a234c54b0025 0x15fc00944918b06) (w 0x2e005813a8027 0x4ea007c00f0275 0x90409540118022 0x3ec377412b870a)) (q (w 0xace08582b28277 0x127e007800b0261 0x1632256c2130469 0x5ec11844af8442) (w 0x81c0bd81668463 0x20c268c20b0993 0x4f40f244dd801a 0x13e402a859089bf)))) (q (q (q (w 0x3dc37e852f023e 0xf3a270c0f9012a 0x3d2272c3cb05c6 0x13b615284e78d5e) (w 0x152e26586350775 0xed22bfc4970641 0x1bd22c1c40d030a 0x26400346ef8d82)) (q (w 0x107204cc0f7013a 0x1adc11b471f843e 0x100c346831e8e43 0x1c8e10b83350186) (w 0x1c9610a841f046d 0x94c393c3d907e9 0x12bc20147298612 0x153436b868709d2))) (q (q (w 0xd5c297832d0756 0x1aa42a544af8b3a 0xeac2a680550542 0xa9c16084f90b3a) (w 0x1ca413b84af06ea 0xb3a257c5910b36 0x1c259407f80fe 0x164048854b8256)) (q (w 0x3d407986f500ba 0x126c24c84390982 0xcd406086d701f6 0x47c1bc409184ee) (w 0x129a260c3570582 0x130427c80550206 0x24429783570e32 0xc4c28b8593012a))))))) (q (q (q (q (q (q (w 0x16741df85690b1e 0xffa048c59b04ee 0x2442a64417882e 0x1902048c4af0e52) (w 0x2442c844a7842a 0x12be37581f88123 0x3c008800b0ad5 0x1bae16383cc8daf)) (q (w 0x7dc07180870701 0xe8c13d8161008e 0x109c297812b0742 0x4dc08f84430896) (w 0x18d40ce81ed0836 0x8d41f5814d0c6e 0x118c32b846b046e 0x3cc218842f085a))) (q (q (w 0x15a42cc80950e0a 0x15342c680f9041a 0xdd41bc83130a2e 0x10341d482950b3a) (w 0xefc2c983d70e2a 0x16841aa859b050e 0xa82023c7290122 0x21e02a82b509ce)) (q (w 0x36c0ef81450ad5 0x35c2c540918362 0x1bcc11a852f042a 0x454372854c81c7) (w 0x47439041618172 0x145c189829301f2 0x1354239843902c2 0x167434d83ab0776)))) (q (q (q (w 0xb0414684f90652 0x16841a0859b054e 0x56c16d865282c3 0x8540fc840307fe) (w 0x2442c8858b04ae 0x2e42b4858f0b32 0xbe407181ed03de 0x118c275849308d6)) (q (w 0x1b942188433085e 0xb1c16680b9012a 0xf22048c3250652 0x1adc1bf83ff07a2) (w 0x195c275811f0dea 0x1b94043843109f2 0xeac07c86e30172 0x132436d40878b42))) (q (q (w 0xb6c34e40e38362 0x85420183ff0886 0x1bd417c812b04ae 0x10cc32b84eb0926) (w 0x163c2cc84e10862 0x56e04a83ab050e 0xc8c0ad80e30b15 0xa0c2c88087058e)) (q (w 0x16242a6809104ea 0xefc2ce83ab07d6 0x3e42d082870b36 0xd041ba82fb06f2) (w 0x5841ba83130a2e 0xafa043c3410b1a 0x4ac12f83a10536 0xe5c2408443076e))))) (q (q (q (q (w 0x6741f981370836 0x8d411b81ed03de 0x124c35c846b05f2 0x10d421780650cae) (w 0x1b9409184310866 0x792032c0f9012a 0x1942a64091828a 0xbec18985170b1a)) (q (w 0x83407482c70172 0xc94194837906ea 0xa4414a840d0b3a 0x21c38a83d70752) (w 0x11c2ca83410b26 0xefc1b285690b32 0x11e39482870b36 0x1961d582770849))) (q (q (w 0x21e2cf83e70b25 0xa7a071c4970639 0x1032074c3b7090e 0xea41db415b8456) (w 0xeac1db41618812 0xf7c2c1840884bf 0x9d405c832884f7 0x30419a831c851b)) (q (w 0xd6c1ae82528537 0x6403b854a857f 0xc7c18d83a1005e 0x1a1c278829f0542) (w 0x9dc1b484a10d52 0xa7c01982808033 0x107425d40338546 0xc8e325858c80ef)))) (q (q (q (w 0xd061e68407040d 0xb42204c68101e5 0x1372212c3290106 0xa141944427810a) (w 0xb440068083050b 0x6c40ef44438086 0x2dc03c808c8903 0x1abc1504079816a)) (q (w 0x2d607180f2811b 0x2de1a6834904a5 0x38e19b82fd06d1 0xd2618a830d04a5) (w 0x8d21a6c4250649 0x85411b4425842a 0xe5c1f78160890f 0x13261f083f282c3))) (q (q (w 0xf921f1c3e307e9 0x1c941de44dd8396 0x8b411786d689c3 0x13e61d9840e89cf) (w 0xccc29784e70819 0x941354517865a 0x160e1ed83f48a97 0x1c522c5c2cd079d)) (q (w 0xe6c1f8458d868e 0xac41d587088c6b 0x125610a84948ca7 0xcc415883ab0031) (w 0xefc2cd82fb0b3a 0x1684043858f0ad2 0xbcc18d40198b2e 0x128435486870c72)))))) (q (q (q (q (q (w 0x145c34dc2b106d2 0x164c1f9839d0b3a 0x21c17d801907ae 0x662cd82770b2e) (w 0xeac34d82ef01d1 0x9dc1cb859d0562 0x16842c983f90662 0x21c00c84450b36)) (q (w 0x92c1cc40198b2e 0x10ec26b84b707aa 0x53c0e1816f087e 0x13ac1dd83fd0806) (w 0xda425284a30d72 0xefc15883ab0ca6 0x15a42cc859d05f6 0x165c2cd85a1010e))) (q (q (w 0xac41d48708829f 0x9c41a3859d0e2a 0xf5c1f982fb072e 0x642ca8597029e) (w 0x11d4095414f810e 0x3a437a82570497 0xc8c2a640e98756 0xe5c1db84d30cea)) (q (w 0xeac2cb82b105f6 0x28c04843238b36 0x34418b856b0123 0x10c193824f01aa) (w 0xfac2c483f307b2 0xcb419d852f0b26 0x21c00c8595029e 0x292127c3230b2e)))) (q (q (q (w 0xca41418253062a 0x77c0a2856b01aa 0xb341f983c703c2 0xfac2c4824f05be) (w 0xcb419d852f0b26 0x21c00c8595029e 0x16842ce83230b2e 0x1c0433a836e849f)) (q (w 0xac40b0852f09a6 0xbec1ce859d09ce 0x93c1eb840d07e6 0x21c2cb814f065a) (w 0x1c4c1e883f4829f 0x16741d582b1072e 0x9d4196832482c3 0x16640b0833901d2))) (q (q (w 0x13c404383bf0b1e 0x134c33a80e30996 0xac41cb83ab076e 0x35c38340e38b3a) (w 0x22c05481e081d3 0x83407480ef01da 0xfd41e883c707fe 0xcb419d852f00a2)) (q (w 0xe742c181610dae 0x94c16684cd09d6 0xeac1db839b0596 0x38c2ce82b1072e) (w 0x6c41034051810e 0x162402883f88153 0x166c2d0859307d6 0x642ca814f088a))))) (q (q (q (q (w 0x97a00cc597010e 0x6b41e640518562 0x1c441e440e387b6 0x641cd804681d3) (w 0x11c18783f9010e 0x94a00cc0870032 0x2dc194404784f6 0x53e04780f6810f)) (q (w 0x5860ce819f0839 0xf520cec1b70701 0xb5c0dbc47b09b2 0xeac38d41c38386) (w 0x100c0e183fc849f 0x9ee13e83a08387 0xfca0afc15f074d 0xd8c1de427d873a))) (q (q (w 0x6600c859085af 0xf92191c3e107e9 0xda61f982e585ca 0x6fa1dfc2d706dd) (w 0x5340b8828b05b2 0xdba0b8c0e701ca 0x12ac0dfc2a305de 0x19e4243428b891e)) (q (w 0x107c36842d98662 0xf260b98402878f 0x86c11a81c10801 0x85436584868383) (w 0x31c0658418879b 0xd5c1a982528833 0x83c0f6823488eb 0x134e0e2840c899b)))) (q (q (q (w 0x20e19480830649 0xf2a03fc2df00fd 0x8120d6c1ad07b6 0x3d216fc2090102) (w 0x119c36743db8182 0x632233c2170d7a 0x62a26cc699027a 0x11640c644e78d32)) (q (w 0x1b440ae865888b3 0x14be36582368a2f 0x121a2a6c16b0d89 0xe921e3c1a1078e) (w 0xa5c1af44bf897e 0xee21afc40d0816 0xfd41cb83d1082e 0x19540c4441787f2))) (q (q (w 0x101e20384dc8ad3 0xcac16882e10651 0x137609e81888657 0x15ae02b806109ed) (w 0x15ac2ab80530a05 0x162615a83bc8ad7 0x17642a9810b09fd 0x155c05f85388217)) (q (w 0x2fc2a145918b7e 0xa822cac5cb0ac6 0x1842a945978562 0x2c24845998ba6) (w 0x2c2b8459b801e 0x11a22b8c011001e 0x1676008800b001e 0x2c00780110ae5)))))))) (q (q (q (q (q (q (q (w 0x194e1c183948b43 0x195619883330a8d 0xa7a259c4b30255 0xcec30c465984ee) (w 0x102a32ac6550a7a 0xa5c1da469b87ae 0x1abe1e886ea876b 0x158232ac6550d75)) (q (w 0xed420646b78756 0xb0c12943b58816 0xac41b642c18582 0x1af613b855a8d77) (w 0x103218fc277063d 0xbc0fc46c5845a 0x57432484610316 0x1b5e0ae83a2805f))) (q (q (w 0x103a371c39b07f1 0xe6c12946eb865a 0xafc11784128e03 0x1c1613b862c8827) (w 0x7940ef807d0369 0x934002813e836b 0xe6425a84b7088e 0x1572002c3870296)) (q (w 0x46628484f70232 0x12d62da82b10b51 0x16a225bc3450c75 0xac41b7450980c2) (w 0x101e17484068c77 0x127a085c1190215 0xe2c0db41198022 0x127e33a836a836f)))) (q (q (q (w 0x782383c2770e45 0xeac1d14709838a 0x1de03b83988747 0x37a1e5c3930795) (w 0x9dc04640df80f6 0x1c4603d8206811b 0x4ca389c1430901 0x1c66005800f0022)) (q (w 0x4b238dc1a90231 0xb8c1f247218022 0x143c15a85fe85c7 0x113e227847c8e4b) (w 0x2ee05e80bb000d 0x1c6a05ec0d70651 0x1ca61058209044e 0x782395c1b10409))) (q (q (w 0x1cb60d884810046 0x8c0a0871b03c1 0x50615a86d08047 0x9b6137826d07f1) (w 0xf92137c3130149 0x782397c1b10352 0x66c27b473180f6 0xc7435784008e67)) (q (w 0x1cd611282068d5f 0x103239bc2f701ed 0x2c09746f18de2 0x2c2ba47398022) (w 0x14f239dc011001e 0x12fc333473d817e 0xf5c1f944bf82ba 0x1cf6066873c8e7f))))) (q (q (q (q (w 0x24e04f80930a41 0x1d0606180cd0a59 0x24c28c80950b55 0x62c32f86628127) (w 0x166e008859a8e87 0x19fe0c5867f0541 0x193a3a2c2750749 0xa92327c6bb00c2)) (q (w 0x66411b474780c2 0x7ac08282348e93 0x1d2e0a5839883d7 0x19c23a6c0610bed) (w 0x117426d474f80c2 0x69e0dd81a707aa 0xfa61f483eb0c19 0x117636486370bb9))) (q (q (w 0x11ea26dc3ab0dad 0x86c38f4637866e 0xc601881628d93 0x1c7e19c833708f9) (w 0xc60c480310319 0x1da31bc3390c6d 0x5c09f475182a2 0x92a00bc1890316)) (q (w 0xce419b83c10576 0x1ae436783ff0da2 0x8dc236846f09d6 0xedc134836e8497) (w 0xeac12543b78576 0xf0603085588497 0xce419b82b108fd 0x1b3c36883b70662)))) (q (q (q (w 0x11c427586b90cea 0xeac11b846d08de 0x106c223801688ff 0x1d4e04780f2802f) (w 0xe9a3aac0cd0ab1 0x118427881f9051a 0x3260648414851b 0xb023abc31307e9)) (q (w 0x1ba41bd837706a6 0x141429d83538982 0x43408480ff0c0a 0x1416082852101f2) (w 0xb3a374c1a10b11 0x1aba167c3cf09ca 0xdea1e7c4eb0d5a 0xcc420444e58582))) (q (q (w 0xea437546ad819a 0x1ae433a83bb06da 0x1032357c46f08e2 0xca430146eb87ae) (w 0x1cfa3acc0b9019a 0x2fc0fb475b873a 0x194632885208ebb 0xc4c1ef82c106f9)) (q (w 0xde418582c08ebf 0x7440fb430b86ee 0x92c26d4761846a 0x7d2125c199042a) (w 0x18223b1c18903ae 0x121c23584f10496 0x1822125c60b0332 0x11843b1876582ba)))))) (q (q (q (q (q (w 0x664243846b0c92 0x141410a85ab0c16 0x164c30785590baa 0x1b8c12947678b82) (w 0x11843b147698692 0x31406447638c92 0xdec1ab8308818b 0x66430540c986f2)) (q (w 0x8ca3b5c18906af 0x5741ab876308d6 0x7460e882338c12 0x7d423284550ed5) (w 0x16ac0e8860902ba 0x7440e9823283a3 0x17542c985ab0b82 0x45c24f84c28467))) (q (q (w 0xd2430485210dae 0x3a41f8837f05f6 0xafc1ae834f0736 0x1bac1d4832d06b6) (w 0xfa430283d70d36 0x8cc109853b041a 0x164c2d585c10baa 0x99c1cc40e98ece)) (q (w 0x5bc0ba83bb0772 0xd6e04985588467 0x1d641fa82910611 0x2fc29d83590e2a) (w 0xd6429d43f187ae 0x119610682130dd6 0x11942d581d703a1 0x11ac0f5865083a3)))) (q (q (q (w 0x11940e881f708c2 0x15642ea85ab07e2 0x164c2d585c107d2 0x62a074c0e90ece) (w 0x3341e741d18cbe 0x75e06686950662 0xeac017847f0749 0x8dc23584f102ba)) (q (w 0x7d2017c2150332 0x1d40ce41eb82ba 0x164a0cec1f903ea 0x170430385e50496) (w 0x92e2ea860f0c0a 0x92c1f8c10d0ab1 0xafa125c6050baa 0x111439f86eb04e2))) (q (q (w 0xed61f083b484e3 0x8e41dc83b70ea1 0x192433a846b0996 0xc541fc447f88ae) (w 0xb54271449f8736 0xdbc03a8269075a 0x7e41de83bb0d76 0x118435c867503ea)) (q (w 0x11bc238805b00be 0xac411b86c708d6 0x83430585f30332 0x5742bb86070bca) (w 0x181430485c10b26 0x13740da42d58baa 0xea41f0847f075b 0xf860cc840f081a))))) (q (q (q (q (w 0x12ac26486990759 0xcb415f86bb0736 0x83c29d827107c2 0x1abc11b82110426) (w 0x182c2f981990562 0x18242c9815d05aa 0x3a42e085770c0e 0xfc412585d50c0a)) (q (w 0x77a125c5d50c0a 0x18433141c5838a 0xb5619a83ce857f 0xd320d9c1b30b15) (w 0x103c1ef83a90e8a 0x133a1d6c3430dba 0x1d541e643cf84ee 0xf861848376879b))) (q (q (w 0x164c0cc87650799 0x170430786030c16 0xf0c0d343cd8baa 0x2fc37e81f700e6) (w 0xa24133833d0ab2 0xffc36883b905b6 0x118427586b90d9e 0x11ac236846f085e)) (q (w 0x73c30385e5090e 0xc6410a836501d2 0x92c1e686090756 0x182c30785c10baa) (w 0x3a60cc859280e7 0x1ce30585d500e6 0x17cc2ac80610e85 0x17042c9860902ba)))) (q (q (q (w 0xd5c2c941a78c06 0x69c1abc5d50513 0xc2e090830a834f 0x83423286570759) (w 0xf0433386c708a6 0x164c304815d0be6 0x1cc12585d50b82 0x1ce2ea8289034e)) (q (w 0x1cc0d3c5050ab1 0x15c0c540738baa 0x34c394424b832e 0xeb617782a28513) (w 0x8c610382310415 0xf0607b865f031d 0x1a241b582f50c99 0xbb417880b48787))) (q (q (w 0x1cdc15140b58786 0xf3621c86a90787 0x1ac21f8c4ab0942 0xfc41b782f105de) (w 0x82401d80ee85df 0x1196029849c87e3 0x18ca23fc2210a71 0x65c23244c387ce)) (q (w 0x133e0d886a288cb 0x1cba26ec0c10dc1 0x14242a744e385d2 0x24c04b85148a43) (w 0x162e03080f6812f 0x3c39c45c1812a 0x194620f83b88c9b 0x59a26ec33309b9))))))) (q (q (q (q (q (q (w 0x1b1a32fc2050d3e 0x17fa344c19700ae 0x664385469587ce 0x4b609681de8d3f) (w 0x1a8e34f83630d75 0x1aea357c1990b31 0x63216bc2b105ae 0x1ac6235864903b6)) (q (w 0x1b762a182210c61 0x2d226cc4d903c9 0xfac2d140b5819a 0x17d406185388dc3) (w 0x1cb409982ce8dfb 0x1c2e0b282088267 0x1cd6007871b0e69 0x15d606d80d90ae9))) (q (q (w 0xfe2385c2270e15 0xf7c3b4436986d2 0x4b239cc34907ea 0xcc405a412d8262) (w 0xde01b827e8e87 0x74e0e981d50e9d 0x74c11c86b10c89 0x49c092818e83a7)) (q (w 0x118c235876084ff 0x13b2358c431085e 0x1ca3a2c23b047a 0x28423446e18dc2) (w 0x17ec1d585fc8ea3 0x8bc11685708eab 0xc3404480b2845f 0x2c00880128113)))) (q (q (q (w 0x12c034430d801e 0x1a8a025c0af0692 0x14d2057c32d0752 0x57438b45718202) (w 0x137608084dc8d47 0x19321fec68d07f9 0x1a041ed471782f2 0x1ccc2b143db8666)) (q (w 0x1cce08c82ce8d03 0x1d662df86670bf5 0x1d862e5815d0c55 0x1d8e2df80610aa1) (w 0x14ec2f9833b0c9d 0x1564047860b0c1e 0x434083851c8ecb 0x43408b85148ecf))) (q (q (w 0x4438c8732822f 0x37e06f81e08023 0x1b92399c2b10df1 0x150a2c8c51f0b22) (w 0x100a372c6310676 0xc7a3b4c6010eaa 0x1a9a24bc0f5092e 0x7c361476b8232)) (q (w 0x173c0668618803f 0x3c00587208edb 0x14cc06085c2801f 0x19ae335818a8e43) (w 0x1c2a04bc1cf012d 0x8ac117470b81a6 0x1f603e8710845f 0xd4a03bc38700ed))))) (q (q (q (q (w 0x42423243538236 0x4d609a823288cb 0x12a080c10107b5 0x944142404b815a) (w 0x2b635f82d105c2 0xc5a119c17f0c99 0x9ca142c3f907be 0x5e40b3425584aa)) (q (w 0x9ce1d5861c82f3 0x119a168c2b50a2d 0x6bc09842e18186 0x66e0cd82d087b7) (w 0xb82168c2170eb9 0x1584296855b066a 0x4fa170c5630aa2 0x10ec1c084490006))) (q (q (w 0xe2436b40038252 0x6e40a38003070a 0x1a8c0fc818f02de 0x195c22a815d0cce) (w 0x334218843508c6 0x51e33485608253 0x156a0b7c5910aad 0xafa0dcc7410e7a)) (q (w 0x154a0fcc0610252 0x63a08bc767022e 0x21a0c7c1890d5e 0xac432c438181aa) (w 0x8241148734870b 0x119c0b2873488cf 0x10461d4841088cf 0x82410381af025d)))) (q (q (q (w 0x15a62b482368a2f 0x3aa2b8c5710aa5 0x43429640eb8236 0x155a2b8c5710226) (w 0x11a22c8c5d3021a 0x3ba2b9c573021a 0x34195465985d6 0x145e28b8209008a)) (q (w 0x134a042c0850e19 0x36c19541c98392 0xa0c192432b801a 0x944148834c864b) (w 0xa0c06d8328869b 0x196c0cc845089a7 0xc96192804288a3 0xd6a334c1990771))) (q (q (w 0xad41e34097812e 0x66e02b819a86b7 0x10e12882cb0085 0x183c1e3c2210d9d) (w 0x1abe29d86090c16 0x1c3613b815d0cfd 0x174c2f083ab0e0d 0x177429a85d70bb6)) (q (w 0x42407f84f48e0f 0x16462c885f68e23 0x1cd630e810d0bb5 0x1d062ad810d0bad) (w 0x14f239ac7350ac1 0x154a29ec55b01fe 0x3ee29a851d01f6 0x18423aec1050a25)))))) (q (q (q (q (q (w 0x10bc15f47418e82 0x10923b7c01908d6 0x62336c1f70cda 0xff418f477180c2) (w 0x1a3418f43fd8756 0x118c0eb431f8d9e 0x158a346c43103af 0x3fc3ae46b78d6e)) (q (w 0x9ce139861e8ebb 0x185a1e7c3ab079d 0x1bd23b9c5f50562 0x4841bd477584ee) (w 0x3fc2ae47778586 0x14fe2b885d90a7e 0x14b22b8c6610bb9 0x3ec3ae8515021e))) (q (q (w 0x43e23f860081f7 0x11fe2a380ff0bc1 0x4ba2a3c6830e91 0x1cac0548041019e) (w 0x1a0e36086ce8cc3 0x1b3a139c2730c45 0x15ac0c545478a8e 0x1540d086448d83)) (q (w 0x14b408884f68ebb 0x16bc086854e8223 0x1af635e85608ef3 0x1caa38cc7190ed5) (w 0x4423b5c0a90082 0x25c2a741118e22 0x15407b40978126 0x1dee0ba80768e23)))) (q (q (q (w 0x177a3bec3bd0776 0x884200477f8332 0x1e0621c87108803 0x1e0e02a81a10939) (w 0xc16182830708f9 0xa8a183c7490031 0x122c3be806704c6 0x6f40f786b90852)) (q (w 0x17043ae8465086a 0x7be0cc8061012a 0x1ba426a83cd0995 0x14ac18983f9072e) (w 0x1604287872503de 0x15942ff80610c5e 0x4fc00a80a483df 0x111c0ab81e505be))) (q (q (w 0x1ad422a841b002e 0x5241068219043a 0x12743228435027a 0x151404a85c10e9e) (w 0x7bc090811f0a56 0x16dc2c0862701f2 0x15942ff806107d2 0x56306862f0332)) (q (w 0xe7c17c82c90501 0xe6423e83b905fe 0xa8c15282af0556 0x111c09f800104b2) (w 0x107420d84850976 0x1154245818b02d6 0x5240de84930d72 0x12743228433086a))))) (q (q (q (q (w 0x18404a85c10e9e 0x6f421b416b8332 0x8dc11c81750292 0x115423583b9031a) (w 0x66421a842f0d72 0xf941aa837c8433 0xbac0e682c104a6 0x8642c5808f0166)) (q (w 0xc4c3ab83f9072e 0x189c0b5852b093e 0x18bc1f485810bde 0x18342b285ff00c2) (w 0x1c2c24840b3802a 0x4f42cd80a1036a 0xb0422c83e30112 0x2441be8397054e))) (q (q (w 0xc4c387847507f2 0x3fc2958545093e 0xfa42db80b3020a 0x6642b285ff00c2) (w 0x7ba00ac0150c5e 0x183400a850f0212 0x562ef80190aca 0xe74387826b0729)) (q (w 0x2ce36983bc8113 0x17fa0dac1510ef5 0x4342ef41cd8ee2 0x1df20f7c0150c42) (w 0x52c00281bd056e 0x1dfc33882190cb6 0x1ae423583070b3e 0x189c07b8435085e)))) (q (q (q (w 0x177c0f7862f0b02 0x7341f480150c42 0xbf418183010aca 0x73600a82f10c42) (w 0x18320f7c20d0411 0x2fc07a4219839a 0x7460e880f6817f 0x34052421d80a6)) (q (w 0x4342b242598012 0x177c00a862104c7 0xa06399858a84d7 0x9ac2b281cd0bfe) (w 0x54310859f011e 0x15320e6c60d0c5e 0x1c401a801b0292 0x3dc07a818d0316))) (q (q (w 0x6e0de84390d32 0x1c60ae84870761 0xeac31982850815 0x1dfc00a81f30062) (w 0x173426f83a90b3e 0x117c0f880a700e2 0x974124844b098e 0x1df420d841d0876)) (q (w 0x5441068175002e 0x8e411b83bb037a 0x129423986990d72 0xefc1b783970956) (w 0xfa42db85810c4e 0x7342ef80150c42 0x5e2cf862f0efe 0x17fa018c15100ed))))))))) (q (q (q (q (q (q (q (q (w 0x5431080170562 0x8da00bc2190c5e 0x6e23982390036 0x18842ef8263002d) (w 0x2c40454015802a 0x3bc07682e7038e 0x3410482070076 0x834208401781a6)) (q (w 0x11cc35c82370d3e 0x6641b784ab094a 0x8843a440718562 0x29e0cc801a80ef) (w 0x54619981990d09 0x82a0bac01b09a9 0x8c203dc1af00f6 0x222071c0e30682))) (q (q (w 0xd0c22140898286 0x73608285c0838f 0x198a0f8c781091d 0xa82103c0cd0afe) (w 0xcb42458375054e 0x9dc07a8497086a 0x8661a3840c8417 0xae1a8802b00f1)) (q (w 0x17ca03cc1a10775 0x8a427c42498d2a 0x9ae17a80f284c7 0x1b8a142c4c30c1d) (w 0xecc02342c98612 0x175216fc229081e 0xfac2d941a7834e 0x1840e942f98c12)))) (q (q (q (w 0x15642d581a70be6 0x74e1ab85d50032 0x1aea17fc3490889 0xc443bb43418662) (w 0xd5e18583510623 0xfd41ef802b0ebd 0x1aba015c1210646 0xc8e29d860f0676)) (q (w 0xdda19dc1390769 0xf9c0e94399867e 0xed61f581d28763 0xefe17e830108f9) (w 0x12b21e6c30f0dc5 0x8a418643e381fe 0xf9c30543e5844a 0x175a205c62f07d3))) (q (q (w 0xb842b344118a7a 0x10ce3b385d885c3 0x1a7a0c4c1990311 0x11ac3a4441f883e) (w 0x36421386be886f 0x107c3a44427801a 0xd6408e8378883f 0x684320863e86f3)) (q (w 0x111e08487828887 0x1b02225c7570149 0xe741b4445988ba 0x1574082843288bf) (w 0x5208bc1170a4a 0x3cc349443387ce 0xf9c1914485885e 0x121427480150d42))))) (q (q (q (q (w 0x23c05680b901ae 0x28c0d881af022e 0xd34207432387b6 0x2b41a381ff008e) (w 0xc8c1c183950736 0x940ee81af0362 0x66436840ad87b6 0x2b426786048647)) (q (w 0xd361f385d4815b 0x182424582770b2d 0x162c21984350c16 0xf9c2f9449180c2) (w 0x1a4c24882488927 0x185c0b585d68923 0x148c2ad85f50c06 0x124430985e70af2))) (q (q (w 0x2b40518117039e 0x1a940d8808f07b6 0xf82056c0190362 0xf8623a84c1023e) (w 0x12461d584330c11 0x164c282858b0be5 0x135421c86a10866 0x124624883b8895b)) (q (w 0x1244350843301d1 0x6c420540e9895a 0x1ac0be81668923 0x12440748284895b) (w 0x6c41b48397011e 0x3a60d886930352 0xe6c005835105bd 0x98a005c653073a)))) (q (q (q (w 0x2c074426386aa 0x940ee81a90362 0x292005c3db015a 0x196439740258692) (w 0x9cc33440ad89c6 0x151a142c5d90c3e 0x1754307853b0442 0xb7e219860b0c12)) (q (w 0x69a028c0510509 0x5a142c1b10866 0x119c387802506ba 0x194a00bc00901a6) (w 0xd2c1af834987de 0xd24206425184a2 0x24012854b04a2 0xecc387811884a3))) (q (q (w 0xfd41ef87010352 0x2c00b825107f2 0x103c0d881af03ba 0x18ac24b86168693) (w 0x125c308434b8ac6 0xd2c16b855d0c3a 0x158c16b855c8697 0x92216bc34b00c2)) (q (w 0x61c0c882d70362 0x36c01c870f0232 0xe5c14282090172 0xfd4202832d07f2) (w 0x5c1a481dd04a2 0x2c0d781a90032 0x1c3c23340398362 0x94401c820305af)))))) (q (q (q (q (q (w 0x7740d781b1002e 0x36c28b40178016 0x1c5c39440398012 0x6a40d8836902aa) (w 0x61a0aac00b01a6 0xe7408c416582ca 0xe41b0815502ca 0xfd40128299052e)) (q (w 0x2c00481af09c6 0x6c400b81a906d2 0x2c4173808a8073 0x2b407780ed07ea) (w 0x117a056c1a9035e 0x2c60d880170352 0x55635284330ec9 0x554069804d0159))) (q (q (w 0x6c401c80b10232 0xa1400c800b0352 0xb942254017802e 0x177436e82368073) (w 0x1ae423583b9009b 0x105a056c435085e 0x17f430085d3021e 0x1802056c0ad0b16)) (q (w 0x174a058c58b0eaa 0x17f429c860100ee 0x58c2e8844e821f 0xeac1d78077055e) (w 0x5560b68389077a 0x5540b18537089d 0x5b41c483ab075e 0x14420aac3bd055e)))) (q (q (q (w 0xdf40aa80a50242 0x1342c483bd054e 0x11ac087806103a2 0x2c421a842f0d72) (w 0x2404781f3015a 0x6642f0402d805a 0xc2c052404d8c62 0xda41cb802d08ba)) (q (w 0x105a016c0090072 0x159c11081990d6e 0xb42b185530a5a 0xb4c27182850032) (w 0x5c01c83f50e5e 0x6bc0d4800b0012 0x34c1f8402d8362 0x1cbc271802d05d6))) (q (q (w 0x6bc0d8803907ea 0x5c00580090352 0x3b408e808a805b 0x34c104803b01de) (w 0x8cc1c180888073 0xb420780090362 0x102a01dc1a90016 0xe5c24284cb0772)) (q (w 0xc4c01583f908ba 0x82405c80a5011e 0xf7c1d480390076 0x6bc0d8840d081e) (w 0x6400580090352 0xae0168017050a 0xb401583cd06a1 0xcac1b04017802e))))) (q (q (q (q (w 0xa3c1ce84670512 0xfd41f980250896 0xb8a015c009080e 0x9438783f508ce) (w 0x9600484d3064e 0x9432a853f05bd 0x5c0ff81fd0056 0x6bc0d4800b0032)) (q (w 0x7fc00582d70362 0x137430b402d802e 0x176201cc61f0a86 0x162c140842f086e) (w 0x17dc26e85f48077 0xe601c803b0a72 0x154c29681510ab5 0x14fc01c85630aba))) (q (q (w 0x834047802d05f6 0x7fc0fe802b004a 0x6a40058019002e 0x1ca2012c1b1035e) (w 0x6a4012822b08be 0x6c400b81fd03fe 0x119c137870e804b 0x5c0ff802501d2)) (q (w 0x2e0058009035e 0x9ac14d401783ca 0x96343842f0182 0x11b427584030d6e) (w 0x37a015c33508d6 0x2a439581b10082 0x121c1068533005b 0xe62a181990e92)))) (q (q (q (w 0x942a982210055 0xc1c2b1402b88d6 0x10fc183857c8077 0xb741c583d509ae) (w 0x10040e0840302ee 0x10ac27480e701ca 0xf9c01d80c1004a 0x88411b814d066a)) (q (w 0xeac2ee403b8de6 0x10619a84030bb6 0x83410b802d0b75 0x154c01284e90082) (w 0x384015803b0b4a 0x9618c843307d6 0xae00c81f90ba5 0xb6066812901e9))) (q (q (w 0x176c1f383eb0055 0x197c11185a08057 0x89c39686608077 0x16ec0d887130076) (w 0x14d42d285530056 0xae012843307d6 0x2a43b580cf0265 0x10cc0d88319044e)) (q (w 0x78421787528077 0x2e400c803908d6 0xc6401d852d0462 0x4e4015802507f6) (w 0xdda01cc4330362 0x120c01b403b88ea 0x11e418d831d0756 0xaec17e82ed0386))))))) (q (q (q (q (q (q (w 0xdb41b586bb056e 0xf9c24d84ab09de 0xcc41f585b10b4e 0x1062848018806f) (w 0x2261f5854f01ea 0x22407880a70031 0x15b42d3854f0872 0x2261f585b50b62)) (q (w 0xbe2045c2b50545 0x3c415240a784ee 0x126c2d480a70642 0xbdc17a8089091e) (w 0xc2044c3eb0a9e 0xc8c053c3b904ce 0x4fc00081630756 0x10ec21e8449089a))) (q (q (w 0x744338821b0292 0x1ae40cc865b0e92 0x3dc217846b086a 0x22402080190003) (w 0x153c2b685b10b6a 0xac1f581690072 0x408e80928073 0x16bc0ac82a70192)) (q (w 0x135401b83a30646 0x16d40cc801b098a 0x169c2a7837f0b66 0x2261f585b10ada) (w 0x1272049c3130e1d 0x24c04b8001043e 0x66400d80370b5e 0x16c42b685a70a9e)))) (q (q (q (w 0x6b400885b507d6 0x10cc18c80190112 0xfac020400187d6 0xfac2a785310002) (w 0x1b9c04282ce8003 0x88c2a140378362 0x50c2b4864d0332 0x12040ab820d027a)) (q (w 0x6c432f80190db6 0x1fc1fb40418866 0x4437b87090356 0x8042408143071e) (w 0x10cc0d8865f0082 0xe40008433006e 0x601580250632 0x1712008c31307f1))) (q (q (w 0x146c25580110682 0x16fc3b1816b0036 0x171c2de856f0aa2 0xfac2e580190332) (w 0x1d8c0ba83b8804b 0x16f42b785510332 0xeac2e440398b8e 0x941cb80190072)) (q (w 0x601580010b96 0x1f200fc021003d 0x4ba010c07b02f6 0x59a012c72b00fa) (w 0x12a4006807b0042 0x17d439685748043 0x3fc079843105aa 0x174c29c86010aae))))) (q (q (q (q (w 0x89c11880b9041a 0x23c09c82290362 0x72c1e581c48057 0xac389873a8073) (w 0xae0d884a90072 0xac3b5872d0049 0x5c0ef402b8952 0x154c07e84fe802f)) (q (w 0x1d4201cc1110a6a 0x1dac01240418146 0x65c32080f4804b 0xa5c34d407b80a6) (w 0x12fc2a8407d881a 0x21604a852280ff 0x1992044c1c90231 0x173a049c2150d1a))) (q (q (w 0x159c316861903f2 0x9dc10340a98c02 0x159c30c85cf0c5a 0x1c1430c40ad8c02) (w 0x3e4076853e8163 0x15ac22e866a8183 0x1bac0c28714819f 0x37e3a6855c81a7)) (q (w 0x3862b180610bf9 0x1acc29982210b9d 0x39e1ee86c481cb 0x174a074c1990031) (w 0x16ea076c5dd0562 0xac42e540ef81ca 0xdbc156871e81e3 0x5cc20d40fd86d6)))) (q (q (q (w 0x8d40a684030382 0x9940b8410f846e 0x46606b84b68223 0x4a606482c307c1) (w 0xb1c05c81b101c5 0x1c8c032831f0aa2 0x14b413b83ab0442 0xd4423a855b0ace)) (q (w 0xf342a9832d067e 0x158c34b85570ac2 0xe5c013825480cb 0x122c37480670116) (w 0x68415a86b90852 0x19e39e8720804f 0x14e2071c3e700e5 0x5742fd41338d9a))) (q (q (w 0x5260848442827f 0x5462d2810909f5 0x5562b180ff0a85 0x82a03cc2b500f1) (w 0x69c30483090ee2 0x92434984330c06 0x5fc10480b904c6 0xf7c0e38229081e)) (q (w 0xeea0acc6f104c6 0x98c16441638332 0x4ba0acc15906a2 0x1cac3b580210e5a) (w 0x502097c22902b2 0x5062ee84ff08ba 0x5660c1817d0e55 0x8d41b6811106d5)))))) (q (q (q (q (q (w 0x10b423584a1046e 0x4461098431085e 0xcd4061831f0a19 0xf8a061c4ff0442) (w 0xc1a0b2c2130d96 0xc4419f41678cee 0x1434084856282d3 0x5442a7416b8bba)) (q (w 0x175c01685da82a3 0x5b60668320805b 0x14e0cb80530035 0x1f20b8c1790959) (w 0x1fc2b0407d87ae 0x5ce188839880ff 0x5d6106876b01c9 0x1ac20bbc1cf0769))) (q (q (w 0x7543364179842a 0x8540bc864303b2 0x141c06184f482fb 0x5fe08187108187) (w 0x520c1c35906ed 0x75c00a407d80fa 0x1a9c1c6873e830b 0x5cc3834187802a)) (q (w 0xe41ab80f90626 0x5ca0cbc53f01f6 0x1c9c16041738626 0x3e4032831306fa) (w 0x19c0d882308353 0x10442a083fd0172 0x3ec29c835708fe 0xcb429f803901fe)))) (q (q (q (w 0xf64160837d02e6 0x14c43ab858307a2 0x3fc0d3831307d6 0xe407c81550352) (w 0x5a0d4c53f01f6 0x18f40088037071e 0x6a40cb85bb02e6 0x14fc07d803901f2)) (q (w 0x5fc02a808c8023 0x13dc08284f280ab 0x4540848514811b 0xf1400a408d811a) (w 0x4561eb80148213 0x520b9c2cb0029 0x6c400a417f859a 0x6a61ec8014832f))) (q (q (w 0x520a9c1530029 0x1b0c00a41ab8e2a 0x6be3538014835b 0x520d8c72d0029) (w 0x120400a41c38e56 0x71e3898014838b 0x520e4c69b0029 0x163400a41d78e7e)) (q (w 0x776375801483b3 0x520fec4450029 0xb3c00a41ff84e2 0x80e1e580148403) (w 0x520d9c1b30029 0x198400a40438086 0x82636d8014840f 0x5210bc2ff0029))))) (q (q (q (q (w 0x12a400a402b8056 0x9601280148437 0x52010c0210029 0x19400a401f803e) (w 0x34e069801480cb 0x52115c7190029 0x56400a40e781ce 0x24e049801482b3)) (q (w 0x520bac1750029 0x1d6c00a4037806e 0x4600880148467 0x172a00ac1690615) (w 0xe441fc41698ae2 0x16ec35185da8493 0xeea128c5d70aa6 0xecc20940a7814e))) (q (q (w 0x16d41c285a884ab 0xc0c37c42638b66 0x1de42d242658b82 0x153c08285a484cf) (w 0x3fc2a7426b8a32 0x99c1a985310b4a 0x4a207fc26b02a2 0x25c223411f823e)) (q (w 0xd640ee8379041a 0x99e13a832882a3 0x1aa42d682a1068a 0x52423580b9019a) (w 0x153c07f8215090e 0xc220a4c1a1056a 0x7f40d58151052a 0x153c0a485b906b2)))) (q (q (q (w 0x169408f84fb0762 0x16a42a7811f0dbe 0xdda0a4c5a30b6a 0x40e941518626) (w 0x16e40a481f301fe 0x4642d6815106b2 0x1542d941518292 0x16d404b85a9056a)) (q (w 0x16b408f84fb0a9e 0x54428c81490232 0x46600085b880ab 0x9d4150809703e1) (w 0x4540ad40bd817a 0x16b408c83b10292 0x5240f980ff017a 0x16a415a854f0dbe))) (q (q (w 0x74c08f84fb0b6a 0x9a05ec055023a 0x10d423a837106e6 0x1b7c04b8711017a) (w 0x4742d285b50b52 0x3fc08f84fb00aa 0xf9c0d340278a9e 0x1d240cc865080ab)) (q (w 0x39436a85e0817b 0x46619686ba81cb 0x3ba0a4c5730af5 0xfac0d340e581ca) (w 0x1b2411a40ef81fe 0x8e011801682a3 0x7bc3a4415b8272 0x55c0ae85bd0ba2)))))))) (q (q (q (q (q (q (q (w 0x11ac07a80b9074e 0x115c32486570842 0x686120823d08a6 0x23c0ed81e50b4d) (w 0x7bc24e41a7827a 0x17920d3c5d1034e 0x1d142f141db87d6 0x16f40c681a70172)) (q (w 0x6840c581570cce 0x8fc11e816c8317 0xac408986aa82db 0xd3c2f485370c72) (w 0x8f411d832d0686 0x17b434186f48227 0xd0c1a285f102ea 0x1744120823d065a))) (q (q (w 0x5d62f581db0b4e 0x14dc0ae82130a5d 0x36c06a80110b7a 0x6862f585d10172) (w 0x1404247805709cd 0x178c15382c1053e 0x66411e823b06ea 0x16f40ae85d10bda)) (q (w 0x68419480450412 0xc940b985ed0332 0x76c2d385d102ea 0x121a022c5eb0b1e) (w 0x7f41bb85f101f2 0x5741d384c508e6 0x163c2e88241047a 0x44030818a82e7)))) (q (q (q (w 0x35e26880d70aaa 0x5cc2de802b032e 0x76c2d385d10332 0x17b402285eb0b1e) (w 0x17b437783c6808b 0xd0c1a285f10a6e 0x1744120823d065a 0x134c06b41738bd6)) (q (w 0x6642f5802b032e 0x163c0ed85a70ba2 0xeac0d585f081af 0x62400284bd0752) (w 0x5741d384c50d32 0x8f40cc80d70b7a 0x91c12182450482 0x17ac2c781db0ba2))) (q (q (w 0x5cc02283090bda 0xea408981aa808b 0x90437a83a10be2 0x18e424486570ba2) (w 0x8ec11e80450bd2 0x1162f685e30bd6 0x11401b83930389 0x163a01bc1db0b4e)) (q (w 0x5b424c848b0e8e 0xdc2de80450bce 0x155411e823b0bc6 0xdc1f385e4806f) (w 0x16406580f4806f 0x16608685e0808b 0x20e194808301b9 0x154a065c6ed01e5))))) (q (q (q (q (w 0x23428e84ff0206 0x1654159850c811b 0x37624781be81af 0x1d840b281d50195) (w 0x150c2e585630172 0x17740aa80d902d2 0x20439840cb81a2 0x20600c80cb0b6a)) (q (w 0x204006817f0d7d 0x5340ce400d87d2 0x11cc2118237046a 0xcc433c84248103) (w 0x6bc1c781d68197 0x1e01b800681a3 0x11e204cc0370131 0xdc23d40d9806e))) (q (q (w 0x44e01b869c8207 0x9320a6c03708f9 0xdc20a4165806e 0x5ce01b81b682db) (w 0x10620bac0370679 0xdc05d417f806e 0x62e01b86368177 0xba0d0c0370e3d)) (q (w 0xdc062402f806e 0x6e01b801a818b 0xefa0d3c0370609 0xdc07e41af806e) (w 0x44601b811081fb 0x99201bc03700a5 0x1ec2ed4053820e 0x159a083c5610a16)))) (q (q (q (w 0x13b202cc62300b2 0x161a058c0b10eda 0x81c1138223038e 0x8da0dbc0110362) (w 0x3cc217846b009a 0x8c405c81e1011e 0x17840cb8139044e 0x80a026c20d0032)) (q (w 0x7140a185870396 0x782026c04d032e 0x4e60cb81b1004a 0x1360db8567009a) (w 0x146a0dbc08f0939 0x6fe2df8551039a 0x1fe35e86b700fd 0x7da0afc27902bd))) (q (q (w 0x14a201ac1f5006a 0x434082861f06a6 0x17742b1815502d6 0x55636c85da820b) (w 0x4362dd810d0aa1 0x18ec0de82690061 0x11ac25082370472 0x4dc1e4849c8063)) (q (w 0x10bc23581c10d92 0x5ae07b843109d6 0x1c32043c283010d 0x4342e241c7856a) (w 0x72e1088236821b 0x1284266841d01f9 0x10bc0c9819508d6 0x25403085c1093a)))))) (q (q (q (q (q (w 0xbcc05841db842a 0x18940ed40ad815a 0x25414085cb0afa 0x76e32386108163) (w 0x19f2006c00d0025 0x1ca009c2f105ee 0xc41de409f813e 0x6bc1f640318562)) (q (w 0x844107803102c2 0xcbc35c846b060e 0x10243818435085e 0xac406681cf0c86) (w 0xe1c1c483b882c3 0xaa419c836c83df 0x3f60d380fc83e3 0x69e0f881ed083a))) (q (q (w 0x11ac0e584cb0061 0x6bc081816a8063 0x40e17882fd06ce 0x15f204dc09b01ed) (w 0x3d2092c1250312 0x9fc00d40f58222 0x1dbc18341118d32 0x1844311861f042a)) (q (w 0x8e20b5c5c50bee 0x1d0c0394189833e 0x3c607885be833f 0x34c07382330455) (w 0x1cc05a832d0cba 0x14e4073822a835f 0x2d4196833301a6 0x6bc1588073016b)))) (q (q (q (w 0x45413e877301e2 0x18440fc861c8397 0x7b60e785c50bee 0x8bc1b6832d03b9) (w 0x40408885330956 0x170c2e587630332 0x6bc30b41018b8e 0x1cc24583ac835f)) (q (w 0xafc03084350df6 0x8aa0fac0cd0032 0x7d405a41f7845a 0x162a05ac11504fa) (w 0xc4030842f0026 0x1cc05a85790bea 0x72c08081af0332 0x45413e801903da))) (q (q (w 0x2d61f580728063 0x2d42d74101896a 0xbdc3548262816b 0x192c38183eb0942) (w 0x33403981fd05f6 0x2d4080868f0dc2 0x38404940318062 0x11b2049c6310032)) (q (w 0x180410a8307030a 0x1dcc07880930562 0x13c43ba85c8816b 0xdb422d84a10256) (w 0x172c19880010882 0x4060e785cf0b7e 0x4a074c0e905b1 0x16140b080730ee2))))) (q (q (q (q (w 0x24c07486010c52 0x97c01940938202 0x11dc0b2826104d2 0x44c06280f28067) (w 0x37418082f100ba 0x7c419b80330882 0x1ae433a864b06da 0x11c4239842f0d52)) (q (w 0x854183846b08de 0x184c2fa86190c2e 0x2d404985c30af2 0x38c01881cf02d6) (w 0x75424a86fe8067 0x5e43328643053a 0x24e06682b10c62 0x3340bc809f0c85))) (q (q (w 0x1dcc07880930c02 0x7a40c44093896a 0x4dc09a810e816b 0x7040bf816d0972) (w 0x17404d40c5818e 0x31404f840880bb 0x13ac02280b500ba 0x128c23984390d72)) (q (w 0xcc41b684ab094a 0x173c2df85cb0b46 0x16e2022c5c70ade 0x754356405d833e) (w 0x11402e86730196 0x38c34780310126 0x5f42d740458066 0x171430881db0c46)))) (q (q (q (w 0x38c0188033008a 0xc8c00d84d48063 0x664088401b8332 0x18ec00c84ab0ec6) (w 0x16fc2e381fd05f6 0x643b1801a8067 0x38c2e480330b9e 0x171c2b785cb01e2)) (q (w 0xce07a85428037 0x3940b340458b2a 0x17619680b70d76 0xef4314811109a9) (w 0x24e030819909c2 0x15f419680b70089 0x1b9401940458c4a 0xce312857d0b2a))) (q (q (w 0x35c0f1803d0095 0x39c06883290106 0x8ac0d180890522 0x34c0238071062e) (w 0x9f40ec83470086 0x640fe82fb022a 0xf41cd81d6807b 0x11602e8044807b)) (q (w 0x18c023c0d5010d 0x46c037806d0052 0xab408180b10a52 0x20425580dd054e) (w 0x6440ca8193009e 0x85434486c70a1a 0x189431887610066 0xa1c00c80610afa))))))) (q (q (q (q (q (q (w 0xe1c088828a8053 0xce15881990126 0x11402182530052 0x1cc0e7801900c2) (w 0xc400d80e3007a 0x7c4081836a8053 0x64c04084ab01ba 0x1d8410a86c7032a)) (q (w 0x1842be86250c62 0xac4009864e808b 0x672009c061008a 0x57c11a80990d16) (w 0x20414684c508d6 0x12c40ca81930256 0x68410a818b0d8e 0x189431586310ec2))) (q (q (w 0x4c19680610afa 0x97400c80610066 0x1cc0e7803d0052 0x4e018801b01c6) (w 0xcb41a781330d09 0x13241cb80bc8053 0x6ac39d820d0752 0x66401480d303ba)) (q (w 0x7f413e82fb0032 0xd413d4029822a 0x12c424181bb0256 0xcdc0c580d902e6) (w 0x1da41ff83b70672 0x13c427586b90cea 0x11b4237847108c2 0x8543aa830708d6)))) (q (q (q (w 0x17e42fe80290c02 0x6c07180130bf6 0x862009c0310632 0x1b1c0eb820d0736) (w 0x6406f819902ba 0xb4200dc61d022a 0xaac0b981750376 0x62014c2db055e)) (q (w 0x1b3c1ff80290646 0x11bc23084eb0d72 0x854183846b08da 0x187c00d862304e6) (w 0x186c2e283190c3a 0xc400980e30bee 0xbbc29080188027 0xfac2d484b500e6))) (q (q (w 0x1c7200dc01300e6 0x1c25940298352 0x1a042b58146800f 0x15400840318032) (w 0x3ea019c0f90306 0xc4c184808d0982 0x49c09240338066 0xeac10f80a6806b)) (q (w 0x19d408c81aa807b 0x1d2420f84710752 0x77405781c8808b 0xa82022c045041a) (w 0x1e402b82b5073e 0x1142ab404f8496 0x1162a9855d0ac6 0x15e13682930589))))) (q (q (q (q (w 0x144202ec02909c9 0x172031c62d009e 0x198c042405d8626 0x2fc289406d81ee) (w 0xf60de803c80df 0x127c13e825503ed 0x1c608a81ff042e 0x16942a7801b0b5d)) (q (w 0xbbc039401b82ee 0x174c2ec80ed0b32 0x4e00c801b0026 0x158401780450acd) (w 0x157c2a985630aba 0x38c00c80130aa2 0x6e09f85be8027 0x1bf400d81330a5d))) (q (q (w 0xd6c061402f8b7e 0x1724033820a808b 0x1e62a887630b86 0x10bc2b082bf0c29) (w 0x1d24297846b02ba 0x132c05940818332 0x55409d85348107 0x2162dd85530a3a)) (q (w 0x1be2e0806100dd 0x159c36882a706e9 0x6fc037856100ca 0x11bc21786b902de) (w 0x2140cc874908d6 0x38c03981fd01ca 0x392032c0130032 0x1a043c20d03ba)))) (q (q (q (w 0x7ac297828d00ea 0x158402d805f02ba 0x6fc01a806f028e 0x10bc324846102de) (w 0x2140cc874908d6 0x194187833f010e 0x64039811f002a 0x99a003c0e30026)) (q (w 0x66c33f80b90cde 0x5542ed82b5019e 0x16ec2a985d309fe 0x117418c801306ca) (w 0xf0c3ac40358ad6 0x10bc32486a90062 0x15ac22e80730106 0x48a018c019000e))) (q (q (w 0xdd41a2833f093e 0x4c01882a706f6 0x25410e4031800e 0x6e00d851f0a06) (w 0x123c26a8455009d 0x13f42e48111086a 0x6c2b585c7037e 0x444247808a809f)) (q (w 0x1cdc2e0852709e6 0x8340ee806280b7 0x122c2358307090e 0x10d421786b908aa) (w 0x15ac00d804f00b6 0x133412b81b480b7 0x58c1de86c70cb6 0x123423584cb0546)))))) (q (q (q (q (w 0x115c32482b502ba 0x14540a384f70ac2 0x16c2a885490aae 0xc41878313067e) (w 0x1c22e856b006a 0x4c00c80e300e6 0xc6090805c800f 0x16ec2a985990059)) (q (w 0xd44043402d82ee 0x6e4040403581ca 0x1d24235842f037e 0x194187802f006a) (w 0x664039811f0062 0x38c0098007005a 0x19c08340318032 0xb840728079008a))) (q (q (w 0xc40168199005e 0x38c0bb81fd0152 0xbe00380190026 0xd624f811d0075) (w 0x66402784a700d9 0x1fc2ab403b8ad6 0x2a401780350076 0x664039817703fa)) (q (w 0x38c0098007005a 0xbe00c80310ad6 0x156c27b81c70ac1 0xd62b585510aae) (w 0x16c01d83510159 0xc3c18980350036 0x664018856b005e 0x38c0398007005a)))) (q (w 0x1652003c0130032 0x1a24257850d023e 0x7f43b08631042a 0x172c2ee801301c6) (w 0x6407085630bfa 0x1b800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,562999987039322144),(1,282280554095039643588122443815),(2,3874194599633979097127),(3,12483174432),(5,102816619585687),(6,120405785362544),(7,98967590600871),(8,10469916705),(9,15033909280),(10,123709756219537),(11,12550856870),(12,46),(13,14497038368),(15,842273745229897842),(16,102816619323506),(17,102816619528327),(18,6936818045460558168178),(19,123707273224246),(20,14295441522),(21,102816619053134),(25,16980385825),(27,1072086299564918101250582765585),(28,10470162465),(30,7464236253309738361193875993133090),(32,824242854582894622),(33,120960977641586),(35,986401031759044747),(37,65590719657141344337510539),(38,1135009922716500082),(40,7464550723628072641074387548233775),(41,29319661219454987001913369),(42,942113),(43,1013428677441224848),(44,138553498501153),(56,139098758258802),(57,1523798),(59,96718677764131256539545629),(61,19647258389713345988214801),(62,139101979770994),(70,10201727009),(72,12282175623),(75,12215058455),(91,121510733349021),(93,15089589791726120427526),(96,8265132240304329556001),(100,123709018079389),(112,7516577807),(113,1523827),(117,56825306493165181198278796),(118,6510223424),(119,1490977),(125,10470228001),(126,8276094665860160089348510792810521),(127,12214255649),(130,917537),(132,134705409581170),(133,15033565217),(134,123157785034785),(136,1072086299564922611997035716622),(138,16980549746),(139,15033630753),(143,15100780689),(148,123705796829329),(150,100615112966278),(151,1139534413333717165),(152,98416089710726),(156,103366643867762),(160,111226488629847895019356207),(164,1008886590141939745),(166,1837523629186318408),(167,1288112508703596558),(168,8296297847301297351307029624668192),(169,118758799892594),(172,842273747243212914),(173,102816619602055),(180,102265051283517),(184,7674615729923577430152),(187,55),(195,16980000882),(199,1360149213027319846),(203,102816619585650),(211,3925101312742167678799194081404364583195639833),(214,842273746773524594),(216,102816619225202),(217,1017933924591100018),(219,45639348037424201655902222),(225,846779546565165170),(226,102816619479154),(230,86441406191734919298015257),(232,14508844018487257410486286),(233,1491030),(238,139102986403954),(245,11585037196439035723823),(247,202317723639856),(248,12987070831176561827872),(254,16980312178),(256,1017933374499733618),(260,842273747041992818),(269,102816619348082),(277,1139509673315336306),(292,1769639),(295,14020628946655025913948),(296,11585537165267241943087),(300,10201784459),(318,1999017),(319,166029410197518),(352,123709286916241),(375,29319661219454985995280398),(388,15101272268),(389,123709823328401),(390,98967590600816),(401,111225787599529898595065903),(413,16980082869),(422,942144),(433,3023201),(448,986399382491603083),(472,1491059),(480,14206428078128464511811598),(483,114852565058373786924490781),(487,896306371543924372040243961903),(498,1139514622124294256),(500,942192),(529,3547451),(531,14698373267),(535,3383583),(540,3547423),(552,34154552733070276633559054),(554,3481903),(556,166035919855658),(561,3416379),(562,2398346971400487747601),(564,80273610948638),(585,942158),(590,19647258394216945615552526),(591,1646745),(602,100062068351030),(614,11806208973589042167833),(616,102816283836554),(620,15975704609030874193934),(621,109412398870107956040917039),(626,1013428677642551441),(629,3416445),(632,3383659),(656,100059182391311),(671,15033663521),(692,19647258394225192691089440),(709,10551893420373096783894),(712,15033024545),(718,98967590600734),(720,98967590600768),(794,16376332489),(797,12987016787981637378080),(798,1491008),(811,3416427),(815,103366643826860),(820,13577312604388730609711),(825,16912924796),(829,19647258394225192422604814),(836,23878683284360327426474001),(839,14631223386),(840,942110),(843,1490974),(847,111225344855148633803726895),(859,8389500958),(860,3481969),(868,123617277192009961460531234),(875,13355929156955920621615),(907,98967926169768),(909,842273747646120104),(922,15033253921),(924,16980213913),(925,98967590600782),(928,123159932780577),(932,11806425149670160719904),(933,197919140020263),(939,16376406169),(944,102262097961003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2563618,get4 s2563618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2563618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x47c001816903d5 0x11642668193032a 0x115423581d10782 0x10bc3b0862b08c6) (w 0x2540e68431086a 0xc4c039852907ce 0x177431281770026 0x3842b185fd0b96)) (q (w 0xe00d80070032 0x1d5c18582e909c9 0x1e09480fb0626 0x234064831300ad) (w 0xc07c810b0072 0x2ac31a80b68027 0x85407580c104a2 0x7ec0f580b9041a))) (q (q (w 0x42436b84c50846 0x14fc038805906fe 0x43439a815d022e 0x132c028401b834a) (w 0xe5c3a083cf09e2 0x96c1298395008e 0x12400d849f0052 0x7940ef80a10262)) (q (w 0x24400c8591021a 0x1c402c87350756 0x4c082853f01c6 0xc0bb80ff022e) (w 0xcb412783f68037 0xe04194839b062a 0x9d40d9814901aa 0xf3c1d2837f0e82)))) (q (q (q (w 0x114c32b84eb09b6 0xeac00d813d031e 0x434048873502ba 0x1c402c80190b22) (w 0x45c082853f01c6 0x1c001817701fe 0xe00180f90026 0xa003c1f101f9)) (q (w 0x894001401383e6 0xa611180028037 0xa016c0db0005 0x65c001402f840a) (w 0xd611480028063 0xa01cc2270005 0x1c6c001403b835a 0x11e0e18002808b))) (q (q (w 0xa024c1c50005 0x824001404f89a2 0x15e32f800280a3 0x202cc4270005) (w 0xac00140018026 0x5e00b80028027 0xa005c00b0005 0x94001402b8436)) (q (w 0x7e00f8002804b 0xa02dc12f0005 0x6c4001405d82b2 0x18e0ad800280bf) (w 0xa011c0230005 0x84001406587ca 0x13602680028043 0x232001c1390005))))) (q (q (q (q (w 0x3a033c0fb023e 0x1a3a014c0390052 0xe60e986730002 0x5a036c143002d) (w 0x18ec17d806f8492 0x1c408884aa80e3 0x1841f386050c0e 0xec41a684930332)) (q (w 0x1142038c3e90032 0xf60cc867b007a 0x66403081b703cd 0x6c2d0873b001e) (w 0x16c0228057041a 0x10e40a784d8801f 0xf4c36483fe808b 0x1d2c0a580050976))) (q (q (w 0xf433482af0556 0x183c2bb83ab0646 0x135427781ef0c12 0xd340cc83e7008a) (w 0x1b400781cf00c2 0x124c00c83b100e2 0x19419d830c800b 0x141f4403d80b6)) (q (w 0x6c19d40058d22 0x11602d859d0037 0x7441068157005d 0x2e047800b093a) (w 0x64c0ca81a702a1 0x1e23584a1000e 0xaa002c0550009 0x4c00c858b011e)))) (q (q (q (w 0x3b4029402f800a 0x14e2ec85d30a3a 0x16a42d784b505dd 0x640e983eb0a42) (w 0x15e34b811700ab 0x7742da820d0e91 0x640fe830906aa 0x1dc2da405b800a)) (q (w 0x10bc235805b0ce6 0x148401380f70a62 0x74c04b863d07d6 0x1a5c07780570032) (w 0x6402985d480af 0x63409e804880a7 0x12600280190332 0x15c02dc031030d))) (q (q (w 0x2c0154065800a 0x14a430f8625000e 0x12413f8065009a 0x10d422a842f00a6) (w 0x140098061005e 0x1e00c8057022e 0x158c34f83630c75 0x15742ac83030d6e)) (q (w 0x13400385150aa6 0x4c00c811700ca 0x122003c00500ae 0xbc030843508aa) (w 0x2e00280130032 0xaa007c033001d 0x10c1604033814a 0x100c035832d0087)))))) (q (q (q (q (w 0x126002820d0302 0x5c403483730085 0x7402480470e2e 0x8c031803b00ba) (w 0xcc004801f028a 0x13ac35c85d70282 0xbc21884350002 0xeac01085d50026)) (q (w 0x154c036800f009a 0x1402b8019000e 0x1c03385db0bba 0xac12c804e8013) (w 0x32007c0050062 0x430b802d00be 0x182c036803d009a 0x1c033800b000a))) (q (q (w 0x2602b8009001e 0x156c016805f08d1 0x1b4022804d0002 0x1c03380050042) (w 0x242ac8057001e 0xd403e8738800f 0x6c08a827d0456 0x1a5a004c005000e)) (q (w 0x1402d400b80aa 0x55c0168050801b 0x28c09e83c1025a 0x1c0f08017011e) (w 0x4c00c80610062 0x802007c059000a 0x78400b80a10726 0x140078031000e)))) (q (q (q (w 0x12c0a9400f8016 0x1a242b484f70322 0x140ab803f02f6 0x83409e8019000e) (w 0xb4000855a8037 0x1564026801b00a2 0x5c00680410006 0x4c018800703c2)) (q (w 0x2c0078553000a 0x1b4001c0ef0003 0x24401480248017 0x4400381e1002e) (w 0x1400180310002 0xb6c0a640018016 0x2ec1ff82bd0572 0x2741d58323078e))) (q (q (w 0x13bc232807b0b6a 0x16e401b822109aa 0x9c2d984fb0a62 0x18f41f5856d0b62) (w 0x2400c801503a6 0x2401c8001000e 0x1ba001c0ef0d2e 0xc00080070626)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h79 h92 h95 h96 h97 h107 h114 h115 h119 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2563618 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1481,(R (R Z3200 u61 61) u64 64),(R Z4113 u103 103)⟩,⟨(R u65 Z449 65),Z1877,Z3663,(R u65 Z449 65)⟩,⟨Z781,Z2228,Z3904,Z781⟩,⟨(R u82 Z1113 82),(R Z2512 u51 51),Z4011,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1516,Z3337,Z4138⟩,⟨Z541,(R (R Z1982 u47 47) u55 55),Z3758,Z541⟩,⟨Z821,(R (R Z2302 u47 47) u61 61),(R Z3929 u107 107),Z821⟩,⟨Z1202,(R (R Z2721 u55 55) u61 61),(R Z4033 u87 87),Z1202⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1669 1) 34),Z3493,(R u65 Z237 65)⟩,⟨Z622,Z2052,Z3806,Z622⟩,⟨Z951,Z2357,(R Z3956 u117 117),Z951⟩,⟨(R u18 Z1303 18),(R u59 Z2914 59),(R Z4054 u107 107),(R u18 Z1303 18)⟩⟩,⟨⟨Z320,(R u34 Z1801 34),Z3589,Z320⟩,⟨Z671,(R u98 Z2148 98),Z3857,Z671⟩,⟨Z1044,Z2378,(R (R Z3976 u79 79) u117 117),Z1044⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R u124 Z3004 124),(R Z4078 u96 96),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1497 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z4119 u107 107) u117 117)⟩,⟨Z498,(R u34 Z1916 34),Z3682,Z498⟩,⟨Z785,(R u124 Z2261 124),Z3909,Z785⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),(R Z4017 u87 87),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1535,Z3395,Z4151⟩,⟨Z592,Z2013,Z3763,Z592⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2326 u111 111) u125 125),(R Z3936 u120 120),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1262,Z2753,(R Z4038 u103 103),Z1262⟩⟩,⟨⟨Z275,(R u34 Z1719 34),Z3500,Z275⟩,⟨Z632,Z2065,Z3823,Z632⟩,⟨(R u18 Z972 18),Z2362,(R Z3961 u79 79),(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R Z4060 u117 117),(R u82 Z1323 82)⟩⟩,⟨⟨Z400,(R u34 Z1813 34),Z3613,Z400⟩,⟨Z700,(R u98 Z2160 98),Z3873,Z700⟩,⟨Z1076,(R (R Z2456 u47 47) u64 64),(R Z3981 u87 87),Z1076⟩,⟨Z1399,(R u63 (R u59 Z3031 59) 63),Z4085,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1502,(R Z3228 u125 125),Z4124⟩,⟨Z513,(R u98 Z1937 98),Z3694,Z513⟩,⟨Z791,Z2267,Z3917,Z791⟩,⟨Z1182,(R u119 (R u115 Z2627 115) 119),(R (R Z4022 u87 87) u103 103),Z1182⟩⟩,⟨⟨(R u1 Z206 1),(R Z1552 u96 96),Z3462,(R Z4164 u120 120)⟩,⟨Z604,Z2019,Z3773,Z604⟩,⟨(R u82 (R u65 Z864 65) 82),Z2332,Z3944,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,Z2778,Z4042,Z1274⟩⟩,⟨⟨Z293,(R u98 Z1739 98),Z3536,Z293⟩,⟨Z651,(R (R Z2114 u97 97) u107 107),Z3830,Z651⟩,⟨(R u18 Z985 18),Z2367,(R Z3965 u79 79),(R u18 Z985 18)⟩,⟨(R u59 Z1345 59),Z2965,(R Z4065 u96 96),(R u59 Z1345 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1839 98),Z3618,(R u1 Z417 1)⟩,⟨Z735,(R u59 Z2180 59),Z3881,Z735⟩,⟨(R u18 Z1088 18),Z2474,Z3986,(R u18 Z1088 18)⟩,⟨(R Z1418 u60 60),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4101,(R Z1418 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1512,Z3325,Z4132⟩,⟨Z525,(R u98 Z1949 98),Z3738,Z525⟩,⟨Z797,Z2276,Z3923,Z797⟩,⟨Z1191,(R (R Z2671 u51 51) u60 60),(R Z4026 u87 87),Z1191⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1631 u31 31) u64 64),Z3467,(R u65 Z225 65)⟩,⟨Z618,Z2027,Z3799,Z618⟩,⟨(R u82 Z910 82),Z2343,(R Z3949 u103 103),(R u82 Z910 82)⟩,⟨(R u18 Z1293 18),(R (R Z2881 u55 55) u64 64),Z4049,(R u18 Z1293 18)⟩⟩,⟨⟨Z315,Z1764,Z3543,Z315⟩,⟨Z663,(R u34 Z2132 34),Z3848,Z663⟩,⟨Z1027,Z2371,(R (R Z3970 u79 79) u107 107),Z1027⟩,⟨(R u59 Z1357 59),(R u124 Z2994 124),(R Z4070 u96 96),(R u59 Z1357 59)⟩⟩,⟨⟨(R u65 Z434 65),Z1868,Z3635,(R u65 Z434 65)⟩,⟨Z777,(R Z2192 u47 47),(R Z3900 u87 87),Z777⟩,⟨(R u82 Z1103 82),(R (R Z2485 u111 111) u128 128),Z3997,(R u82 Z1103 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R Z4106 u103 103),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1490,(R (R Z3201 u61 61) u64 64),(R Z4114 u107 107)⟩,⟨(R u65 Z450 65),Z1887,Z3665,(R u65 Z450 65)⟩,⟨Z782,Z2230,(R Z3906 u103 103),Z782⟩,⟨(R u82 Z1119 82),(R (R (R Z2539 u97 97) u114 114) u117 117),Z4012,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1532,Z3339,Z4140⟩,⟨Z546,(R (R Z1983 u47 47) u55 55),Z3759,Z546⟩,⟨(R (R Z824 u79 79) u96 96),Z2320,Z3930,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z2722 u55 55) u61 61),Z4034,(R (R (R Z1230 u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1714 34),Z3495,(R u65 Z238 65)⟩,⟨Z628,Z2055,Z3808,Z628⟩,⟨(R u115 Z952 115),Z2358,(R Z3957 u120 120),(R u115 Z952 115)⟩,⟨(R u18 Z1306 18),(R u59 Z2916 59),Z4055,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u34 Z1803 34),Z3591,(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨Z692,(R u98 Z2151 98),Z3861,Z692⟩,⟨Z1048,Z2379,(R (R Z3977 u79 79) u120 120),Z1048⟩,⟨(R (R Z1391 u92 92) u123 123),(R u124 Z3007 124),(R Z4079 u103 103),(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1499 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z4120 u107 107) u120 120)⟩,⟨(R Z509 u66 66),(R u34 Z1918 34),Z3684,(R Z509 u66 66)⟩,⟨Z786,Z2262,(R Z3913 u117 117),Z786⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z4018 u87 87),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z185,Z1536,Z3451,(R (R Z4158 u117 117) u120 120)⟩,⟨Z595,Z2014,Z3764,Z595⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2328 u111 111) u125 125),Z3937,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1265,Z2755,(R Z4039 u107 107),Z1265⟩⟩,⟨⟨Z277,(R u34 Z1720 34),Z3517,Z277⟩,⟨Z633,Z2096,Z3826,Z633⟩,⟨(R u18 Z974 18),Z2363,(R Z3962 u79 79),(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),(R Z4061 u120 120),(R u82 Z1332 82)⟩⟩,⟨⟨Z402,(R u98 Z1827 98),Z3614,Z402⟩,⟨Z718,(R u98 Z2163 98),Z3874,Z718⟩,⟨(R u18 Z1081 18),(R (R Z2458 u47 47) u64 64),(R Z3982 u87 87),(R u18 Z1081 18)⟩,⟨Z1400,(R u63 (R u59 Z3037 59) 63),(R Z4093 u117 117),Z1400⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1503,(R Z3229 u128 128),Z4125⟩,⟨Z518,(R u98 Z1942 98),Z3719,Z518⟩,⟨Z793,(R u124 Z2268 124),Z3918,Z793⟩,⟨Z1184,(R u119 (R u115 Z2633 115) 119),(R (R Z4023 u87 87) u107 107),Z1184⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1628 u31 31) u64 64),Z3463,Z4166⟩,⟨(R Z614 u92 92),Z2020,Z3774,(R Z614 u92 92)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2333,Z3945,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,Z2799,(R Z4045 u117 117),Z1277⟩⟩,⟨⟨Z308,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3538,Z308⟩,⟨Z652,Z2117,Z3831,Z652⟩,⟨(R u82 Z1000 82),Z2368,(R (R Z3966 u79 79) u96 96),(R u82 Z1000 82)⟩,⟨(R u59 Z1350 59),Z2971,(R (R Z4067 u96 96) u103 103),(R u59 Z1350 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1850,Z3619,(R u1 Z420 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R u59 Z2184 59),Z3895,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1089 18),Z2476,(R Z3988 u96 96),(R u18 Z1089 18)⟩,⟨Z1447,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R (R Z4103 u103 103) u107 107),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1513,Z3327,Z4133⟩,⟨Z529,Z1959,Z3741,Z529⟩,⟨Z814,(R (R Z2297 u47 47) u61 61),Z3924,Z814⟩,⟨Z1192,(R u124 (R u115 Z2681 115) 124),(R (R Z4029 u87 87) u117 117),Z1192⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1663 1) 34),Z3488,(R u65 Z226 65)⟩,⟨Z619,Z2028,Z3800,Z619⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2345,(R Z3950 u107 107),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u18 Z1297 18),(R (R Z2883 u55 55) u64 64),(R Z4050 u96 96),(R u18 Z1297 18)⟩⟩,⟨⟨Z316,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3553,Z316⟩,⟨Z664,(R u34 Z2134 34),Z3849,Z664⟩,⟨Z1032,Z2374,(R Z3971 u79 79),Z1032⟩,⟨(R u59 Z1361 59),(R u124 Z2995 124),(R (R Z4074 u96 96) u117 117),(R u59 Z1361 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1872,Z3639,(R u65 Z443 65)⟩,⟨Z778,Z2223,Z3901,Z778⟩,⟨(R u82 Z1107 82),(R (R Z2486 u111 111) u128 128),Z4000,(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3177,(R (R Z4109 u103 103) u117 117),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1495 u95 95) u125 125),Z3220,(R Z4115 u107 107)⟩,⟨(R u65 Z452 65),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3670,(R u65 Z452 65)⟩,⟨Z783,Z2236,(R Z3907 u107 107),Z783⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2551 18) 34),Z4015,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1533,Z3341,(R Z4145 u120 120)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1984 u47 47) u55 55),Z3761,(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2323 u111 111) u125 125),Z3931,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,(R (R Z2724 u55 55) u61 61),(R Z4035 u96 96),Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1715 34),Z3496,(R u65 Z239 65)⟩,⟨Z630,(R (R Z2060 u103 103) u120 120),Z3809,Z630⟩,⟨(R u115 Z963 115),Z2359,Z3958,(R u115 Z963 115)⟩,⟨(R u82 Z1319 82),Z2947,Z4056,(R u82 Z1319 82)⟩⟩,⟨⟨Z353,(R u34 Z1810 34),Z3594,Z353⟩,⟨Z694,(R u98 Z2157 98),Z3866,Z694⟩,⟨Z1057,Z2435,(R Z3978 u79 79),Z1057⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z3016 u114 114),(R Z4081 u107 107),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,(R (R Z3226 u125 125) u128 128),(R Z4121 u107 107)⟩,⟨(R Z510 u66 66),(R u98 Z1932 98),Z3686,(R Z510 u66 66)⟩,⟨Z787,(R u124 Z2265 124),(R Z3914 u120 120),Z787⟩,⟨(R (R Z1154 u31 31) u55 55),(R u119 (R u115 Z2621 115) 119),(R (R Z4019 u87 87) u96 96),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1545,Z3452,(R Z4161 u117 117)⟩,⟨Z598,Z2016,Z3765,Z598⟩,⟨(R u82 (R u65 Z859 65) 82),Z2329,(R Z3940 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,Z2756,Z4040,Z1268⟩⟩,⟨⟨Z281,(R u34 (R Z1729 u2 2) 34),Z3521,Z281⟩,⟨Z634,Z2109,Z3827,Z634⟩,⟨(R u18 Z981 18),Z2364,(R (R Z3963 u79 79) u87 87),(R u18 Z981 18)⟩,⟨(R u82 Z1334 82),(R (R Z2961 u123 123) u125 125),Z4062,(R u82 Z1334 82)⟩⟩,⟨⟨Z403,(R u98 Z1836 98),Z3615,Z403⟩,⟨Z721,(R u59 Z2173 59),Z3875,Z721⟩,⟨(R u18 Z1083 18),(R (R Z2459 u47 47) u64 64),Z3983,(R u18 Z1083 18)⟩,⟨Z1406,(R (R u59 (R Z3042 u51 51) 59) u60 60),(R Z4095 u120 120),Z1406⟩⟩⟩,⟨⟨⟨Z88,Z1504,Z3317,(R Z4128 u117 117)⟩,⟨Z519,(R u98 Z1943 98),Z3733,Z519⟩,⟨Z794,(R u124 Z2269 124),(R Z3919 u79 79),Z794⟩,⟨Z1187,(R (R u115 Z2644 115) u123 123),(R Z4024 u87 87),Z1187⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1629 u31 31) u64 64),Z3464,(R u1 Z211 1)⟩,⟨(R Z616 u92 92),Z2021,Z3793,(R Z616 u92 92)⟩,⟨(R u18 Z890 18),Z2339,(R Z3946 u96 96),(R u18 Z890 18)⟩,⟨Z1286,(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z4046 u120 120),Z1286⟩⟩,⟨⟨Z309,Z1746,Z3540,Z309⟩,⟨Z653,(R u34 Z2128 34),Z3832,Z653⟩,⟨(R u82 Z1009 82),Z2369,(R Z3967 u79 79),(R u82 Z1009 82)⟩,⟨(R u59 Z1351 59),(R Z2989 u60 60),(R (R Z4068 u96 96) u107 107),(R u59 Z1351 59)⟩⟩,⟨⟨(R u1 Z423 1),Z1852,Z3632,(R u1 Z423 1)⟩,⟨(R (R Z748 u31 31) u47 47),(R u59 Z2186 59),Z3896,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R Z2482 u111 111) u128 128),(R Z3994 u103 103),(R u18 Z1094 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R Z4104 u103 103),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1514,Z3328,(R Z4136 u117 117)⟩,⟨Z530,Z1962,Z3745,Z530⟩,⟨Z816,(R (R Z2299 u47 47) u61 61),(R Z3925 u96 96),Z816⟩,⟨Z1197,(R u124 (R u115 Z2682 115) 124),(R (R Z4030 u87 87) u120 120),Z1197⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1666 1) 34),Z3489,(R u65 Z231 65)⟩,⟨Z620,Z2030,Z3801,Z620⟩,⟨Z917,Z2351,Z3951,Z917⟩,⟨(R u18 Z1299 18),(R (R Z2884 u55 55) u64 64),Z4051,(R u18 Z1299 18)⟩⟩,⟨⟨Z318,Z1799,Z3561,Z318⟩,⟨(R Z665 u79 79),(R u34 Z2137 34),Z3852,(R Z665 u79 79)⟩,⟨Z1038,Z2375,(R Z3972 u79 79),Z1038⟩,⟨Z1381,Z2998,(R (R Z4075 u96 96) u120 120),Z1381⟩⟩,⟨⟨(R u65 Z446 65),Z1874,Z3641,(R u65 Z446 65)⟩,⟨Z779,Z2224,Z3902,Z779⟩,⟨(R u82 Z1108 82),(R Z2487 u128 128),(R Z4009 u120 120),(R u82 Z1108 82)⟩,⟨Z1478,(R (R Z3198 u61 61) u64 64),(R (R Z4110 u103 103) u120 120),Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1496 u95 95) u125 125),Z3222,(R Z4116 u107 107)⟩,⟨Z460,Z1905,Z3680,Z460⟩,⟨Z784,Z2241,Z3908,Z784⟩,⟨Z1126,(R u34 (R u18 Z2557 18) 34),Z4016,Z1126⟩⟩,⟨⟨Z141,Z1534,Z3378,Z4147⟩,⟨Z565,Z2011,Z3762,Z565⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2325 u111 111) u125 125),Z3932,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1259,(R (R Z2726 u55 55) u61 61),Z4036,Z1259⟩⟩,⟨⟨(R Z270 u2 2),(R u34 Z1716 34),Z3498,(R Z270 u2 2)⟩,⟨Z631,Z2064,Z3817,Z631⟩,⟨(R u18 Z971 18),Z2361,Z3960,(R u18 Z971 18)⟩,⟨(R u82 Z1322 82),Z2948,Z4057,(R u82 Z1322 82)⟩⟩,⟨⟨Z378,(R u34 Z1811 34),Z3596,Z378⟩,⟨Z695,(R u98 Z2158 98),Z3868,Z695⟩,⟨(R (R Z1072 u87 87) u117 117),Z2446,(R Z3980 u79 79),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3030 59) 63),Z4083,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1501,(R (R Z3227 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨Z512,(R u98 Z1936 98),Z3688,Z512⟩,⟨Z789,(R u124 Z2266 124),Z3915,Z789⟩,⟨(R (R Z1155 u31 31) u55 55),(R u115 Z2624 115),(R Z4020 u87 87),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1546,Z3460,(R Z4162 u120 120)⟩,⟨Z600,Z2017,Z3767,Z600⟩,⟨(R u82 (R u65 Z862 65) 82),Z2331,(R Z3943 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,Z2767,Z4041,Z1273⟩⟩,⟨⟨Z288,(R u98 Z1735 98),Z3525,Z288⟩,⟨Z650,(R (R Z2112 u97 97) u107 107),Z3829,Z650⟩,⟨(R u18 Z983 18),Z2365,(R Z3964 u79 79),(R u18 Z983 18)⟩,⟨Z1341,(R (R Z2964 u123 123) u125 125),Z4064,Z1341⟩⟩,⟨⟨Z405,(R u98 Z1837 98),Z3617,Z405⟩,⟨Z722,(R u59 Z2178 59),Z3879,Z722⟩,⟨(R u18 Z1087 18),(R (R Z2460 u47 47) u64 64),Z3985,(R u18 Z1087 18)⟩,⟨Z1411,(R u124 Z3111 124),Z4097,Z1411⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1510,Z3318,(R Z4129 u120 120)⟩,⟨Z522,(R u98 Z1948 98),Z3735,Z522⟩,⟨Z796,(R Z2271 u107 107),(R Z3922 u87 87),Z796⟩,⟨Z1190,Z2647,(R Z4025 u87 87),Z1190⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1630 u31 31) u64 64),Z3465,(R u1 Z212 1)⟩,⟨(R Z617 u92 92),Z2025,Z3794,(R Z617 u92 92)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2341,Z3947,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1290 18),(R (R Z2880 u55 55) u64 64),Z4047,(R u18 Z1290 18)⟩⟩,⟨⟨Z310,Z1751,Z3542,Z310⟩,⟨Z654,(R u34 Z2131 34),Z3847,Z654⟩,⟨Z1023,Z2370,(R (R Z3969 u79 79) u103 103),Z1023⟩,⟨(R u59 Z1356 59),(R u124 Z2992 124),(R Z4069 u96 96),(R u59 Z1356 59)⟩⟩,⟨⟨(R u1 Z424 1),Z1866,Z3633,(R u1 Z424 1)⟩,⟨(R (R Z749 u31 31) u47 47),(R u59 Z2190 59),(R Z3897 u79 79),(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1095 18),(R (R Z2484 u111 111) u128 128),(R Z3995 u107 107),(R u18 Z1095 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u124 (R (R Z3121 u92 92) u123 123) 124),(R Z4105 u103 103),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1515,Z3335,(R Z4137 u120 120)⟩,⟨Z531,(R (R Z1979 u47 47) u55 55),Z3756,Z531⟩,⟨Z818,(R (R Z2300 u47 47) u61 61),(R Z3928 u103 103),Z818⟩,⟨Z1200,Z2710,(R Z4031 u87 87),Z1200⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1668 1) 34),Z3491,(R u65 Z232 65)⟩,⟨Z621,Z2033,Z3803,Z621⟩,⟨(R Z941 u51 51),Z2356,Z3952,(R Z941 u51 51)⟩,⟨(R u18 Z1302 18),Z2912,(R Z4053 u103 103),(R u18 Z1302 18)⟩⟩,⟨⟨Z319,(R u34 Z1800 34),Z3582,Z319⟩,⟨(R Z666 u79 79),(R u98 Z2145 98),Z3854,(R Z666 u79 79)⟩,⟨Z1043,Z2377,(R Z3973 u79 79),Z1043⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u124 Z3003 124),(R Z4076 u96 96),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1875,Z3661,(R u65 Z447 65)⟩,⟨Z780,Z2227,(R Z3903 u96 96),Z780⟩,⟨(R u82 Z1109 82),Z2488,(R Z4010 u120 120),(R u82 Z1109 82)⟩,⟨Z1479,(R (R Z3199 u61 61) u64 64),(R Z4111 u103 103),Z1479⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
