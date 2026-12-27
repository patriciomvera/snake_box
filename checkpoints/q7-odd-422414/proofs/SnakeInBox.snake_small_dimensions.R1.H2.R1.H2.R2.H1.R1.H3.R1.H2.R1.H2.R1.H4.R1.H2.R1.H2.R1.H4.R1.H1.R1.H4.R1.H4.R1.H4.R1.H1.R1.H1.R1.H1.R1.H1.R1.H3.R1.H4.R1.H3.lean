import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s1305685 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225878437907) (lf 1630361895557480490) (lf 10604036126)) (node (lf 936845489248239752) (lf 1745097) (lf 778303) (lf 15033983072)) (node (lf 120409073868939) (lf 1080978823225868432) (lf 3277139) (lf 16912449656)) (node (lf 7046897705) (lf 68725718556701) (lf 3539327) (lf 7046897705))) (node (node (lf 10134610055) (lf 1368215) (lf 132507057873101) (lf 14631067738)) (node (lf 954862087519248530) (lf 14027399305) (lf 3514795) (lf 827478)) (node (lf 86441664369572614550798350) (lf 14564368595) (lf 3408225) (lf 86441664369572614550798350)) (node (lf 129205167022219) (lf 6510338139) (lf 9664659472) (lf 129205167022219))) (node (node (lf 13624270987) (lf 102816283967642) (lf 132506990543024) (lf 102266258800686)) (node (lf 1253401) (lf 7315628109) (lf 3227941) (lf 15033213024)) (node (lf 53328528777233) (lf 66526963769431) (lf 3408241) (lf 53328528777233)) (node (lf 11142112670088899641358) (lf 15101296856) (lf 128653061865496) (lf 11142112670088899641358))) (node (node (lf 3154370575) (lf 4228243487) (lf 138554908639412) (lf 12482953274)) (node (lf 50029725442067) (lf 6510223437) (lf 3350935) (lf 16912449637)) (node (lf 1482925) (lf 12765570287405265141786) (lf 3473785) (lf 1482925)) (node (lf 132503030849709) (lf 1612345848116297766) (lf 128653330300956) (lf 132503030849709)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 129758144315562) (lf 10604183582)) (node (lf 5570453523) (lf 1876181) (lf 8658067553) (lf 1597542)) (node (lf 10478164982626875818004) (lf 50033618231379) (lf 3424599) (lf 10478164982626875818004)) (node (lf 11879653513) (lf 123709890977997) (lf 10939924496) (lf 11879653513))) (node (node (lf 22541666230281) (lf 66524279021593) (lf 139104396091565) (lf 1876131)) (node (lf 17044108140551) (lf 8560262142083443769480) (lf 3490065) (lf 16107044950)) (node (lf 10671571094) (lf 16443449557) (lf 3514795) (lf 10671571094)) (node (lf 11879686315) (lf 778331) (lf 10200834072) (lf 11879686315))) (node (node (lf 15944059559947) (lf 2072763) (lf 64329148424243) (lf 119858445107246)) (node (lf 48929945346057) (lf 14832771277) (lf 3309867) (lf 131956428636256)) (node (lf 417827) (lf 66526426865689) (lf 3506545) (lf 417827)) (node (lf 96218744414351) (lf 63229100089443) (lf 138548666662936) (lf 96218744414351))) (node (node (lf 96217938911371) (lf 581699) (lf 13872528070710125199416) (lf 15369453626)) (node (lf 50031738740763) (lf 6510223377) (lf 3227973) (lf 933990)) (node (lf 1368103) (lf 120960977617050) (lf 3375485) (lf 1368103)) (node (lf 11879702673) (lf 62129454243913) (lf 138548935098396) (lf 11879702673)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 62129722712109) (lf 12482723875)) (node (lf 14161207443) (lf 6912925767) (lf 3162371) (lf 933955)) (node (lf 14832345243) (lf 50033618214931) (lf 3359067) (lf 14832345243)) (node (lf 32438747504683) (lf 139103322218709) (lf 9664380944) (lf 32438747504683))) (node (node (lf 900812294652502150) (lf 1515673) (lf 62129722695729) (lf 16107044899)) (node (lf 47830836371463) (lf 6107521035) (lf 3522845) (lf 123159932829786)) (node (lf 18144022470681) (lf 48934106587159) (lf 3457383) (lf 18144022470681)) (node (lf 15906250925) (lf 778271) (lf 10201096216) (lf 15906250925))) (node (node (lf 25839664226315) (lf 1482909) (lf 2007157) (lf 11677777966)) (node (lf 972878684850667668) (lf 5436432455) (lf 3277107) (lf 1876070)) (node (lf 1466531) (lf 123709622395033) (lf 3424627) (lf 1466531)) (node (lf 96218677297294) (lf 958565) (lf 95667980976156) (lf 96218677297294))) (node (node (lf 82208726765350394861289480) (lf 1663171) (lf 68727329366109) (lf 12483182650)) (node (lf 102814874558611) (lf 62128917192721) (lf 3424585) (lf 15704408170)) (node (lf 11745435815) (lf 68725987057755) (lf 3506557) (lf 11745435815)) (node (lf 132503030833297) (lf 66528037642313) (lf 102265185058846) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 1482901) (lf 68727060930605) (lf 1597603)) (node (lf 29139004497941) (lf 7047028807) (lf 3326211) (lf 16912449603)) (node (lf 1302559) (lf 119860928987282) (lf 3490139) (lf 1302559)) (node (lf 129204361732267) (lf 139103322218653) (lf 9664512016) (lf 129204361732267))) (node (node (lf 9597722763) (lf 1414164371814629402) (lf 13577380161131920359472) (lf 983075)) (node (lf 10671562903) (lf 1053954476615417994) (lf 3490079) (lf 131956025983066)) (node (lf 53328528793625) (lf 12617996333166656798742) (lf 3457387) (lf 53328528793625)) (node (lf 34637770743847) (lf 106390194929471084095471648) (lf 123155503644696) (lf 34637770743847))) (node (node (lf 2080514063) (lf 2072733) (lf 68727329415253) (lf 11677925422)) (node (lf 17044376608787) (lf 1504253957957566478) (lf 3391803) (lf 933989)) (node (lf 1482915) (lf 1794139) (lf 3375481) (lf 1482915)) (node (lf 62125695688721) (lf 2007269) (lf 119857237147676) (lf 62125695688721))) (node (node (lf 97316511015049) (lf 1646787) (lf 1711438235534458972) (lf 1597526)) (node (lf 102815008776331) (lf 123709085524113) (lf 3457359) (lf 16107110512)) (node (lf 1384489) (lf 51133398229021) (lf 3408255) (lf 1384489)) (node (lf 16174686353) (lf 59930565173323) (lf 119857371365406) (lf 16174686353))))) (node (node (node (node (lf 1138823) (lf 11289668610479358230546) (lf 129758144512202) (lf 128653464518686)) (node (lf 1204243) (lf 1876169) (lf 210015311609918) (lf 1876035)) (node (lf 6862900449933387776138) (lf 1080987069898653840) (lf 3342675) (lf 6862900449933387776138)) (node (lf 11879653543) (lf 68725718491165) (lf 83572547584016) (lf 11879653543))) (node (node (lf 11208351879) (lf 101167016493206) (lf 132507057873069) (lf 15033172003)) (node (lf 1237015) (lf 15638143177) (lf 3547567) (lf 1876054)) (node (lf 86441664369572614550765582) (lf 14832804051) (lf 3440993) (lf 86441664369572614550765582)) (node (lf 6862972516324592599178) (lf 6510338135) (lf 138548129792016) (lf 6862972516324592599178))) (node (node (lf 11476885643) (lf 1532085) (lf 132506722107568) (lf 11677491246)) (node (lf 13745439023113) (lf 14027432139) (lf 3309861) (lf 15369764960)) (node (lf 53328528744465) (lf 53332287348761) (lf 3441009) (lf 53328528744465)) (node (lf 11142112669538808283150) (lf 15101296848) (lf 131951596797976) (lf 11142112669538808283150))) (node (node (lf 87420906365067) (lf 1515697) (lf 134705476960436) (lf 119859250413626)) (node (lf 50031738724379) (lf 6510223433) (lf 3547567) (lf 16913309820)) (node (lf 1876141) (lf 121510733373595) (lf 3506553) (lf 1876141)) (node (lf 11879702697) (lf 1612345848116068390) (lf 131951865233436) (lf 11879702697)))) (node (node (node (lf 1204363) (lf 12550824083) (lf 129207784521898) (lf 138549069316126)) (node (lf 10134659219) (lf 1026937276964864194) (lf 8658034801) (lf 15705071722)) (node (lf 10478164982626875817996) (lf 63227757764691) (lf 3473751) (lf 10478164982626875817996)) (node (lf 15637815465) (lf 139103322218715) (lf 95667175669776) (lf 15637815465))) (node (node (lf 40133852274697) (lf 1405154423310975000) (lf 9298226494919463764140) (lf 835619)) (node (lf 47830836387863) (lf 1663051) (lf 3522833) (lf 933974)) (node (lf 10671571086) (lf 14564368533) (lf 3359079) (lf 10671571086)) (node (lf 1417387) (lf 6376087583) (lf 10939990040) (lf 1417387))) (node (node (lf 24740957921293) (lf 16980074677) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 3359023) (lf 15033319520)) (node (lf 811043) (lf 66526963769369) (lf 3539313) (lf 811043)) (node (lf 96768768688294) (lf 125359560868002) (lf 86871887822876) (lf 96768768688294))) (node (node (lf 96217938911367) (lf 614467) (lf 13872528070710125068344) (lf 12483084346)) (node (lf 87421711769747) (lf 7583965201) (lf 3260741) (lf 983142)) (node (lf 56628003282983) (lf 120960977551514) (lf 3391869) (lf 56628003282983)) (node (lf 16174686383) (lf 62129454243881) (lf 10603487262) (lf 16174686383)))) (node (node (node (lf 1597587) (lf 7852204085) (lf 68726792478797) (lf 12483584058)) (node (lf 12013756563) (lf 5839052807) (lf 3187075) (lf 1597554)) (node (lf 14832345237) (lf 63227757748243) (lf 3391835) (lf 14832345237)) (node (lf 32438747488267) (lf 123709890928797) (lf 119856431841296) (lf 32438747488267))) (node (node (lf 1138699) (lf 12416524441) (lf 13577380161132188991568) (lf 16107462768)) (node (lf 87421443301523) (lf 129207314784459) (lf 3408159) (lf 15369715802)) (node (lf 18144022470673) (lf 48934106488855) (lf 3211625) (lf 18144022470673)) (node (lf 1417357) (lf 1843297) (lf 13087473688) (lf 1417357))) (node (node (lf 1140973579) (lf 2072757) (lf 68727597867123) (lf 128654538260526)) (node (lf 972878684850667656) (lf 5436432399) (lf 3309875) (lf 15705350250)) (node (lf 1859747) (lf 123159866671256) (lf 3473779) (lf 1859747)) (node (lf 1450033) (lf 1876195) (lf 102265050841116) (lf 1450033))) (node (node (lf 82209907356971112272592904) (lf 1728707) (lf 14020102025498824900700) (lf 12483231802)) (node (lf 120409073885339) (lf 132506252353741) (lf 3359055) (lf 15704457322)) (node (lf 11342766215) (lf 53332555816989) (lf 3539325) (lf 11342766215)) (node (lf 11879653521) (lf 66528037642281) (lf 10603749406) (lf 11879653521)))) (node (node (node (lf 4764917767) (lf 2007221) (lf 110016382146554406048989228) (lf 704547)) (node (lf 46731190542357) (lf 99135754527527676485877768) (lf 3350935) (lf 16913031292)) (node (lf 17044242358287) (lf 1744981) (lf 3244381) (lf 17044242358287)) (node (lf 129205167038635) (lf 9298167940976811344028) (lf 128652524994576) (lf 129205167038635))) (node (node (lf 10403029131) (lf 1414164371814563866) (lf 132507057660081) (lf 1335416)) (node (lf 10268893319) (lf 6241755211) (lf 3522847) (lf 14630666330)) (node (lf 53328528793617) (lf 12617996332616565440534) (lf 3244397) (lf 53328528793617)) (node (lf 34637770711055) (lf 106390194929471083827036192) (lf 10201374744) (lf 34637770711055))) (node (node (lf 3154255887) (lf 1135009372759752860) (lf 68727597867093) (lf 138550143057966)) (node (lf 17044376608779) (lf 1504253957957533710) (lf 3473723) (lf 1876082)) (node (lf 1417385) (lf 12765570287955625001034) (lf 3408249) (lf 1417385)) (node (lf 62125695672337) (lf 57731273482311) (lf 123155772080156) (lf 62125695672337))) (node (node (lf 114910844559503) (lf 1679555) (lf 16980484317) (lf 14630469699)) (node (lf 120407194820747) (lf 132505178546321) (lf 3490127) (lf 138554572243056)) (node (lf 3825541159) (lf 68725718605853) (lf 3441023) (lf 3825541159)) (node (lf 8855234388183685070992) (lf 59930565173291) (lf 123155906297886) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204359) (lf 11289920812058490978322) (lf 129758144512170) (lf 131951999451166)) (node (lf 3422740499) (lf 1745101) (lf 8658067577) (lf 1876163)) (node (lf 8043618171440365453450) (lf 1080987069898621072) (lf 3359063) (lf 8043618171440365453450)) (node (lf 12416524455) (lf 105180088500219139439820828) (lf 85771570872336) (lf 12416524455))) (node (node (lf 13355835527) (lf 1515577) (lf 130307900154029) (lf 15033720928)) (node (lf 17044108140563) (lf 14564270217) (lf 3383707) (lf 835670)) (node (lf 86441664369572064459407374) (lf 14295916693) (lf 3473761) (lf 86441664369572064459407374)) (node (lf 8633913990596238000266) (lf 794719) (lf 85772107743256) (lf 8633913990596238000266))) (node (node (lf 13624369291) (lf 1532077) (lf 1085497268139327664) (lf 13087653934)) (node (lf 31337759301653) (lf 14832738507) (lf 3326245) (lf 15033221216)) (node (lf 319523) (lf 66526426882121) (lf 3457393) (lf 319523)) (node (lf 97318524510351) (lf 15101264080) (lf 10201481240) (lf 97318524510351))) (node (node (lf 87420906365063) (lf 1507504) (lf 66528306077753) (lf 123157785346106)) (node (lf 32437673615379) (lf 7583965257) (lf 3178821) (lf 15704342630)) (node (lf 1876149) (lf 120960977617098) (lf 3187075) (lf 1876149)) (node (lf 97318524493969) (lf 1908841) (lf 10469916700) (lf 97318524493969)))) (node (node (node (lf 1335435) (lf 837768498751226002) (lf 1941613) (lf 11677319203)) (node (lf 10403094675) (lf 5839069255) (lf 8658034785) (lf 16107044931)) (node (lf 10478164982626875768844) (lf 63228026200147) (lf 3490135) (lf 10478164982626875768844)) (node (lf 15637749897) (lf 123709890977949) (lf 102264245534736) (lf 15637749897))) (node (node (lf 92919001325703) (lf 1515701) (lf 9298240007367613317292) (lf 1335398)) (node (lf 47830433718279) (lf 6107537483) (lf 3375385) (lf 983126)) (node (lf 10671538318) (lf 14832803989) (lf 3408231) (lf 10671538318)) (node (lf 15906218155) (lf 778327) (lf 95667712540696) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 16980074669) (lf 1666395641519816754) (lf 11677769774)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 3457327) (lf 15033368672)) (node (lf 1368227) (lf 66526426767385) (lf 3359091) (lf 1368227)) (node (lf 96768768688270) (lf 860261) (lf 10469269532) (lf 96768768688270))) (node (node (lf 711647915559436422) (lf 680003) (lf 13872528070709319761976) (lf 128655343566906)) (node (lf 87421711769739) (lf 62127843418129) (lf 3293509) (lf 16912449638)) (node (lf 56628003266567) (lf 120410617757850) (lf 3416479) (lf 56628003266567)) (node (lf 11879686289) (lf 66527500755017) (lf 10940039198) (lf 11879686289)))) (node (node (node (lf 873787397950750854) (lf 1482931) (lf 68726792478765) (lf 1597475)) (node (lf 14161240211) (lf 56630687883271) (lf 3260675) (lf 983107)) (node (lf 14832345229) (lf 102158438020455122562727954) (lf 3440987) (lf 14832345229)) (node (lf 58827831894059) (lf 139103322218701) (lf 123154966773776) (lf 58827831894059))) (node (node (lf 5033287691) (lf 1531963) (lf 13577380161132188991536) (lf 933923)) (node (lf 10268893331) (lf 129207314768011) (lf 3440927) (lf 14630568026)) (node (lf 53328528793629) (lf 12617996333166656897094) (lf 3359083) (lf 53328528793629)) (node (lf 1941677) (lf 106390194929471084095537232) (lf 10201251864) (lf 1941677))) (node (node (lf 1140973575) (lf 1417373) (lf 66528306159701) (lf 131953073193006)) (node (lf 972878684850651272) (lf 5436399631) (lf 3178809) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 119311240331416) (lf 3506547) (lf 10773348927599370633250)) (node (lf 26941189365777) (lf 1908965) (lf 13087506460) (lf 26941189365777))) (node (node (lf 82209907429036952849072136) (lf 1859779) (lf 1711438235534524524) (lf 138550948364346)) (node (lf 102815008776339) (lf 123709085556881) (lf 3408207) (lf 138554169589866)) (node (lf 11745419399) (lf 68725718605909) (lf 3359103) (lf 11745419399)) (node (lf 16174686377) (lf 108807456308923179341512744) (lf 13087522846) (lf 16174686377)))) (node (node (node (lf 9597689991) (lf 1515687) (lf 110016824881924623227781164) (lf 1335382)) (node (lf 810733705035423890) (lf 14564335817) (lf 3449251) (lf 14630469718)) (node (lf 86441664234464075638292494) (lf 6241820755) (lf 3318163) (lf 86441664234464075638292494)) (node (lf 129205167055019) (lf 9298167940976811278492) (lf 131951059927056) (lf 129205167055019))) (node (node (lf 10403045515) (lf 12550824107) (lf 132506990739664) (lf 16912449571)) (node (lf 10671546515) (lf 7315497035) (lf 3178789) (lf 14630715482)) (node (lf 18143888220177) (lf 1777753) (lf 3285391) (lf 18143888220177)) (node (lf 11142112670088899674150) (lf 106390194929469984315408416) (lf 15369175064) (lf 11142112670088899674150))) (node (node (lf 25840603750411) (lf 4228341807) (lf 68727597867061) (lf 12482797626)) (node (lf 32437673631771) (lf 1504253957554880526) (lf 3506491) (lf 983141)) (node (lf 1482921) (lf 12765570287955625000986) (lf 3424633) (lf 1482921)) (node (lf 62125695639569) (lf 57731273482279) (lf 15369207836) (lf 62125695639569))) (node (node (lf 792713258540826760) (lf 1745091) (lf 139104597410012) (lf 14631329882)) (node (lf 120409073901723) (lf 132506252353681) (lf 3539279) (lf 983154)) (node (lf 2751782921) (lf 68725987057741) (lf 3473791) (lf 2751782921)) (node (lf 1466419) (lf 1630362445917470794) (lf 10604027934) (lf 1466419))))) (node (node (node (node (lf 1335431) (lf 12550840499) (lf 1062978719843958954) (lf 10604134430)) (node (lf 5570224147) (lf 1876173) (lf 8658067569) (lf 835651)) (node (lf 1286173) (lf 1728595) (lf 3408215) (lf 1286173)) (node (lf 12416589993) (lf 123709890978005) (lf 86871082516496) (lf 12416589993))) (node (node (lf 13745036271623) (lf 66524279119897) (lf 139104396091597) (lf 1876003)) (node (lf 47830433718291) (lf 15638012041) (lf 3375377) (lf 15704342614)) (node (lf 87421577519247) (lf 14832836821) (lf 3490145) (lf 87421577519247)) (node (lf 7315234859) (lf 6376087639) (lf 86871619387416) (lf 7315234859))) (node (node (lf 13624500363) (lf 1532061) (lf 64329148555347) (lf 11677646894)) (node (lf 31337759301641) (lf 15906480331) (lf 3260711) (lf 128657893703776)) (node (lf 352291) (lf 66526426882073) (lf 3482023) (lf 352291)) (node (lf 97318524477583) (lf 1859683) (lf 10201530392) (lf 97318524477583))) (node (node (lf 96217938927759) (lf 1597507) (lf 13872528070710125199448) (lf 12483076154)) (node (lf 32437673615371) (lf 7584096337) (lf 3195205) (lf 16107044966)) (node (lf 1026919682631073954) (lf 990912328639266970) (lf 3219847) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 66528037642343) (lf 10469965852) (lf 132503030849705)))) (node (node (node (lf 1597579) (lf 1482805) (lf 68727060930667) (lf 11678277678)) (node (lf 10403111059) (lf 56630687899719) (lf 8657969249) (lf 16107724912)) (node (lf 10537361557) (lf 63228026216531) (lf 3539287) (lf 10537361557)) (node (lf 1400875) (lf 139103053766813) (lf 13087408144) (lf 1400875))) (node (node (lf 900812294115631238) (lf 1515689) (lf 1974385) (lf 15704809578)) (node (lf 47830836371475) (lf 7181393995) (lf 3522841) (lf 16912449622)) (node (lf 87421510402190) (lf 9003002018649834406036) (lf 3424615) (lf 87421510402190)) (node (lf 1450157) (lf 6376054815) (lf 102264782405656) (lf 1450157))) (node (node (lf 1171471) (lf 16980074653) (lf 1666395641519685682) (lf 15369355310)) (node (lf 828746454143238280) (lf 14832738445) (lf 3522863) (lf 138553498501216)) (node (lf 1400995) (lf 123709622493337) (lf 3391859) (lf 1400995)) (node (lf 96768768655502) (lf 893029) (lf 10940022812) (lf 96768768655502))) (node (node (lf 783705509597364358) (lf 811075) (lf 2072701) (lf 131953878499386)) (node (lf 120407194837147) (lf 62128917192777) (lf 3342661) (lf 131957099724906)) (node (lf 10846892702916925472774) (lf 1810525) (lf 3441021) (lf 10846892702916925472774)) (node (lf 16174686381) (lf 66527500754985) (lf 95668115193886) (lf 16174686381)))) (node (node (node (lf 1006706695) (lf 1515701) (lf 68727060930637) (lf 1335363)) (node (lf 15944596496403) (lf 1646665) (lf 3293443) (lf 1597560)) (node (lf 990878240020267148) (lf 116562394103954) (lf 3473755) (lf 990878240020267148)) (node (lf 90068884532266470469812234) (lf 123709890863261) (lf 15369109520) (lf 90068884532266470469812234))) (node (node (lf 5033517067) (lf 1414164371814629418) (lf 13577380161132188794928) (lf 1335410)) (node (lf 87421443301511) (lf 981896882577490058) (lf 3473695) (lf 128657491050586)) (node (lf 18144022437905) (lf 12617996333166656897046) (lf 3391851) (lf 18144022437905)) (node (lf 1433647) (lf 106390194929471084095537184) (lf 119856968712216) (lf 1433647))) (node (node (lf 25840603766799) (lf 2072749) (lf 66528306159669) (lf 11677876270)) (node (lf 1269787) (lf 1504253957957566534) (lf 3211577) (lf 16108003440)) (node (lf 1384611) (lf 123159866572952) (lf 3252619) (lf 1384611)) (node (lf 62125695688749) (lf 1941733) (lf 10469687324) (lf 62125695688749))) (node (node (lf 82209907429036952849055752) (lf 11953940565911115726914) (lf 1711438235534524508) (lf 704579)) (node (lf 120407194820755) (lf 132506252353737) (lf 3440975) (lf 16107061360)) (node (lf 783718705347707014) (lf 68725718605901) (lf 3383707) (lf 783718705347707014)) (node (lf 132503030800529) (lf 128108407095464) (lf 10603905054) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 1515671) (lf 139104396091627) (lf 14630469667)) (node (lf 954862087250813074) (lf 15638077641) (lf 3482023) (lf 15033172054)) (node (lf 86441664369572614550798358) (lf 7852499029) (lf 3375457) (lf 86441664369572614550798358)) (node (lf 129204361715851) (lf 9298154428528259072156) (lf 9664610320) (lf 129204361715851))) (node (node (lf 11476787339) (lf 12550758555) (lf 132506990739632) (lf 16912769148)) (node (lf 10671546503) (lf 6241787981) (lf 3195173) (lf 138553095848026)) (node (lf 53328528777241) (lf 66526426882133) (lf 3375473) (lf 53328528777241)) (node (lf 11142112670088899674126) (lf 123709823844560) (lf 10201382936) (lf 11142112670088899674126))) (node (node (lf 25840603750407) (lf 4228341791) (lf 138554908639444) (lf 13087752250)) (node (lf 50029859676187) (lf 1712209) (lf 3522875) (lf 1876088)) (node (lf 1876137) (lf 12765570287955624935450) (lf 3449251) (lf 1876137)) (node (lf 11879702701) (lf 1612345848116297798) (lf 10469818396) (lf 11879702701))) (node (node (lf 936845489248256140) (lf 1679561) (lf 1056831) (lf 15033172035)) (node (lf 120409073868947) (lf 1008921229187940496) (lf 3162451) (lf 16912449650)) (node (lf 3825606697) (lf 68725987057693) (lf 3506559) (lf 3825606697)) (node (lf 63225878454323) (lf 1630362445917470762) (lf 15369224222) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0e134826f07bd 0x1c160a2814b07c1 0x14aa383c29d0515 0xf9c366452b8aee) (w 0xd2c2df47098d8a 0x1b241a585c28e17 0x1c2c362470d8df2 0x157c2ae470b8dd6)) (q (w 0x15742af85428e1f 0x132a389c4390e23 0x157c29144cb8aee 0x119a38bc55d0e2b) (w 0x15d4241471987ce 0x15dc2ac44a5894a 0x1c762bb851e8e37 0x147c38fc5770ae9))) (q (q (w 0x1c8e1dd87218906 0x1c9637382f10b31 0x1562393c49f0a61 0x1ca6241871f8e3e) (w 0x14fa395c2c30e0d 0x1cbe2ba872d8aee 0x12ea398c4830872 0x14a425444bb8946)) (q (w 0x132e265853e8953 0x1284399c57f0905 0x3a409047358972 0x1ce60ca81be8e6f) (w 0x1caa39dc41f0879 0xda41e083c30642 0x155c274473d86d6 0xe161c282770a36)))) (q (q (q (w 0x148228dc3510789 0x5239fc56b0ada 0x149a3a0c6790c3a 0x151c27c47438a52) (w 0x120c16d857d09f3 0x1d1e0fa82648e8b 0x13ea3a4c2f70789 0x15dc28844fb8a52)) (q (w 0x13723a5c51f0a23 0x15b426c474d8942 0x14623a8c4b30e9f 0x188400a474d8e9a) (w 0x14442b446218cfa 0x18fc34d80148ea7 0x189434080148eab 0x197c30980148c4b))) (q (q (w 0x1a060d7825a8c27 0x131413b849b09dd 0x13162bd84828937 0x15ee1ca83910515) (w 0x1d5e1d483ad0d39 0x1a7a266c49f0999 0x40a3acc3a5075a 0x17da081c00f0026)) (q (w 0x523adc3b1075a 0x9cc1b246298c52 0xf6423e475d84e2 0x157c284475f87ae) (w 0xce43b1c4b50ec3 0x1d9e2bb85048ecb 0xb2c23e47698ab2 0x15f23b5c28b08c6))))) (q (q (q (q (w 0x2e4067476d8a8e 0x128c267476f8462 0x1dc63b084f6899f 0x12e23b9c56d0ad5) (w 0x78c0b344a18942 0x1a8c30e86470486 0x59a3bac1af0cc2 0x1b8c31f865b03be)) (q (w 0x1de63af873c8eef 0x196a08ec7650239 0x59a3bbc77703c6 0x9da30ec6a30c3a) (w 0x18fc0b3477b89ca 0x141419c463f8dc6 0x1df6034812a8a0b 0x2ce07a80b30251))) (q (q (w 0x3f407c80f50c41 0x1e063b083388eff 0x523c1c73f0779 0x15dc279478581ee) (w 0x144a3c4c51f0f0f 0xd7428385138ada 0x1e36242860a8f17 0x19623c7c30f06b9)) (q (w 0x121c24286f903d6 0x1e4e27c84b68f23 0x1214366479585b6 0x123c36647978912) (w 0x1c9c28547998916 0x2823cdc33907c6 0x44e10c832d0226 0x44a196c7650245)))) (q (q (q (w 0x34c1e081138116 0x97c320476581aa 0x9742f8479d8bde 0x2823cec79d04c2) (w 0xcac10c808d021e 0x2e43b787650252 0x191400a47658462 0xf24301460f8c1e)) (q (w 0x5340bb479f8c0e 0x10fc14f83f682ef 0x3742ef47a18882 0x15fa3d1c66b0c02) (w 0x12e625c857f8a52 0x1be23d2c7350245 0x1e663cc86c9091a 0x1e9e14e82a30885))) (q (q (w 0x196224fc49f0a89 0x1ac22a2c6470682 0x1ea62ed86cf06f6 0x1eae1eb82cb0859) (w 0x11b229ac5770a69 0x65411d47ad8e22 0x15462af85508f5f 0x4aa2a6c5770a99)) (q (w 0x85c12d47b1807e 0x1ed62ac846c8f67 0x157423b849d0add 0x15761eb842a893b) (w 0x12423dbc7730ab5 0x425e87b98aca 0x114c30444bd82aa 0x153e2b6854e8f77)))))) (q (q (q (q (q (w 0x90c3dec32b0141 0xba3dfc0cf01a6 0x1eec30547c1854a 0x124c24880008f77) (w 0x124e077812a8923 0x18922a0c7730a81 0x6a40d247c381ee 0x7420d4c1d1039e)) (q (w 0x6a60d4814d029e 0x1f160ad815d04b5 0x1f1e33981950cb1 0xf2a251c4a309bd) (w 0x11ca26fc15307a6 0x103423a47c986fe 0x1f3620f84048f97 0x11f2396c72d09e5))) (q (q (w 0x1eb421c47cf88a2 0x1f4620f847c8f5b 0x4a23d8c0430f61 0xf9415447d38122) (w 0x1f560f586048553 0x1f3e225840d0f9d 0x14e23ebc0ff06d1 0x151e26d85398a8e)) (q (w 0x7323ecc21b08f9 0x7423edc1ab035e 0x1f7e0d487dd8086 0xffa29bc56d0a6d) (w 0x8da2a3c23b0a8e 0x132c0df42378946 0x9c4139836c8947 0x13fe2b284fe8997)))) (q (q (q (w 0x159635e86970f09 0x11e2152c2a50101 0x103c21b4785881e 0x14be2af852e8fc3) (w 0x13ca3f1c3890515 0x62c1fb44f38e36 0x1f8a0c5c43d0882 0xd1c235471b870e)) (q (w 0x151e24085468fcb 0x7423e7c7cf07f9 0x13340df47e7833e 0x6d43d547e989b6) (w 0x16cc2d580148f57 0x16ce10b82648b57 0x9dc00087b909c9 0x25c015802709cb))) (q (q (w 0x4f406580cd0136 0xae0ab8014804f 0x4aa04dc2f70515 0xb241e040cb80c6) (w 0xa141aa8157878a 0x23c09647b984fe 0xeb435147eb8256 0x1fbe1d687408fdb)) (q (w 0x99224dc49b02a9 0xa741e047f1835e 0xca423e47f38786 0x1fde1d686a68feb) (w 0x191a3fcc3ad0b21 0xeb435447fb875a 0xe6c142839c8ffb 0xe7617883ba8737))))) (q (q (q (q (w 0xda23ffc5290a91 0x47a400c36d058a 0xf0a401c3af0156 0x1c7c235480585ea) (w 0x201e229871f8906 0x15e2404c721076d 0x120c1ad880b8a26 0xa411480cc901b)) (q (w 0xab415884e48053 0xd9402282b8819b 0xb3421542b186d2 0x3a412f811e8857) (w 0xc4418484e4901f 0xd441a7828a8623 0x26e179809a9023 0x110c21e81b10855))) (q (q (w 0x204e06e811e8857 0x4cc2d2481584be 0x7401848178b06 0xeda40cc08100fe) (w 0x4823a5c35d0e96 0x12e603084830972 0x10da293c7ff0a4d 0xb9c1dc47ff85ce)) (q (w 0x15f62be84829037 0xeda08fc735023d 0x48a284c5090e2a 0x5da38ac3370ec6) (w 0x15fc28647638306 0x15e4241457f8906 0x207e1bf8808903b 0x1412127c24f0ba1)))) (q (q (q (w 0x15b42bc45058aee 0x15de241856b8ad6 0x13bc13b457988e6 0x20862b4847489df) (w 0xf7c241876d0a61 0xed2298c65507ce 0x14322bac5750e3a 0x15ac23c450d8a52)) (q (w 0xb7c1e2456b8906 0x1db611282648e3b 0x4a2411c0410255 0xb7c1e148258146) (w 0x20a619e83c0904f 0xcd2394c7290e31 0x1cbc241482b8522 0x20b6124879c8e5f))) (q (q (w 0x992417c3e707bd 0xb9c1da48318876 0x13a627482769067 0x20d6219854108e5) (w 0x136626c856d1039 0xe241b2456d8476 0x28c09648378566 0x13b627682769073)) (q (w 0x19022bac5750905 0x93e07480df049e 0xdb228cc5290a31 0x1ca432a45298202) (w 0x14c629886509077 0xada41dc83b0ca1 0x20f62028403008e 0xee241fc4d90471))))))) (q (q (q (q (q (q (w 0x35c1ae47218e42 0x120c405835c9083 0xf0c19383c49017 0x21161f2843e9087) (w 0xcd2423c29105ad 0x16409047698ed2 0x1643ca81209093 0x137e13a84de8f2b)) (q (w 0x117a106c1510419 0xf64231445f87b2 0x68e0a781a288c7 0xada0d2c14f0349) (w 0x9cc18b42b784e2 0xc661398318862f 0xae21ecc3d908c1 0x9c439542b984e2))) (q (q (w 0x10b61eb842c88c3 0xf2a1fbc3d507ed 0x122c38c43cb82a6 0xfd61e683f48e33) (w 0x8120cbc147032d 0x52410142058292 0x5be0a2816e8407 0x106a20ec3cf0839)) (q (w 0x9b418a441b879e 0x1cae1d5880e862b 0x15923f3c0690fcd 0x123c1ce45658c76) (w 0x33613580cc873b 0x1d2a135c26d0621 0xec43ca43118742 0x1dae3af876a8e97)))) (q (q (q (w 0x2395c1370e55 0x12640004497892e 0x624a80008933 0x55224ac4bf02a9) (w 0x130c0aa44bf8982 0x1306273827682ab 0xa6a13bc4eb04ed 0x1604241429b89e2)) (q (w 0xa6e2af829a8907 0x12ba255c4e30955 0x138c25844af89c6 0x12562b384948963) (w 0x12fa260c5670981 0x155c27444bf8aae 0x131e29e84c68987 0x9da000c53d0001))) (q (q (w 0x147424b42778a7a 0x138e28e84ec892f 0x5224cc4e10931 0x56400a414d829a) (w 0x54e0a9801482b3 0x520a7c14f0029 0x185c00a415182a2 0x139e2f6801489c3)) (q (w 0x52274c62d0029 0x18cc00a44eb8c6e 0x13c62e7801489db 0x5228ec63b0029) (w 0x162400a453d8c5e 0x1e0038166802b 0x59a006c00d02cd 0x18640b340118022))))) (q (q (q (q (w 0x155e342862882cf 0x54a1e5c2750795 0x99c270415384ea 0x59e342816684eb) (w 0x13a2270c5f509cd 0x1a4c27544e78d12 0x13ae34784ec89d3 0x1472276c5d509e1)) (q (w 0x1a2c29e44f18d2e 0x562c780148a3b 0x1c6229ec25d0f5d 0xabc423455f8ed2) (w 0x13d628984f48acf 0x8e22c0c2df0acd 0x1c0a8458981c6 0x144c40e458f801a))) (q (q (w 0x17b6157880c8b9f 0x126a30bc7b70e31 0x11da30cc3ed07de 0x10da314c4a50ad2) (w 0x1294410462d8e5e 0xb763b882dc8c5f 0x1572319c7930241 0x157621e84430362)) (q (w 0x48c05880af0931 0x18de3a9835e815f 0x3b40958039022d 0xd841bb826a8c77) (w 0x17bc09580d706be 0xa34027805900a6 0xb5c16c858b0526 0x19341e182df05fa)))) (q (q (q (w 0x86404f40538c1a 0x22e09481170116 0x11d208bc3971009 0x1c307426b8a82) (w 0xb621bbc00d0022 0x93e12780590c66 0x200a319c04f0259 0x173c1af468581be)) (q (w 0x1a2e20786548d13 0xda2316c40f0c59 0x1da619b80d7060e 0x20f23b8c7351005) (w 0x20d42078653081a 0xe1c1b7865507ce 0xe4432d865708a6 0x1944322864f0516))) (q (q (w 0x1d2a3cac2df09be 0x8c42d647af8266 0x11ac32c8647068e 0x9942b782250e1e) (w 0x20f4206843b08e6 0x195c32c84530c8a 0x13d41ad480d89be 0xabc1d4830f0b02)) (q (w 0xdbc40686530c8e 0x19441c8865b0cae 0xe1c32486590f2a 0x1e56322864f0516) (w 0xa2a296c7730a59 0x2036322864f1086 0x20323a9c75306b9 0xdbc23b47958f2a)))))) (q (q (q (q (q (w 0x203e3a98476901b 0xfe4239482181c6 0x15343b9835b0896 0x114c2ac855b0a22) (w 0x1624224835c87f3 0x144c1b0444988ee 0x20d63ca83c08b13 0x127c23e840d0865)) (q (w 0xcd4229850b0cb6 0x211e1f382910abe 0x1942425c0230299 0xc3c32a8847908e) (w 0x19643ca884305be 0x20d43238329067a 0x195c322864f0516 0x127624e846a909b))) (q (q (w 0xd1c05581370e29 0x894418883c8e2b 0x15642c0846b0ca6 0xcd4285876709f2) (w 0x19141e586510522 0x4b2285c3590c9e 0x87c006800700de 0x10ec1298265045e)) (q (w 0x196c416825708fa 0x210c17e850b08a6 0xc3c194833d0f2a 0x1914327828b0c8e) (w 0x1f4432d45818cae 0x162440e47d188a6 0x174432082af01c6 0x107c12c82490ca6)))) (q (q (q (w 0x142c229865b08fa 0xca419e87951086 0x193c1458647061e 0x20d42c086570c8a) (w 0xb5a285c84d0cb2 0x1944148871909e6 0x195422983650556 0x19409644f385be)) (q (w 0x183c05f830100cb 0x13cc32d882d01ee 0x191c19e86570786 0xc841b48365008a) (w 0x1914327828b106a 0x142c32486590f2a 0x13dc055878089e7 0xaac07e82d70bde))) (q (q (w 0x1d22c0c36506d2 0x894063826503a6 0x16243e8846a8b13 0x2fc09e812d009e) (w 0x1c3c30785d10672 0x3dc07784ab0ec2 0xb5c3ce84fd09ee 0xac42c582910b02)) (q (w 0x19141e182df05fa 0xd9402282ab0ca2 0x16408e404586d2 0x1142d6411d8522) (w 0xc841a783290c8e 0xa2c27983c1067a 0x19643ca86450c9e 0x11628586490cae))))) (q (q (q (q (w 0x200a194c7351091 0xa4432844f3826e 0x1ccc27d82d70b03 0xd9415583c305be) (w 0x20d419085898c8e 0xa2c2858649008a 0x1fec3ca86450c9e 0x142e1bd8820808b)) (q (w 0xb6419b804f1071 0x145c28a84f90ec2 0x106420b849a8a2f 0x9940e984388833) (w 0x7ea24dc22508ca 0x11b23c0c265035e 0x119c29f85590936 0x35c412449b8ab2))) (q (q (w 0x1d1614887448f2b 0x11223e8c0ab0f49 0x203a224c37b01c6 0x174432d80df08a6) (w 0x19141b783970af6 0x195c18780450c9e 0x37c1bd835c901f 0x20963ec876a9043)) (q (w 0x112231c21b08c5 0xa442af483182ae 0x6bc0c481fa906b 0x20e63b2823104ca) (w 0x155409485191081 0x6840a7844b016e 0x19142018409078e 0x10ac3458472878f)))) (q (q (q (w 0x119c28c83e50ae2 0x194c15783f906b6 0x17bc32080b3078e 0x1ee4187880f0a16) (w 0x114c237864f0c8e 0xb341b786590cae 0xe5c2e882c9058a 0xc3c42342c5808a)) (q (w 0xb7c32c833d0c8e 0xb141e182f30caa 0xa1432b846f08be 0x2092162c33d008a) (w 0x196c1ca83c30596 0x1141428645058a 0x11f2162c8310c92 0x9642e8439588c6))) (q (q (w 0xf1e14984e4872f 0x10041fe81a70839 0xdde3278376834f 0xfe63258373072d) (w 0xfd21fec2e70ae9 0x111c38f84670302 0x69c262870f0792 0x130426185330a76)) (q (w 0x14dc15785ed061a 0x7e422041a7903a 0x69c2c58653083e 0xb7c17182e105d2) (w 0x19343998743076a 0xff432a865b0c86 0x192c32b83f90cb2 0xdda0d3c65b0c92)))))))) (q (q (q (q (q (q (q (w 0xb8612982650466 0x69e3258545034d 0xdda186c3270fe9 0xe520f8c1f703e2) (w 0x114c31441f7861a 0xfe6207847287eb 0x69a20ec37107e9 0x196420e83590766)) (q (w 0x10762298476834f 0xe5a20dc53b0835 0xa041ca4397827e 0x69e0d3865688bf) (w 0xa7e220829f087d 0x191420f84270561 0x5f400b816e88c7 0xfb414d82db07c6))) (q (q (w 0x1934263827705c6 0x11d200bc52f0c86 0x140418a816f88a6 0x118c32d837d002e) (w 0x1dcc1b78649081a 0xc1c39984fb103a 0xcd419c8087063a 0x5f614884c50ec2)) (q (w 0xa6e15f82bb05ad 0x10f421f81f105fd 0xf941ca8281050a 0x11f4228821b08ce) (w 0x15424c41f18cb2 0xb6c16b858b006a 0x190c21e82df05f6 0xb7c0c540558c1a)))) (q (q (q (w 0x6424c421b8c9e 0x6616d82d7006a 0x21c00c80550435 0xa442a28339066a) (w 0x13bc321860d0c8e 0x114c23383e507da 0x140418a81f10cb6 0x21c0be829b002e)) (q (w 0x13ec19a8339063a 0x131439987610e1e 0x1964321864d0522 0x191c1b781a70766) (w 0x94c1bb40178a8a 0xce40438314806b 0x7e41704055866a 0xe5c2d681410b16))) (q (q (w 0xc5400c850282fb 0x6619a8339010e 0x6200bc0170ca1 0x1c642988335088e) (w 0x183432186510522 0x151432381a70cb2 0x1314387876105ce 0x5c32a873309f6)) (q (w 0x6418f883a8033 0x5e32c8545002e 0x5ba00cc1f904c9 0x160419a4087881e) (w 0x107c21382b1060e 0x1dcc20e865b03e2 0x131440e87610e1e 0x19241d986590c8a))))) (q (q (q (q (w 0xff432a8647034e 0x95c0be416f802e 0x107432d838f0ba2 0x5bc40e88090ee6) (w 0x19540d386490cb2 0x5e32b801707fa 0x5be23b873f076d 0x5a0bec45307f1)) (q (w 0xaac16c40178a8a 0xa74151873a834f 0xdac04a831683e3 0xe2415988370437) (w 0x1624325429b850a 0xdbc31442b3802e 0xb5e32c84530577 0x192c32786450e79))) (q (q (w 0x25618b8095002e 0x11414082d70566 0x195c00b864b0536 0xb14325429b8cb6) (w 0x26c1e142b3802e 0x192c3f982b2858b 0x114c14d82bb002e 0xa6e32c865b0cae)) (q (w 0x193c32282850589 0x252159c0170c96 0xacc02282b10502 0x25600b864b0c8a) (w 0x1954159c40f08e9 0x196432b8453012a 0x2034329881d0ee6 0x1dcc32c865708a6)))) (q (q (q (w 0x14c32a4095903a 0x17b4317836f081e 0x254324830f055e 0x2074399851309f6) (w 0x5c325829b0ca6 0x196c32b84530c8e 0xa8c2ae40538cb2 0xa4419c4095878a)) (q (w 0x34c08980d48537 0xb2c14283948227 0xaee3f983c3008a 0xcfc165c2930199) (w 0x4a405183370676 0x35c06f80e10bde 0x1d84289835d06b6 0x193418784c5103a))) (q (q (w 0x191c14b86590c1a 0xe641c585d10c92 0x191415d836f0af6 0x5c32580530c9e) (w 0xae41b540178cae 0x386173872080a7 0xdfc1dc873f08f1 0xb5e027812a8577)) (q (w 0xdac18382ab0f9d 0xb2438342e186d2 0x86c1b242c9864e 0x1d406481228437) (w 0x13142a8844a8193 0x86c23083c285c7 0xa04142804485f7 0xc5616f844285ff)))))) (q (q (q (q (q (w 0x68a18ec30f1055 0x5041dc41ad835a 0x36c057431f85e2 0x149c21b40af8242) (w 0xdf638b83b686b7 0xa2a01ac2570069 0x7c620f81f1061a 0x10e2186c3410775)) (q (w 0xe3e178839d0a4e 0xcd21cac30f066d 0x2f40944397861e 0xfe63a6823a87db) (w 0x118e22181f50069 0x192c239c48d0cb1 0x130e24286588983 0x1962263c0170cb6))) (q (q (w 0x13ee00b86550916 0x1914151857b0785 0x13041e284630c9e 0x118e27d84c7002e) (w 0x93c1b085170bdd 0x1904157813d01c6 0x96412486530ba2 0x191c2d6830f03e2)) (q (w 0xbcc16f833d069e 0x162c32786450136 0xe441e0865705fa 0x131c27d84630136) (w 0x1304324864f0c8a 0xc84158424f802e 0x109c20f828b0723 0x11ce2398016884f)))) (q (q (q (w 0x193c322842703ed 0xe2c1e144278716 0x109c24586548983 0x196c231829d0cb2) (w 0x5c239864b0986 0xe2c1e0429d849e 0xa7412784850cb6 0x5c32c848d0c96)) (q (w 0x9141218376802f 0xbc41ad839c849f 0xd6e1bf816e853b 0x5be1bf814102dd) (w 0xdda213c2e70871 0x118e10b8255045e 0x11ce23f84530939 0x117422d84190ffd))) (q (q (w 0x11b423583f307e2 0x1494291849f0e1e 0x11fc30686430c9a 0x11fc41944c3802e) (w 0x10c423644c7802e 0x1dcc38784c308f2 0x10c626385210a46 0x130e22e845b0831)) (q (w 0x14843b9847f0839 0x5fc23f8426898f 0x109e23f83f308da 0x11fc17783f10871) (w 0x13ec21384c289f7 0x1c3c23b84790cb2 0x1484291849f0ee6 0x1834321864d0a4a))))) (q (q (q (q (w 0x5c13281d308fe 0x109e00b847f1066 0x10404f832506cd 0x2e4010860f0c76) (w 0x124c077812907da 0x174412382510f3a 0xdbc1b8837f0c92 0x62403c8780813f)) (q (w 0x109a192c0d3025a 0x195400b809f0a8a 0x130e071835c884f 0x109e32584270cb5) (w 0x5c23f84310cb1 0x195400b809f044a 0x192c32d84270a8a 0xee617483b8813f))) (q (q (w 0xfce1f883f30831 0x1e2a213c1e10399 0x1f8a218c397061e 0x2ac19644fb864e) (w 0x14063878466865b 0x140e193832106d1 0xb7614882dd0639 0xd4e1a9828106ad)) (q (w 0xd5e0f9823304c9 0x2040c682a71031 0x63638787188103 0xa9e06f83ab0241) (w 0x1e1228bc1410b95 0x1e82298c2f10f06 0x128a299c15b03c2 0x742251c7e1032a)))) (q (q (q (w 0x1eca29dc14f029a 0x1f0a2a2c7ab0846 0x6b4201455581f6 0x5ac25e41ad8816) (w 0x149c1de416b82da 0x7642c643bd8fc2 0x15762a084388a4f 0x1d020dec4cf0379)) (q (w 0xdaa2b8c0bf017a 0x14a629483170646 0x8322bac7b708e9 0x12c25e4581842a) (w 0xb1c20540498092 0x1842c3404b880a 0xa4416d42c780b6 0x17b617584388b13))) (q (q (w 0x1652307c0610f49 0x3742f1462f85d6 0xeda329c66f0c0a 0x108c202468b86fe) (w 0x8de11b84828847 0xb6c1f181bb0949 0x6ee14887870a56 0x1b6c006800709d1)) (q (w 0x78c0ef800687c7 0x78c0ef858e8e0f 0x1c0a781ca8e2f 0x1c0a68167001a) (w 0x1c309414d801a 0x53239dc669001a 0x1ac096414d82ce 0xb623a6c0b70e7f))))))) (q (q (q (q (q (q (w 0x1e0e240835f09ea 0x1b2188c3410621 0xf4425406d807a 0x1cea3c5c1cd0396) (w 0x440a6473b8022 0x1c00684e0829b 0x1eae2ff80110bfe 0x11fc15786370f09)) (q (w 0xbac2c346378902 0x1a403581588f6f 0xdf61be846a8f87 0xc423e7c30f0a15) (w 0xae2188c47f061e 0x14ca15cc36d1002 0xdcc2f447e38852 0x3d431247f586e2))) (q (q (w 0x16b23ffc66501f2 0x174a400c5d1027e 0x4ba406c5af027e 0x4aa097c0690fba) (w 0xdfc35f47df8fbe 0x16823fac7f50bb2 0x114c378480f85d2 0x168c229859e904b)) (q (w 0x120423f837c9057 0x1416148850486fb 0x33a284c5090729 0x2dc01680d30f7a) (w 0x5460a88240805b 0x2e00587d30571 0xe7e13f8281073d 0x1fca3d4c7f50f51)))) (q (q (q (w 0xc04421439f873e 0xdbc41447bd8516 0xd2c0a1829c8fa7 0xbd417c828a8feb) (w 0x79c0f087aa85eb 0x79e2ff83ca83c3 0x11d20ccc1990845 0x9fc18242f9890e)) (q (w 0xf9c21a43038606 0xf2e16f8720860b 0xffa079c0f306d1 0x14fc2f64423832a) (w 0x1b3c2468700886b 0x38c34447978f2e 0x8c4068468984ba 0x19cc1a385ae9053))) (q (q (w 0x19641a386469063 0x13d41ae48338b5a 0x1bf4187829105b6 0x35c2b2836f0dd6) (w 0x13c035806905be 0x4b41e281290782 0xd0c1a386cd0c12 0x13d42614837867a)) (q (w 0x16dc2d282db061e 0x3ac14882df06de 0x16ac1e283c101ee 0x1ac2df85c50b72) (w 0x4b41a0803d009e 0x20dc2d385c70252 0x974419825f067a 0x88c23d854489eb))))) (q (q (q (q (w 0x1a9c41e840b0392 0xadc34e8783055e 0x1d0404980f701d6 0x13c035806901ae) (w 0xb7c33c812d0252 0x1a43ef41c986de 0x8842b885458fce 0x55c1e283c10392)) (q (w 0x1ab426f834b0d3e 0x55e2da833d0bee 0x2fc110854509e1 0xd1c30484f5017a) (w 0x97441981570902 0x16aa0e4c23504be 0x2f405f82210a8a 0x55c0e485a709ea))) (q (q (w 0x20cc12f8481046a 0xc3c261415784ba 0x19e03383008393 0x13d62d5834709e1) (w 0x58c2a2c1b50f41 0xd041a385b88f07 0x171c1a186cc8f43 0xd2c2da43438f42)) (q (w 0x8bc13247a18d3e 0x17b2419c1e30fcf 0xa141804837893e 0xdec31b483b8502) (w 0xd0c3d086ac8c6f 0x1e8629f84328687 0x72a296c52d07c1 0x5c43d5403f807e)))) (q (q (q (w 0x15160ad8544907b 0x6bc10c818906ed 0x2e441480d304ca 0x282420c231067a) (w 0xbc046810f0502 0x20a406981290432 0x78c0f4874d0172 0x97419e884104ca)) (q (w 0xba050c1570462 0xa841e2410f8542 0x20a406a80bb005e 0x77c0f487ab0432) (w 0xa06118826503c6 0x1d3630483410bed 0x55c19e82810bf6 0x8d4050879d04be))) (q (q (w 0x95412887aa8143 0xfe01f81ce82af 0x9fe13f88110e91 0xa060fa81ef0f55) (w 0x7ea3a4c2fd058d 0x48a414c09b05ea 0x184090484180c2 0x1f8624387e0908f)) (q (w 0x10722c7c0110b1d 0x121c3c2441d890a 0x212e1d383949093 0x1f8a05bc0b700c9) (w 0xea42b347e382c6 0x20861d588208acf 0xc7239bc3ab0e6d 0x4c4342431d8752)))))) (q (q (q (q (q (w 0x27e3ac809e8753 0xac2342c48f1035 0x11fc24e481b8eba 0xb60ae802c893b) (w 0x1ca2005c0f70015 0x121440347298916 0xff624783fc900f 0x106238ac3af0e29)) (q (w 0x123c14e4419879e 0xfce1e683f2853b 0x5aa0b7c48902dd 0x123c2984145828a) (w 0x14c61e6861882d7 0xef2196c3af0659 0x12343fa43bd890e 0x4761d6811c8c33))) (q (q (w 0xada24dc48b0935 0xade2018405008e 0x1cda2c7c1670b1d 0xe9c1cb473784be) (w 0x1a161d28684872f 0x14ca0bec48b02f9 0x14016453382c6 0xe961d283fc805b)) (q (w 0x10c215dc4890575 0xeb416e43a7874e 0xff624384a285bb 0xb6a0ddc3ad0375) (w 0xe8c14882e900b6 0x10c6334873a8747 0xda2251c37b0839 0x5341bb436986de)))) (q (q (q (w 0x110c22083d5036a 0x9942d9822f0887 0xeda334c2df04ba 0x168a39dc37f0e86) (w 0xba42c247f585d2 0x8bc116814c909b 0x214607b83ec909f 0x196216ec2af05b9)) (q (w 0x196a429c22508da 0xaee20684290576 0x10a6117822d06ed 0x148c387884508d9) (w 0x118e231826490ab 0x19641dd82bb10a9 0x89411884291002 0x19a4050848108fe))) (q (q (w 0x10fa15dc25d0ba2 0xfda1eac3d507ae 0x53214fc43f053e 0x19a61ea85b30f06) (w 0x19a2400c2910dd9 0xaec13246698fce 0xaee12e866908c6 0x110c3dc82f70089)) (q (w 0x9942d98231045e 0x110e334825d08fe 0x192a42ac15d02ed 0x97433484430576) (w 0x842c082228577 0x11fc1ad4443800a 0x3ac1f6435b8902 0x1606240879a81d7))))) (q (q (q (q (w 0x213c3d5806b0aad 0x15c22abc22d045e 0xf7a3cdc0a30536 0x1eaa19ac335088e) (w 0xada1efc25f0356 0x155c14383d701ee 0x4a40d5884f034a 0x8bc116821f07be)) (q (w 0x72c01f84df04ca 0xfe12f8235039e 0xfa0d2c36f104d 0x1c0201fc265043a) (w 0x5ba143c6ed07ce 0xf7e050848108a6 0x1dec27f829100a9 0x127423c845b082e))) (q (q (w 0x1fcc1ac836f083a 0x1ee40228297073e 0x99423182310c8e 0x11bc321864d0902) (w 0x156c3b985590ece 0xaec32a83e708da 0x11fc12e803f0cb2 0xfc15d809f0142)) (q (w 0xfc328846f04ba 0x95c214405584ba 0xfc02a865b04ca 0x12403b403f84ba) (w 0x100c02381a280ab 0x1db401f4047880a 0x1de0f98034807f 0x974050847f10a5)))) (q (q (q (w 0xb143ae8648852f 0xaee327836f06f6 0xb143f9827b0089 0x43213dc2ff0c9e) (w 0x29c06280ad0092 0x16b409e82910672 0x10f421584211022 0xfbc13d8829078a)) (q (w 0x1d9c387846707ca 0x15cc2b4856f0962 0x114c15d847708e6 0x196c32b86590c8e) (w 0x120423f82ff006a 0x1934306864f0142 0x162c32286510c86 0x9442e8820f03f2))) (q (q (w 0xfc0f781f506ee 0xf7c32c40c584ba 0x162c01a865b0cae 0xddc12885d103f2) (w 0x192c01f81ef03ea 0x1582062c25d018a 0xf9c2c58297106e 0x436214865903da)) (q (w 0x7cc22980350cb5 0xbac148858b0abe 0xc3c01f80a10902 0x196432386490cae) (w 0x97406286550ca2 0x126c3b3831c806b 0x195c32480a1006a 0x194432c83e70c8e))))))))) (q (q (q (q (q (q (q (q (w 0xd612e80c50caa 0x127c21c83e70cb1 0x17440a0839d0a4a 0x1dc2c582f104b2) (w 0x120423f864b013e 0x194401f81d30142 0x1de12e80c50caa 0x94c1e187f30ed5)) (q (w 0x1ba13dc6450716 0x1d9404584430072 0x60c1c680ef0926 0xddc12d81f30312) (w 0x185c20e4039835e 0xf0c32b836f08a6 0x196401c815d1052 0x193c0d7827b0cb6))) (q (q (w 0x43432a86450ca2 0x195401a807705fe 0x74c050847f018a 0x194411a879d007e) (w 0x2fc29d403584ba 0x5201cc12d017a 0x1de09687eb017e 0x4b409582210fb9)) (q (w 0x1da045c03500d2 0xe9c2c9407785d6 0xfb407b829101ae 0x542c885990b3e) (w 0x8b411140c585d6 0x1dc03580c4821b 0xb7c05083c306de 0xfc01a81e90116)))) (q (q (q (w 0xd401f81e90c5e 0x7a43db407785ce 0xd401f825f00ee 0x18041f3860880ef) (w 0x31614886008117 0xcd2045c25f0115 0x18242fb8719018a 0x28424086010c0e)) (q (w 0x14fc295876704be 0x22c21c85430e1e 0x11fc03b803f03a6 0x114c28085428117) (w 0x1b3436586cf0872 0x74c050847f0e12 0x177a062c077007e 0xf9c2cc86e907be))) (q (q (w 0x7140cf803884f7 0x1014025842c8073 0x67e26f80390097 0x71609682210fbd) (w 0x67c0e2800b0f85 0x5841b787a90eba 0xfac1f484188017 0x1a5437586fd08b2)) (q (w 0xa1c13d84770c72 0x127c3b98439086e 0x2c1da85250a42 0x120423f8253018a) (w 0x10bc0e980a1046a 0xfc0f4820f00ee 0x2e0458251006a 0x31637483e70df9))))) (q (q (q (q (w 0x137c0cf82710805 0x1b941f386f2833f 0xa1c20687e1033e 0x74c23f8439086e) (w 0x1dc2178035007e 0x1e6c11142718116 0x2842408069038e 0x10b213dc035007e)) (q (w 0x71405c819f0f72 0x2f4111419f825a 0x1ac0e3827b09ce 0x14fc3b3819f00d2) (w 0x2c129821504e2 0x10bc01a803f046a 0x14ea005c1610116 0x59c383800d0022))) (q (q (w 0x126a0cfc1df03c6 0x13c413d83e70ece 0x163c008819f09ce 0x1dc0508707001a) (w 0x78c0ef800b0116 0x1aca0cfc03f006a 0xed4361838b0392 0x1d7c12c836f0bba)) (q (w 0x1c3c38c84530eee 0x14442a485430e86 0x1b7c1f3849b0872 0x18740cf86d10db6) (w 0x120423f81df03c6 0xfc0e980a104ba 0x2e0058077006a 0x139a0cfc0930445)))) (q (q (q (w 0x77c383800d0022 0xf9c3d641c583c6 0x28423f84e709e2 0x89403b803f03a6) (w 0x87401a821f025e 0x87c39f808b0016 0x22e045800b006a 0x74c050847f0f59)) (q (w 0x71203bc077007e 0x1da097c6d1045a 0x2c097822507ce 0x4203bc03f006a) (w 0x1dc36f81df045a 0xfc00581870116 0x44278400b806a 0x1de36f8007001a))) (q (q (w 0x1a7a045c40f0539 0x4be36586b11096 0x61e35584530d5d 0xd210ec2df0acd) (w 0x824086421f8efa 0x13ac05e810d8022 0x87c095806b038e 0x7ac36b81e303be)) (q (w 0x826005803f006a 0x71c093810d09d5 0x1b5c0f181df00d6 0x1fac275410d83d6) (w 0x2c0f58209021a 0x6a2093c03f006a 0x240ba81d10072 0xd411a810d024e)))))) (q (q (q (q (q (w 0x436104800b007e 0xd408680690259 0x119415e8026824f 0xdec23b847906be) (w 0x1dcc12986fb0df2 0x143c28384af0a26 0x1aa414883390b02 0x49c05180b90b86)) (q (w 0x74435c85e302d2 0x3402180fb01da 0x35c086803300d2 0x1b5c36a86e70412) (w 0x78c2ce86310d1a 0x11fc0f481eb03be 0xd401f80a10902 0xd400587d50016))) (q (q (w 0xdf2005c25f007e 0x7ac33440278696 0xa041308376806b 0x23c0bb8222807f) (w 0x90c3ce4005800a 0x7d401f4043806a 0xfe021803503de 0x8bc21482610f55)) (q (w 0xd43ce8265048a 0xdf201ac03f0086 0x11d201fc34b06fe 0x11fc20783c90a5a) (w 0x1a639682da8087 0x213a050c1a50871 0x114c371410d87a6 0xf8a093c6df0db6)))) (q (q (q (w 0x44278875508a6 0x49e0938007001a 0x1c006801102a5 0x81c2c7415387a6) (w 0x1bec22986f682eb 0x179c1bd86bc834b 0x71e3dd86068353 0x42404b80990091)) (q (w 0x36424c40978216 0x11fc18f409981b6 0x7cc3d5410b8902 0x99412282430413) (w 0x9760a08587043f 0x97e42485410fc1 0x6740da81e70809 0x1eaa0f3c00b0be2))) (q (q (w 0x17c41218271848a 0xf4270427b8016 0x14d42b482f8852f 0x180c207879f07fe) (w 0xaee30581c7053b 0x17c410b822f04e1 0xd1c2fb42718016 0xd1c42542f98b4e)) (q (w 0xcd612687aa863f 0xdf6004800f09c1 0x10720f0c1e10395 0xe76240837b0ea6) (w 0xe74305824b0669 0x17dc0b88607061e 0x3fc11185cb0bf2 0x90406b808f01e2))))) (q (q (q (q (w 0x17c4105860904e2 0xc3c1ce408f8016 0x17e42fb860701e3 0x182c12080d701fe) (w 0x23c12385cb105a 0x182400585f10416 0x2c12385f0811f 0x13840b9827a81ff)) (q (w 0x182c07885f90202 0x17dc30380d70c12 0x17c412080ff0b96 0x20f207fc08f0016) (w 0x3fc416824b049a 0x1b207fc00b0be2 0x7443d581e50042 0x20b4125824d0f16))) (q (q (w 0x23c1be800b0be2 0x406010829680db 0xaec30181b90085 0x914302804b07ce) (w 0x4040e885ef006a 0x88c036860b038e 0x137c300860701fe 0x904047860904e2)) (q (w 0x1a2021c00b0be2 0x161c2f6829105d6 0x13c0e981e507ce 0x7440e586010bee) (w 0x5d40b881e10c0a 0x120423f85ff049a 0x17c402182070c12 0x1c5c0e540698016)))) (q (q (q (w 0x81c047837d0bfe 0x1b6021800b0be2 0xf841f385330c09 0x1e7c22685530e4e) (w 0x5d430081e7036a 0x1eec036816902e2 0x7f430485ff00d2 0x2c2f880430c0e)) (q (w 0xd426f804a80d3 0x23e175825e80db 0x1534226879f0c01 0x180c20784750ad2) (w 0x182c3dd860500da 0x1a44168035048a 0x11fc02181fd0c0e 0x1012021c00b0be2))) (q (q (w 0x17e2034c04b0362 0x15643eb8767063e 0x71c24e846b06de 0x2c2f8847f0c16) (w 0x992036c609068e 0x6ac12187ab0306 0x10c138800b0be2 0xa3c185841881ff)) (q (w 0x1dcc19c833708ea 0x89c2ac855b0ece 0x169c17c806d0e32 0x17ac2f98091016a) (w 0xd4302848108fe 0x17dc30486010146 0xda2036c7bb0c16 0xcdc20e85f9060e))))))) (q (q (q (q (q (q (w 0x156c3b38773063e 0x169c17c87190ab2 0x5e403684e10176 0x90c30587bb0f56) (w 0x10c240823f0492 0x28c30380350c0a 0x2c2f882450446 0x3fc2fb86090c02)) (q (w 0x1d9c18f406d84e2 0x115c06380548123 0x12ac387846708da 0x15621c854b0a86) (w 0x2c2f8823d00d9 0xa74300406d8086 0x92430586070f76 0x68401a8605031e))) (q (q (w 0x10c00585f100da 0x10e1a38728806b 0x1f2a036c48507e9 0x8cc2d340ff8ad2) (w 0x91c2e5813f04ba 0x40612282430f56 0x12243ac80350795 0x172c124860b06fe)) (q (w 0x5c62fd8101048e 0x5c4220840d0ad5 0xdfc2448759006a 0x91c2e582490c16) (w 0x91412187ab03ea 0xd407041718bf6 0xdfc3ac81010912 0x172c124860b0bf6)))) (q (q (q (w 0x3860b88605048e 0x9941e081890225 0xfcc1a284668203 0xdb2089c4850832) (w 0x16aa0b8c0fb1046 0x16aa0b9c0bd017e 0x1c2de800d0022 0x1c28e41758b7a)) (q (w 0x6c63698011001a 0x72e0088007029d 0x74600b800b0c81 0x48439b80dd0bb1) (w 0x198c16e866083c3 0x79633686710cd6 0x18820a6c3d50299 0x1c276862506e6))) (q (q (w 0x18920f3c00d0022 0x81e0068011000e 0x82e27681410029 0x8f60068011000e) (w 0x5060a0813f0b05 0x172a125c48d0e45 0x1982126c0e301d2 0x9762d785f10156)) (q (w 0x81a138c00d0029 0x1c27342078d86 0x9ee368800d0022 0x8ea14bc01107c5) (w 0xb1c39c429d8fd2 0x6f60de84828577 0xb7600584870af9 0x70217cc00b107d))))) (q (q (q (q (w 0x1434097433580c2 0xd61308034825f 0x20421b4c40f0845 0xd7a1b9c5dd0baa) (w 0x15c090437d87f2 0x9da1d3c0e9073b 0x14e41ff427785ca 0x3b607680ca85cb)) (q (w 0x1292073c0e70921 0xb9c39143b58016 0x106a1e9c6a90797 0x3742eb43df897e) (w 0x103c17282dc87c7 0xf041c982f485cb 0x45e08b8811078a 0x175c1bf82e90e41))) (q (q (w 0xfa612a861c8727 0x99412a82330c39 0x77c30e43eb84a2 0xfae1f5825103c6) (w 0x4921f4c25107d1 0xfbe005823b0ea2 0x1a7c178837f0e41 0xdec04743f58eb2)) (q (w 0xfd624383f4811f 0x344067801f0f81 0x1c7a00fc2170432 0xbd2067c7590686) (w 0x3461e083c3069e 0x18721fcc2f10e41 0xb34145441b84ae 0x1112166c4410f4e)))) (q (q (q (w 0x39407340818102 0x2c0ca823681cb 0x8de129841a81cf 0x17602f805d092d) (w 0x10da02fc2fd0785 0xc9c166441b904e 0xb961e482e4859b 0x1ce218ac1d30629)) (q (w 0xc9e267800b0c66 0xf2440e85370801 0x1b43e987288803 0x7de0fb83c08843) (w 0x65414e442b8716 0x57400f8222853b 0x8bc11b4447842a 0x9940f9823688b3))) (q (q (w 0x114c2f4445988b2 0x9b419d445b8bca 0xbc437d433b84d2 0xedc1a085a088c7) (w 0x213418643b98772 0x1fd418644818bce 0xee4240837f0e02 0xba4173859c861b)) (q (w 0x120618788208773 0x42e1bf84c70215 0x2102248c3710c51 0x340e544998156) (w 0x26427741cb82ce 0xa5e36d8296893b 0x1c8a257c3cb0c09 0x16c2cf44bf8772)))))) (q (q (q (q (q (w 0x168c1b8859289c3 0x178c06f86b889ff 0x143e0ca856c8a03 0xf461e883cd08cd) (w 0x9c6003801104e1 0x14b633787390ddd 0x10e2299c7c70de5 0xa44417453b87e6)) (q (w 0x1c00884ec8a83 0x442754543801a 0x1ada2a4c00d000e 0x10fa2a5c6f506e2) (w 0xc74372443f836a 0x4d406e8120863b 0x16441c986ae8aa7 0x155e1a0871e8727))) (q (q (w 0x180c2f080610aa5 0x4d40f045538cda 0x198c2fc85d900c2 0x19ac1d1858c8abf) (w 0x4d409d85848acf 0x95c12980768ad7 0x182406e853c8ae7 0x157a2c0c6730bce)) (q (w 0x7642d1455f854e 0x5740b081fa8b17 0x15ac28b858682c3 0x149e293866e8a2f) (w 0x72a2c7c73503c1 0x174a1ebc04b07ae 0x3fa0f0c1e10abe 0x1c242f640ff894a)))) (q (q (q (w 0x1abc1fa85908abf 0x176a1fac6a90bae 0xf8c33045bd8266 0x18bc243874487c7) (w 0x1b2434f86cf0d8a 0x176606e856c8bab 0x1882306c3c90845 0x185e008800d000e)) (q (w 0x18a609c81350b49 0x18a42d3813f0b95 0x152636b85488c5f 0x782319c3e3108d) (w 0x1acc30b41e1806a 0x12ec25580c88c2f 0x9c62cb82708193 0x5042d281430b09))) (q (q (w 0x5d409f85428283 0x190e1bf85e68c83 0x178a325c0570245 0x1522326c6fb06fe) (w 0x1c02334c1ed03f2 0x2ac32546438c86 0x200c02b85828c97 0xe742fb46b38242)) (q (w 0xea42f4439d8b22 0x169a361c5c90d5e 0x1d1a09dc13b0286 0x5ac3794143845e) (w 0x1bca0b5c5a10df2 0x164a1dec6f9077a 0x201c14b46d380b6 0x170c09f85e28dab))))) (q (q (q (q (w 0x4fc2ee4707874a 0xb62320c64102ea 0x1aea369c35f0da6 0x1c2635e86bf098e) (w 0x1abc356818708ed 0x7b40f783b88e2f 0x95412882968e4f 0x47c3b087688e5b)) (q (w 0x10f239ac0ab098a 0x10f623383e50f96 0x1cde12a82510c2d 0x152c35c81d90115) (w 0x22e237837109fe 0x2ac09c80350c1d 0x11be1b7873486e3 0x11a2a5c2910659))) (q (q (w 0x95c26f841f883e 0xbc40ec83fc8e6b 0x22c23143fd80ae 0x22e1dd83b709fe) (w 0x16441ddc0570f49 0x18fc36a807688c7 0x1b5601a884089ff 0x167a2c0c5810de5)) (q (w 0x61c394473f85d2 0xd0c3a2c6a90d4a 0x201c37b47478d5a 0x1c642ef47518df6) (w 0x65437a445b88b6 0x15a421e47698cea 0x1c8c25282df0ab2 0x1ab41a1874708a6)))) (q (q (q (w 0xd41d986ab0d5e 0x10f61b881390182 0x1bcc29982e50df1 0x19cc38086fd0dd6) (w 0x1634207860c85cb 0x166c2ce859f0b46 0x1dee1a586ac8edb 0x1be21e5c3cb0a91)) (q (w 0x20ac38c47518ea2 0x1c962d087250b3a 0x62a3bec4a50f69 0xb7c1ff840d08be) (w 0x6541e4836f0a6e 0x1a9c404881d0e46 0x1a94124841f0cc2 0x1aac26f82570d46))) (q (q (w 0xdc409c8035036e 0x62e1b8877b087a 0x83221ec3e70ef9 0xd41e9445f84a6) (w 0x62c1b881390ef6 0x62e39d84dc8273 0x89417480190b0d 0x182430388070e46)) (q (w 0x12bc09c860b006a 0x55a1b8c139006a 0x1e821e9c019045e 0x1ca41d284a508e2) (w 0x182430082e707ce 0x4ec2c383d30c0a 0x30401a83710c5e 0x4e43a681390c16)))))))) (q (q (q (q (q (q (q (w 0xdc612c862e8277 0xe9612b87d90f55 0x10341d281f50881 0x1cd4301879f0846) (w 0xe9630085f1036e 0x75c182840d08f9 0x115c11484e302aa 0xbbc3be845108aa)) (q (w 0xe9430283e70e52 0x202416f836f057e 0x17f42f585f30496 0x129429f834b0276) (w 0xd4303881d0a6e 0xdc409c86090c02 0x38209cc13b0182 0x92409d40e18766))) (q (q (w 0x9542a441398272 0x62c29e413b84a2 0x1bbc09d86530bc6 0x6c20aac6fb0cde) (w 0xe720c5c25104aa 0x7820ebc03507c6 0xf5c02341e1858e 0xafe128825502a6)) (q (w 0x1602177c53b086d 0x16821b8c03509b2 0xe9637c864307f2 0x10e21e9c72f0bd9) (w 0xf5e1f382f103b2 0x18fc09380ff008d 0x944132825503ea 0xc340eb43e3836e)))) (q (q (q (w 0x1ccc28f84a107f3 0xf8c28b8035094a 0xb1c0df43e3806a 0x9940e98069031e) (w 0x145c1fc4437806a 0x120c267843687f3 0xf8e01a84df07c6 0x63c2678061037d)) (q (w 0x9940e980690906 0xd41f184df0032 0x1b941fe859887c7 0xff6373866b0dda) (w 0x1674220c40f0609 0x209222bc5a30b36 0x21c3724471881e 0x21e37386ed0dd2))) (q (q (w 0xaf420a830b0a61 0xb8c22684670422 0x114c40384010846 0x17142e381950792) (w 0x17042df85b50686 0x16a42d885af0b92 0x153c29b84a50ab2 0xaec21842bd903a)) (q (w 0xd424184cf0316 0xf5c29642bb84aa 0xb941fe845700ae 0x14fc0db82bb03ea) (w 0xd424184cf094a 0xf2404342bb83a6 0x62c218863f06d2 0xd5c33482e5052e))))) (q (q (q (q (w 0x99412a82bb0032 0x12942b481b704a2 0x62e01a881d0a6e 0x1284252851f07f1) (w 0x4e415e818b0e66 0xaee1f183b3006a 0xdfc33a87690bb1 0x1564404815508b6)) (q (w 0x178a0aac035094a 0x15640aa813508b6 0x1aba0aac035094a 0xd042eb871706fe) (w 0xaec00c835702aa 0x15a415e818b06e2 0xd41d983e3094a 0xa0413241558272))) (q (q (w 0x1d34394418b84a2 0x18243dd818b0c0a 0x55430080350c0e 0xdfc0e384768317) (w 0x12942b4818b0b96 0x55601a81550c16 0x89401a83b3019d 0x171c2e485c508a6)) (q (w 0x5560aa81390462 0xd425c418b84b2 0x62c2d280dd0c52 0xaee09c85af0b4e) (w 0xe3a15ec0dd0971 0x7cc2a1436983b2 0x1fc42ee825306e3 0xf8e09a856b04ca)))) (q (q (q (w 0x62c33982bd0bcd 0x7cc1e542bd806a 0x9941dc872704a6 0x128431983410e46) (w 0x75a1fcc0350e66 0x1cd41fc43fd88b2 0x8c40c58155036e 0xb821fcc2bd0576)) (q (w 0x35c3d182e18792 0xb1c0f0873f0242 0x1782090c0350aa6 0x1e8c06e85e505c2) (w 0xdbc09041e181ae 0x10c40f0850e8243 0x95c12981e70362 0xdbc3af812106ae))) (q (q (w 0xff41a088090e46 0x207425085370a9e 0xecc15e83f90e66 0xaec0c58155006a) (w 0x8c40c5815507c6 0x1d3412541218576 0x642c3803505d2 0x48415d86090462)) (q (w 0x95c129820883c3 0xf5c30441e784ca 0x180430284a50a7e 0x79c2c3851703c2) (w 0x62c15d82310242 0x171a090c03502aa 0x190c34241558272 0x78600c880e8317)))))) (q (q (q (q (q (w 0x1c840f082e70df1 0x48401a82470c86 0x179a0aac1550462 0x4840aa8135048e) (w 0x786123812082ab 0x16941bf806d0b89 0x4e42e4803503c2 0xdfc2ee413982aa)) (q (w 0x14741bf817c83c3 0x1d5427584e909da 0x147c186839282fb 0x91c01a81e7894a) (w 0x8c400c82098242 0x17742a1424b8272 0x72c0f0806c8577 0x91403482970c7e))) (q (q (w 0x1a612382650486 0x1c8c39282f10c99 0x78625285591012 0xecc0f0834107e9) (w 0x6c4220863e857b 0x9140e98669010e 0x1a412182bd04ca 0xd4252853f0ad2)) (q (w 0x48409c8231048e 0x1a6125815509be 0x4e403483570411 0x1a4123851680d3) (w 0x9141b841558242 0x8262ee82650486 0x55409a824b848e 0x48409c823100d2)))) (q (q (q (w 0x48407081210492 0x3862b3866080d3 0x3fa090c14103cd 0x18fc09380470016) (w 0x99412a81f50862 0x3fe26f81b704a2 0xd6a09ac40d008d 0x174c338867308a6)) (q (w 0x504090800b0cea 0xecc1a180ff0273 0x124c027873881ff 0x12442418737099e) (w 0x18fc09381b10016 0x9540e981f50862 0xd0c09c825104ca 0x3fe03483b301fe))) (q (q (w 0x178a09cc40f0c31 0x1c8c40f858505e2 0x19cc0ec813882ab 0x16bc2c6866d0cde) (w 0x68e3d881a28273 0x1dcc04383a308ad 0x15f440e849f09f2 0x6dc17283b30e8e)) (q (w 0x2c09c867485c3 0x137c0d1804b05c2 0x6dc132825503a6 0x160a09cc0ff00d2) (w 0x1c3424f834b07ae 0x7842be83a50e16 0x4e40a080ff0766 0x2c085867285c3))))) (q (q (q (q (w 0x16342e986710cde 0x1bea173c00b0cea 0xb82174c5a306d2 0x3fe07f813905ce) (w 0x4e637d828705d1 0x18c170c0fb0255 0x19605f806485cf 0xd0c27384530e51)) (q (w 0x13ac3aa800b09e2 0x3ac07684e90c26 0x3fc03283b30032 0xdfc03642e980d2) (w 0x1d5427684f10016 0x198a1abc4e90c26 0xda633085d301e2 0x19c21b8c7071011))) (q (q (w 0xdc4005867506d2 0xb9c09587a901ae 0x88c05e835700c6 0x68c025821505ca) (w 0x5dc0f681f904b6 0x1f1426f82650686 0x6dc07f806505d2 0x1d8a07fc0690766)) (q (w 0x99410682230046 0x2e409680eb04a2 0x994223868085d3 0xd5a1b4c0b905d2) (w 0xba43e28177033e 0x4b401e8369016e 0x6dc07f80b90252 0x1e2418640b780d2)))) (q (q (q (w 0x79c005866101c2 0x3fe0f7843e81c3 0xc201ec03d00dd 0xc603e807f0542) (w 0xf9c03ec00b0ef9 0x13c430984eb02ef 0x2c403419f89ce 0x13a427886130eaa)) (q (w 0x174c229803e8543 0x16bc33a86710ce6 0x2c27f42e98016 0x1c7a186c2550862) (w 0x1dc093800b0696 0x89412a81750862 0x2dc1178231045a 0xd2c0a080e08697))) (q (q (w 0xba2070c0b70462 0xa82174c00b101a 0xd2e03280eb01da 0xd0c1a587830f65) (w 0x8c411283b303f2 0x1a407080b7045e 0xc361a1830c8697 0xfb407b87a906e1)) (q (w 0x8bc1a5830d05d2 0xd0c1128069045a 0x3de05b82310766 0xec01881ed09fd) (w 0x3dc1ab80630256 0xc3417480650686 0x1a4116822f01c2 0x2dc11282310766))))))) (q (q (q (q (q (q (w 0x15c42848620816f 0x38605e80a309d2 0x9a07bc05b0b41 0x9e0ba8077024e) (w 0x19a20b9c0b902e5 0x2c11c430d83e6 0x8ee005823a8473 0x7121a5c00b0e71)) (q (w 0xeb42c441c58da2 0x8e011844286af 0x40213fc27904fd 0x12243e441018466) (w 0xc1624583048467 0xa7200fc15d003d 0x24c002415d8016 0xfe09f803e800b))) (q (q (w 0xe9a049c00b06f9 0xf3c1ef429d84c2 0x85e10b844686e3 0xe3a1bec3ad0931) (w 0xec4307438f891e 0xe8e005856c8727 0x11221d0c3a10a11 0xec419443a58016)) (q (w 0x2be1d780ae8653 0xbba064c1370191 0x4f404b42ef890a 0x9fe141827e812f) (w 0xdf2141c3ab0539 0x121c316429d84c2 0xb361ea82cc86fb 0x152130c2610725)))) (q (q (q (w 0x10429440558916 0x165c11e835a8727 0xd042b4816f094a 0xaec30e837f083a) (w 0x18fc14b8077024e 0x91c12181f503f2 0x1a2a0b7c24504ca 0x1d0c12382bb0c82)) (q (w 0x49c1a1846b0ac6 0x8b4118863f00ee 0xecc0b78225045e 0x8ca0b7c0b7048a) (w 0x18fc09382bb081e 0x53a119c1b10a92 0x6920a7c0bf017a 0x5ac23b847908e2))) (q (q (w 0x168417883bc82d7 0xbc61788724847b 0x1f8421c83e70dc9 0x14a11ec23d05e2) (w 0xae418b8323050a 0x8fc02540538726 0x5aa11fc4df048a 0xedc09c85210ee6)) (q (w 0xae61d987a90686 0x7642cf84c70b41 0x1c3c292849f047a 0x19da11ec1390a46) (w 0x9a61348691072e 0x1be435481a50fc9 0xe5437f41a58b86 0x1d9c3b9816b0e2e))))) (q (q (q (q (w 0x22c28f85210e12 0x28c05c834303c2 0xbc61d987a90252 0x4e215cc16f0571) (w 0x14843b9816f02d6 0xecc3d4816f0116 0x13c41a087408273 0x4e419e80d3003a)) (q (w 0x3d415c80b9025a 0x2dc03482f101f2 0xfb402940d382de 0x1efa029c0fd0256) (w 0x4b407c820b003a 0x50405c80b30252 0x1a4123805301a6 0xd0c07040d3816e))) (q (q (w 0x4ac09480630172 0x15e209cc0650766 0x13a420784530622 0x147427587410eaa) (w 0x3e407a877f09e2 0x5ae032813901ae 0x18c0b9813f09d9 0x194095812907da)) (q (w 0x5f4187875282e7 0x1dfc278874109d2 0x5cc06b80f901ea 0x91c02987a902d6) (w 0x1a406980650766 0x1bfa029c16f016e 0x1c2420683a108f2 0x1dcc0f384090e2e)))) (q (q (q (w 0x38429081a10082 0x28c05c8343076e 0x1ea409581290042 0xc440aa40d38766) (w 0x13c43a0875509d2 0x3d407c80d70efe 0x14c11f80d281c3 0x14e05b806902de)) (q (w 0x13c43a0834101c1 0x1e02070c0f501f2 0x53c0a8402d805a 0x4a41f680210726) (w 0x8607e84cb0256 0x4a407c802d0415 0x14c0a080b90166 0x840b78247036e))) (q (q (w 0x2022016c069016e 0x1d0427483410622 0x3e407a877f09e2 0x14e032813901ae) (w 0x1454387871909cd 0xd04229830f06ba 0x13ac3a0875509d2 0x3e407a877f09e2)) (q (w 0x1ea4029817301ae 0x8401680650766 0x5bc05b8069048e 0x1c3c11e81a4805b) (w 0x7843d4808b0a46 0xecc1a182250282 0xb4118816f048e 0x22e03480b70042)))))) (q (q (q (q (w 0x3d4276813f0b55 0x1ea40b5817301f2 0x91c03280210766 0x5bc05b80690116) (w 0xa2a045c02d0462 0x103421284330552 0xaac0b1819b0812 0x7401286d3004e)) (q (w 0xee41818121034a 0x127c387832f025a 0x2405f87870a22 0x14942918319013a) (w 0x35c07a80e10a3e 0x1ea41cd80d3076e 0x8940b782470282 0x8c41a18353045e))) (q (q (w 0xb411683d90766 0x2dc04580690042 0x14c1228640804b 0x8b411783b30f52) (w 0x2dc010802d0462 0x2dc1238069004a 0xe3a013c249004b 0x16340ec802d87ce)) (q (w 0x14e337866b0ce6 0x14e029800b097d 0x22e1e5800b0861 0x940db873500a5) (w 0x9c0f98052813b 0x94c013808b04ca 0xc92029c02504ae 0x99419e83430172)))) (q (q (w 0x88c046845e8167 0x5043b780b90252 0x9640f981830312 0xc9c241408d84ca) (w 0x10c40d880b90016 0x2cc029808d0c82 0x994129825703a6 0x9403483b304b2)) (q (w 0x22a029c1b7004e 0x2de1d9834304ae 0x95c069c2590c81 0x8bc1168231016e) (w 0x14e013802500a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,828758000223346835),(3,1026919682631073927),(5,516155),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,95663820357678),(12,16174743697),(15,815243352043864208),(16,14698373279),(17,102266930585735),(18,1134977481351872559),(19,842243505572790319),(20,693282995252667918627511648273),(21,873791246241448070),(22,2454451367624149564053492215316497),(24,53198934853679317580349574),(26,10603716655),(28,8670843510289723646111),(30,783711556978466950),(31,309521584107469920160161439769),(33,299616552525258933874517852185),(34,8301953677456122576942),(35,8707921672960638042284),(36,16616688715103144019930474951534026758),(37,9298240006267967209642),(41,8855491068068643979311),(42,407816507271813973339533161295000989058997432497122033091269533769734),(46,122406174417886809864421391),(47,132506252443793),(50,10671497351),(51,72543260834744847966658703),(52,711639116379045935),(54,4612231017210527318078),(59,98967590600824),(62,38690090808160015501189176),(64,72846488431829688402452620),(67,114857251103395483231395942),(69,39880612847444159549475916866682290208),(70,76471421108175966093189153),(71,37783101309053011197403153),(72,124826055505240290765250582),(73,28413151371721600143802394),(74,76171219020331187833503945),(75,386577386038278509654456906192164514570246),(76,123615100178952994481725446),(77,8892357587952331268290),(78,4766826814078809020600233268469792),(79,1135039062526509102),(80,111229477015901935061671984),(87,67962582269071984779177599206112337934),(89,8855446062863863767129),(98,7651336297),(100,71946372038738822674740844661039046670),(101,87421510361227),(102,247615514018863101733507317766),(103,67705454285144922029277240),(104,8412728728487013326993),(105,76471199693203335824547873),(114,117570471193471488694116358),(115,4722848419710780194863),(117,10671595667),(118,87421711687819),(120,309521584070549423609587408922),(121,990912328639144093),(123,79172890648591),(127,16175136941),(128,123709555024025),(129,878304192523108507),(133,309521584070648508298947698705),(134,1022418832051265708),(135,941344690761965702),(137,4192710258614144095408718211193115768867061794),(139,8412728714190879137937),(142,255042247670697459528776204305),(143,38689094494794762149904406),(147,1135006073687965813),(151,15828315341412536877078),(154,8670987630425534726253),(157,131952670908528),(160,702645114417979425),(161,1974441),(162,2089335797133173826439968242941962),(166,8892141388229699272872),(169,124806650757288),(171,92369581219870),(172,873797843311214726),(174,3947868970543292301326),(176,1080963428250927248),(179,107214464712872),(184,120410617405579),(185,5866767261653634129953),(186,810742502202212376),(187,316949224232528776009641058360),(195,138546586230870),(197,106394769987728037139718176),(198,15532703509397612847192),(203,10994736881380184383498),(204,1085496717980590253),(207,4868238862701899384060636616654904),(209,837765199746654367),(210,113648325283735774079877176),(211,1504313882280853518),(212,981870489063325789),(214,8670987639222433071242),(216,1053941280395296874),(221,124826313710124323868114991),(222,38689094494803559316799526),(226,98967926202470),(227,138549069258782),(228,856689267271199337875698573341),(229,1026919682631098536),(232,102266259095598),(235,47523673768733227501240772875176378399),(242,8634058113475324362766),(248,76473450479740094625972418),(251,139104060448988),(257,1378133375302656018),(258,1378164161628233746),(259,1008905284121591904),(260,842274295858208796),(262,102266662445202),(267,99516071198864),(269,120960977633482),(270,12323366352390885957719),(271,842274295992426526),(281,7707939643711617656605253402067041),(283,16979918934),(284,172627285393434),(285,172627285327898),(293,102816686415900),(294,711654509138894875),(295,102816015515694),(302,837756402310529047),(303,4612194984015327526960),(304,576486592974413846),(308,188022595977283),(309,1661898639633449068),(312,810742502202146832),(314,80273610948675),(315,121198982830933380784816194),(317,98967590600806),(319,132506252288153),(320,1085466478122352670),(321,86441553675605619815735313),(323,138546787524713),(331,98967590600818),(333,12618036868861905264662),(334,10551929449170115747865),(335,132506990280872),(336,623978000237514578751136661560),(338,8006823787225169404044),(339,86441553689108172293513230),(344,8634067138824709439682),(345,14020102025498824941675),(347,1062978719844090060),(349,810742502202245148),(350,41875550031810544706827913915135410208),(351,76171182131325197283033245),(354,8892357587952868163778),(355,86871082655759),(356,1026942225639678146),(357,2028466291749552949036883760136210),(358,8892326058356624605360),(363,10671570959),(366,1909594969065898043),(368,120407194714251),(369,38689906390261073732845630),(370,76171182126821597655269470),(371,120407194738827),(372,76169189527162169223274552),(375,61147023406922231373257586619848196130),(378,8412728724089973784721),(380,576512433309761562),(381,8412728728488691572948),(383,1013427025824710702),(386,13577348635934797389872),(390,98967925956720),(394,132506721067057),(395,14228807826),(398,103371791171249527879041111),(399,103367622207080622914215958),(404,4722645723640808816657),(406,217903743633626957657296543758),(410,11142112670088899641375),(413,1540282755446235158),(417,15033630809),(421,11142315338119512449038),(427,1504258906229702670),(436,76169189653275057579040912),(440,277331515939561726010775109666),(441,8302012226449093894172),(443,810743601982406702),(446,37783101309054662612598832),(450,2028478672963555933725056765018140),(456,70730278001255868624634050),(459,12618090910408166268998),(462,5801160379221589802771945644883994),(463,1135030815786868892),(465,576512433309696026),(466,63145348290971402350547985950191345693),(468,86441553801714655652192281),(474,227057741840443),(477,316941062101426246076518809617),(483,16617114724943864953791974275622780938),(488,1693423836756484184),(489,38689795660254834403442705),(490,16175112368),(500,11275575382),(501,96217804775510),(502,10671571091),(503,28411933665912711857487886),(505,2535600816102142132265419658395682),(507,15638003880),(524,2535581007851665260734022372622370),(525,111229477430241347721068592),(526,1711436585998639196),(527,76473450479738993033724076),(528,4563851682405733396400575938805822),(529,13355929156955920621615),(531,1085463729074946190),(532,101716503920686),(533,139104060448987),(534,1135039063399170220),(536,837768498281513018),(538,15200693639618360639505),(539,6125911694626824464197694478483503),(542,316949224232528776009641082936),(557,113648324905416361943695388),(560,1026940026280878283),(561,2920983923988827478572259577421846),(567,36390212765802177592532319560156831769),(568,8633639242977797611629),(569,37783396492987540009639992),(576,104576695600647841765384221),(577,237503102304318),(585,120407194837134),(586,14499591230488700059682),(587,14942159955973048975366),(589,15200662114420969373776),(590,16617053857906804222867422093791944710),(591,3481969),(592,3514655),(593,14020088512500852285469),(594,227057741840446),(596,3514641),(597,3547409),(600,3547421),(605,3547423),(606,2028404384168011861222355525255174),(607,594254744909292042318321795104),(608,139103322202320),(609,104575551798932480008347677),(610,230906032537662),(613,14698438810),(614,3481903),(615,3547439),(623,227),(624,79172487995407),(626,2028448957264014187361744988487686),(627,80273610948710),(628,80273610948722),(629,1080944184179867760),(630,702641815480746012),(631,15052993570294320398402),(632,80273610948728),(633,86441406115155032525709329),(634,5608467799828595417175),(636,3481935),(637,68917073748282960992862402),(639,623976187808150934638456979512),(640,8855419025868774957083),(641,120411087610010),(642,15237474527328661594134),(645,316950433268988321034756644893),(646,3514711),(648,3383643),(649,3416411),(651,711654512695975969),(652,3514715),(653,123709018415257),(654,1053922586415644778),(659,8855274904080005603375),(661,3383655),(663,3449191),(664,2454431560583041301546289728946210),(665,1053944579064004651),(666,3383659),(667,3416427),(668,3481963),(672,13208413754460270772311),(674,132506453409965),(675,32644945174231755805507610),(676,1080962878159519856),(677,255042247670832568067688701966),(678,3383667),(680,3449203),(682,8265127720761850642528),(683,316949224343182218854067060792),(686,14056995507048368701488),(687,111229440122413787105329169),(690,5866762749257175728218),(697,16979918968),(698,1697927436652413036),(699,209465555796030),(701,9335079445721964413122),(702,233105055793214),(703,188574834868286),(709,9297807599673259991087),(711,4421951569577415685875874931138574),(729,1482928),(734,8264843959342521901073),(743,190773858123838),(746,623994323613798452450728329230),(758,13577380161131920097297),(774,109412029912708484048576559),(777,837749804301860922),(779,981883686357368922),(782,98967590600790),(786,1008886590141939808),(795,37783101309053012204036122),(797,990879339733221515),(799,1135006073687965820),(800,54408008319310178454085665),(801,1134992876058189917),(805,5801001905668187577310696190451729),(809,8855274911783164182555),(836,316941063208429071974319644701),(857,47522984132125641791178723186801106970),(865,708177870553942005196874301471),(874,86444025696937483853619222),(897,196819561537603),(898,196819561537571),(903,3449209),(904,3088753),(905,13909421554458692288560),(906,299607786669183913019509448718),(907,1711506405456576598),(908,13872496542763753201752),(909,8412728729038447247554),(910,15101263953),(911,38690090862203211029659704),(916,36574286196931022201487422),(917,86441553675596823252877329),(918,11275575410),(920,38689795660254835611516976),(921,235304079048766),(922,1139543212647989422),(923,119858043002970),(926,8412728728488691384474),(928,80273610948694),(930,76171181617864256455884862),(932,8892344068353730928655),(933,24181099215703673994952721),(935,3416379),(936,76171181577331859809353784),(938,1134987379708313724),(939,1785951),(940,1835103),(941,1294431),(942,14765744323),(943,16980418780),(944,3449175),(946,123705729687688),(947,3383639),(948,9298212957725321977899),(949,76472675612895760893886644),(950,7342856270845887615980403117383696),(952,316941063023831003756406980633),(953,3416445),(954,97312550895662),(955,1135006074023149614),(956,9335065932174168965274),(958,38690090808160015501213752),(960,1080965077316993168),(961,132502963724456),(962,14020102025498623565916),(966,1134993976173994014),(967,104576326571191325424279578),(968,97315437125678),(969,2744607),(970,10670530583),(971,16913268865),(972,16107962497),(977,837756402579324955),(978,38689094494794762149871630),(980,1135030266030686301),(981,810742502202261534),(983,24181099215703124104921105),(985,1135009373095297180),(988,15101173912),(989,1134993975368638494),(990,72543961905597441805664400),(993,7158151948349799022735),(994,138550948733084),(995,837765196256469035),(998,1139543212648317098),(999,2596457949340327102683570799861789),(1000,316941063023831003756406972430),(1001,15100256345),(1005,11745468558),(1008,13577366650333239574576),(1009,139104395583661),(1011,1441961),(1013,10671513742),(1014,1876063),(1015,80273610948703),(1017,15101296841),(1019,15704342623),(1020,9664454672),(1021,11677720622),(1022,16107044959),(1023,8264857502583775559738),(1024,138546787311687),(1025,86441406115155582617075737),(1026,123709823754385),(1027,37783396492988639521259576),(1028,38689205319407381657403424),(1029,38689094629935189986885658),(1032,8412728726838417309849),(1033,708130114515660456140170567702),(1034,86441664356061815668711446),(1035,5756068777307792465944),(1036,62871522110316104501043340),(1037,1053963273782313164),(1038,228707009282110),(1040,12765709898993713274909),(1045,1134986279055695888),(1047,13208413754460270772294),(1048,837753099548024890),(1049,1433769),(1050,299616552525258933874585165906),(1052,8855450560964926316688),(1053,131955691233424),(1057,15101239504),(1058,132506990280809),(1060,1711436585461702748),(1061,12618090910408166268950),(1064,14698143891),(1066,99517480624262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305685,get4 s1305685 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305685 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c04581f30139 0x2cc132802700a6 0x94c0db83b300d2 0x5a41114053804a) (w 0x133c02781fd0382 0x35c241812d05f2 0x19040b9800b0172 0x14c04687810862)) (q (w 0x964132825303a6 0x95c0138069036e 0x34c0454053804a 0x8bc11682310686) (w 0x941d9825700a6 0xb5c1a54053804e 0x120c1d184cf01ae 0x10c40d8800b032a))) (q (q (w 0x99412981d303ea 0x1834273408b84ae 0x440068007081a 0x14dc1b7875f08fa) (w 0x155c40e880908a2 0x187414b81b10016 0x8bc112843100ee 0x22c1188343045a)) (q (w 0x9c02981b70e6a 0x34c1d98069004a 0x8bc116823104ae 0x6dc02987350116) (w 0x96013802500d2 0x1a9c35481d90695 0xd0c11880b2804f 0x1a60f987e680a7)))) (q (q (q (w 0xe0423383f308e9 0x1b4113870f0ee6 0x2c40384c5103a 0xf6c225408b88a6) (w 0x1534387839708ce 0xc3c2b4856f0ece 0x12ec14e85b8811b 0x7fc298409d8906)) (q (w 0x113420984150616 0x114c1e4842305c6 0x13142a8857d0a72 0x15c3e885c88167) (w 0xd43dd882b08a6 0x16743258604816f 0x1f42069c0350b86 0x16142d280e180ae))) (q (q (w 0x166407085be81eb 0x171c07086ac81f3 0x38601a86090b42 0x34c1f380f90c01) (w 0x2dc2ac84bb08ce 0x38401a84a50906 0x1ba402b854a8243 0x484303859f0b8a)) (q (w 0x38401a8745006a 0x7f412088308243 0x113c0c780d701ba 0x154419881bf0d66) (w 0x13143d284cd0976 0x15c0ec857d0906 0x17242e1858308a6 0xd1c2d285a70b8a))))) (q (q (q (q (w 0x12741ce4139806a 0x32425d80a905da 0x15c0ec848308c6 0x16443548349069a) (w 0x1a8433b85d70bee 0x48409c85b50c36 0x1ca064c03501c2 0x1241638071062a)) (q (w 0xa6c05380ad018e 0x172c2c382270c02 0x129c2f585f30b4e 0xf941e884c50ec2) (w 0x12942ac84670302 0x1e92039c0350e3e 0x134c000805d0162 0x524108820309a2))) (q (q (w 0x1544171844d04da 0x7540cb4001898a 0x160c0e181c10992 0x2c4055811b092e) (w 0xf241ed83dd0672 0x3e4000814b04de 0x1acc06c80db01ba 0x1c7c233807301ea)) (q (w 0x156426684bb0ec2 0x15f424184c5016e 0x60648035094a 0x181c2e280ab04c1) (w 0xe0c03640018002 0x1ccc25080af09de 0x16ec2d88345067e 0xd1c2c180570b52)))) (q (q (q (w 0x1ce3e785b680bb 0x169c2e2805d0b91 0xd400083470b4a 0x75406d84bc8003) (w 0x12840248071073a 0x2a405280c70952 0x1e9439982270452 0x1a8430d8035100e)) (q (w 0x17dc2c880570cee 0x13bc1c187168093 0xd241a6839d0132 0x12405484a10ad2) (w 0x15c3d28733094a 0x175c2fb86ab0b22 0x1abc30d86a10cee 0x601a80010b6a))) (q (q (w 0x1632024c3470b91 0x17606e825d0776 0x12840eb86b301ea 0x18419640718e66) (w 0x128402e86b28133 0x17601a873301ea 0xf241ff81b907c1 0x2a60558814814b)) (q (w 0x1292038c03500e1 0x14fc2958535014a 0x20d2052c40f060a 0x1b2c34f86b1061e) (w 0x1b24366802100a6 0x2be118836880a7 0x199400587290686 0x1b2c367845300a6)))))) (q (q (q (q (q (w 0x6dc36286c90d9a 0x18c3124053804a 0x2c6032812b07da 0x176c07580ed0c49) (w 0x1554358830f0a16 0x2c603280b10ffe 0x50c1228243040d 0x6bc09a8474816f)) (q (w 0x89405982650d8e 0x6dc1a180cf08ce 0x114c34f86230cfe 0x156400586cd0d9e) (w 0x199436283b50ad2 0x1b2c26f8025016e 0x14c05b80af004a 0x1b2c36784530162))) (q (q (w 0x940db86cd0d3e 0x178425186b680a7 0xf9c2ad80a50ee6 0x1072057c4530e32) (w 0x178c35c837b011a 0x1ad2046c453015e 0x177c37386e5011e 0x292047c08d0b32)) (q (w 0x170c2e080a587ce 0x23e04783470b7e 0xa2c12f82df1085 0x1a5c37c81a90de6) (w 0x10b426f82b7011e 0x1a4c3de408f873e 0xe7c0e987b9011e 0x29c02a408f8042)))) (q (q (q (w 0x1d9c1cb884b052a 0xd1c42182df0936 0xa1c376813d0516 0x168c2e486fb0d7e) (w 0x18f437087010dfe 0x23c34c85e90d36 0x74c0af8179073e 0x9943c08245048e)) (q (w 0x14c3dc81b70042 0x23e18e86b680ab 0xd1c1bd8473100d 0x5d415d80770c2e) (w 0x89401080af848a 0x154123822d045e 0x11b416f87128163 0x7641a380c79086))) (q (q (w 0x172437d82870516 0x1b8c34d87010b46 0x76406280c6819f 0x167c37b828b068e) (w 0x1b6c34985c50dfa 0x91c1cf80cf0162 0x1ee40108055044a 0xb7c2ae405580a6)) (q (w 0xa2c1bd88430e2e 0x1abc123839f0bae 0x1a7435486a30cf2 0x1a9435481d907ce) (w 0x1ee402a86ad0b22 0xd5202ac02100a6 0xc04058c3c51086 0x6dc41c8054818f))))) (q (q (q (q (w 0x29428e405580a6 0x1ee406340cf89ce 0x16bc0488662818f 0x1b420e800b0ad2) (w 0x9f431d802a8123 0xf043f983550656 0xc7c005857e81b3 0x36e2e486750d7e)) (q (w 0x13341a540f58122 0x1bfc37b86f105ba 0x29435340f98ce2 0x46e35786a50d52) (w 0x3e408d838d01e9 0xdbc088812b009e 0xb9405180bf01b2 0x3ac10680470446))) (q (q (w 0x5840c1842d04b6 0x9943c081d3035e 0x15402988390f72 0x31a06cc1b709be) (w 0x1f4c40340eb873e 0x149c005806d01eb 0x6941da855881f3 0xd1c03e41118cde)) (q (w 0x1f62e48675050e 0x18fa075c83901d5 0x1dc0058347100e 0x9541f4843102ea) (w 0x154029883901d6 0x8b41178225036e 0x29433640eb81b2 0x1c743f040a58cd6)))) (q (q (q (w 0x127c19e83470b82 0x29400582dd0e3e 0x1f608d807d08a6 0xb9403e80f90b15) (w 0x198203ec1b70222 0x1b400584731062 0x6ac0da8404814b 0x31c3f9838d0f66)) (q (w 0x14c41c80eb00fa 0x89426f8055036e 0x3143be407d81b2 0x19c437b83470016) (w 0x1f42e286ab0dfa 0x14c41c80d9044a 0xa8202ac055036e 0x1cc2d2407d89ea))) (q (q (w 0x202a039c3471062 0x6a4339830f0016 0xdec3c740d98d7a 0x15642e986630a22) (w 0x114c403846b0016 0x1ce229807281d7 0xdec03640eb81d6 0x44600585ce81f3)) (q (w 0x3e206cc0eb01b1 0xfa4075c5d70016 0x1abc35686610d3a 0x4ac06b80f081f3) (w 0x2c41bd807b00da 0x18fc03b86170c3a 0x90c1cf8209052e 0x1ee1228265048e))))))) (q (q (q (q (q (q (w 0x91c31f80af0c39 0x8941168297048a 0x914010806900f6 0x99203dc05300aa) (w 0x8c43b2812d00f2 0x33c27540798172 0x2be03283ed0196 0x96c2a480ed019d)) (q (w 0x177c31b837c8197 0xb7c37386e50d6a 0xe7c03980b1011a 0x35c00280cb04a2) (w 0x1e403281b7015e 0x3e413281af03a6 0x38c2f4400580d2 0x1da412883a3015f))) (q (q (w 0x1433a86bf0c7e 0x1e403d806905ca 0x14c13281af00aa 0x137c0234005836e) (w 0x103c24f83048197 0x1bdc37486f105ba 0xb9400286710dfe 0x74c03d81b70196)) (q (w 0x1ee413281af085a 0x16029805500f2 0x33e331837b0ba5 0x19cc18781110985) (w 0x139a076c6bd0352 0x13d4229800b0e52 0x13c427587550c26 0xb9c42884e90e82)))) (q (q (q (w 0x1e403d8065000a 0x1c7a002c05300aa 0x1dc30e800b068e 0x4462188175024e) (w 0xfc416d82cb05b1 0x2c2be877d09f2 0x19d437d86bf068e 0x18f437087010b92)) (q (w 0xa2c06b831b01b2 0x1f4009808307da 0x2064027806305be 0x9540d9839f0062) (w 0x1ee4032811102c6 0x89411680f904c6 0x1e403d8069000a 0x1d02018c05300aa))) (q (q (w 0x194173885100fa 0x11741f9847880fb 0x129438f877d0ad2 0xd1c005837b0636) (w 0x1bdc35d85e50516 0x1aac37e86710dfe 0x1a4434986350b8a 0x95403e839f0062)) (q (w 0x894116811102c6 0x1e43dc807b000a 0x16029805500d2 0x144418f879506b9) (w 0xc3c20e85690ece 0x1dc30b861d06f6 0xaec14b863f02ea 0xba018c2470486))))) (q (q (q (q (w 0x1d94096801d00f2 0x1560a180b904fe 0x50c12280210061 0x8c01e403180aa) (w 0xc7c051812d0252 0x10c400587330a1a 0x5d403b86170c3a 0x6bc02a8143036e)) (q (w 0xc4c1e3407984ca 0xcc14c82c10c3e 0x212c19d83370672 0x56423383d108ea) (w 0xc6c2ac85690ec2 0xd5425284c504fa 0xdbc06783c10016 0x114c05180bd0122))) (q (q (w 0x2154111407b80e6 0x1ec06d407d842a 0x1c0203dc0a3073e 0x1f2041c5e701da) (w 0x4b203dc08300f6 0x1ea011c0bf0046 0x3ac34e407b836e 0x1ec35786ad0cc2)) (q (w 0x8c02a807904a2 0x1e602980050062 0xab4014837108f1 0x1a240c884ad0ad2) (w 0x13840ae83a3094a 0x28c071837b027a 0x83c128807d0bca 0xa5c35d83470016)))) (q (q (q (w 0x1bf42cf86710dfe 0x1e431a85c50d56 0x9940e981af0046 0x1540a1842f036e) (w 0xa602980050062 0x29438f800b019d 0x1df203cc45300e6 0xd1c005807b908a)) (q (w 0x20c03c85c90cea 0x1e60888255036a 0xfa42eb837b0149 0x1e435786ad0d3a) (w 0x2c0da807a80f3 0x1bf43388297068e 0x98c03c85c50d56 0x1540a18225045a))) (q (q (w 0x1e602980050062 0x1e413281f90051 0x18ec0374029800a 0xf043f983550656) (w 0x562037c493071a 0x2c418b827902e2 0xc841b340799086 0xe1c09583c10082)) (q (w 0x197c309809b01f6 0x4ac020836680f7 0xc8413e815901f6 0x1a4a03ec3c106aa) (w 0x26c34d869700da 0x2c03e836f070e 0x59403c82f700f6 0x6bc0fc806f04b6)))))) (q (q (q (q (q (w 0x1540db82650046 0xa8c058406f90a2 0x29203cc3c5088a 0x7bc3c1407b81ea) (w 0x1bc112822d0222 0x50c02a80310052 0x1cca002c053000a 0xd0c2dc80ab025e)) (q (w 0xa601a869f0bf6 0xc63be8807050d 0x171c304813701c1 0x13cc2e440538b42) (w 0x182c36186be80df 0x296055831e8123 0x17e42c981370b6d 0x181c1d485e4817b))) (q (q (w 0x161206cc5c50d56 0x172c2d280db826e 0x2f406c806d06f6 0x128404880530192) (w 0xaea05ec0350e66 0x185c0ba861d0752 0x90c05e80690f56 0x1ccc2508245048e)) (q (w 0x1b2070c005006a 0x1b3436586cf0f52 0x1024046808681d7 0x133416381bf031e) (w 0x12942b4833d0afa 0x2361a78461006a 0x3b602b8133054d 0x182c2d186bf0bd2)))) (q (q (q (w 0xdec2eb40f5806a 0xf0c206808d0d3a 0x1b4229836f08ea 0x128407a84a50ad2) (w 0x1792046c0350e66 0x181c2cf86bb01da 0x120430440ed806a 0x23435685e70d7a)) (q (w 0x57c08080f501da 0x8c413281d30f02 0x1ccc250881d0a26 0x38412381b701d6) (w 0x2360128005006a 0xa5c31f84810c39 0x1a4125821f0c2e 0xd440e8513011a))) (q (q (w 0x38412182450462 0xb7c177408d800a 0x486055872a81c3 0x4be2e486750d7e) (w 0x198434e81370505 0x4d62da85f70b22 0x167c33881210d75 0x19ba090c5c50c0e)) (q (w 0x1a3431886ef0166 0xf0419e871908ce 0x2ce036845306de 0x1db4059812f0c15) (w 0x6dc26f8047010e 0x14dc25285690ab2 0xd439984a1103a 0x8941178110825f))))) (q (q (q (q (w 0x10b409781208273 0x14c09a80bd04aa 0x9401487b9011a 0x1401a87330942) (w 0xa642e680cc817b 0xbe41b080850036 0xc3c425839706f6 0xfc420c401b849a)) (q (w 0x6c35c867b0c3e 0x6041e083550636 0x119c1b780cf08ea 0x1ec036845307a2) (w 0xe7c048820f00e6 0x12942b4855904b6 0x207428984c50ec2 0x5d200dc7330942))) (q (q (w 0x9440ab8737014a 0x6e26287610036 0x994048822500f5 0x128400d81ed04aa) (w 0x95403b401b8e66 0x6c041807384a2 0x36200dc03501f2 0x1a400d86bb0e5a)) (q (w 0xd439984a1017a 0x940028029011a 0x7fc0bc81128037 0x11d41ba82f9040e) (w 0x114c03680e904a2 0x1b2435880eb0cca 0x1a7c36586cf0bf6 0x156433f86cd0c46)))) (q (q (q (w 0x572014c4a50ad2 0x1afc37a805701d2 0x1db4059860b0cea 0x10dc172811b010e) (w 0x15a42ac81b709be 0x133440e8537094a 0x6bc01481d30afa 0x23400d823104ca)) (q (w 0x2160128005006a 0xdec1e0880506e5 0x130a048c06d06de 0x19d42f480d106de) (w 0x24618780910d36 0x19f4036836f01a1 0x96c0b280910d7e 0x7fc07083c28123))) (q (q (w 0xdbc1ba86270d06 0x3a4036811705f2 0x1cdc218863f02ce 0x24409d825102ae) (w 0x207428984a50a7e 0x45c0414091806a 0x3e404886df0d2e 0xa40e9808500d2)) (q (w 0x6c1188265035e 0x940028035011a 0x167c06285ec810b 0x1bdc118826503a6) (w 0x81413b84d08123 0xc24044841705de 0xdbc107882108f2 0x45c06882970bca)))))))) (q (q (q (q (q (q (q (w 0x3a417c809100d2 0x19c437f86f70d76 0x1b6435586fd0c0e 0x1a4436d86930c6a) (w 0x74c0d78029010a 0x8c4046802504ca 0x12942b4853f0036 0x1401a881d0a26)) (q (w 0x4c412385da8037 0x9434f85b9013a 0x1a42af85948053 0x91412181d3040e) (w 0x14fc014823104ca 0x942fd86c9094a 0x169a014c005006a 0x4c42f44085902e))) (q (q (w 0x4c42f140898c16 0x1fcc063408d8c0a 0x224036836f013b 0x14c12380c9010a) (w 0x2960148005006a 0x13fc0ba83470c39 0x1b41a3846e817b 0x1eac31f861d0262)) (q (w 0x91c12182bb02ea 0x1da066c069048a 0x334067c2450486 0x1401a80a500d2) (w 0xc1c07940a58036 0x15c0648715071a 0x171401a859f026e 0x32630386fd0d56)))) (q (q (q (w 0x1a41228243052d 0x6c00280a50192 0x1b434b40a58052 0xbec1b784fb0d36) (w 0x57c0808351069e 0xcf439486d08193 0x1b41b783c101a2 0x152431f812702ce)) (q (w 0x914064878100ee 0xbea066c2310486 0xd441a780d989f6 0x1b6c34982970202) (w 0x2941228243019a 0x1401a81b70052 0x94410340298036 0x114c39486c4814b))) (q (q (w 0x1b3c3648343019b 0x38601a80250d9a 0x1db4059806f0c15 0x1cf4043811b01ae) (w 0x96c1c680470eba 0x58426f815f085a 0x9943c081d3035e 0x15a42ac801b036e)) (q (w 0x128440e8537094a 0x14c3dc80350e66 0x1be002802901c2 0x182c2e4808900e1) (w 0x8b409c807b04aa 0xd4029806f044a 0x14e002802901c2 0x41c1f882750709))))) (q (q (q (q (w 0x1524003800d0022 0x44c302406f84b6 0x1c62fb85eb0be6 0xcec36a81310709) (w 0x16a41f940b38156 0xf3c1f880b30b62 0xa3405940eb8582 0x3ac2e1806105b6)) (q (w 0x1aa2059c2c1079e 0x2cc30d867705de 0x604037820f00e2 0xd5423382890636) (w 0xf043f982df067a 0xdbc1e782c10786 0x114c03d806d08ea 0x12942b485590a7e))) (q (q (w 0x15f427c84c50ec2 0x74c01a87330942 0x22440a406f835e 0x18fc05582510bd2) (w 0x182c35785c90cea 0x1ccc25081af00de 0x224054406f806a 0x1abc2e486750bd2)) (q (w 0x4e403d82550c16 0x1bc2d98265044a 0x128400d8359004a 0xa407080350e66) (w 0x1be0298069000a 0x179a038c1311029 0x1824055807100e6 0x1bc35685c70ce6)))) (q (q (q (w 0x1ccc250805300d2 0x14e00280350052 0xf0c16f80c50935 0x2ac03885e5071a) (w 0x181c33886f7068e 0x1b2c2e286ab0dfa 0x129400d802500a6 0xd401487330942)) (q (w 0x15c2ea4053800a 0x5ec19a406f8b2a 0xe0408983f308d2 0x81c10782510bb6) (w 0x107423a806f00d2 0x1b3c2fd86c908a6 0x9433f86230d3e 0x133425285690ab2))) (q (q (w 0x6bc0e980350afa 0x3240fd406f84ca 0x1ce1188265035e 0x96c20782bf0361) (w 0xd9a03dc1af061a 0x34423082730206 0xd3c03d816504a2 0x11d41b783c30782)) (q (w 0x1ee2b48453083a 0xe2417a88110789 0x1a6c044c0d1070e 0x1cc034807b0dc6) (w 0x129400d81b700de 0x99400280350052 0x1ca014c0530462 0x1b3436f86970112)))))) (q (q (q (q (q (w 0xd401281b70052 0xa6029801b000a 0xd4252853f0121 0x224002802900a6) (w 0xa436d86cb0d26 0x6e00d802500a6 0x176a014c15b0195 0x99403881af014a)) (q (w 0x2ac39982250942 0xd0c2dc8665100e 0x1b2c36785fb016e 0x14e0a186cd0d3e) (w 0x89411680bd00ed 0x4c40fc800080df 0xaec140807702ea 0x1bc13282470486))) (q (q (w 0xd400d8143048a 0x4f4000406f800a 0x169c2c381570b96 0x1c600d8143000a) (w 0x4042813101b5 0x11c0d84001800a 0xf0c21d87490696 0x10c40e981b7071a)) (q (w 0xc7c14b407382a6 0x5d405580730e6e 0x1c400083e904a2 0x7e40d78143000a) (w 0x4dc1dd407b8036 0x171c30485a10156 0x14c0fc807b0d5a 0x13342628761004a)))) (q (q (q (w 0xd400d806f0afa 0x4038407b800a 0x168409b805c8003 0x435685c70c12) (w 0x9540da807905fa 0x1ec2d982650272 0xd4012805300de 0x2052000c01b000a)) (q (w 0x28c25080538266 0x94410b87330bb6 0x2dc2ca82070cca 0x6bc00c81430bf6) (w 0x86a02ec23104ca 0xb7c3a4834f034e 0x13e41e183c10c2e 0x1b42be836f06f6))) (q (q (w 0xaec14b863f00ee 0x1be01a82470486 0xdbc1e0834f0589 0x17d4305860700da) (w 0xa4c07240718bfe 0x19e426a812505b6 0x1d2413386150cbe 0xf0c162822b05be)) (q (w 0x201c233836f0302 0x1b601a845300da 0x1a6c07a84fb0589 0x167c02985e480f3) (w 0xd3c03c806d0ce2 0x2ec01780d5067a 0x83c10c82170146 0x64060825b02ca))))) (q (q (q (q (w 0x13e4252855904fe 0x1bc39984a10afa 0x1c40a18265035e 0x4118802500ba) (w 0xbe00280350036 0x63c15584070361 0xb8c1d1836107f6 0x11d418780e9081a)) (q (w 0x18fc09381530c2e 0xfa403982970862 0x15a4038802f04a2 0x133440e8513094a) (w 0x9402e806f0afa 0x41188265035e 0x1401a801b0286 0x28c09987a4805f))) (q (q (w 0x94410b80570bce 0xbc30480770b42 0x8c400c8265035e 0x50c00280350002) (w 0x1440a240018036 0x10440de820103fe 0x1b1c0ca80e70696 0x1334182840d0052)) (q (w 0x15f42ca86c50a7e 0x81c0058069094a 0x1b0436586c90cca 0x940db867f0d9a) (w 0x126a002c26503a6 0x20c41f382eb0376 0x19cc2c6866f0cd6 0x6612480690cc2)))) (q (q (q (w 0xb7c39484650871 0x13d40cf84eb09ce 0x4c33c86970162 0x129429f8279001e) (w 0x212c14886b48037 0x8742db402f8672 0xd1c1e285c10b7e 0xf40944051867a)) (q (w 0xb7c1ab403d825a 0x1441e286eb01ee 0x9a017c02f067a 0x28c017859100b6) (w 0x1fcc23d8029007a 0x8c03481b7018e 0x3ec01540278492 0x9c1c588510e7a))) (q (q (w 0x1d8426684f90036 0x6400584c50afa 0x8c132815f03a6 0x94c1248257000a) (w 0x74c1e940198002 0x2c034859f04ca 0x92437b80c50ce2 0x181200cc0010032)) (q (w 0x16742e180d3026e 0x103423d841a8037 0x7941a5808e804f 0xb1c0df853300a2) (w 0x9c0148035036e 0x13e425081350036 0x1ccc29f8761099a 0x6dc25284c50afa))))))) (q (q (q (q (q (q (w 0xe2c04e401b806a 0x1ccc25080ec8053 0x6401a80290036 0x95c00281d304b2) (w 0x924129826500d2 0x1dac1e140198002 0x40c265401b8af6 0x13b402b81330b1e)) (q (w 0x4c2fa865f002a 0xd400d8009001e 0x4043b28351069e 0x57c03481890032) (w 0x95c002825904ca 0x2600082530492 0xc3c261836f03ed 0x144c013842b0c2e))) (q (q (w 0x2c252881d0a7e 0x10c414b85490576 0x74c0028009046e 0x994124825704b2) (w 0x1392002c00104a6 0xe8c1bc8037028e 0x130c1b080a7015a 0xc3c18f80e304d2)) (q (w 0x144c2628761068e 0x67a004c00b103a 0x1d7c003800d0022 0x115400486170716) (w 0x1df438f83cd07e2 0x10c415d83470016 0x81c14b854902ea 0x95c12c8573046e)))) (q (q (q (w 0x89411782310492 0x41298025000a 0x185c1c58778800b 0x6541d180d701c6) (w 0x1cd421882bb0362 0x81c0b3824904b2 0x6dc00282570286 0x60008253004a)) (q (w 0x161e282a51031 0x2635383470b81 0x3618287110e31 0x3c2007c5750e31) (w 0x196c2e8864901be 0x114c00640118cae 0xfc15d400d881e 0x4e093863f02ea))) (q (q (w 0x19ac2c6802d0cc9 0x1b2200ac00b0cde 0x6636786cb019a 0x5433083410cc9) (w 0xd1c2e140158016 0xc4062401b8d52 0xd1c2df40258efa 0xd1c00640278d4a)) (q (w 0x19d4338866f0cd6 0x3633685af0cc2 0x182c2e480dd1005 0xc14394840f030e) (w 0x11c437a40298016 0x21c18287290052 0x1aba014c00b08b6 0x9c182840f0092))))) (q (q (q (q (w 0x1812014c0290012 0x1aa42e186531006 0x15642b484a10052 0x2c25287330a7e) (w 0x37408f400d801a 0x1562015c00b0053 0xd1c22987190a0a 0x19c4337866b04ba)) (q (w 0x19cc2d786610cea 0x129421a882a805b 0x1662017c3e70e52 0xbc3d186010652) (w 0x1814055811c8063 0x1aa42ce85c30ca6 0xc600580310dce 0xd62e2841d0b91))) (q (q (w 0xd601a83470e2d 0x10e416f83bf06de 0xf9c252853f0ad2 0x6c01bc33d0016) (w 0x6e0168031004e 0x18242f380dd0ee1 0x174a018c6ad0b8e 0x19bc332858d0216)) (q (w 0xf600586750ce2 0xfe122819d0095 0x129428f818b0df1 0x9ea024c6730016) (w 0x11d42b7870f0e32 0x15240ba840f068e 0x6c430e81270c7e 0x3a025c243048a)))) (q (q (q (w 0x19ac207883108a6 0x198433a86710cde 0x2a40e3400f8cda 0x76c24a84d70456) (w 0x5fc0c3882b0426 0x9439483d108b6 0x1ccc25084a50ab2 0x131429783e70e0a)) (q (w 0xccc41740518016 0x169c2e288150792 0x1aba029c3470b4a 0x2402981870566) (w 0x14bc252856900a2 0x2c39984a1098a 0x181405485e28013 0x21c00486a90b86))) (q (q (w 0x129439985690942 0x12c006800f0016 0x33c01586728013 0x179c2e386090156) (w 0xdda004c0090d5a 0x361218245007e 0x1bb4374808b0b7d 0x116c028862b0d0e)) (q (w 0xae00584a50ab2 0x16942d380dd0651 0x14600583470b06 0x89c1a4834d0831) (w 0x16d423a846903ba 0x1c0c0c386af0b22 0x9c1f380510e0a 0x15642b4852f0056)))))) (q (q (q (q (q (w 0xb400584a5098a 0x194c3b886048057 0x6c01586a90b86 0x2c018802d0016) (w 0x137c004800d005a 0x3612781d08013 0x6e00582e90cc9 0x78c01f804b019d)) (q (w 0x13fa016c4df0057 0x8bc10380770026 0x16cc1328245044a 0x632009c343005a) (w 0x49c0e2856f0682 0x1524103823300ee 0x78c121803f0eea 0x4c1188265048a))) (q (q (w 0x91c11a809f09be 0x8b408840138002 0xb60ef81e3044a 0xf400c81410579) (w 0x1b340a080488033 0x661a181e90032 0x176c33284a11025 0x5415e87330bf6)) (q (w 0x16542de85fa802b 0x5600a80318a2e 0xc400a80490d99 0x96c10b80a30172) (w 0x74c0f481df0032 0x1bcc3218784802b 0x15a401286cd0e02 0x137c20284a50ea2)))) (q (q (q (w 0xd0c00d81ab036a 0x99412d82250462 0x1ca200ac0150b66 0x1dc09381c50016) (w 0xd0c12884310a92 0x660ef81e3002a 0x71400583410e51 0x10c41038077024e)) (q (w 0x641f582510276 0x6600a81e303be 0x95400dc2310271 0x5400c85b304ca) (w 0x4e000809f0026 0xdbc2ad87730839 0x114c1a387f30e32 0x191c32885ad008a))) (q (q (w 0x195c32a86590cb6 0xac00987b90002 0x364008401589be 0x40441c83510bde) (w 0x196417f800d00d2 0x400b86450c9e 0x9ac18240118026 0x71401f81b1081e)) (q (w 0x78c2a481d309be 0x33c09381af0486 0x1dd43bb801103c6 0x400a81af0486) (w 0x12a008c247046a 0x10a40868077007e 0x9941228231045e 0x4600080110b66))))) (q (q (q (q (w 0x1bdc37d836f0839 0x5619e80370782 0x1dcc24f80a10839 0xf9c38c855b0ac2) (w 0x19bc335883108a6 0x2c33086750ce2 0x1fcc428807c8033 0x10741d2836f0d72)) (q (w 0x1bdc37d85e30cde 0x15a43a78513005e 0x96c0f484a5103a 0x8c0e9801903be) (w 0x4c00081d1005a 0x22c335402b8022 0x1ba437385bf0bbe 0xac31586870dda))) (q (q (w 0x4c4300402b8022 0x214046802f0bbe 0x78c0f4802b0012 0x74c00081d10032) (w 0x1c5a015c0130022 0xf041b780151062 0xac0138577067a 0x440e980130032)) (q (w 0x13c43e182e0802b 0x20c00488510046 0x179c2e385a1027a 0x5437e86ad0d2e) (w 0x7a40f1801304b6 0x440e8802d03be 0x2c02140098002 0x5d42a48077024e)))) (q (q (q (w 0x9441f48431038a 0x7440ef81e30012 0x1392004c0010022 0xc4c14a828f0706) (w 0xcdc19c841d0616 0x15642ad87670ee6 0x184c22980330e32 0x199c32e86110ba6)) (q (w 0x198433a86710cde 0x66099811e802b 0x178c2ce86050ca6 0x5600a800b005e) (w 0x9e1e2810f01a9 0x18043d1800b0031 0x542ef85990cd6 0x2ec05c8027067a))) (q (q (w 0x86410b80a3016a 0x7a40f181d304b6 0x108200ac23103be 0x71409382970016) (w 0x94409d87770862 0x77c0f18013002a 0x24000801103a2 0x18240998028802b)) (q (w 0x85c2f380a30172 0x1dc2d0800b04a2 0x77c00480150ce6 0x440e881e303d2) (w 0x101400740098002 0x1d42007c4df0016 0x15dc01a4015804a 0x5419e83c106de))))))))) (q (q (q (q (q (q (q (w 0x96c0da81ab001e 0x1fcc03387da801f 0x2a200ac7b90786 0xdbc00a86090262) (w 0x128420286f31092 0x2c25287330ad2 0x1be42e386730bce 0x6ac00786ad0e02)) (q (w 0x137c00d81b504aa 0x400881d10026 0x99411882250b66 0x16cc0a640098012) (w 0x360a1800d03d6 0x3e0b181ef0a89 0x260008009001a 0x40e840118492))) (q (q (w 0x14bc2a040018022 0x1dc1e4800b098a 0x18740d884310a92 0x9940e281e3052e) (w 0x2412b801104a6 0xe420240138002 0x15f424f8305081a 0x10c42a480770016)) (q (w 0x7140e981e302ce 0x137c009825304ca 0x400482570022 0x9ec1a381768027) (w 0x1874218854900ee 0x8c4117825702ea 0x240098225045a 0xd0410340138022)))) (q (q (q (w 0x12fa00ac61d00ee 0x99412c81e90a2e 0x1dc009843d044a 0x9ec00884310016) (w 0x95c41982070a92 0x5400482530002 0x20cc004825704a6 0x72430b40138002)) (q (w 0xf0c15d836f0716 0x146424d82df04b2 0x2c14b8733094a 0x20cc30e83e70862) (w 0x1cc200ac25704a6 0xb7c118826503a6 0xcf41a383c502ea 0x2c1f38013002a))) (q (q (w 0x10c430e807704f6 0x94c12b88330a92 0x2e00080110012 0x4612b88330a91) (w 0x40db87e30019 0x1f32000c0090016 0x16ca004c41f0356 0x3fc02380070876)) (q (w 0x31c00487c507ee 0x6b41b183c30fe6 0x137c3f680650006 0x4b400e876500d6) (w 0xe0778759017e 0x8bc14f840d0a8d 0x74c0ec82650ffa 0x19841e4819502ba))))) (q (q (q (q (w 0x1fdc1d686ab0d4a 0x13c03587fb0006 0x1fe405f80d7025a 0x8405f812900ca) (w 0xc5a001c7570eb6 0x1d641b6836b070e 0x26428875a800f 0x243f782e10eb5)) (q (w 0x104003400b8006 0x243f780fb0016 0xe3ab875b0006 0x1e40d82b506c9) (w 0x2624584850df5 0x1be2005c0af0d7d 0x24a009c485090e 0x5600182af049a))) (q (q (w 0x6600180e30125 0x65400a401b855e 0x260048700802b 0x7635e848b0d71) (w 0x86103848d00ed 0x96304848b0c09 0xa6375848b0dcd 0xae24582eb0b41)) (q (w 0x22016c24d0471 0xc09140098026 0xbe00181248027 0xce2018c00306bd) (w 0xc16c40338006 0xde00182da806b 0x74200bc003002d 0xc1f740398006)))) (q (q (q (w 0x36001800c807b 0xc2000c0030001 0x26430540038a26 0x4a01fc47f1002) (w 0x1e4c01b404180b2 0x11fc17587ae806f 0x16401b80408087 0xde14880ab08fe)) (q (w 0xada01ac2df0069 0x1822020c4030586 0x1c6c1c840458f1a 0xbdc38d40498516) (w 0x141c001801c8097 0x1aa400480330716 0xdbc19e82d505a6 0xf0c1e280a301ae))) (q (q (w 0x13c16f812d0256 0x1f6c0c281ca8007 0x7340e782650b66 0x1842ce865503d2) (w 0x181402786d700b2 0xe6400440038006 0xe2c00440518786 0x1ae4280803080a7)) (q (w 0x144c1e1836f0716 0xcb400982d10966 0xc08c847f011a 0xd1c055800905be) (w 0x4e16f80510df2 0x1b5c347851b0af5 0x170c1e182df0012 0x1bba009c2df0026)))))) (q (q (q (q (q (w 0x137c071840502ba 0x11ec0e9866f0346 0x152411782650492 0xf0c12b865504a6) (w 0x2412980110d72 0xf0c02880530bc6 0xb7c35480130c0a 0x22001c6c90006)) (q (w 0x1782008c0010492 0x1bf2009c6f506f6 0xd41e14031890a 0x8b430b403589f2) (w 0xb241664051845e 0x1524245807680a7 0x1a4129805d84ae 0x121431f40658012))) (q (q (w 0x1bfa035c07700cf 0x1e5c00040318062 0x1ab402b832c80db 0x8202bc5a10b8e) (w 0x860a1825704a6 0x19e1218067019d 0x14a037c37b0035 0x924033405387aa)) (q (w 0xde09b803680e3 0x1b400080210f31 0x400480950043 0x1b8c025c28b0096) (w 0x121434d8389070e 0x84000838b0012 0x1b7c34b804a80db 0x241c4838700da)))) (q (q (q (w 0x12e01080010716 0x137c0db81990019 0x1ce05f812880db 0x102c15a83630eaa) (w 0x4f401f81a310a2 0x7bc0fc80670b46 0x9fc19e80530b92 0x1b400b83c50286)) (q (w 0x17a4357871b0136 0x11fc24286e30d36 0x12c26f838d070e 0x84000838b0012) (w 0xd8c03984f0807f 0x68c428840b056a 0x168409e80570c12 0x1e440f781eb03f2))) (q (q (w 0xcf402985c7019e 0x11fc1e2814304fe 0xe342f3870109be 0xe1c34b809b0e36) (w 0x1bac35682910dbe 0xe2c004804b007e 0x8a01fc0210002 0x3fc07785650f66)) (q (w 0xdc3048503000e 0x1fcc1ac86eb07ee 0xc8416f82850d5a 0xbf42d08143019e) (w 0xf041a785c70786 0xfc0008009058a 0x1e01086970dbe 0xd3c16f80370b91))))) (q (q (q (q (w 0x1b8c16283c30d5e 0xbf42d140238d36 0x1bb4011c3c30046 0x2400383c1090a) (w 0xde0108001007e 0x1543dc80490781 0x1c24286e30d36 0x4004803f0fe6)) (q (w 0x10ec02340498042 0x3431f81b70b66 0xfdc02480ff09be 0x182c1e181430fe6) (w 0x1214004803f006e 0xde0108001000e 0x112023c0fd0e79 0xf0401b80470046))) (q (q (w 0x1214371869b0dda 0x840008009000e 0xac0014007807e 0x1684245859c8007) (w 0xc840f882b08047 0x1d743af82c505e6 0x20ec3b5402b8982 0x94c3f9802b00ca)) (q (w 0x1d7400084c10782 0x1e01f8021000e 0xae35e84850d7d 0xde2d184850b41) (w 0xdc01182570019 0x1943ed800c807f 0x18402c8017007e 0x41201fc47f009e)))) (q (q (q (w 0x96409587eb0076 0x6cc03580710f56 0xbf40fc807f0b66 0x1c010806500d2) (w 0xdc12982708077 0xfc01d800d00b6 0x5a023c143009e 0xdc02d81ab084e)) (q (w 0xec23f804704ae 0x17201bc04f007e 0x16c12980171066 0xec01b80230012) (w 0x4027847f007e 0x1cd400a81b0802f 0x1ac1b783990862 0x50c00083c300e2))) (q (q (w 0x1442d9802105fa 0x6dc00381f904ca 0x18c0264015801a 0x1401d8115059e) (w 0x5408c805f0002 0x8c401082fd0286 0x202002c1f904ca 0x8c400281b3036a)) (q (w 0x8417e81f904ca 0x1bd43b4801a800b 0x1f1c03740158bd2 0x5424285e70de6) (w 0x121433a4015836e 0x12142f3401b8ce6 0x2e01580e30016 0x7a009c0130029))))))) (q (q (q (q (q (w 0x1a840a240158442 0x212c0e082010d4a 0x1d842668269005a 0x12d425b833d0e9e) (w 0x9c0c881930966 0x28c05d803d005e 0x11401880150446 0x1400b802100aa)) (q (w 0x83c015847f001a 0x74c10a8219045a 0x6c005806b0b66 0x4007814300ce) (w 0x4c00d4005800e 0x2c421d80408027 0x4c010839f000a 0x74c00d800b02ba))) (q (q (w 0x19c00b806b0b66 0x4003802b0286 0x1626f800f001a 0x6426d836f0069) (w 0xabc0ca80e30476 0x924218841f0362 0x94c30b81530576 0x5c0038021000a)) (q (w 0x3c00681b70286 0x412c806a800b 0x3c0a1800504a2 0x178a005c011000b) (w 0x22006c5e70916 0x3e002800104b2 0x46337848b0ce5 0x12c40e0816d012d)))) (q (q (q (w 0x1fcc27e836f099e 0x1ab406385c706ae 0x38c011847f0eca 0x6240bc800f001a) (w 0x19400180110052 0x9940e980210766 0x20cc01c8017045e 0x14003801d0016)) (q (w 0x1b7431c86950002 0x10c14886ac8027 0x8c2458013004a 0xa4007800d01c6) (w 0x7400580650022 0x4e0008005000e 0x4cc3a582910d51 0x38c011847f004a))) (q (q (w 0x44014800f001a 0x841d980650006 0x14003801d0016 0xca00ac0130002) (w 0x1d8408480750186 0x13dc1b784ab0962 0x1fcc1a3813d09fa 0x31c2e1829106ae)) (q (w 0x1be400a87650d52 0x74c0c480290026 0x8c00b822f04ca 0x841d980650006) (w 0x74007800d01c6 0x2c0008011000e 0x24129805d000a 0x50002))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h91 h94 h95 h96 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1305685 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1254,(R (R Z2726 u55 55) u61 61),(R Z3975 u115 115)⟩,⟨(R Z405 u80 80),(R u98 Z1736 98),(R u63 Z3246 63),Z4086⟩,⟨Z664,(R Z2060 u103 103),Z3703,(R Z4167 u124 124)⟩,⟨(R u18 Z985 18),Z2348,Z3886,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u123 (R u91 Z1387 91) 123),Z2782,Z3998⟩,⟨(R Z510 u66 66),(R u98 Z1838 98),Z3337,(R Z4116 u107 107)⟩,⟨Z748,(R u98 Z2145 98),Z3759,Z748⟩,⟨Z1069,(R u63 Z2385 63),(R Z3916 u124 124),Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1499 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),Z4018⟩,⟨Z565,(R u34 Z1922 34),Z3491,Z4133⟩,⟨Z792,Z2229,Z3827,Z792⟩,⟨(R Z1154 u55 55),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3935,(R Z1154 u55 55)⟩⟩,⟨⟨(R u39 Z320 39),(R u63 Z1573 63),(R (R Z3013 u121 121) u124 124),(R Z4054 u107 107)⟩,⟨Z625,(R u39 Z2013 39),Z3613,Z4151⟩,⟨(R u82 Z910 82),(R Z2302 u61 61),Z3862,(R u82 Z910 82)⟩,⟨Z1212,(R (R Z2616 u55 55) u59 59),Z3956,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1264 91),(R (R Z2750 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨(R u1 Z426 1),(R u98 Z1742 98),(R u63 Z3267 63),(R Z4092 u115 115)⟩,⟨(R Z694 u30 30),Z2065,Z3719,(R Z694 u30 30)⟩,⟨(R u82 Z1008 82),Z2357,Z3899,(R u82 Z1008 82)⟩⟩,⟨⟨Z158,Z1414,Z2794,Z4004⟩,⟨Z517,Z1850,Z3397,(R Z4120 u107 107)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2157 98),Z3763,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u63 (R u39 Z2396 39) 63),Z3920,(R u82 Z1103 82)⟩⟩,⟨⟨Z249,(R u96 (R u94 Z1530 94) 96),Z2922,Z4024⟩,⟨Z574,(R u98 Z1942 98),Z3524,Z4137⟩,⟨(R u18 (R u1 Z838 1) 18),Z2239,Z3831,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,Z2499,Z3939,Z1167⟩⟩,⟨⟨Z340,(R u34 (R u1 Z1663 1) 34),(R Z3093 u59 59),Z4058⟩,⟨Z634,(R u39 Z2020 39),Z3635,(R (R Z4155 u115 115) u121 121)⟩,⟨Z917,(R (R Z2325 u111 111) u125 125),Z3873,Z917⟩,⟨(R u96 Z1216 96),Z2653,Z3960,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),Z2757,Z3985⟩,⟨(R u65 Z447 65),(R u39 Z1763 39),Z3317,(R Z4097 u121 121)⟩,⟨(R u94 Z707 94),Z2077,Z3733,(R u94 Z707 94)⟩,⟨Z1025,Z2367,(R Z3907 u107 107),Z1025⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u91 Z1426 91) 96),Z2872,Z4009⟩,⟨Z530,(R u39 Z1867 39),Z3458,Z4124⟩,⟨Z778,Z2174,Z3789,Z778⟩,⟨(R u82 Z1115 82),(R u63 (R u39 Z2402 39) 63),Z3926,(R u82 Z1115 82)⟩⟩,⟨⟨Z303,(R u96 (R u94 Z1538 94) 96),Z2965,(R Z4028 u115 115)⟩,⟨(R Z614 u80 80),(R u39 Z1959 39),Z3559,(R Z4142 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z3837,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z3943,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z374,(R u98 (R u65 Z1692 65) 98),Z3194,(R Z4062 u121 121)⟩,⟨Z650,Z2031,Z3654,(R Z4159 u121 121)⟩,⟨(R u91 Z948 91),Z2332,Z3878,(R u91 Z948 91)⟩,⟨Z1224,Z2664,Z3965,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 (R u82 Z1331 82) 94),Z2768,Z3992⟩,⟨Z471,(R u34 Z1802 34),Z3327,Z4101⟩,⟨Z724,(R (R Z2116 u107 107) u121 121),Z3739,Z724⟩,⟨Z1053,Z2371,(R Z3912 u115 115),Z1053⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1470 u30 30) u61 61),(R Z2884 u55 55),(R Z4013 u124 124)⟩,⟨(R u91 Z544 91),(R Z1901 u103 103),Z3465,Z4129⟩,⟨Z784,(R Z2195 u59 59),Z3806,Z784⟩,⟨Z1140,Z2459,Z3931,Z1140⟩⟩,⟨⟨(R u39 Z309 39),(R u96 (R u94 Z1542 94) 96),Z2971,(R Z4032 u124 124)⟩,⟨Z619,(R (R u39 Z1982 39) u55 55),Z3591,(R Z4147 u121 121)⟩,⟨(R u82 Z903 82),Z2276,Z3858,(R u82 Z903 82)⟩,⟨Z1192,(R u98 (R u82 Z2587 82) 98),Z3951,Z1192⟩⟩,⟨⟨Z385,(R u98 Z1730 98),(R (R Z3201 u30 30) u61 61),(R Z4082 u107 107)⟩,⟨Z658,Z2055,Z3684,(R Z4163 u124 124)⟩,⟨Z970,Z2338,Z3882,Z970⟩,⟨(R u96 Z1228 96),Z2706,Z3971,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1256 u27 27),(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨Z406,(R u98 Z1737 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4088⟩,⟨Z665,(R Z2061 u103 103),Z3706,Z665⟩,⟨(R u82 Z997 82),Z2349,Z3895,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1388 91) u95 95),Z2783,Z3999⟩,⟨Z512,(R u98 Z1839 98),Z3339,(R Z4117 u107 107)⟩,⟨Z749,(R u98 Z2148 98),Z3760,Z749⟩,⟨Z1070,(R u63 Z2388 63),Z3917,Z1070⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u94 Z1527 94) 96),(R (R Z2910 u119 119) u128 128),Z4020⟩,⟨Z567,(R u98 Z1932 98),Z3495,Z4134⟩,⟨Z795,Z2230,Z3828,Z795⟩,⟨(R Z1155 u55 55),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3936,(R Z1155 u55 55)⟩⟩,⟨⟨Z328,(R u96 (R u94 Z1643 94) 96),(R (R Z3015 u121 121) u124 124),Z4055⟩,⟨Z628,(R u39 Z2016 39),Z3620,Z4152⟩,⟨(R u82 Z912 82),Z2311,Z3863,(R u82 Z912 82)⟩,⟨(R u96 Z1213 96),(R (R Z2619 u55 55) u59 59),Z3957,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1273 91),(R (R Z2752 u119 119) u125 125),Z3980⟩,⟨(R u65 Z434 65),(R u98 (R Z1745 u66 66) 98),(R u63 Z3269 63),Z4094⟩,⟨(R Z695 u30 30),Z2067,Z3721,(R Z695 u30 30)⟩,⟨(R u82 Z1009 82),Z2358,Z3900,(R u82 Z1009 82)⟩⟩,⟨⟨Z159,(R (R Z1415 u27 27) u32 32),Z2804,(R Z4005 u115 115)⟩,⟨Z519,Z1852,Z3399,(R (R Z4121 u107 107) u121 121)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2158 98),Z3784,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u63 Z2398 63),Z3921,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z261,(R u94 Z1533 94),(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨Z588,(R u98 Z1943 98),Z3536,(R Z4138 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2242,Z3832,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2538 u115 115) u121 121),Z3940,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z343,(R u34 (R u1 Z1666 1) 34),(R Z3094 u59 59),(R Z4059 u115 115)⟩,⟨Z645,(R u39 Z2021 39),Z3637,(R (R Z4156 u115 115) u124 124)⟩,⟨Z924,(R (R Z2326 u111 111) u125 125),Z3874,Z924⟩,⟨(R u96 Z1217 96),Z2654,Z3961,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1303 18),Z2761,Z3986⟩,⟨(R u65 Z449 65),(R u39 Z1764 39),Z3318,(R Z4098 u121 121)⟩,⟨(R u94 Z716 94),Z2080,Z3735,(R u94 Z716 94)⟩,⟨Z1037,Z2368,Z3908,Z1037⟩⟩,⟨⟨Z194,(R u96 Z1437 96),(R Z2880 u55 55),Z4010⟩,⟨Z539,Z1886,Z3462,Z4126⟩,⟨Z779,Z2179,Z3794,Z779⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2435,Z3927,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u39 Z304 39),(R u96 (R u94 Z1539 94) 96),Z2966,Z4029⟩,⟨(R Z616 u80 80),(R u39 Z1962 39),Z3560,Z4144⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2272 u107 107) u124 124),Z3839,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),Z3945,Z1182⟩⟩,⟨⟨Z375,(R u98 (R u65 Z1694 65) 98),(R Z3198 u61 61),(R Z4063 u124 124)⟩,⟨Z654,Z2051,Z3680,(R Z4160 u124 124)⟩,⟨(R u91 Z951 91),Z2333,Z3879,(R u91 Z951 91)⟩,⟨(R u96 Z1225 96),Z2665,Z3967,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 (R u82 Z1332 82) 94),Z2776,(R Z3995 u107 107)⟩,⟨Z472,Z1824,Z3328,Z4102⟩,⟨Z735,Z2117,Z3745,Z735⟩,⟨Z1058,Z2378,Z3913,Z1058⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1471 u30 30) u61 61),Z2901,(R Z4014 u124 124)⟩,⟨(R u91 Z546 91),(R u34 Z1910 34),Z3467,(R Z4130 u121 121)⟩,⟨Z786,(R Z2196 u59 59),Z3813,Z786⟩,⟨Z1146,Z2460,Z3932,Z1146⟩⟩,⟨⟨(R u39 Z310 39),(R u94 Z1551 94),Z2977,Z4033⟩,⟨Z620,(R (R u39 Z1983 39) u55 55),Z3594,(R Z4148 u121 121)⟩,⟨(R u82 Z906 82),(R Z2297 u61 61),Z3859,(R u82 Z906 82)⟩,⟨Z1198,Z2597,Z3952,Z1198⟩⟩,⟨⟨Z389,(R u98 Z1731 98),(R u94 Z3223 94),Z4083⟩,⟨Z659,Z2056,Z3686,Z4164⟩,⟨(R u18 Z972 18),Z2339,Z3883,(R u18 Z972 18)⟩,⟨Z1231,Z2707,Z3972,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1259 u27 27),(R (R Z2748 u119 119) u125 125),Z3977⟩,⟨(R u1 Z420 1),(R u98 Z1739 98),(R u63 Z3265 63),Z4090⟩,⟨Z669,(R Z2062 u103 103),Z3716,Z669⟩,⟨(R u82 Z998 82),Z2351,Z3896,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1394,Z2789,Z4000⟩,⟨Z513,(R u98 Z1840 98),Z3341,(R (R Z4118 u107 107) u115 115)⟩,⟨Z750,(R u98 Z2152 98),Z3761,Z750⟩,⟨Z1074,(R u63 (R u39 Z2390 39) 63),Z3918,Z1074⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u94 Z1528 94) 96),(R Z2911 u128 128),Z4021⟩,⟨Z568,(R u98 Z1936 98),Z3496,(R Z4135 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2231,Z3829,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3937 u121 121),Z1158⟩⟩,⟨⟨Z331,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3086,Z4056⟩,⟨Z630,(R u39 Z2017 39),Z3632,(R Z4153 u115 115)⟩,⟨(R u82 Z914 82),(R (R Z2323 u111 111) u125 125),Z3866,(R u82 Z914 82)⟩,⟨Z1214,Z2647,(R Z3958 u121 121),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1286 u121 121),Z2753,Z3981⟩,⟨(R u65 Z437 65),(R u39 Z1751 39),(R u63 Z3270 63),Z4095⟩,⟨(R Z697 u30 30),Z2070,Z3722,(R Z697 u30 30)⟩,⟨(R u82 Z1012 82),Z2359,Z3902,(R u82 Z1012 82)⟩⟩,⟨⟨Z175,(R u96 (R u91 Z1421 91) 96),Z2805,(R Z4006 u115 115)⟩,⟨Z521,(R u39 Z1854 39),Z3432,(R (R Z4122 u107 107) u124 124)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3786,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u63 (R u39 Z2399 39) 63),Z3922,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u94 Z1535 94),(R (R Z2934 u59 59) u61 61),Z4026⟩,⟨Z590,(R u98 Z1948 98),Z3540,(R Z4139 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2243,Z3833,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3941,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z348 u103 103),(R u34 (R u1 Z1668 1) 34),(R Z3096 u59 59),Z4060⟩,⟨Z646,Z2027,Z3639,(R Z4157 u115 115)⟩,⟨Z936,(R (R Z2328 u111 111) u125 125),Z3875,Z936⟩,⟨(R u96 Z1222 96),Z2655,Z3962,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u94 (R u82 Z1319 82) 94),Z2762,Z3990⟩,⟨(R u65 Z450 65),Z1766,Z3323,(R Z4099 u124 124)⟩,⟨(R u94 Z717 94),Z2089,Z3737,(R u94 Z717 94)⟩,⟨Z1038,Z2369,Z3909,Z1038⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R Z2881 u55 55),(R Z4011 u121 121)⟩,⟨(R u91 Z541 91),Z1898,Z3463,(R Z4127 u115 115)⟩,⟨Z781,(R Z2191 u59 59),Z3801,Z781⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2456,(R Z3929 u107 107),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u39 Z307 39),(R u96 (R u94 Z1540 94) 96),Z2968,Z4030⟩,⟨(R Z617 u80 80),(R u39 Z1965 39),Z3581,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2273 u107 107) u124 124),Z3840,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1185,(R u98 (R u82 Z2583 82) 98),Z3948,Z1185⟩⟩,⟨⟨Z378,(R u98 (R u65 Z1695 65) 98),(R (R Z3199 u30 30) u61 61),Z4064⟩,⟨Z656,Z2052,Z3682,Z4161⟩,⟨(R u91 Z960 91),Z2335,Z3880,(R u91 Z960 91)⟩,⟨(R u96 Z1226 96),Z2670,Z3968,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u123 (R u91 Z1376 91) 123),Z2779,(R Z3996 u107 107)⟩,⟨(R Z506 u66 66),(R u98 Z1836 98),Z3333,(R Z4114 u107 107)⟩,⟨Z746,(R u34 Z2122 34),Z3756,Z746⟩,⟨Z1064,Z2379,Z3914,Z1064⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1478 94),(R (R Z2906 u119 119) u128 128),Z4015⟩,⟨(R u91 Z550 91),(R u34 Z1911 34),Z3488,(R Z4131 u124 124)⟩,⟨Z788,Z2223,Z3823,Z788⟩,⟨(R Z1151 u55 55),Z2461,Z3933,(R Z1151 u55 55)⟩⟩,⟨⟨Z314,(R u63 Z1568 63),Z2978,Z4051⟩,⟨Z621,(R (R u39 Z1984 39) u55 55),Z3595,(R Z4149 u124 124)⟩,⟨(R u82 Z907 82),(R Z2299 u61 61),Z3860,(R u82 Z907 82)⟩,⟨Z1201,Z2598,Z3954,Z1201⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),Z4084⟩,⟨Z660,Z2057,Z3688,(R (R Z4165 u121 121) u124 124)⟩,⟨(R u18 Z973 18),Z2343,Z3884,(R u18 Z973 18)⟩,⟨Z1235,(R (R Z2721 u55 55) u61 61),Z3973,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u91 Z1262 91),(R Z2749 u119 119),(R Z3978 u121 121)⟩,⟨(R u1 Z421 1),(R u98 Z1740 98),(R u63 Z3266 63),(R Z4091 u115 115)⟩,⟨Z671,Z2064,Z3718,Z671⟩,⟨(R u82 Z1007 82),Z2356,Z3897,(R u82 Z1007 82)⟩⟩,⟨⟨Z146,Z1410,Z2793,Z4002⟩,⟨Z516,(R u98 Z1841 98),Z3392,(R Z4119 u107 107)⟩,⟨Z761,(R u98 Z2154 98),Z3762,Z761⟩,⟨(R u18 Z1083 18),(R u63 Z2394 63),Z3919,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u94 Z1529 94) 96),Z2920,(R Z4023 u107 107)⟩,⟨Z573,(R u98 Z1937 98),Z3503,Z4136⟩,⟨(R u18 (R u1 Z836 1) 18),Z2233,Z3830,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,Z2488,(R Z3938 u124 124),Z1161⟩⟩,⟨⟨Z334,Z1659,(R Z3092 u59 59),Z4057⟩,⟨Z632,(R u39 Z2019 39),Z3633,(R Z4154 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2324 u111 111),Z3868,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,Z2652,(R Z3959 u124 124),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1288,Z2755,Z3982⟩,⟨(R u65 Z443 65),Z1754,(R u63 Z3272 63),Z4096⟩,⟨(R u94 Z703 94),Z2076,Z3724,(R u94 Z703 94)⟩,⟨Z1023,Z2365,Z3905,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u91 Z1425 91) 96),Z2859,Z4008⟩,⟨Z525,(R u39 Z1866 39),Z3439,(R Z4123 u107 107)⟩,⟨(R (R Z776 u95 95) u111 111),Z2166,Z3787,(R (R Z776 u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u63 Z2401 63),Z3924,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z300,(R u94 Z1536 94),(R (R Z2935 u59 59) u61 61),Z4027⟩,⟨(R Z612 u80 80),(R u98 Z1949 98),Z3543,Z4140⟩,⟨(R u82 (R u65 Z862 65) 82),Z2262,Z3835,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3942,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z349 u103 103),(R u34 (R u1 Z1669 1) 34),Z3177,Z4061⟩,⟨Z648,Z2028,Z3641,Z4158⟩,⟨(R Z938 u27 27),Z2329,Z3876,(R Z938 u27 27)⟩,⟨(R u96 Z1223 96),Z2656,Z3963,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u94 (R u82 Z1325 82) 94),Z2767,Z3991⟩,⟨Z460,Z1799,Z3325,(R Z4100 u124 124)⟩,⟨(R Z719 u80 80),(R (R Z2114 u107 107) u121 121),Z3738,(R Z719 u80 80)⟩,⟨Z1048,Z2370,Z3911,Z1048⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u30 30) u61 61),(R Z2883 u55 55),(R Z4012 u121 121)⟩,⟨Z543,(R Z1900 u103 103),Z3464,Z4128⟩,⟨Z782,(R Z2193 u59 59),Z3803,Z782⟩,⟨Z1129,Z2458,Z3930,Z1129⟩⟩,⟨⟨Z308,(R u96 (R u94 Z1541 94) 96),Z2969,(R Z4031 u121 121)⟩,⟨Z618,(R (R u39 Z1979 39) u55 55),Z3582,Z4146⟩,⟨(R u82 Z901 82),(R (R Z2274 u107 107) u124 124),Z3854,(R u82 Z901 82)⟩,⟨Z1186,(R u98 (R u82 Z2586 82) 98),(R Z3950 u107 107),Z1186⟩⟩,⟨⟨Z379,(R u34 (R Z1729 u2 2) 34),(R (R Z3200 u30 30) u61 61),(R Z4081 u107 107)⟩,⟨Z657,Z2054,Z3683,(R Z4162 u121 121)⟩,⟨(R Z966 u115 115),Z2337,Z3881,(R Z966 u115 115)⟩,⟨Z1227,(R (R Z2697 u115 115) u124 124),(R Z3970 u107 107),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u123 (R u91 Z1377 91) 123),Z2781,Z3997⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z3335,(R Z4115 u107 107)⟩,⟨Z747,(R u34 Z2134 34),Z3758,Z747⟩,⟨Z1065,Z2380,(R Z3915 u121 121),Z1065⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1481 94),(R (R Z2907 u119 119) u128 128),Z4016⟩,⟨(R u91 Z555 91),(R u34 Z1916 34),Z3489,Z4132⟩,⟨Z790,Z2226,Z3826,Z790⟩,⟨(R Z1153 u55 55),(R (R Z2482 u111 111) u128 128),(R Z3934 u115 115),(R Z1153 u55 55)⟩⟩,⟨⟨Z317,(R u63 Z1569 63),(R (R Z3012 u121 121) u124 124),Z4052⟩,⟨Z622,Z2011,Z3596,(R Z4150 u124 124)⟩,⟨(R u82 Z909 82),(R Z2300 u61 61),Z3861,(R u82 Z909 82)⟩,⟨(R u96 Z1210 96),(R (R Z2615 u55 55) u59 59),(R Z3955 u115 115),(R u96 Z1210 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1735 98),(R u63 Z3236 63),Z4085⟩,⟨Z663,(R Z2059 u103 103),Z3697,(R Z4166 u121 121)⟩,⟨(R u18 Z981 18),Z2345,Z3885,(R u18 Z981 18)⟩,⟨Z1242,(R (R Z2722 u55 55) u61 61),Z3974,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
