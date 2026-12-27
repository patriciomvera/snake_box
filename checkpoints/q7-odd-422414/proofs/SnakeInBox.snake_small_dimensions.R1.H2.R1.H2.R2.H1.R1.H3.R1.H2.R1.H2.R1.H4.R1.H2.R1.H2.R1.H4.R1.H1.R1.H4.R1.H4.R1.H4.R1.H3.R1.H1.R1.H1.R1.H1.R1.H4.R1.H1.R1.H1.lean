import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3539303) (lf 141838208024582) (lf 141838208024582)) (lf 56628540153895) (lf 14564270279) (lf 15503777959)) (node (node (lf 17043571204107) (lf 113259898847256) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 53331750412365) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 1523770) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 14832836821) (lf 8658067553)) (node (lf 120407060603027) (lf 846779546229620890) (lf 68725987057693) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 1035927981531660455) (lf 58829174300683) (lf 1630362445917274154)) (node (node (lf 87420906365063) (lf 123155772080156) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417126) (lf 132505178595533) (lf 16309313715)) (node (node (lf 30238650327059) (lf 133055269191766) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 972895731106496662) (lf 3547567)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 900803498022609030) (lf 3375485) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637815465) (lf 6241755211) (lf 13429788193594314162220)) (node (node (lf 7600842271574581174410) (lf 131951999451166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189333009) (lf 1728595) (lf 138554908508340)) (node (node (lf 118209782210711) (lf 128658296356966) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828630) (lf 1008925627905638552) (lf 3490077)) (node (lf 1288046537603203086) (lf 1679561) (lf 12986944728738600517712) (lf 3162451))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 129204361732267) (lf 44535523106831) (lf 70926084153425)) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (lf 16174686377) (lf 120410953375891) (lf 14020102025498824900668)) (node (lf 32437673631771) (lf 12416639145) (lf 120960977617050) (lf 3309867)) (node (lf 15100780697) (lf 118210990497927) (lf 16242229475) (lf 3318163)))) (node (node (node (node (lf 9799024774) (lf 3391851) (lf 9799024774) (lf 9799024774)) (lf 56628540137479) (lf 15638077641) (lf 62129454243881)) (node (node (lf 43431850270727) (lf 126454038577176) (lf 43431850270727) (lf 43431850270727)) (lf 12684992683) (lf 62128917192783) (lf 63228563054643)) (node (node (lf 46731190542357) (lf 123159127523406) (lf 46731190542357) (lf 46731190542357)) (lf 133603213598867) (lf 1761367) (lf 3187075)) (node (lf 102815008776339) (lf 102816283967642) (lf 123709890977997) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 12175328519691929477130) (lf 130307900137643)) (node (node (lf 113810124972175) (lf 133051376877596) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510375) (lf 114912858284177) (lf 2007157)) (node (node (lf 47832447049751) (lf 126458467762266) (lf 47832447049751) (lf 47832447049751)) (lf 16443154611) (lf 53332287348809) (lf 3391755)) (node (lf 51131384569883) (lf 16980091061) (lf 6510338139) (lf 3293511))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (lf 8560118009301034123400) (lf 7315529805) (lf 139104127639757)) (node (node (lf 44533509398543) (lf 100067235512366) (lf 44533509398543) (lf 44533509398543)) (lf 11216124826914660876304) (lf 63227623530515) (lf 1892567)) (node (node (lf 7896026202252887867526) (lf 138553901154406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957911) (lf 1794139) (lf 3473695)) (node (lf 1288081172555022350) (lf 1630279) (lf 12987084341976316444752) (lf 3408215))) (node (node (node (lf 13624369291) (lf 119856431841296) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 12322848423588720590862) (lf 13577312604388730732592)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 32437539397643) (lf 12416524441) (lf 1810525) (lf 3440943)) (node (lf 1253521) (lf 127007486173319) (lf 57731273482279) (lf 3473761)))) (node (node (node (node (lf 2617368583) (lf 3539307) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 25840603750411) (lf 1245208) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 53331750395921) (lf 1666395090623021106)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 1089973376486105234) (lf 12617996333166656798742) (lf 3285391)) (node (lf 120409073901723) (lf 68723570860077) (lf 121510733455517) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 113811198697611) (lf 100066161770526) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 132506252353741) (lf 1675407238955171892)) (node (node (lf 118207768879251) (lf 1785946) (lf 118207768879251) (lf 118207768879251)) (lf 12685058197) (lf 53332287234073) (lf 3490065)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 6376087639) (lf 3342667))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 14832738507) (lf 139104127393965)) (node (node (lf 10035389090457605750792) (lf 119858445107246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 97318524493969) (lf 63228026183699) (lf 2072701)) (node (node (lf 48929945346057) (lf 138554169589866) (lf 48929945346057) (lf 48929945346057)) (lf 12282290327) (lf 12765570287955625000986) (lf 3195173)) (node (lf 10671546511) (lf 47834057990151) (lf 123709823844560) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430763) (lf 114912858267791) (lf 132507057856689)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 63225475784723) (lf 7852433491) (lf 139104597410012)) (node (lf 50029859659795) (lf 32439015923739) (lf 53332555816989) (lf 3211569)) (node (lf 160532187676712) (lf 1646665) (lf 1612345848116068390) (lf 3162467)))) (node (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 43435877294091) (lf 1925227)) (node (node (lf 43433863667727) (lf 102265050841116) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349415) (lf 62127843385361) (lf 134706483716307)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 14564384967) (lf 3416479)) (node (lf 8043492070650799079562) (lf 12685107373) (lf 139103322218709) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 981897982156300426) (lf 68727060930667)) (node (node (lf 113811198828687) (lf 119857371365406) (lf 113811198828687) (lf 113811198828687)) (lf 96218677297294) (lf 132506252353681) (lf 139104664330421)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (lf 31339772796967) (lf 123709622509769) (lf 3211543)) (node (lf 14832607389) (lf 1515697) (lf 6376054815) (lf 3457359))) (node (node (node (lf 5033517067) (lf 3309953) (lf 5033517067) (lf 5033517067)) (lf 10994520702001000833034) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 1425454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 118211795902611) (lf 68727329366109)) (node (node (lf 7969822186296669536392) (lf 1982578) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 121510733439131) (lf 3326245)) (node (lf 1302681) (lf 12027736546106405347334) (lf 194621209362531) (lf 3473755))) (node (node (node (lf 918828891648401546) (lf 85772107743256) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 114363102478478) (lf 132506990739632)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 11289920813158069854226) (lf 7852433429) (lf 1139544861982818492)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 68725987057749) (lf 3408183)) (node (lf 12081004712) (lf 5973352521) (lf 15638257831) (lf 3408231))))) (node (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 15638012103) (lf 1044962122311188646)) (node (node (lf 25839664226315) (lf 117657945423896) (lf 25839664226315) (lf 25839664226315)) (lf 7315267629) (lf 44535523155985) (lf 64329148555347)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 133603213615283) (lf 16443449557) (lf 8657969249)) (node (lf 102814874558603) (lf 103366643826858) (lf 68725718556701) (lf 3178809))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 58829979607051) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 126454307012636) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417102) (lf 114912858316945) (lf 16309182643)) (node (node (lf 47830836371475) (lf 1753174) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 1777753) (lf 3383707)) (node (lf 1286173) (lf 139100906021037) (lf 8265136760400524181660) (lf 3342661))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 7315497035) (lf 139104396091627)) (node (node (lf 7600842271574581174406) (lf 133051511095326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688745) (lf 50033618231379) (lf 1990887)) (node (node (lf 6715326495144419672198) (lf 131956831289446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501730326) (lf 977398781112287384) (lf 3359007)) (node (lf 10551960965571011592206) (lf 1745097) (lf 12987084341976450695256) (lf 3277139))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 102815948431499) (lf 43435743043599) (lf 70926084153393)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 133605361344659) (lf 14020102025498824769596)) (node (lf 50029859676187) (lf 12416639129) (lf 120960977551514) (lf 3326251)) (node (lf 1286289) (lf 127007083520135) (lf 16242262243) (lf 3375457)))) (node (node (node (node (lf 2617319431) (lf 3441003) (lf 2617319431) (lf 2617319431)) (lf 10846928735012546469894) (lf 14027399305) (lf 1621357445551554600)) (node (node (lf 25840603766799) (lf 128653061865496) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 53331750412305) (lf 1666395641519816786)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 837769598330101906) (lf 48934106488855) (lf 3195139)) (node (lf 120407194820755) (lf 1548349) (lf 139103322218715) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (lf 2751782921) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 113811198713999) (lf 1277980) (lf 113811198713999) (lf 113811198713999)) (lf 97318524510351) (lf 132506252353743) (lf 68727329415253)) (node (node (lf 84023517546404981246148614) (lf 128657491050586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685090997) (lf 53332287348761) (lf 3326221)) (node (lf 51129237020685) (lf 12684992669) (lf 6510338135) (lf 3342663))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (lf 1400875) (lf 5436448781) (lf 139104127639725)) (node (node (lf 10035244958226898321416) (lf 102266258800686) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11879702701) (lf 63228026216531) (lf 1892535)) (node (node (lf 7896026205551489900678) (lf 131957099724906) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639155) (lf 51133398278171) (lf 3490079)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 15101305049) (lf 3424599))) (node (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 12322848423038629232654) (lf 13577380161132188794928)) (node (node (lf 5570453523) (lf 133053121708086) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 1744981) (lf 139104664527037)) (node (lf 50029725442059) (lf 833265998702641304) (lf 53332555817045) (lf 3457327)) (node (lf 1843353) (lf 963883583378350214) (lf 56631493189671) (lf 3490145)))) (node (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 1663051) (lf 131957033582760)) (node (node (lf 43432789794827) (lf 138548666662936) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 62127843418129) (lf 16443662563)) (node (node (lf 17044108140563) (lf 1687630) (lf 17044108140563) (lf 17044108140563)) (lf 1089973376620322962) (lf 12617996332616565440534) (lf 3293443)) (node (lf 120409073868947) (lf 68723570860061) (lf 139103053766861) (lf 3178813))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (lf 7046897705) (lf 120410416439435) (lf 1062978719843958954)) (node (node (lf 96217938911367) (lf 102265185058846) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688294) (lf 132505178579089) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 138553095848026) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 12691760790363645214744) (lf 3522833)) (node (lf 10478164998020038606860) (lf 9298010295745849426076) (lf 6376087631) (lf 3359055))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 15906480331) (lf 1135039063399416012)) (node (node (lf 11879456911) (lf 123156980039726) (lf 11879456911) (lf 11879456911)) (lf 132503030849705) (lf 12470404365078758055954) (lf 70926889558109)) (node (node (lf 48932092846089) (lf 133057014022256) (lf 48932092846089) (lf 48932092846089)) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3227941)) (node (lf 87421510402190) (lf 56630151012359) (lf 1859683) (lf 3211609))) (node (node (node (lf 42333143965709) (lf 133050571571216) (lf 42333143965709) (lf 42333143965709)) (lf 1053937981860438154) (lf 113813078204559) (lf 132507057660081)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 6241853525) (lf 139104597409980)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 51133398294557) (lf 3244337)) (node (lf 1417385) (lf 5436416071) (lf 1612345298024710182) (lf 3309923)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875364007) (lf 58829979623499) (lf 59930565173323)) (node (node (lf 81605370723237347941498886) (lf 113260167282716) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189349391) (lf 62128917192721) (lf 134706483716275)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 14430134471) (lf 3449251)) (node (lf 8043618172539944263826) (lf 12685107357) (lf 139103322218701) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 1053955576194228362) (lf 62129722712141)) (node (node (lf 6420178585566483398790) (lf 123155906297886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1450033) (lf 8265082710607389065360) (lf 138554908754132)) (node (node (lf 118208171532435) (lf 133055940280416) (lf 118208171532435) (lf 118208171532435)) (lf 31339772698647) (lf 123709622509721) (lf 3424537)) (node (lf 8117414155484147122316) (lf 12617973936) (lf 6375989279) (lf 3490127))) (node (node (node (lf 80396297311661228071944203) (lf 83572547584016) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 10994736874783114616842) (lf 15906611405) (lf 1974385)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 133605361361107) (lf 68727329366077)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 1405154423310975000) (lf 121510733373595) (lf 3309863)) (node (lf 1302673) (lf 118211393167559) (lf 194621209395299) (lf 3490139))) (node (node (node (lf 918828892453707914) (lf 86871619387416) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 114363102445710) (lf 132506990543024)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 11289920815357093109778) (lf 14564368595) (lf 1056863)) (node (lf 102815008792731) (lf 103916399648939) (lf 53332555767837) (lf 3424567)) (node (lf 1368103) (lf 7047159881) (lf 128108608413863) (lf 3424615))))) (node (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 13490512009) (lf 1908841)) (node (node (lf 17043571204103) (lf 119856968712216) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 53331750412361) (lf 64329148555315)) (node (node (lf 15944596496403) (lf 117661569302606) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 16443482325) (lf 1729453183732678752)) (node (lf 120407060603019) (lf 103366643826842) (lf 105181121517887267174711324) (lf 3309881))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (lf 1035927981128999046) (lf 12175256455500821782538) (lf 130307900334283)) (node (node (lf 113809185431687) (lf 128653330300956) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899384334) (lf 123709085573321) (lf 133605898215603)) (node (node (lf 30238650327047) (lf 138552827412566) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 53332287348821) (lf 3424519)) (node (lf 33537051025421) (lf 139100906021021) (lf 9298154428528259072156) (lf 3162439))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637881001) (lf 5167996941) (lf 132507057873101)) (node (node (lf 7600842271574514024582) (lf 1294366) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62125695688721) (lf 63227757764691) (lf 1990871)) (node (node (lf 7895918115861830975622) (lf 133056342933606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 1008925627905540248) (lf 3408159)) (node (lf 1288081172555055126) (lf 1745101) (lf 12987084341976450695248) (lf 3342675))) (node (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (lf 129205167038635) (lf 12322848423588720623686) (lf 62129454063665)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 16174686353) (lf 981902380739747986) (lf 14020102025498287898684)) (node (lf 32437539397651) (lf 101717107875993) (lf 990912328639266970) (lf 3359023)) (node (lf 15100780689) (lf 127008023109831) (lf 1892455) (lf 3408225)))) (node (node (node (node (lf 4764803079) (lf 3457387) (lf 4764803079) (lf 4764803079)) (lf 10847144907794660253702) (lf 15638143177) (lf 132506789404873)) (node (node (lf 43432789811215) (lf 131951596797976) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 62127843434513) (lf 1666395641519816754)) (node (node (lf 954848893111279762) (lf 128656685744206) (lf 954848893111279762) (lf 954848893111279762)) (lf 1089973376620331187) (lf 12617996333166656897094) (lf 3227907)) (node (lf 102815008776331) (lf 68723570860085) (lf 123709890977949) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 129206509478091) (lf 129758144512202)) (node (node (lf 96217938911371) (lf 138548935098396) (lf 96217938911371) (lf 96217938911371)) (lf 97318524477583) (lf 123709085573265) (lf 68727329415221)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 12416622741) (lf 48934106505241) (lf 3244303)) (node (lf 10478020865789331144716) (lf 16980091053) (lf 6510338127) (lf 3162443))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (lf 32438747504683) (lf 7315628109) (lf 139104396091597)) (node (node (lf 10035389073414974177288) (lf 113261375242286) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030849709) (lf 50033618214931) (lf 1761463)) (node (node (lf 7896026205551422750854) (lf 133056611369066) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639143) (lf 50033349713947) (lf 3522847)) (node (lf 10671579287) (lf 56630687899719) (lf 15101305041) (lf 3473751))) (node (node (node (lf 7453250302387237781643) (lf 126453501706256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 114912858300615) (lf 13577380161131920359472)) (node (node (lf 82814444134824463330082835) (lf 1490998) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225610018867) (lf 5973385299) (lf 139104664395965)) (node (lf 50031738724379) (lf 1531963) (lf 53332555817037) (lf 3506479)) (node (lf 1843345) (lf 1035941177416278150) (lf 1612345848116297798) (lf 3514795)))) (node (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 50033081294923) (lf 128108541313192)) (node (node (lf 25840603750407) (lf 86871887822876) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 62128917192777) (lf 16443662547)) (node (node (lf 47830433718291) (lf 138552290541646) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 119311441748167) (lf 3326211)) (node (lf 120409073868939) (lf 11658900734476825231388) (lf 121510733389981) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (lf 11879653543) (lf 129206509461643) (lf 129207784521898)) (node (node (lf 113810124955783) (lf 113260301500446) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688270) (lf 132506252353737) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3391763)) (node (lf 12684861595) (lf 1548473) (lf 6376087583) (lf 3408207))) (node (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (lf 58827026554891) (lf 13758980237) (lf 1080994218401956012)) (node (node (lf 14026940559) (lf 126455514972206) (lf 14026940559) (lf 14026940559)) (lf 11879702673) (lf 12470512453668838203410) (lf 70926889558077)) (node (node (lf 10330573028832560988180) (lf 1966192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515577) (lf 12765570287405265141786) (lf 3260709)) (node (lf 1302685) (lf 56630687883271) (lf 63229100089443) (lf 3359067))) (node (node (node (lf 9887797121271134789642) (lf 1179664) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1053944578930204810) (lf 114363102478534) (lf 132506789224625)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 7852466261) (lf 139104597278908)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 51133398229021) (lf 3277107)) (node (lf 1482921) (lf 5973286983) (lf 15638257891) (lf 3342691)))) (node (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 58829979639883) (lf 1630362445917470794)) (node (node (lf 96216999387275) (lf 117658213859356) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 101553901283135817486237712) (lf 134706483585203)) (node (node (lf 30238247673863) (lf 128657222615126) (lf 30238247673863) (lf 30238247673863)) (lf 4094107701) (lf 14430134423) (lf 3482023)) (node (lf 8043618172539944263818) (lf 16980091067) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 12416589993) (lf 1053962173263995018) (lf 62129722712109)) (node (node (lf 7600770206283894702214) (lf 126454441230366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 26941189365777) (lf 8855378520966094717072) (lf 138554908754100)) (node (node (lf 100615985488007) (lf 1835104) (lf 100615985488007) (lf 100615985488007)) (lf 30239992635415) (lf 119311441666201) (lf 3244315)) (node (lf 1302559) (lf 630857) (lf 1843297) (lf 3539279))) (node (node (node (lf 10403029131) (lf 85771570872336) (lf 10403029131) (lf 10403029131)) (lf 10994736881380184383498) (lf 15906480269) (lf 62129722695761)) (node (node (lf 1543675923) (lf 113261912113206) (lf 1543675923) (lf 1543675923)) (lf 16174686381) (lf 120410819158163) (lf 68727329235005)) (node (node (lf 17044376608787) (lf 2064508) (lf 17044376608787) (lf 17044376608787)) (lf 12416639157) (lf 120410684874907) (lf 3162411)) (node (lf 1843359) (lf 127007486189767) (lf 133606435250403) (lf 3539291))) (node (node (node (lf 918828892453732493) (lf 100065759117336) (lf 918828892453732493) (lf 918828892453732493)) (lf 3020251149) (lf 113813011087502) (lf 132506722107568)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 14832804051) (lf 25636634718)) (node (lf 120407194837147) (lf 103916399583387) (lf 68725987057741) (lf 3473719)) (node (lf 30239724216359) (lf 5973286921) (lf 15504007367) (lf 3457383))))) (node (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (lf 56628003266567) (lf 14564335817) (lf 62129454243913)) (node (node (lf 25839664226311) (lf 123155503644696) (lf 25839664226311) (lf 25839664226311)) (lf 11879686315) (lf 44535523123217) (lf 64329148424243)) (node (node (lf 29139004497941) (lf 119860592590926) (lf 29139004497941) (lf 29139004497941)) (lf 133603213631667) (lf 9003002018649834406036) (lf 3162371)) (node (lf 120409073885339) (lf 103366643761306) (lf 123709890978005) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 12175328513094859710474) (lf 130307900334251)) (node (node (lf 96217938927759) (lf 131951865233436) (lf 96217938927759) (lf 96217938927759)) (lf 1360112928808026126) (lf 132505178595529) (lf 1099011914909499570)) (node (node (lf 47830836371463) (lf 123159932829786) (lf 47830836371463) (lf 47830836371463)) (lf 12148170901) (lf 48934106603545) (lf 3211529)) (node (lf 51129237069837) (lf 12685058205) (lf 9298167940976408625308) (lf 3211591))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 6241787981) (lf 132507057873069)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 11216124826914795126824) (lf 63228026200147) (lf 1990839)) (node (node (lf 7896026205551489900690) (lf 1884262) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101717107957927) (lf 1008925627771322520) (lf 3440927)) (node (lf 1288081172555055118) (lf 14228750536) (lf 12987084341976450662480) (lf 3359063))) (node (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 12322848423588720623630) (lf 13577380161132188991568)) (node (node (lf 3422773267) (lf 128655075131446) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 1089988771796639890) (lf 14020088509751603462204)) (node (lf 50029725442067) (lf 12416622745) (lf 120410617757850) (lf 3408175)) (node (lf 1843357) (lf 118211393151111) (lf 57731273482311) (lf 3440993)))) (node (node (node (node (lf 1543626759) (lf 3506539) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 15638012041) (lf 132506789404841)) (node (node (lf 43433863553039) (lf 133051108442136) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 62128917192781) (lf 1666395641519685682)) (node (node (lf 954862087519273109) (lf 131955220676686) (lf 954862087519273109) (lf 954862087519273109)) (lf 1089971177462849682) (lf 12617996333166656897046) (lf 3260675)) (node (lf 120407194820747) (lf 33539064438813) (lf 139103053766869) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 129207314784459) (lf 129758144512170)) (node (node (lf 113810124955787) (lf 95668115193886) (lf 113810124955787) (lf 113810124955787)) (lf 96218744414351) (lf 132505178595473) (lf 1675403390463148084)) (node (node (lf 100615582834835) (lf 133055537627226) (lf 100615582834835) (lf 100615582834835)) (lf 16443187381) (lf 53332287332377) (lf 3457297)) (node (lf 10478164980977407000588) (lf 16980091037) (lf 6510338079) (lf 3244363))) (node (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 14027432139) (lf 139104396091565)) (node (node (lf 10035389090457605750796) (lf 117659421818926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11879702697) (lf 63227757748243) (lf 133056343752886)) (node (node (lf 1253401) (lf 1917034) (lf 1253401) (lf 1253401)) (lf 12282388631) (lf 12765570287955625001034) (lf 3178789)) (node (lf 10671579279) (lf 56630687948871) (lf 15101272273) (lf 3490135))) (node (node (node (lf 15944059559947) (lf 128652524994576) (lf 15944059559947) (lf 15944059559947)) (lf 837765199746654346) (lf 114912858300559) (lf 132507057856721)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 6241820755) (lf 139104127525053)) (node (lf 32437673615379) (lf 33539064422427) (lf 68725987057755) (lf 3522863)) (node (lf 1008893188419813520) (lf 1035945575462789254) (lf 1612345848116297766) (lf 3539297)))) (node (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 58829174317131) (lf 131957033337000)) (node (node (lf 43432789794823) (lf 100066027552796) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 53331750363153) (lf 16443662515)) (node (node (lf 17044108140551) (lf 119861129461846) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 14564384979) (lf 3350935)) (node (lf 6862900449933387776138) (lf 12685107381) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 22541666230281) (lf 22541666230281)) (lf 12416524455) (lf 129207314768011) (lf 1941613)) (node (node (lf 113811198697607) (lf 117658348077086) (lf 113811198697607) (lf 113811198697607)) (lf 96768768655502) (lf 132505178546321) (lf 134706483601589)) (node (node (lf 118207768879239) (lf 128657893703776) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 119311441764505) (lf 3424531)) (node (lf 14832345243) (lf 1548465) (lf 6376054863) (lf 3440975))) (node (node (node (lf 5033385995) (lf 3277185) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 14832771277) (lf 1135037413930401964)) (node (node (lf 14027202705) (lf 133052584837166) (lf 14027202705) (lf 14027202705)) (lf 16174686383) (lf 120410953392339) (lf 70926889361469)) (node (node (lf 10330573028832560988168) (lf 138554572243056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 31339772813337) (lf 121510733439179) (lf 3309861)) (node (lf 10671562897) (lf 12027664488512367419398) (lf 194620672491619) (lf 3391835))) (node (node (node (lf 918820095555379338) (lf 138548129792016) (lf 918820095555379338) (lf 918820095555379338)) (lf 1053944579064422538) (lf 936862535504150670) (lf 132506990739664)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 7852499029) (lf 139104060407996)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 68725718605853) (lf 3309875)) (node (lf 1482925) (lf 7047028807) (lf 15638257863) (lf 3359079)))) (node (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 50033081278475) (lf 1630362445917470762)) (node (node (lf 113809185431691) (lf 119857237147676) (lf 113809185431691) (lf 113809185431691)) (lf 25841409253391) (lf 123709085573325) (lf 16309313747)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 14430036119) (lf 3514795)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 756688309946753158) (lf 3219847) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879653513) (lf 5436448843) (lf 13429734148749316948012)) (node (node (lf 7600842263877932630150) (lf 128653464518686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62125695688749) (lf 8855446076609772716176) (lf 134706416484532)) (node (node (lf 118208171532423) (lf 138553498501216) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501828646) (lf 123709622493337) (lf 3391773)) (node (lf 17044242358287) (lf 178126521466952) (lf 70925010313297) (lf 3244369))) (node (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 1695823) (lf 62129722695729)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 11879653521) (lf 133605361377491) (lf 14020102025498824900700)) (node (lf 17044376608779) (lf 101717107974297) (lf 120960977617098) (lf 3244331)) (node (lf 1286297) (lf 113812943986823) (lf 15705358563) (lf 3342685))) (node (node (node (lf 1171471) (lf 102264782405656) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 133053390143546) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 16443416787) (lf 8658067569)) (node (lf 102814874558611) (lf 102816351084699) (lf 53332555702301) (lf 3506487)) (node (lf 56628003282983) (lf 14027399367) (lf 15504007335) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e43582c511a5 0x258624485ad08c9 0x11e24b1c407078d 0x17b24b2c47d07fe) (w 0x22c15149678792 0x1d0e425874292d3 0x2ea4b5c83b0ed1 0x3d41c2496d80c6)) (q (w 0x25c6251847892df 0xf1a4b9c17711ed 0x212c3b2453d8a7a 0x25de41d87e692eb) (w 0x25e6494817711f1 0x1c7c4bdc8530df9 0x7244bfc74b12fb 0x1c8c42486fc9303))) (q (q (w 0x1f8c42588489307 0x26162e388498dfa 0x21b24c3c84b0f0d 0x217a4c4c9430936) (w 0x1d5a4c5c8c10936 0xefc0f887a10fc2 0x1ff638e87fc931b 0x10c42af498f8be6)) (q (w 0x264e22789629323 0x128e25184a9078d 0x1cc2254c7210e99 0x1d3641187318fda) (w 0xa824cac2690571 0x1a643164997840a 0x25d440e46998abe 0x266e18383829333)))) (q (q (q (w 0x26764968571114d 0x267e3b588210e91 0x171a4d0c3c908f5 0x16ac48b49a38936) (w 0x16c449349a58b52 0x71a4d2c9a51232 0x94c15149a782ee 0x22be45788b31353)) (q (w 0x18524d5c3090011 0xf1a4d6c4030bf6 0x26be1ff83ed0942 0xc2a4d8c99f038d) (w 0xa2c37949b38646 0x190c33b49b58512 0x1c743b582a4936f 0x18b24dcc1c90e92))) (q (q (w 0xd9c0fc49bb8c86 0x210c42287e4937b 0x1fb43f547e58b8a 0x270641087b8937f) (w 0x1db43ddc7ed0f75 0x271638d877a9387 0x1f8c3eac84b0fa9 0x272638f878e938f)) (q (w 0x1d144e5c8450f11 0x27264e487da939b 0x11d24e7c4a5078d 0x16244e749d187ca) (w 0x274e2708008939f 0xf1a427c84f0df9 0x26f24eac59b0b32 0x10ac2b149bd86d2))))) (q (q (q (q (w 0x14dc29e49d78b26 0x234405c89068a6f 0x2405789068a7b 0x276638e876a91a3) (w 0x276e00480af1211 0x27762d685b71231 0x277e48480b911a5 0x11f24e9c9d30acd)) (q (w 0x1c0cd49e18a3e 0x127c1e3419b833a 0x22d42dc8904833b 0x16ec2db88b693c7) (w 0x63c00449e393c6 0x16a449949e58316 0x1c7c3bf49e7927e 0x27ae3a5834313d3))) (q (q (w 0x1d1c4f6c83b0f95 0x1f1a4f8c51113df 0x27143a347c79096 0x1d2c4f4834493e7) (w 0x27de07a814c93eb 0x1bf43b5882110a1 0x1dba4fcc2a50ed7 0x27b43db476f8e42)) (q (w 0xf1a4fdc4690a22 0x1f1c3f149fd8b26 0x2806422884293ff 0x74a38fc71f0e95) (w 0xb2c0fc474b8172 0x281605c82b49407 0x1d5417d87110ee9 0x1dd63cc83be8e23)))) (q (q (q (w 0x1c5e0f887170eb1 0x15823acc4330ac5 0xb3c5014a0781f2 0xeec14383829407) (w 0xe741c24a098732 0x283642485c49417 0x23ca507c19103a5 0x22508c8f70b56)) (q (w 0x2b44664a1384ce 0x6240044a15815e 0x9a41594a17831a 0x286e05681d29433) (w 0x9a43184a1d831a 0x288616b83ba943f 0xdd4511c9cb0ef1 0x62c0044a25868a))) (q (q (w 0x28a62c58560944f 0x1ece3f1884b0f65 0x1f24515c8450fad 0x28be3fd85f0945b) (w 0x1d22518c4b513a9 0x28d62348a339382 0x24f2517c71b145d 0x1c0c49e4a378e02)) (q (w 0x1dee4b5877a9473 0x11ec23a80650175 0x28ee4f881c892d7 0x27ee45b89fb1169) (w 0xae251ec4330abd 0xa2c159421b8436 0x28fe25582cd0cf6 0x290646285b51261)))))) (q (q (q (q (q (w 0x290e46285bb1225 0x291646285b91245 0x1ee428884691209 0x1d2438d871d0f96) (w 0x1c6e4fd81c90e8e 0x24da4fdc5d5117d 0x58c4934a478baa 0x99c15a4a499142)) (q (w 0x26be4d7867c9497 0x19ec33c84090c29 0x83c16782b6949b 0x22f40b088a2949f) (w 0x1fb44294a5191f2 0x294e51c895490a7 0x29561cb82fd0705 0x295e203840d0cf9))) (q (q (w 0x11f4203844f097d 0x1c7440f4a5988f6 0x24fc2bb892694b7 0x18342084a5d9142) (w 0x116432c4a5f894e 0xf0c1e284be94c3 0x201e425880694c7 0xdda425c3e908f5)) (q (w 0x299e1c98a6584a6 0x29a60f981f706d5 0x1482535c5ab1279 0xc3a536c3c90982) (w 0x29be1c1838701f6 0x1e2c538c83b1055 0x29d631b867894e7 0x19f433c84590cad)))) (q (q (q (w 0x10ea53cc24514ef 0x29ee2b0856708a2 0xa5c29e8a7d8172 0x2a061f3803094ff) (w 0x24a2541c0b50011 0x1482542c8e1040a 0x159c21584730a6e 0x2102543c4e10262)) (q (w 0x11f2544c61d100e 0x2a360048a8b87ce 0x24f4547c5af1189 0x169c28085209523) (w 0x159c2b0842b08e6 0x2a4e09d818b09c2 0x4fc54ac13b0011 0x159c0e98433152f))) (q (q (w 0x2a6e23f847a9533 0x2a7643986c510cd 0x2a7e20185f70c29 0x19f433c84a10cad) (w 0x1b2436289449543 0x246c3618920928b 0xf0432b4945928a 0x2a8430a8a4d1547)) (q (w 0xcac1c24aa194f2 0x7545494aa58646 0x2a4e05780b50012 0x2a660e9851d1531) (w 0x2a9e52c855d0a41 0x73400483e708fa 0x2a8454c818b031e 0x76453481db0772))))) (q (q (q (q (w 0x24c436686c91526 0x16b454889131246 0x2a86535893d0b52 0xa9c554c77b067d) (w 0x2ab63bd82a69557 0xe24557c28904e5 0x18c5574ab1870a 0x249a557c3850712)) (q (w 0x1c1a559c9090b66 0x43a78ab5907a 0x93c12a8ab783e2 0x2aee2d589229573) (w 0x29ea55ec8451051 0x240c58abf89c2 0x277405680b3124e 0x277c469845f0b66))) (q (q (w 0x62c2708a7e93bf 0x14f446680b30012 0x2e446c4a15942a 0x2b06364894694ff) (w 0x209c3464ac39246 0x94c15348278e46 0x285650a88b4958b 0x244a563c6c91245)) (q (w 0x231449189311526 0x2b26209861c9527 0x16b42d585af1525 0x248a549c93d0b52) (w 0x2b364ac8acb8d8a 0x2b3e46f86c71241 0x2b3c36686c511d5 0x1c24383800091d7)))) (q (q (q (w 0x1c261ff83ee8e0f 0x52423e84790d96 0x2b3e00180070866 0x2b4609e81390011) (w 0xeea569c28704e5 0x9dc1398399050e 0x2b5e565830e95ab 0x17bc1b989cb0ff1)) (q (w 0x2b3256cc5d505ea 0x89256dc34505ea 0xb2c13a4add8476 0x7ec56fc2b70572) (w 0x2b3e56781d295c3 0x74a571c02d08f5 0x2b3a503c18b140e 0x29ac4914acf831e))) (q (q (w 0x11f4384847895cb 0x2b9e14382748e13 0x1e24574c8450ecd 0x2bb60dc85a695d7) (w 0x4d609a8acf15a1 0xeea577c4fd0b4d 0x2a8413a8ae70512 0x35c16b8a5895cf)) (q (w 0x15742908ae7056a 0x241f3847d08f6 0x7340c781910316 0x2b9e5728a931532) (w 0x884540840b0089 0xb841d983ba808b 0x2a060f981f50443 0x2a0409f84af0089))))))) (q (q (q (q (q (q (w 0x62c00483e708f6 0x1b34550818f0322 0x7545738ae50d92 0x2a4c54c4aa19526) (w 0x76c5534ae795ca 0x2409f83e708fa 0x2b9c0c7818b1542 0x2362549cae51526)) (q (w 0x2a4a550c90104a6 0x16b44894a9383b2 0x24fa573c93d154f 0x1582578c9150b5a) (w 0x1ac2b34af38322 0x2a4e5498ae695eb 0x2acc2d485ad120d 0x2bde2d489309567))) (q (q (w 0x2a445498af9927a 0x2bee25383c69527 0x135c22d84750cb2 0x2bf62b385630a36) (w 0xa9a57fc2f506f1 0x1c843c84b01840a 0x18b431b86e48e43 0x22742f085810726)) (q (w 0x11f41f383e9124a 0x2457385ab0df6 0x2a3c549818b02fa 0x1e462d489310d02) (w 0x2bdc581c43115cd 0x210454980670f22 0x18b23c8c7870e46 0x244c582c4310bc2)))) (q (q (q (w 0x1b9431b8ac30bca 0x16b437d85810726 0x2272583c6810b56 0x2492584c89b1532) (w 0x2c2458389151532 0x16ac2d68a9303aa 0x16a43c88931151e 0x1e1e3c387231082)) (q (w 0x1fc29e8b011251 0x1e4621889128a7b 0x274e21880b513a5 0x18c5498b079226) (w 0x1d9c3c386c90a7a 0x16b412587890e32 0x2332584ca8f0b52 0x62c00480b3016a))) (q (q (w 0x1b2429e80631612 0x1e2438c87670f0e 0x2a3c2d485ad0496 0x242c1458b04919b) (w 0xa5c153820504de 0x2a4c364853d119a 0x92c54785ad0b52 0x1c643b3836d0d02)) (q (w 0x1e1c031807f0f12 0x75444d453d9576 0x18c4e98af10726 0x1e1e54785ad1526) (w 0x233628e8af50011 0x1e1c0e9813f0276 0x75444f4787951e 0x16a43c389e70726))))) (q (q (q (q (w 0x75444e4787951e 0x56c3c389250726 0xbd429e8aff06e6 0x14f61258a8f0b56) (w 0x11d43c3c5fd0bc1 0x169c22d84570c5a 0x139c07f83850372 0x6442b3856309fa)) (q (w 0x269448288f30862 0x2a3c2d585ad1526 0x9a40ed80be8373 0x4ec0e989d311e2) (w 0x16b45498005000e 0x2a3c340853d0372 0x74c0318b0693cf 0x14f40dc85ad1526))) (q (q (w 0x2332578ca8f0d02 0x6e44f38af1027e 0x233654786810a7a 0x2421880b51515) (w 0x644033818b11e2 0x2a3c2d68a93119a 0x14f6340853d0372 0x24c2466c11103a5)) (q (w 0x238229ec5a90a7a 0x2a2a4f3c9a50d9a 0x62c13780090172 0xa2c57e819100ce) (w 0x23742f084310c5a 0x2982578c6cd0d92 0x86423c82b705ae 0x62c13780090172)))) (q (q (q (w 0xa2c0dc836d00ce 0x237c36585e10c5a 0x1a0457889050862 0x279c2d585ad151e) (w 0x298654985a90a7a 0x1c09c874b04dd 0x159c2b184fd09ce 0x1784316828b14c2)) (q (w 0x237c218836d0d96 0x279c57889050372 0x16a454986810a7a 0x2b3454785ab0b5a) (w 0x1b1449741b98b56 0x178431a453d934a 0x17ca530c9110862 0x1fdc4678af1840a))) (q (q (w 0xf2401787230572 0x2d4372847d1082 0x284444e80090726 0x62c0be818f0ad2) (w 0x18dc2b3855f0322 0x18d431885d30d3e 0x1b1449289050862 0x23ac2f2853d14c2)) (q (w 0x16a454986fb128a 0x6e454785ab0b5a 0x18d42188aa682fb 0x1a0455d86c90bc2) (w 0x24c40be8a930372 0x1a431a417d8b52 0x5f449e41b980ce 0x1fde218847c82fb)))))) (q (q (q (q (q (w 0x18d4316828b15f9 0x1b2436285e10862 0x19ec20484ba928b 0x19431a4a618cf2) (w 0x16ac4824a8f80c6 0x190c3174a939212 0x2aee5818af8954f 0xad257ac6a90de1)) (q (w 0xe741c14afd84d2 0x2c161c586f49607 0x288c19f4b078d52 0x2c2632186f09447) (w 0x274e54c80af13a5 0x6e40c581cf1519 0x16b448985e113a6 0x2aec36486c5127a))) (q (q (w 0x23b24e9ca9115ca 0x24f42d589230d9a 0x2aee11a8222951b 0x2b9636386cb0bc1) (w 0x12fa4e9c9d315f1 0x2c2e23e847907b6 0x157c4fec58f13f9 0xf844f28566961b)) (q (w 0x27745494b0f8a36 0x2a4e270856693bb 0xb40044b118326 0x7dc35f89b49627) (w 0x2c5e28186be962b 0x2c661c3839d02f9 0x4c629b81310a41 0x20a258dc3290de9)))) (q (q (q (w 0x18dc57a482995d2 0xe841874af58d16 0x1582557caaf070e 0x4dc0044b1d8326) (w 0x2c7e1f38008826f 0x146c1ed89fd1479 0x27f2590c43308fa 0x2c8e23e855f07b6)) (q (w 0x1e34592c8211019 0x94c57f8623164f 0x1bdc19986f09653 0xa2c14782b49657) (w 0xa2414682b4965b 0x2cb659686f7165f 0x892598c2350569 0xad415c82350056))) (q (q (w 0x2cd619486be9667 0x11f4591c51b1645 0x2ce603382b8966f 0x2c8c57c4b3b95be) (w 0x2c3c1e34b2382fa 0x2acc2af858f0b26 0x146c548817d1646 0x1bc419986be961f)) (q (w 0x2cf62298b238dee 0x2acc21d855b078a 0x1a436289d302fa 0xf142288b3c967f) (w 0x1b144e9817d087a 0x62c58f8b3e967b 0x74c5878069167a 0xdd2587ca910a3e))))) (q (q (q (q (w 0x232c3c68b1f85ea 0x19cc40682b50e3a 0xa4432a861d04ea 0x1bd4378838b0c6e) (w 0x4fc29089930a06 0x2a440c8815b13a6 0x2cfc23d842b02fa 0x1a459e855b0aba)) (q (w 0x62c0048b0f0826 0x232e5488069167a 0x56c4658b291201 0x1a459e8a910322) (w 0x232e4e9894f0826 0x2034594c2530c41 0x1e3415a871d11aa 0x19541ba82750ce6))) (q (q (w 0x1bc41c586370522 0x14844c985030dea 0x175447c8a9705ea 0x6440ad86c913a6) (w 0x11ec215817d1522 0x2cf42ad855d167e 0x232c587841300d2 0xdda465c9d3129e)) (q (w 0x235c1298621164e 0x195413a8673056a 0x1bc41c586370522 0x14844c985030dea) (w 0x274c4a688ff152e 0x2a440c8815b0d8a 0x2cfc23d842b02fa 0x1a459e855b0aba)))) (q (q (q (w 0x299246acb0f0826 0xad438e88c90f1a 0x187413a8673101a 0xe2c31b82910caa) (w 0x264c28186f50de2 0x236c54b85d50a42 0x235446588e711ca 0x157459f842b08f6)) (q (w 0x1a459e81910ab6 0x2a444e9817d02b6 0x104c58786c90d9a 0x23562d489e69197) (w 0x232c57b8a9915cd 0x2022465c93d1522 0x264e3bc88d7908a 0x2c3c465847d15cd))) (q (q (w 0x279e2ea8acc9197 0x1e2438c87f90be6 0x136c2af4a6586f2 0x1a543784a998b1e) (w 0xf1c2c984590abe 0x94c5324a999532 0x2cec48d88cf040a 0x284401783e905ea)) (q (w 0x56c0c781910012 0xf245488a070ac6 0x2a6449089d3123a 0x277423c847d07fe) (w 0x2996465817d134a 0x94c1bb8b270c3d 0x2cec2ea88cf15ef 0xbc48d838b0c6e)))))))) (q (q (q (q (q (q (q (w 0x284436586f50de2 0x64446f84ff0012 0x2994273815b031e 0x27f42af8a070ac6) (w 0x5f448e8a991242 0xffc4d28a9113a6 0x232c4ee847d08f2 0x234c2ea8af694cb)) (q (w 0xe2c31b8b3b126a 0x1bd4378802f07d2 0x64427f80091422 0x158c273815b031e) (w 0x27f449d855f140e 0x29942d589371532 0x5f423e847907fe 0x27744d28a9113a6))) (q (q (w 0xc9418548d39196 0x281e1ce86f48617 0x139a532c4e709fe 0xd841dd4a9989fe) (w 0x2c3e253847a95ef 0xc3a593c39d0de5 0x19cc32a4b3d8652 0x9cc37982b7167f)) (q (w 0x11ec56b81f70652 0x3dc0048b130056 0x274c0be8385070e 0x74c09a84330856) (w 0x269454888d30322 0xe744658a6b13ba 0x17543114ad782fa 0x2b0a589cac3159a)))) (q (q (q (w 0x202458949e793ce 0x2cca5a0c7790e32 0x92c12988cf158e 0x274c48e84131682) (w 0x277409a8ad71422 0x29ac54888d3134a 0x2b7c4674b339196 0x2ccc56d81fb040a)) (q (w 0x2b5c50889d31586 0x10cc09a88df0222 0x2a4446989a513ba 0x2caa09ac8cb14d6) (w 0x84423d81f9167e 0x2cec59682b5005e 0x24741258253119e 0x1c744068b12919f))) (q (q (w 0x233c1c583770f1a 0x10ac219818b0012 0x56c4d2855b13ba 0x2844548813503a6) (w 0x232c535891d15ae 0x5f4469841313a6 0x2a3457f8acc95b7 0x1884406871d0f1a)) (q (w 0x233c56d86f70c6e 0x56c0c5855b0012 0x2b5c508813503a6 0x10ac2198a6b123a) (w 0x26944ee88d30826 0x2a444e9817d1196 0x20ac41d880a826b 0x20ae39083728e3b))))) (q (q (q (q (w 0xa8a465c60d0ced 0x7ec30148cf9332 0x2666574880891a7 0xe1a4d2c6230546) (w 0x279c4d249dd873a 0x1b345574a11858a 0x16b447b4a8d8d8a 0x1840578a8d11e2)) (q (w 0x2a444e9817d0012 0x6441c44aaf826a 0x276c2d488d095af 0x2346559845f016a) (w 0x2abc2d680b511e1 0x2abe09a8a9111ee 0x234455781911519 0x4d454889d302fa))) (q (q (w 0x2a3658c890091a3 0x62447a85a911ed 0x2344546ca8d0316 0xa5c4918a9104a6) (w 0x23464e9894f0496 0x254a557c9d3129d 0x18dc54e86771422 0x202431186210baa)) (q (w 0x1d9c2a38719081a 0x1b1403f8b0103b2 0x5f42c7841311a2 0x11cc290846f0152) (w 0x274c2b084510876 0x4ec2b38135000e 0x2a7649184e11522 0x18844c486370ced)))) (q (q (q (w 0x1c643f188090b92 0x1bec3b287670e46 0xb1433e89428b93 0x10342e482a30576) (w 0x1fc0be886d13fa 0x17262918569026a 0x269447482bb0cf9 0x151c2ea8a11081a)) (q (w 0x2a740ec88eb10c2 0x1b24366807f0b92 0x5f42c7841311a2 0x11cc290846f0152) (w 0x274c2b084510876 0x4ec2b38135000e 0x24f449184e11522 0x16a449440a9955e))) (q (q (w 0x23544714547926a 0x2a60548af88b93 0x2bfc49d85a90a79 0x2c043b387190f12) (w 0x56c0c585470b92 0x4d403f8a910152 0x248c36286c90d9a 0x2a65488a8d11a2)) (q (w 0x2c5429ec5050ded 0xa242a3c9b50516 0x5f400380a904e6 0xa5c49186c513a6) (w 0x2405a8ae68153 0x2aa20beca91026a 0x2b9a2e4cb01040a 0x5f409a8a91015e)))))) (q (q (q (q (q (w 0x20f43e040a98152 0x16b453f8a1482fb 0x248c05489df0b52 0x4d454881bd13a6) (w 0x20f43d640a994d6 0x1c665138930826b 0x273a391c1dd0151 0x12ac2e847658b0e)) (q (w 0x159a3e0c58b0f5b 0xaec33548098862 0x1014201824891a3 0x23ae31c86e491ab) (w 0x19aa26fc4df0acd 0x20ec3fd49a58c72 0x273e1f2847c8ff7 0xf1a4e9c06108f1))) (q (q (w 0x16242af49df8b12 0x285601785209423 0x11d2513c0b908f1 0x11442b04a6b87b6) (w 0x2a460c581d2951b 0x19dc33d82410c29 0x14d429c83c6953b 0x2abe3bd82a09553)) (q (w 0x277a559c4ab0cf5 0x2bd430e49df8b0e 0x2b9e13582b895b7 0x1bee37d8a890dc9) (w 0x672544cb250c41 0x233c335419d894a 0x233e2558474894b 0xefc0008ab50f31)))) (q (q (q (w 0xbac1798ab68f33 0x1bb419986c0956b 0x1bb625a83c68d83 0xe1a574c3070711) (w 0x140c3784af58732 0x2abe557834495f3 0x208a46ac8d507dd 0x10c423a48238fda)) (q (w 0x2c4e2c586f495ff 0x2326464808b10c1 0x159a388c71103e1 0x46c0e24a8d951a) (w 0x21143a24b158b72 0x2cb642485c29633 0x153c599ca2b1099 0x1c042b78b3b8dfa))) (q (q (w 0x1b242f04b418b52 0x107c3cc4b438d8a 0x27341bb4415882a 0x2d160b08b15083f) (w 0x15842af80690875 0xd044f981c8968f 0xca434e86be93e7 0x2d2e22d86569693)) (q (w 0x19e25a6c1910709 0x18e430e4b4f85c2 0x14444ff85c696a3 0x2d560bb81c496a7) (w 0x2d543ebcb190fad 0x1e6258cc1770aa6 0x19f2261c4cd0986 0x12c43764b578c0a))))) (q (q (q (q (w 0x10740b185528ddb 0x19dc1478b4a96b3 0x20843ec4b5b8cfa 0x2036311854f101a) (w 0x2d7619483330705 0x154a5afc1610389 0x2cc415c4b618ade 0x274e03489d29663)) (q (w 0x2d8e2a889c70b85 0x109c38a87950f61 0x19243164b658002 0x208e41187ea96cf) (w 0x125630384950ccd 0xd044f4c9e90f9d 0x2dae4bf81c496d3 0x170a5b6c08d1301))) (q (q (w 0x7223e5c7cb12ee 0x7124bbc50f13de 0x15a459649f193e2 0x2dc60bb8b6a96df) (w 0x144437e88530f9d 0x2dce42686fc90a7 0x2cb25bac5811659 0x21144264b778ade)) (q (w 0x1e8c1df48439086 0x21364be87da8f47 0x1bf24bec0af03a5 0x2de6410885190a2) (w 0x1f3a5bdc1290391 0x4a442947cf8fda 0x1bf442186e490a7 0x2df602082489087)))) (q (q (q (w 0x1bf41bc872110a9 0x1e063cb878096ff 0x2e0637e834110aa 0x11d25c1c1d5033d) (w 0x1b925c2c4790052 0x170c3f587ed108e 0x211e1c983748fd7 0x2e1240fcb79103d)) (q (w 0xd541dd4b878956 0x2e2e4228b729713 0xfba5c6c4890b89 0x1b925c7c475170a) (w 0x4a40e247e58fca 0x116c22c85d09723 0x1f9c4f6850e9727 0x1e763ce83be8fcf))) (q (q (w 0xddc3c4cb8b0f11 0x2e56013847a9717 0x18c25bbc5a916ed 0xde25cbc24b0826) (w 0x10bc5084b9982ee 0x2e6e0bb85529423 0x182a3d0c7a1077d 0x2e762f685f3045a)) (q (w 0x159a3edc7ed0fb5 0x2de43dc4b9f832a 0x2de609483408f73 0x10e23c4c78906e9) (w 0x2e86317862d00d6 0x2e8e35985990de1 0x15425d2c38b0775 0x2642599c6fd1666))))))) (q (q (q (q (q (q (w 0xe6c1c24ba78b0e 0x2eae04681c69753 0x28d60468a35038d 0x297a360c5050d81) (w 0x16d45aa4a5f87ba 0x2d862d48b6096ab 0x2b3a4d1c7031345 0x16ac5a94acf815e)) (q (w 0x2d8e2d48b6296a7 0x1c6a51ac5bb1469 0x1c4c000471b93c6 0x1c5638a80008e27) (w 0x2385c70b0001 0x1c3c000470d8e1a 0x6e392801a8003 0x3b202dc72900b5))) (q (q (w 0x1cdc076470f8e6a 0x1c963a781f081db 0x7c2394c75103e1 0x1d540f847358ea6) (w 0x7c63ab81f08e6f 0xefa3a7c79b077d 0x215437e43bf8f3e 0x1d4642b87048dfb)) (q (w 0x1cfa382c8590e09 0x211402d473f908a 0x1c3e422870e80b7 0x6a39dc83b0e75) (w 0x20ec076401b9076 0x1cbe410872e81db 0x1cca3a0c7ed0e81 0x20f43f847338f2e)))) (q (q (q (w 0x1d5641e87a48ea7 0x1c2a3abc83d0eb9 0x20fc394470b907e 0x1d3e41f874e8e53) (w 0x1cd2386c8390e19 0x20e43ce47359072 0x640d80008ebb 0xefa39bc81b0e6d)) (q (w 0x1f843d443bf9036 0x1c4e3f087128f2f 0x1caa3cdc7e10f41 0x1e543b1472b8f2a) (w 0x1c563ca87148ec7 0x2d223cac23b1359 0x116459f479d89fe 0x1e862dc8b908f3f))) (q (q (w 0x2dda3d2c5b51631 0x16e442947a98e02 0x1fb61e484748fc3 0x19f23f8ca2b0f69) (w 0x195c14781f30c2a 0x211a410ca9d1037 0xd244d9483982da 0x20ee20e8b3a8693)) (q (w 0x9ca41ec45b0cf5 0x19c0cc483f80ce 0x3f45584845870a 0x207c3354847800e) (w 0x214e3898776903f 0x1e8242ac42b171d 0x193454e485782c6 0x26b651981c690b3))))) (q (q (q (q (w 0x19421e49e388d6 0x195a58cc47b08ea 0x2cee33b867d051e 0x2cfe37a82910ca9) (w 0x72409381230e29 0x2dde2bb8b589693 0x119a5c8ca5b0cd5 0x1c543e247b98f72)) (q (w 0x26b64d68466975b 0x26b20cfc005033d 0x1bda4d6c08d091a 0xd545d24baf873a) (w 0x207e31c881e974b 0x2ec60ad84c10ac1 0x25fc58a4bb38a1e 0x2ed6268841492ff))) (q (q (w 0x19400183ef08f5 0x1a1c3714bb7887a 0x234631b88d08d0f 0x19625dcc4ff0de9) (w 0x18b431a8bbb8516 0x2efe15d8b88977b 0x225e0c11f0a1d 0x1e6c4014bc3804e)) (q (w 0x18fc3cd8816978b 0x2c943e64285850a 0x1f360c885628c7f 0x205e288807f1341) (w 0x274c4d0cb850011 0x46c4c04bc78aba 0x1c543d583d89793 0x2cfe59f86f09797)))) (q (q (q (w 0x2f36209815b0ac5 0x15425e7c4311779 0x1bda5e8c1630aee 0x114431643338666) (w 0x2f5620e854e97a7 0xf1a5ebc5d50c39 0x20622d0c59f0b42 0x140457c48198e2e)) (q (w 0x19da5eccb2315f3 0x19e25edc40307fe 0x19f25eec67b0812 0x17743164bdf85ca) (w 0x111c220846497c3 0x2f96229843a97c7 0x2f9e37884ff1645 0x18b25f4c4891309))) (q (q (w 0x10a25f5c645085e 0x1196234846500a6 0x2fb622684410c39 0x158a5f7c7171009) (w 0x156c1c24bf1886e 0x1bd434e838497e7 0x1f9e3f385c28d3b 0x170a5fac6930c5d)) (q (w 0xc941874bf78b02 0xe245fdc38717f3 0x101c20689b697fb 0x158c07e84e697ff) (w 0x211e07f88469803 0xe1a601c6270d4d 0x2cea602c39904ca 0x2602603c3c10c1a)))))) (q (q (q (q (q (w 0x19345914c098222 0x303621d85629817 0x2d1c273800701fa 0x2e8430685e0981f) (w 0x119a608c643136e 0x16441e34c139466 0x116c5dd45918b2a 0x96a2cac62d0c6a)) (q (w 0x1dd25ddc7350ebe 0x1f92232c465026a 0x2b6a3f2c5810726 0x15842b184c10826) (w 0x3056322862c95b7 0x258e280845712c5 0x157a60bc6450ced 0x5440e44c019802))) (q (q (w 0xebc37b415181a2 0x2d9e2178b669833 0x306e32583a30ded 0x30764278a710d15) (w 0x26da60fc6050be1 0x131c5da4c218dda 0x308e23f867c976b 0x1bd260bc6ed182d)) (q (w 0x4640e24c258522 0x116c229855e984f 0x30ae22b83c69853 0x1bca616c191070d) (w 0xe641dd4c2f8c9e 0x1fb620987ec9863 0x2f3c2ca83c51801 0x11d42008b8e9867)))) (q (q (q (w 0x30de2158c00986b 0x2d943d583bd07b1 0x5c02b80e10e2a 0x143c286854f0aa2) (w 0x30e6145826e877b 0x30ee052809f0011 0x30f63ba8135084d 0x1a2c348831b0d61)) (q (w 0x310632586f2987f 0x310e28284ff1321 0x30da5e0c52b1781 0x57c5a44c37878a) (w 0x10c46194c45838e 0x311e411866a9867 0x1a32624c5910ac5 0xf62625c6ad05da))) (q (q (w 0x3136287850d002e 0x30521dec4cb0779 0x3f45e34c15885a 0x2f1e21889910ac6) (w 0x168a627c74f0f4d 0x104c23c4c518786 0x1e6c41a86ae98a7 0x1b9436f832109ea)) (q (w 0x138c0c9856689eb 0x20d621689708d5f 0x2bea4b8c4530ced 0x129c5354afb8942) (w 0x315e0948b5498ab 0x2cea40dc4531035 0x206c54e497192e2 0x31663078b4e9037))))) (q (q (q (q (w 0x72a62dc3090711 0x1f541de4c5d8fae 0xef62e187e30f8e 0x302a3eac4dd0ac1) (w 0x8d410f4c0b878a 0x318622c83c698bf 0x1952631c859078d 0xf7c23d4c65878a)) (q (w 0x31a6265850e98cf 0x25da635c4cb0a19 0x144a4bbc11b0996 0xdda636c54f145a) (w 0x2ffc58c49c99392 0x27ca637c3c10802 0x1ad437a4c718232 0x31d635a86f298e7))) (q (q (w 0xd0a63bc7bb101d 0x116c33b4c798f02 0x3fc2734c7b878e 0x31fe14786f298fb) (w 0x268a640c2bb0775 0x1e2623c49b188e 0x5b42a84c8388aa 0x18ce34d8632990b)) (q (w 0x1d5e392875704b9 0x18d2643c2690711 0xe4c37245dd8bba 0x322e13683889913) (w 0x32360b781730e29 0xe22647c1910acd 0x1bda648c387064a 0x61c1c34c938b32)))) (q (q (q (w 0x9c1568c5e992b 0x317e16b82b2855b 0xaca5b1c57116c5 0x28c15b4c978bf2) (w 0x326e13483869933 0x19d62fc8675056d 0x139264ec0b108f9 0x89415c4c9f89f6)) (q (w 0xbc15c4ca19662 0x158c07e855e9947 0x329e13a82b2994b 0x158251dc11b1475) (w 0x11ea654c50109f6 0x1a9c3674cab8172 0x113c21e4cad8bbe 0x32ae655847d195f))) (q (q (w 0x32c62aa8a2d0a19 0x10e2659c3030705 0x32d631a862f08a6 0x15062a083c30a89) (w 0xada2a2c3090709 0x18041124cb78156 0xa3414786f69973 0xb428f81489977)) (q (w 0x32f610982b28a3f 0x32fe1cc839703f1 0x33061c380fb0705 0x330e0b185b5038d) (w 0x331634a84ff0d7d 0x187a663c9fd0ac1 0xb345264cc98c6e 0x1dbc1514ccb83e6))))))))) (q (q (q (q (q (q (q (q (w 0x333e5a8893e999b 0x2a42668c44f0975 0x3dc0044a918276 0x158c27e8c2a99a7) (w 0x33561ff8c2b8ace 0x2ff2657ccaf08f5 0x288c1ba4cd784ce 0x336622d86589447)) (q (w 0x18b2575caeb06e5 0x188261cc6351872 0x33761518cdb9332 0x814580877b0689) (w 0x11f466a84788ef7 0x335621886349603 0x337e10381ff156d 0x1bd4379845b0b45))) (q (q (w 0x338e539868e99c3 0xf5a672c2f50d1d 0x115c25f4c4f989e 0x33a655e868e99cf) (w 0xcfa675c76f0541 0xb746184ced85ea 0x1fe646b87f899df 0xa9a678c2910cb1)) (q (w 0x3e40e94aeb95d6 0x13f42b14cf38316 0x52267acb9f09ce 0x139a67bc003000e) (w 0x81449a4cf989fa 0x2c3e1ef8b0e99f7 0x33f61e384db198d 0x2cec67fc40308f5)))) (q (q (q (w 0x2ee46634d01894e 0x74a5dcc3c30b1e 0x11fc5ab4d0380fe 0xbac1c6837296af) (w 0x341e05a884a9a0b 0x342612985d50c3d 0xf744ea4d0b9256 0x343e20183ee9a1b)) (q (w 0xfba688c3250621 0x1c455b4d138802 0x114c31a4d1580de 0x123451a4d178c5e) (w 0x23c04c885e946b 0x22d404588649a33 0xf3c2344d1b9a32 0x1dae3b582a69a3b))) (q (q (w 0x27e268fc0991301 0x33ec47149f9840a 0x22d40b0889a99f7 0x5844534d2191e2) (w 0x18ba691c8fd1182 0x4a44f94d258c8e 0x34a624484669a4f 0x345c3178cf1070d)) (q (w 0x1ede51787b699e3 0x1d82415c82b0df9 0x96612c87618e26 0x28be31b8569175d) (w 0xad415980611785 0x34ae1c38cc11787 0x13a62ac84fd09d1 0x34b637985050d7d))))) (q (q (q (q (w 0xd2c1c14d2f8dee 0x4b40c481d28697 0x9c05c8222825b 0x34ce07f85669a63) (w 0xaca69ac32b0705 0x306a69bc23d046e 0x306e1d1864b1a5a 0x29ba696c28b0695)) (q (w 0x13f42724d398746 0x14f629e86be9a77 0x1bc269ec9b50516 0x193c6654c25984a) (w 0x34fe325862e9997 0x2cc0e94d4184c2 0x97c59783869a87 0x34d61918d349a8b))) (q (q (w 0x243a29ec53d0d79 0x22b235ec48b0936 0x29326a3c56f0ae2 0x1bb433e4d498c8e) (w 0x23dc2b888989a97 0x353e32186789a9b 0x23e26a8c2370449 0x4fc6a14d538d92)) (q (w 0x138453e8a909aab 0x99c0c88d550012 0x4743834a7d84d2 0x114c554411d8e4a) (w 0x2a9418783849523 0x227c2c089329aaf 0x1f2c6344d479a8e 0x35662ea88e48f97)))) (q (q (q (w 0x9a46adc45b0ca9 0xe026aec6f50de6 0xb3c0fc83970602 0x32d21c0c2ab0596) (w 0x9a431a4d5f84d2 0x358e3618cac9ac3 0x35961e083c30b49 0x22fa52ecd4714b9)) (q (w 0x356c37a4d678c72 0x35a61978d5b8de6 0x35ae159826914ed 0x1a9c36285591a75) (w 0x35b610e82b68ab3 0x2264cc2111931 0xac26b7c0a3013a 0x28e16882110146))) (q (q (w 0x35c6012802b056d 0x35ce16982cd03f1 0x115c4ea89fd0b45 0x34926bac5050b42) (w 0x2c01d4d7784c2 0xf1425d400b87fa 0xadc03182748077 0x8f411b81f31a6e)) (q (w 0x35ee1ce83ba9af3 0x301e1e186ed180d 0xcce32183331611 0x35d63798d750ded) (w 0x1ee26bec2dd17b9 0xad23dcc5b3083a 0x1a40cb4d7f80fe 0x360e37685d09b03)))))) (q (q (q (q (q (w 0x1f426c2c6430de5 0x107445c4d878ede 0x362e20e85529b13 0xf1a6c6cb6f0de9) (w 0x61c2b04d8f896e 0x91420686169b23 0x3656129861e9b27 0x263601c80371319)) (q (w 0x25726cbc43108f1 0x263c4284a37946e 0x132c636498f8baa 0x3666204861698db) (w 0x24f26cdc2911499 0x12f26cec8910a56 0x248a25ec3c3078a 0x10744a84d9f9b3a))) (q (q (w 0x220429589049b43 0xb2c1d683ba9b47 0x369e03182b29b4b 0xada6d4c47f0ba1) (w 0xb740fc4da79b4e 0x346a6d6c2e11b57 0xada6d7c4ab0972 0x34026d8c2410476)) (q (w 0x4ec0e94d018782 0xf0421e89649b67 0x36de10981f89b6b 0x158452e4db98bbe) (w 0x1d8c3d84dbb8ad2 0x36f61348b5c8ec7 0x23726dfc05f00f5 0x1ae41e34dc18132)))) (q (q (q (w 0x1e7e147879e9b87 0x320a274c0fd09d1 0xbc65c4c8380be 0x2e115800a9973) (w 0x26925cdc5b51735 0x1bfc47549a58dfe 0x31a62d88c6891d7 0x2f425acc5b316b1)) (q (w 0x16ec5d54bd18b6a 0x2dde2d98b769757 0x31ba4d3c5b5134d 0x16e45bd4407880e) (w 0x2e363818b8c96f7 0x352260dc1f71835 0xf0442a4c6f83e6 0x26b62dd89ac90ab))) (q (q (w 0x311a658c5b11961 0x16d44bb4c478e06 0x25de2dc8a3a8b6b 0x25fa51dc5b91691) (w 0x16a41de497f8b72 0x30400180c2877b 0x51c002814a8183 0x51e38184948187)) (q (w 0x31aa0a5c5ab1781 0x16b469444958b62 0x16b62d68b8c9693 0x20ea5c6c00719ad) (w 0x1c043f2483b8b66 0x2f061e08c108fcb 0x31b2608c0b91955 0xa2c32a45b18b62))))) (q (q (q (q (w 0x76c0f480c298d7 0x122c047846898db 0x26a655c5ab079e 0x178266bc70d0e5a) (w 0x30c2694c5ff0d42 0x1a5c59a4d4994d2 0x1a42ad843c966b 0xc00281969b8b)) (q (w 0x233603f88cc9b8f 0x17ba6e4c5690ac1 0xc0cf4dcb8baa 0x10c4580419f83a6) (w 0x373e53483ba9b9b 0x2b726e8cb21159d 0xeea2fdc02f0bf6 0x7e46e9c35d0752))) (q (q (w 0x245424588769bab 0x2174245889a9baf 0x376e14582749bb3 0x376a6eec62900d6) (w 0xeea6edc2b31b4e 0x37860fc8ddf86ba 0xd846f1c35d03f1 0x379e6b28d829bcb)) (q (w 0xf3c2f84de995fe 0x1fc0fd82b69bd7 0x24541e789489bdb 0xd4c3638d109bdf) (w 0x2f2688c005004a 0x2a8c30a4df1951e 0x37ce6da83ee9547 0x2f0a6fac06b0e11)))) (q (q (q (w 0x7b442f4df780ce 0x37e6244848d1176 0x9ba6fdc57110d1 0x9be317862d00d6) (w 0x2c3a044c08901a1 0xbfc1a94dfd816a 0x21ac246890885ff 0x38062658cb09bff)) (q (w 0x22701c31106a5 0x381e05b8e058162 0x2592704c0b715c5 0x30cc4984e0b8862) (w 0x18bc68b86589c1b 0xc21a87089c1f 0x384609c81d2886b 0x24ec4938c691231))) (q (q (w 0x385620e86229c27 0x18b21f6c3c307d9 0xd4a70bc6430ab6 0x10746094e1986f6) (w 0x113c40d4c138386 0x38760db81ee9c37 0x387e25784ab03dd 0xe0a03dc45d00f5)) (q (w 0x11bc3164347868e 0x20fc1c24e218cf6 0xe5c0fb8a551c47 0x389e11183529c4b) (w 0x2eba714c00501ea 0x190c5d74e2b8b16 0x2bde1708af69c5b 0x30ba717c64f0ded))))))) (q (q (q (q (q (q (w 0x19ea617c64f0a7a 0x1bda718c4ab1a5a 0x7b41734e338b16 0x1de03b82949c6b) (w 0xac271bccc10011 0x1d340684347868e 0x38e6134862e8e9b 0x30c271dc2fd03f1)) (q (w 0x15dc4984c318596 0xaa41dd4e3d9156 0xeea71fc39714aa 0x1a40cc4e41859e) (w 0x31a2721ccc1070e 0x34cc1c24e458236 0x9a46954d338326 0x4140838d149c8f))) (q (q (w 0x1c52724c1b30362 0x1c52725c15f02ba 0x1bc0d94117822e 0x8541a94e4d80ae) (w 0x394621b8b9e9c9f 0x38ea729c2d90569 0x269272ac2db05be 0x7dc6b448239046)) (q (w 0x1e7427486f49ad3 0x39662e585409caf 0xe64132899b1835 0xcbc63586f29337) (w 0x91430b836b0782 0x34bc63286be8c2f 0x156c7214c659ab6 0x397650182b29cb7)))) (q (q (q (w 0x397e632828f1a5d 0x3986707828f0c5d 0x18d2731c2c510bd 0x2a8c53b4e6595ca) (w 0x399e20985669547 0x11e26e4c4c11b91 0x2aca734c06300d6 0xb3c65e4ab385c2)) (q (w 0x39b60c98bc29cd7 0x2e3a737c3cf1169 0x9a47354e718862 0x39d617a83409ce7) (w 0xde273bc3a10709 0x157c0ad84c119c6 0x8441594ce38ac6 0x81446e4e7985c2))) (q (q (w 0x13c46274e7b9216 0x39fe0b0889e9cfb 0x26a2740c1c7134e 0x1a3266dc25319b6) (w 0xbd42ea8d950e3a 0x1a3441482a08e3b 0x147e28f847c9053 0x3a0e484841d124d)) (q (w 0xcfa73fc1771cfd 0x17541028d951326 0x13c45e2499385ea 0xfdc118860b0886) (w 0x17cc31186910d1a 0x94c4c982a10bde 0x2c943fe89d90baa 0xcfc3bc8abd0efa))))) (q (q (q (q (w 0xaca3bcc20505ea 0x17025e2c1fb0496 0x47c2958c6913fe 0x1de13b807693ff) (w 0x9de09481191105 0x3a1646d825311cd 0xc01382750569 0x5b40bb88949d0f)) (q (w 0x3a2e0b188989d13 0x23ca746ce870449 0x3a3e43f88b30236 0x9dc43e811b11bd) (w 0x81408c888884ef 0xa8c4cf89a691bf 0xa8c4e184669d23 0x18dc20986209d27))) (q (q (w 0x3a460458e909d2b 0x251a675cceb0df9 0x3a4274bc8ed040a 0x21cc4618e9984a6) (w 0x12bc33e494d929a 0x278e2dd89e29d37 0x309a74ec1290685 0x99469f4e9f82c2)) (q (w 0x117622e86589a7f 0x1966114831f03e1 0x722750c0991211 0x1f5c5e84ea38132) (w 0x3a9e3e78e129d4b 0x26da672c4cb19c9 0x2502754c6bb15f6 0xa944d488e7040a)))) (q (q (q (w 0x3ab631c8d949d57 0x394a281c5030a85 0x27242a94eaf814e 0x3ac610882b69393) (w 0x3ace0bb808b038d 0x1e6a75ac08b116d 0xa446954eb78af2 0x15f42bc87a29d73)) (q (w 0x3af621b86349d77 0x176275bc57d1d6d 0x1fc62947f38fe6 0x27604e8a4a98a7) (w 0x187a525c21d0011 0x15bc2e24ebf964a 0x3b0e05882b49d83 0x2b7a762c4311949))) (q (q (w 0x10c45c24ec7816e 0x27c21984789d93 0x3b360b987069d97 0x19ea5c3c431170d) (w 0x181453a4ecf8972 0x3b4668a80ce94eb 0xac2769c49f10a9 0x27340e54ed583f6)) (q (w 0x126c76041cb86ee 0x4943834ec18dfe 0x3c1fc87989daf 0x112c02484f901ba) (w 0x7142e185c50dc6 0x21040d981b1038e 0x261c3a0871f137e 0x5842c083750f1e)))))) (q (q (q (q (q (w 0x12638085af0726 0x37619283231441 0x1682225c60f1a9d 0x13e632786f717ba) (w 0x102e207840b0cf9 0x27f22d0c7d716b1 0x9c56e474197ba 0x2d662918da8930f)) (q (w 0x32126d4c19d0ba1 0x13c43584ed98ae2 0x3b760fd833e9db7 0x19aa58dc3251635) (w 0xbd43c44edf8936 0x259467384789dc3 0x3b8e19786f499cf 0x3b961228d4f1af1))) (q (q (w 0x2832773cee30775 0xfdc3054ee98ae2 0xf1a775c5ef0be6 0x3bb633d8a5708b6) (w 0xd12777c2e51d35 0x3b32778c2a7037e 0x7f43928ecd82de 0x341477883910406)) (q (w 0x1e043b78b7f06e6 0x3b5a1c8c6fd0e42 0x15bc3714ed78242 0x3bd6129882a9de7) (w 0x3b6e3468edb0d21 0x1c5c3a988370bae 0x2443894ef78e4a 0x1acc37a4ef9812a)))) (q (q (q (w 0x3bf6321867a9df7 0x3bb277fc277116d 0x3f42ac4eed8a02 0x12ac33e45598d4e) (w 0x3c0e4cf82a29e03 0x18d454780671601 0x1d3c3e985329e0b 0xa1c14786308a67)) (q (w 0x12ce2598d8e8e9f 0x1bca3e9c25306e5 0xb4c7724d8f8656 0x363e1978d8e9dcb) (w 0x83c653cda7194d 0x308e15d8c229e0f 0x19f240cc8190c81 0x188a25bc60d096e))) (q (q (w 0x3c262ea8b7311ae 0x269a785c8051dd5 0x235c6ca4f0d8132 0x3c4630883c69e1f) (w 0x1882594c41d1651 0x1ea44704c5398a6 0xbee42982fa9e27 0x214e4ae856f1261)) (q (w 0x244a78ac25f14ed 0x3a6a78bc5c50916 0x1cf40bc4f198c1e 0x267c15341798e1a) (w 0x11fc06c473d8392 0xf3c4c7894e933f 0x3c7605b82b69e37 0xbea78fc2b711b1))))) (q (q (q (q (w 0x2dc6b642fb81ce 0x3c861e484769adb 0xae2791c0b11661 0x1fc5bd4f25816e) (w 0x3ca6045885c9e4f 0x257278bcf1710e9 0x3c5c795c8ab0b02 0x219424488709e5b)) (q (w 0x132c5e846bd8d7a 0x171424d89549e5f 0x132c67487449e63 0x1bfc49c4f339986) (w 0x3cde24589069e6b 0x22c279cc56f0f95 0x3c4c4774dc19b82 0x9dc08f887a9e27))) (q (q (w 0x9946924f3b8a12 0x13c00981789a4b 0x724287851101d2 0x1f8c25487c7162a) (w 0x21d20bcc11b0fde 0x190c4a74f3d8116 0x254a7a0c9551e7f 0x143a439c873188e)) (q (w 0x2cb45b587cf0a96 0x9cc660454b92f6 0xe0a7a1c30f000e 0x1af44c24e239c46) (w 0x2e465c887489e8b 0x2f92622cc450f45 0x251a5f2c06b0c52 0x21a278dc9591e36)))) (q (q (q (w 0x330a7a3c8770ade 0x15ec3d145a18b42 0x7ec153457b8afe 0x3d2e0b08b6a9e93) (w 0x3d3658f8a7319c9 0x3d3e68f8d2116d5 0x23827a8c76104b9 0xa9a7a9c9170252)) (q (w 0x1c7c6614f558496 0x1b8c22482849eaf 0x10fc2a942858dbe 0x15b45b98a0d1456) (w 0xc00281988dbf 0x3d6e19481f89eb3 0x1bda7aec17711b5 0x2a844a74f5f8caa))) (q (q (w 0x3d8602b84269543 0x3c62095c7390255 0x2ab41a242e385c6 0x154c5da85508e73) (w 0x37ae1028dea955b 0x243a78cc3030709 0x29da7b1c90d0c72 0xe527b2c6790522)) (q (w 0x3f41c2439596c2 0xe0c174834481fb 0x3da626287989ecf 0x29ce3488a7306f1) (w 0x7e25ccc2531731 0x244a7b5c241050e 0x8146e54f1b9e36 0x3dbe17081f89edb)))))))) (q (q (q (q (q (q (q (w 0x30ba7b8c39d18ca 0x77c4514f73875a 0x10740b189ac9eeb 0x22fc759886e9eef) (w 0xea40fc4eb391f6 0xea46ad4f79875a 0x398c4604f7b83ee 0x12a415281c71cc7)) (q (w 0x5845334f7d8ede 0x24044ae88ab118a 0x1c0c38089569eff 0x7d40fb82e69f03) (w 0x25364a688fe9f07 0x3e1647880991165 0x2eaa575c25315d5 0x18dc2524f8782c2))) (q (q (w 0x58442e44a58496 0x348c1628f8990c6 0x3e3621b80089f17 0x228a759ceb31255) (w 0x7a44354d099a12 0xb846bd4f8f8116 0x3e4e16e83ba9f23 0x152e295811b0a95)) (q (w 0x7ba7cac64318b1 0x24027cbc3bb05ca 0x5427ccc93102ee 0x2f820a8c4a90e66) (w 0x218a2eec5dd0516 0x78c4344be18116 0x3e760f188749f37 0x3e7e4408d211629)))) (q (q (q (w 0x24527d0c11b16bd 0x229a7d1c89b0b02 0x25727d2c9570b02 0x24927d3cf170ade) (w 0x19ea7d4c8930a56 0x12244aa4fab9c3e 0x212642485c51226 0x21a27d6c52b1111)) (q (w 0x24527d7c907011e 0x1f5c6c54f639ec6 0x78c68d4fb1838e 0x2dac4f68bb29f67) (w 0x205a5d9c11b109e 0x205e427898113da 0x205a7dac4311871 0x78c4364fb78236))) (q (q (w 0x25dc3658dee9f73 0x205a6f7c9150132 0x2eca40bc98508fe 0x241a5d9c52b16de) (w 0x22c2da4fbb9a3e 0x3dce0fb8f728b6b 0x17847dec64304dd 0x3f063658fbf9ee6)) (q (w 0x244463489ef16a9 0x2ecc68f88f1120e 0x2446363811b0a56 0x30e47e1ca8f0869) (w 0x14ac40b4fc58862 0x3eea488c9110236 0x46c2958def0f52 0x24b479c89529bdf))))) (q (q (q (q (w 0x205c6f7495392ae 0x37be08d852b1766 0xc1c1c2815b12fd 0x35c6cb4307873a) (w 0x7e46ef82e701a6 0x3e5a069c39d1836 0xd747128333036e 0x3dcc71d838503f2)) (q (w 0x78c0cc40d7873a 0x377c1368e2905ce 0x7e41c1838506ba 0x1b2c1ce8c1b1c76) (w 0x38ec3288c6a92ff 0x15a44ee8385175e 0x25fc5b58b2d02b6 0xe741838bb301ae))) (q (q (w 0x16f414b89111bde 0x35e08d852b029e 0x158c2b386a50b29 0x22c7cd889e8ca3) (w 0x2dac4c088f502c2 0x1a9608d8bb30a96 0x36441c28bb918f9 0x268a488c1870b2e)) (q (w 0x2444434892d02f2 0xb840f781a30a96 0xe741838d7b05be 0xd84352836d1bde) (w 0x16f4284852b01ae 0x3e9c49840d7829e 0x240c0bb893282f3 0xc1e7bf894e8347)))) (q (q (q (w 0x248a352c4891f49 0x35e06b897f8d9a 0x2cb42458f9d1e55 0x38925d9c913130a) (w 0x9b431a4c1b85fa 0x37be1d68f9298fb 0xc42712ce9110e9 0xd847c84e919636)) (q (w 0x31fe63f8d5a9e73 0x2412620c3ad1881 0x31027bfc91f17d2 0x14f61d6864b0a7a) (w 0x29da6a6cd4d11e9 0x3e460f982e10c1e 0x7e206bc0d71189 0xa3c1734f939656))) (q (q (w 0x22640b188f49f2f 0x3e9e01782229f3b 0xd741b08f7303f1 0x3f1e0ef88909f77) (w 0x1b1c7b94fc981ae 0x3f3606b88909f97 0x227a7e7c1e910e9 0x3f3a7e8cb5f16aa)) (q (w 0x5840e38fd38116 0x25ec38f89011156 0x2b6a7e4cfcd1f92 0x3f244624adb8baa) (w 0x22c2488c449f93 0x1c7c4bf85251f9e 0x2cb4506897b07f2 0x3f340ef8f2b1156)))))) (q (q (q (q (q (w 0x26c64d882a2988b 0x2bbe2b18aef0acd 0xf1421785951801 0xccc70b8198885f) (w 0x7e471480671836 0x33bc71d8b03070a 0x3e5c6974e17873a 0x1b2c2f08e171f06)) (q (w 0xe746bd82970d8e 0x3f246228fcd03be 0x21d476f89549c2f 0x10c468d81c69dbf) (w 0x277431a815b1c86 0x12a4151824b073a 0x3b7c04588250ede 0x3f3e6bd82bb10ea))) (q (q (w 0x3f3a7eac47f1341 0x17846978e5f0c6e 0x7d417086c70d96 0x35ec7e681df1c2e) (w 0x385e7e48c45073a 0x2640cc80d31101 0x56c36589b11c52 0xe1460d824b04da)) (q (w 0x39540fc86c71606 0x7a417282db05be 0x35ec15d8e1703c6 0x3f241ce80d7052e) (w 0x34b469740d3988a 0xd840fc80d78d8e 0x31141ce80d306ba 0x882069c8c51f92)))) (q (q (q (w 0x16046ec422183e6 0x3cac5964c459bae 0x1b340ea85bd1b3e 0x14ac48f4d2d81a6) (w 0x126c4534dd7911a 0x23ac4964e1790ba 0x11fc23d86bc9cab 0x21e4295889c9f93)) (q (w 0x34c0ec8d2c9f9b 0x21d404789129a5b 0x37162288dc49f9f 0x117203dc29300f5) (w 0xcdc79d42938526 0x16de2db8d1c88bb 0x3b6268ec32b1ad1 0x16bc5af4d698b52))) (q (q (w 0x14f60fb853c8b5f 0x25ba688c0271a21 0x16a4760496f81ee 0x30be0fb8c2e9d83) (w 0x3742714c0fb1c51 0x16e46934dd1815e 0x349e7c58e628b73 0x347a4ffc5ab13fd)) (q (w 0x16ac79845bb8b76 0x16a62d487ca9a3f 0xe1a3e5c3a51221 0x16ac79649119cb6) (w 0x396e3808ef28b57 0x38fa6c5c5b31b15 0x1bfc40f4e3f86ba 0xec61d884f8903f))))) (q (q (q (q (w 0x2ab2217cbeb085d 0x122c23344f98b66 0x295652a81f88b67 0x21d201dc3c30075) (w 0xf146064aad8936 0x303653d84e709fa 0x1af42e38ccd0fdd 0x74c03f8009016a)) (q (w 0x38ec13682e1069e 0xa1c17e83051ee2 0xe744ee83850496 0x367c15d81db1a5a) (w 0xbf62de80d303b2 0x306c697828f1ee1 0x296c76f434f873a 0x21a23f4c5c30fd2))) (q (q (w 0x267462388671c02 0x15c442e47e98fd2 0x104c3f447ef90d2 0xdfc01886350792) (w 0x18dc1a988730012 0xb9c6978235047e 0x16f46cf82bb1f06 0x168a3f4c5e102b6)) (q (w 0x18b437984510d72 0xb843218e2d03f2 0x266c36585e10fd2 0x6340c481cf069e) (w 0xa5c17e81cd0322 0x76c0ea839d0b7a 0x34b46bd80d303b2 0xd3e14581f885fb)))) (q (q (q (w 0x267470b849b1bf5 0x193c3f4cb2d130a 0xd3c1c18c2d1c76 0xd841ae8d2f1b3e) (w 0x7540ed81d905fa 0x34b41ce80d30b7a 0x21ce7c18e5e85fb 0x2a724cdc16d16c5)) (q (w 0x14142d183c108ae 0x22925b1c6f70de6 0x24ba452c8a91a12 0x22942b889291a16) (w 0x35345b988d7114b 0x16f45b18637165a 0x22a614b88730d96 0x1bda497c6bf1b19))) (q (q (w 0x4e417f4b6396de 0x37f409c8e2696df 0x158458d8c0f09ce 0x19341e38b2d0ad2) (w 0x22a45dc892f16c6 0xa5c43986cb05c2 0x7646cf81db03aa 0x34b41dd85bd01a6)) (q (w 0x1afc37a487385fa 0x1fa45968bb90ad2 0x21cc7e08f83125f 0xbf469682970776) (w 0x7646cf81db03aa 0x2f9a439c5bd01a6 0x261435e89d70caa 0x1fa459685690ac2))))))) (q (q (q (q (q (q (w 0x19ec31b88a493af 0x26146a688d708fe 0x16f46cf8b2d16e6 0x2b6c48d48a58d96) (w 0x4442878921123a 0xf1c26e831106a6 0x130433e823b0c22 0x235c23f8c0b0ac2)) (q (w 0x26142b489ed14e2 0x2294596884f16e6 0xeb44eb83b70d96 0x7646cf88730752) (w 0x34c0ea81db0b7a 0xea40fc8d2d05fa 0x13766968873075a 0x15a42b184311e89))) (q (q (w 0xa5c7e087e9165a 0x30bc0fc48739a5a 0xd841ae83b5125e 0xbf4696887309ba) (w 0x7646cf81db03aa 0x2226ec5bd01a6 0x63c0c583111c9e 0x24860fa87e910e7)) (q (w 0xd4c111802f1f91 0x62c2b48e910d96 0x24843f48b2d130a 0x75417e8d2d052e) (w 0x16f40ec8d9f03b6 0x34c26e81cf039a 0x24be2ea89589243 0x262431b894f1b2a)))) (q (q (q (w 0x235c36586f71202 0x2cb45b989850ad2 0x367c0ed82fd1a5a 0xed42de80d303b2) (w 0x14f40fc49d79242 0x24841b0835d13ae 0x21cc45249219a5a 0x7640ea81f505c2)) (q (w 0x3f0406984dd039a 0xa5c17e8d2d1242 0xea44548dde90e7 0x367c0ed81d503f2) (w 0x3f0406985bd03b2 0x24846f782fd052e 0x370a452c8731a5a 0x22a64fe86f51816))) (q (q (w 0x22a435c8dfd181d 0x15a437a8c0b0012 0x62c0fc83a9165a 0x7646cf88a5031e) (w 0x3f0406984dd0b7a 0x24846f782fd052e 0x24847dd88731a5a 0x3e0c6ef40d39a5a)) (q (w 0x1b1c06942fd8752 0x18e449b40d38d9a 0x34e069893c89bb 0x77449e487383ba) (w 0x24861b08d7a914b 0x275e60d8f3903f1 0x2244491808b1791 0x33256dc8c510ea))))) (q (q (q (q (w 0x2b6a5b1c0cb1846 0x21cc06981ed03d6 0x21ce73788bc81a7 0xd3c1458f711241) (w 0x24861ce8d2f13ba 0x1afc2e88c430979 0x12f62c58b13162e 0x321256dc6371c55)) (q (w 0x38f448084cb109a 0x2136455895d1262 0x22b45f3c08b1985 0x21de46388771266) (w 0x22b61d383ab03f1 0x3a02611c39b1929 0x16da64ac97b0e3e 0xa447074d09891a))) (q (q (w 0x34b616788d89a17 0x4440e889811189 0x1fc13a837b06a6 0x83c5278da70566) (w 0x34b41dd81f311b2 0x34b26a6c36101a6 0x15bc2d44d8d81a6 0x16a645c88bb118e)) (q (w 0x384c2e38aad12a5 0x1d1c3a189ed0fc6 0x7242d488c292a7 0xba441545a992a6) (w 0x16a40888e8f06a6 0x30cc6cf838b1246 0x77c0f181d5017a 0x92c13483b31a22)))) (q (q (q (w 0xadc1598da700fe 0x7cc0fa88d9041e 0x16a62f083610776 0x2364415c20f1431) (w 0x34c2d481e70766 0xeec6a681f303ea 0x16a636583611b1a 0x21d468f849b1045)) (q (w 0x248c4ae8955129e 0x77c6ce4823927a 0x208c31c8f2b188e 0x25744aa894f10ea) (w 0xaec16a893d1246 0x208e06988d90776 0x261479581e31559 0x367c49e8955165a))) (q (q (w 0x2952411c82306c6 0x77c79548c384d2 0x26145068d9d12a7 0x248c4aa88750936) (w 0x29561dd82d5127a 0x25745d987a91c19 0x29541b18d9f127a 0x208c06988d90bc2)) (q (w 0x3d41a948238d96 0xaa41338a558332 0x244a5d9c383070a 0x2694046847f08f6) (w 0xb4254881d0386 0x187c0a28811100e 0xaac1a9815b0326 0xe0c71f83850496)))))) (q (q (q (q (q (w 0xaec0fc8e3b1766 0x46c31c83bb1862 0x2ece49188c51122 0x260412f807f068d) (w 0x46c5d983b91bc6 0x224443a88c50baa 0x25744aa894f128e 0x34c46c89591246)) (q (w 0x7740f581e70b52 0x2c525d9c82303da 0x46c7a54c3182c2 0x224448088c51156) (w 0x79c5d98d4d9246 0x2ece41181dd03d6 0x236446182cb1c8d 0x16a40698bb31a9a))) (q (q (w 0x208c0ee81eb03ce 0x3cac42148238d96 0x18e4456895d127a 0xe2c4ae8955129e) (w 0xe641348e0e9087 0x16b461989129767 0x248c4ac8f2b109a 0x22b44c187e312aa)) (q (w 0x17844218bb3127a 0x16a406988d90d96 0x3e8445348439046 0x2402426c88d1182) (w 0x231408d8cbf1e96 0x77449188ab1122 0x208c42181e703d6 0x288446c45a98b52)))) (q (q (q (w 0x248a421c3631047 0x22b60fd8d311e36 0x248c4488bc91189 0xacc15a807f115a) (w 0x29340fc828b0c8e 0x236451082d706ba 0x34c2d4884315ee 0x74470c48438d96)) (q (w 0x32fc1078a4f0566 0xd4a456c3b7076a 0x1fc462837b1812 0x32fc1078a4f0566) (w 0xed406988d9115a 0x2932456c843076e 0x7441a94aa39546 0x257479587ea9767))) (q (q (w 0xe2c5268637127a 0x2a046cf83b70fd7 0x16a442183b5115a 0x19bc2538b7c9793) (w 0x2354710862908ea 0x369c68880bd04ea 0x7e41078a4f0566 0x78c0ea83a70756)) (q (w 0x1b2c2f083b71792 0xed406988ad11b2 0x1faa1d3c5a91086 0x4bc00443ab8d96) (w 0xadc6d383531a22 0x102e2058042825f 0x864205835102b1 0xcc41d58523025e))))) (q (q (q (q (w 0x293414883b301ba 0xe9c0f481df1502 0xedc45688d90d96 0x16a40698843076a) (w 0x7e412f834a825f 0xb5c57b8a211bbe 0x233c70f881a8663 0xd4c6b888d5017a)) (q (w 0xacc6d3861106f6 0x20ac1078a4f14ee 0xed41cc8cbf0d96 0x7740f581e70662) (w 0x19f2198c2d703da 0x2f44678e1f1a1e 0xadc6d386291a22 0x295c6f343518566))) (q (q (w 0x1e5430a8aff0786 0x24021d3ce1f0cfa 0x22ac44888c5168a 0xad21d5c24b1246) (w 0x8641d383ab1be2 0x29341488aa306a2 0xed43658a810bc2 0xb5c19888430716)) (q (w 0x7ac0ee81ed11b2 0x34c2d4812f03ce 0x3e8445e412f8d8e 0x246c47c88891146) (w 0x247c42688fc8663 0x22ac7d088c486a3 0xe9e49188911202 0x2a8a1d5c4990f35)))) (q (q (q (w 0xb5c5108a811b36 0xed64af89388767 0x102e2f78019189d 0x12664a182c510d9) (w 0xf5a2d4c1631825 0x124c1d547958f56 0x124e5d588708757 0x1eae1c9816106e9)) (q (w 0x8860fa83610441 0x23d444c8be710c5 0x4be366812e8fd7 0x34e36680d311b1) (w 0x24841a781cf068d 0x35ec6ef83611a5e 0x7341a94347873a 0x397c71d8e771c7e))) (q (q (w 0xd1c1dc82cb059e 0x2dac4624347873a 0xd4c1a3811102b6 0x397c73b83b91c7e) (w 0x34c16782cb1c76 0xd2a1a3c12f073a 0x377c1b08d2f069e 0x4bc1ce83471af6)) (q (w 0x230c167882a868f 0x4bc06983470a7a 0xb5c6658de0868f 0x1b1c1a3484395ee) (w 0x4bc1ce80d31086 0x213645788be868f 0x2b440e9821913c9 0x1af46e880b915be)))))))))) (q (q (q (q (q (q (w 0x367c49e87e9130a 0x34c0ee81db03b2 0x22b61a3812f03aa 0x365c6738a631801) (w 0x1fa47a280b90862 0x7646cf88ad03aa 0x24f406981dd03b6 0x3c1a456c6c703ba)) (q (w 0x3edc42d48af859e 0x11fc35e886710be 0x25ec4df89851346 0x1af2461cd9f127a) (w 0x22344c2811b102e 0x230c48f89391182 0x230e45688179b3e 0x230c1d482d50775))) (q (q (w 0x4bc6d288af03f2 0x3d7a461c34701a6 0x11fc35e856910aa 0x26fc4c285c30fd2) (w 0x7e41d4893d12f6 0x34c0978da5115e 0x20438a491f868e 0x71c09381230af6)) (q (w 0x14a40b085af1a3e 0x240445588c510ea 0x247c49e857b9246 0x22b446181e903be) (w 0xd1c4bd89bf0e3e 0x79c0f583a68b5f 0x25ec38f88ad0b5e 0x268c43a45af868e)))) (q (q (q (w 0xe9c0f18955127a 0x25ec4df871f1b3e 0x230c0f383a69187 0x25ec38f85af06c6) (w 0x22d21b1c8ad068e 0x25dc6fc43a79f3e 0x16be1d383cf0b6e 0x221a461cf7f1231)) (q (w 0xe9c2d785b70912 0x32dc03f83311186 0x83c527871f0f76 0xb546cf81f912f6) (w 0x1c7c1a843a783de 0xeec1d4897b074e 0xd8c29e81ef05aa 0x4bc1a380d3115a))) (q (q (w 0xd440f1881686a3 0xd8c29e8de5115a 0x32947ea4351825e 0x1af42b484311f86) (w 0x17844c28b2d0fd2 0x7a41b181df127a 0x1c7c2bd436386a2 0xd8c49e897b137e)) (q (w 0xd1c1a881e903be 0x79c6a64351915a 0xd44456834703d6 0x15c449843518d8e) (w 0x16b44e38d8a86c7 0xd421d3c16d0ae2 0x1fac45943518d9a 0x12ec0ee80bc8af7))))) (q (q (q (q (w 0x18b45ee80d5089e 0x34443218efd1c42 0x83c52788af1b4e 0x7e442185e106c2) (w 0xb5c6658dd30d8e 0x4bc1a3835101a6 0x97c0fc40d38d96 0xd1e0ef8888825f)) (q (w 0x3c821a8c20f1b4d 0x165465245af88fe 0x2dc448347e98862 0x15a43f347eb91e2) (w 0x1f9e2b385630982 0x3af240bc4cb1ad1 0x165c2b0484384d6 0x230e0c68008915b))) (q (q (w 0xd4203ec4a100f9 0xa24617435185a6 0x2a7248fcfbd154e 0x2c6423a83c108a6) (w 0xf142508c629243 0xb4c10782b292bf 0x2a9c1448fbc938f 0x1d0637787408513)) (q (w 0x562568c6371499 0x11d2202c401080a 0x3cdc4344b7d95f6 0x1a403087089793) (w 0x3026237843897cf 0x304e45f8d8b1169 0x3da2619c5d51c29 0x12bc7654cb7899e)))) (q (q (q (w 0x10c46158afe99cf 0x347e2e584109a23 0x2c4a391c7231489 0x38c20dacc43036a) (w 0x3b1a6a6c39905ba 0x8f40974d8d8432 0x1c8a11ec2b70572 0x63c4be47238d9a)) (q (w 0x1c0ca8cf49b37 0x36760fd8da699eb 0x1f526e1c5cb0151 0x114c60047d58316) (w 0x22bc0fc4ddf878a 0x14d429c8c62915f 0x274c2b145358956 0x138458e49d38866))) (q (q (w 0x2aa422c8bd89bc3 0x2aa428b8a1097b3 0x2a42158aa89423 0x157c28a84749bc7) (w 0x2a42e88a431bc6 0x2aa40544515948a 0x2a40f381969bc7 0xaec78f4de781ea)) (q (w 0x20740e089a50116 0x2d4440888070952 0x25744a789e710ea 0x50c0158955118a) (w 0x148408880f5026e 0x56c209846f08da 0x1c8c51e85610abe 0x127c6f18509095a)))))) (q (q (w 0x2a428a84ab08fe 0x135c0ce40f59486 0x2a428a80f5026f 0x4dc4c840f59486) (w 0x2a4521851501ea 0x1e7c6e7865481eb 0x379c0f5839d175e 0x12ac5d38a3d0e46)) (w 0x157c2368521093e 0x67426b856117b2 0x290c054851501ea 0x7aca41148a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,1188999232510689289),(13,127242025229758921382625287),(29,1008923428546789520),(34,2564878375396853967686837950728964239877324935),(36,4612122900030191558685),(45,126033247002113479417102347),(59,321265438430319699119964784956359499186314),(61,130302598029450),(62,72845492303143909704466573),(68,82209907568657337390530567),(78,842269899086766219),(81,788223404620783751),(84,1835103),(96,927837191354318991),(97,963870386419859607),(105,12281970782),(107,76471494908671857517822125),(110,132503299317935),(118,127242468005662085500534803),(122,133055672205407),(126,950362888019001491),(139,15089576277628300705802),(142,136189121980540456635149205514),(149,118477903405421912725274630),(150,842260551761551502),(151,842272098110234792),(152,7933045819780329840787),(154,3187019),(163,13577312604388663763017),(165,12618009843415447429145),(168,8782516118010110126727959729545230),(188,871585958027251672001020698718),(190,3187027),(205,981886983952629915),(206,123709286916303),(207,65893320073950822701056135),(209,9298140900131283918875),(218,626468692572326017162544390299),(220,129207784136843),(229,232750863449850680044907839502),(248,222104838832168),(269,1040432130981970062),(272,9298244482926673993884),(286,6899915548466227757198),(300,17531121683048928624328710),(311,8707921672960638042284),(315,963870386016215063),(322,63140926257732844179407098236942032968),(324,76473450479738993235148974),(329,138554573168781),(342,100067437764751),(369,1085494517682217105),(381,34456525915544701768908806),(382,9335133465825064108176),(383,6789226077373867409555),(387,94909975052706117819007023),(389,851282596369686674),(408,5801338663746843266007961497813086),(409,1139543212648267957),(419,126454374121496),(420,837771247530205330),(421,846779546699489450),(423,130304208887976),(424,1085468127255666827),(433,119853277749277),(448,6899879516919020281999),(456,2596457942689168883803926728884255),(458,57495520299320238845096499909224529946),(467,34156102444244244965580829),(469,1824019977129828369),(472,1139543208688459933),(473,623994626214575596634230874268),(474,8855446057364291846193),(478,21269980672137193424543189720009203790),(479,220457719136328),(502,1035945026109628550),(514,7416487435122425118868),(515,9335137988668561154249),(517,59485062437019035034756677438475403335),(522,27506161805062804009533446),(527,1292566082363932698),(535,76171255918323485374070989),(538,8671005660219421343883),(549,9335137998015349260457),(558,711652309847171095),(562,55497418992198156086805039802011418694),(585,86447051188181290870628378),(586,12618090910408166268998),(588,8855473062466562695215),(593,116562259992721),(594,586835264922934209310628372494),(596,3547423),(601,132505379938449),(603,1085494517279621265),(606,5132048865247106901334425022660752),(609,27506272503542194532073478),(622,8634085101539662078048),(623,1094495120404332698),(628,133055739748507),(634,7707632599820830025495640416026696),(636,856689267197407851383156326406),(641,1103501220080320664),(655,62569364469401543649673358),(665,3283907800872843280408),(666,76473450457220447221768399),(667,119311441690777),(670,139104463184045),(672,123159866687640),(674,1094478076094660755),(675,1139543759249580203),(677,38689205319406831834226713),(684,9003105606939358675099),(701,708167595791306964464969400367),(712,121510733349021),(714,9298240006267967611082),(720,32342160285471891861512206),(724,2170450587824128617940059114618894),(725,871585957584304634250622935127),(726,1585329197751697487),(727,932356183070220359),(728,34760011924705551143452694),(729,100948885029553636389298190),(730,284753715345052492021589286929),(731,12322888959833724805134),(732,3209985700644520189966),(733,576504186167091222),(740,31131906138138427168997390),(750,1094503917571096749),(765,128106460790951),(779,5132043911673487076763208512790680),(793,74055672631994578025996458),(799,2974039),(808,623995230898868868974619549850),(812,1819518574713471015),(826,8892380109248801398926),(835,940873120095320660024565923891),(844,74055672631994579234283722),(846,76473524199153047258488986),(850,76171181775491893016797263),(855,1094495119531794579),(862,1080977169931051089),(864,16443482301),(879,4722803383716654194714),(886,132506252378321),(893,309517654766519300482801418300),(894,28992077918),(898,1819525176280088672),(899,213856219643910),(900,8486466158039661658246),(901,216055242899462),(902,218254266155014),(903,126033542186047456325828627),(904,34456525915544702910005266),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,716157562165182554),(909,529900602323420399103912361998),(910,287236849716500806075570118703),(911,3514655),(912,3547451),(913,1499231),(914,213308745809960),(916,216057524879400),(917,3350797),(919,3481873),(920,3514641),(921,3547409),(922,218256548134952),(923,220455571390504),(924,16624574905800796888285198),(925,3449113),(926,28411490944058791454490638),(927,3416349),(928,9335137990317962666160),(929,3383583),(933,932341340804694166),(934,13614057440757258764296),(935,129206173704365),(936,1801510777770606688),(937,3187043),(938,3187015),(939,32038674276311596202786826),(940,990912328437547147),(942,218258695880776),(944,164378196393990),(945,2711851),(946,1013431426891784399),(949,4722789847075960176654),(951,3547439),(954,213310893555784),(956,284760062906653807818505117743),(957,31131869222130632009891854),(960,3547447),(963,16242204871),(964,4722789854223926706202),(968,129207314767950),(970,15052930516600733884422),(971,3318087),(972,3099395317538511470598),(973,222656742391880),(974,16443400371),(975,130307833077937),(976,1288077325875011610),(977,224306009833544),(978,3394610777814538117142),(980,68725987041368),(981,11585118260681968443421),(982,1085491220020134095),(985,2892111),(987,1508763056686546982),(988,4722848418062922276878),(989,3514703),(992,9335137992516986142927),(995,3383639),(997,9335142492817742848157),(998,990912328102273183),(999,3514711),(1001,11585037196439035723823),(1002,990912328840241299),(1003,2842911),(1005,3514715),(1008,4722762847470307696671),(1010,37782916796577929243353117),(1011,4442347877523953975022446956961814),(1012,76171182131347190535807123),(1013,539804123670901261113053405206),(1014,114363101438023),(1015,8043483056850581823504),(1016,2842959),(1017,222109000056931),(1019,1058466322848465038),(1020,2974055),(1021,3449191),(1022,3481959),(1028,1058466323049865370),(1030,264948790558054204299589271594),(1035,104576326584701574281912349),(1036,37480832969660159670714408),(1037,76171219020333936612565192),(1039,4612194984015461744688),(1040,76171219020333936612573384),(1041,132503769120814),(1043,1860050425496748082),(1044,287236849347309189185243791398),(1045,8670811988390934077609),(1050,1058459725644046478),(1052,11585118278274758623261),(1053,4722848418613416312911),(1054,1085489020191482032),(1055,1053937981860438171),(1057,1058470171944280203),(1058,539798683541831705747122258066),(1059,1053958323832209555),(1060,8855364967279077605468),(1061,1040445877024571527),(1062,747786512751789650465547075598),(1063,28186771550),(1064,28455207006),(1065,138553095626845),(1066,8486488679886492393677),(1067,10551947485560401289245),(1068,9335137995265026924744),(1081,8486430102296889712670),(1083,708177872841365309530366246959),(1106,1302624),(1108,76473487400244890865991861),(1110,1139531116342124698),(1111,8633913996644156039340),(1121,842260551895761030),(1124,6715398548333900587023),(1125,1085497268072218825),(1126,87421509361679),(1127,1085491219147604166),(1128,13577871088677286715472),(1129,1044962122311188519),(1130,569517102945257209550647640198),(1131,3416427),(1135,69518842685763405895426071),(1141,14020088508102268911676),(1160,66800641758581733673123996),(1167,76473487400253688703828142),(1168,72846414743955678869184710),(1175,133048088453219),(1186,9298217479472999424154),(1190,4908922536242970232352461054935087),(1193,138548733550685),(1199,9335137995264959815880),(1200,12322934001327489499206),(1201,14832836817),(1202,113813011112078),(1203,1612398074985767010),(1204,11142049619144025038865),(1205,62871780463815627174445190),(1206,6420237140058287759494),(1207,103366643605651),(1208,9298244509318241714379),(1209,8264979067335235330075),(1210,3383599),(1211,3247018808625449869326),(1212,8486484160886587252763),(1213,28723642462),(1214,932332544376094859),(1215,1499222),(1216,576512431430483982),(1217,27717009502),(1218,576514084926324816),(1219,1049465169229701263),(1220,8855473062466563088465),(1221,8855148803293056737310),(1222,25390246351217788077613065),(1223,38689869460746878073749542),(1224,1058466873409683663),(1225,284758853980834193189330411567),(1226,1058448728514674830),(1227,11142297321521979711530),(1228,2973999),(1229,38689205305894383349358621),(1230,8855419025868775497821),(1231,6493907013966452818001),(1232,936862535503724682),(1233,12987016787982040104977),(1235,1288079525166702606),(1236,11142315338119512449038),(1237,1094477525801844870),(1238,4169319985712931749905),(1239,72846340956976084891861126),(1240,28411527860067136033734670),(1241,837771247731761298),(1242,139104596893867),(1243,1139543212648366288),(1244,28411527860064937010446350),(1245,1139543212648317130),(1246,12416549017),(1247,3514721),(1248,3481935),(1249,2744623),(1250,3449143),(1251,1085468127255675049),(1252,232760536037143348928926007322),(1253,3416379),(1254,2580767),(1255,1040449725315760270),(1256,1040449725382910154),(1257,990912328505090187),(1258,139103322218696),(1259,76473450475213952728285356),(1260,3481903),(1261,67705712620638843091812430),(1262,139100771664026),(1263,123709890977992),(1264,968387732895359118),(1265,2914918868503522131982),(1266,120407194820742),(1267,7181459542),(1268,2810167),(1269,1292563883072208918),(1270,3449175),(1271,2810143),(1272,28413003779752411055472662),(1273,28411823044005510452002830),(1274,1292563332980850710),(1275,7896026205551691227270),(1276,38689426680315922522431502),(1277,8633787858466026315806),(1278,139103053766856),(1279,284755528881373902947058376729),(1280,3416445),(1281,12081045679),(1282,932341891634380959),(1283,139104597278907),(1284,102816686686381),(1285,139100771729562),(1286,576514084926357584),(1287,986391133402873998),(1288,1058469622188810455),(1289,842269349062525062),(1290,7969961829222340280455),(1291,102815008776326),(1292,1058448728581857446),(1293,788217356300238987),(1294,842269348257251467),(1295,1062978718233223343),(1296,132503769120943),(1297,18136064262251954405949466),(1298,18136064257745605194104854),(1299,936862535503962271),(1300,1139534415481421978),(1301,3416411),(1302,2842967),(1303,139100771164253),(1304,1139543211977187537),(1305,2744607),(1306,4169319983513908494353),(1307,16913268865),(1308,15033442417),(1309,15090724729618677481482),(1311,8892344067255361183910),(1312,14631026783),(1313,13825720415),(1314,14362591327),(1315,8634085096041432768608),(1316,8265123215508995563547),(1317,1040427732398391434),(1318,1085497268004847784),(1319,100617059377294),(1320,8486340030308973068315),(1321,16107962497),(1322,4422020910845445208305599033598090),(1323,132505715417264),(1324,72543814295617704243101838),(1325,3481969),(1326,1135030266030686301),(1327,8892371093803075444872),(1328,72846488503903778604712080),(1329,1080987070167130256),(1330,76473487305666550650331282),(1331,94905289007684416478355482),(1332,101717040799896),(1333,968388282987135177),(1334,972895727079022663),(1335,8929070911221921120426),(1336,3449203),(1337,34760233245086644238106650),(1338,132502963200105),(1339,9298244509318241452204),(1340,76171219020309195453202601),(1341,8634062630277010899082),(1342,8080642281020750913695),(1343,113810124955694),(1344,9298244482926741102748),(1345,932332543839166602),(1346,8486484158686758821927),(1347,66196621656182437952249999),(1348,1914089222441615402),(1349,968387732895285383),(1350,120410617782426),(1351,129207784038539),(1352,1067476821309317323),(1353,986406529451376787),(1354,968361341193633926),(1355,118208171532426),(1356,1103514963975757970),(1357,113812742193233),(1358,1085497268005109960),(1359,15637995688),(1360,128655344123947),(1361,76171219020333934464827560),(1362,102816753819802),(1363,1139543212648317098),(1364,123709622509772),(1365,16926990841658739207225358),(1366,79172421296209),(1367,16624574910307145563291670),(1368,8633918497494601515146),(1369,1085497267669557417),(1370,17833685210871661313736710),(1371,1918659564040838266886),(1372,32340684347767820887670790),(1373,1035925232752582790),(1374,3416435),(1375,70730241089747271422206090),(1376,1761382),(1377,835670),(1378,11142315338119445266446),(1379,1892438),(1380,1630414672786972770),(1381,1990742),(1382,933974),(1383,8080637788415165923467),(1384,1085493965846020205),(1385,1053939631262097546),(1386,1053943479552794762),(1387,986391134678106271),(1388,2332742055024220779640721947050022),(1389,1139534415481233517),(1390,1049465169229701254),(1391,8633913992245169733770),(1392,8633913992243559088167),(1393,936862532081139847),(1394,1859767),(1395,1058442130840731787),(1396,1094477526070542490),(1397,32340979549720044529565710),(1398,9298167940976408625341),(1399,76170591763467142023053466),(1400,13208332681418425950255),(1401,990912328639144095),(1402,102815948423322),(1403,132503769112745),(1404,139104060383445),(1405,132505379938511),(1406,1058448728581857422),(1407,1058466322915647686),(1408,986402131404865678),(1409,139100771729578),(1410,139104597278781),(1411,139102985822269),(1412,1139544862318485724),(1413,594278926635913260167079264398),(1414,1139531116342493384),(1415,1085481323139809415),(1416,986406529451647123),(1417,1139544861244612796),(1418,1288077324264357913),(1419,134706416525492),(1420,8634058125577939419334),(1421,139102986346675),(1422,990912328639144083),(1423,11585073225236054728730),(1424,9335038907826819940491),(1425,1139543762471190740),(1426,3481963),(1427,139104597409979),(1428,109411771653779054783848495),(1429,139104060407989),(1430,576514084926357592),(1431,103915594293390),(1432,96218677321870),(1433,4722789871818260496410),(1434,16443408563),(1435,9335038907826820432014),(1436,788221204657979531),(1437,9298244509318241714380),(1438,1103514961828012178),(1439,9335151511563212128460),(1440,563003285842837578),(1441,1859799),(1442,26296350451642499535708185),(1443,8634067138824709456076),(1444,12322934001327489499150),(1445,1135037413930541228),(1446,986391685037965471),(1447,132506990739625),(1448,13356005721448725102666),(1449,38689205292383034577305622),(1450,1288079525166702614),(1451,132502963167313),(1452,123709822804049),(1453,9298244509318241820880),(1454,134702725243050),(1455,10551960980964509982742),(1456,12765709902292852490266),(1457,82215848109282772222312456),(1458,32039412254177976394006534),(1459,1139539913509396685),(1460,1544765462205054998),(1461,576512431430516758),(1462,4722789864667407892497),(1463,6789226077373867483283),(1464,4722789871266356781078),(1465,27918336094),(1466,4722929486155689426973),(1467,104576695564619044209549341),(1468,11437373169657520209951),(1469,1288077325875011598),(1470,1085484072322023622),(1471,4722789853673566847002),(1472,4722789852024635015190),(1473,8043618173089632895114),(1474,114363102478471),(1475,8892389113150192607367),(1476,12617908281),(1477,4722789854223926640666),(1478,8929066404873044705419),(1479,8486466158589753508040),(1480,10589007621191241433136),(1481,130307229155533),(1482,936862535235461255),(1483,129758143275051),(1484,94904624852840169098043423),(1485,12765561280205473407007),(1486,108816532138533191454097478),(1487,986403780672577675),(1488,8707921672962785788108),(1489,1139544312227045589),(1490,11811659833),(1491,8670983144970466771151),(1492,102816283861146),(1493,1288072926217846801),(1494,186368428949510),(1495,139104060407995),(1496,120960976576539),(1497,6789226075724600041615),(1498,34759974995184208725999622),(1499,4746653365566915466453483746058440),(1500,1139531116543705242),(1501,32038452888361113923944458),(1502,9298240006267967471818),(1503,12616933425),(1504,626470808782878213465190285513),(1505,792729753094414482),(1506,96768767647783),(1507,1058466873409667279),(1508,8043708236831950323793),(1509,30830486416546749686562822),(1510,120960976511003),(1511,76171182131347190535807180),(1512,12765709898993713274909),(1513,1062978719844114637),(1514,104576031423286146071412815),(1515,13355960682703672369226),(1517,132506990485703),(1518,132506990485680),(1519,132506722107537),(1520,6862837345655286128655),(1521,12322848430735546228806),(1522,130305953980587),(1523,8486466158036507517062),(1524,4722875442960160981071),(1525,1085496717980950733),(1526,1630361895557636173),(1527,198465338834984),(1528,1058466873409224843),(1529,8154447280511064170674),(1530,1103515515208163498),(1531,106390195055573523063570461),(1532,1089975025887764626),(1533,73146911988722182323912850),(1534,8929066404872709161106),(1535,1139543212648243401),(1536,8929215044004330766538),(1537,73753441181594520896553131),(1538,129205167038618),(1539,9298244509318174744777),(1540,8043721780623295242378),(1541,1139543762806735053),(1542,599233709255209296722970951818),(1543,599233709292125307270466224332),(1544,70730204160225930347012234),(1545,856725236946700783730016108570),(1546,1085496717980852429),(1547,8892389116998885998797),(1548,139104060407965),(1549,1053945129424298158),(1550,4722888963654916227154),(1551,1612416766616059942),(1552,9335137998015416770772),(1553,120409073991837),(1554,139104597278893),(1555,10551960978765486702617),(1556,130306826453197),(1557,986403230916870298),(1558,986391685037899935),(1559,1139543762806472877),(1560,10551929455767118389273),(1561,109412029908202684592807978),(1562,8486479672687237652682),(1563,8929215044004330725581),(1564,8670987639222433071242),(1565,113809252556943),(1566,32039633624114613744893962),(1567,112443752373284640605765714),(1568,139104597401773),(1569,1103511116020621519),(1570,76169927396920719559073873),(1571,34156139337734042256015377),(1572,986399382491603098),(1573,13651153627726985224245),(1574,6937391252185562137352696987500616),(1575,25995004526041467670028294),(1576,8265136760399987286172),(1577,109415461452963107158966287),(1578,1085485721589465289),(1579,10551947485560669921311),(1580,132506990731433),(1581,1094477525197996179),(1582,12802463742563576889358),(1583,132502896591014),(1584,130306356682952),(1585,9335137995265295384776),(1586,76473487395749536770457772),(1587,936862535436583047),(1588,12618090910408166268950),(1589,1080994218401956011),(1590,117659959222417),(1591,1085496718249033901),(1592,28411823044005510452027406),(1593,1139544311153000629),(1594,1139544312226742453),(1595,2974031),(1596,1950089428668301334),(1597,8892375600151817486536),(1598,1058470170803527819),(1599,9335151511563211866289),(1600,12617973809),(1601,111611974123661),(1602,104575551798932480008347677),(1603,1058448728716075162),(1604,114852675792881974466011165),(1605,1058448728715903115),(1606,1842004685268148230),(1607,986403780672577695),(1608,102816485294234),(1609,1139540463198052540),(1610,65892213129660720711196686),(1611,1049465718582927530),(1612,792729753027223687),(1613,1058449279075868826),(1614,932356186829086859),(1615,981904030141407378),(1616,8486322025257252274310),(1617,896312544523829383),(1618,120960977551507),(1619,8633913992795529773222),(1620,120411087610010),(1621,100949106403997718168330257),(1622,73753109108664451860971698),(1623,70730204160228680669446282),(1624,27506309415048039130251290),(1625,1094478076094881962),(1626,8670987648019868237962),(1627,34759827421229969580310534),(1628,109413622153383),(1629,139102986313901),(1630,1040428282691272873),(1631,12685107368),(1632,103366643761299),(1633,1288079523287638030),(1634,16443400372),(1635,1139531116342476954),(1636,1630433364417462314),(1637,1139543212312354989),(1638,1950085030084952078),(1639,896344759033901351275193958474),(1640,8265082710607321956496),(1641,98416425255046),(1642,1058470171944542378),(1643,23575750664013640577925126),(1644,1135039063399309484),(1645,32644945066125572801159182),(1646,32644945066119525420056590),(1647,31131758528153741401669642),(1648,76473561110659443088392348),(1649,544759813427198308464242081834),(1650,111829918476942290041921591),(1651,1085487920612253835),(1652,1878064824006098994),(1653,4722789847626051567654),(1654,11437499272096421175334),(1655,132503702012077),(1656,76171182131347188388020378),(1657,986404327542382734),(1658,8929210537655118815371),(1659,963870386017198219),(1660,1089992620221554834),(1661,8486511180284925698087),(1662,9335146996416699236506),(1663,1049453076279795854),(1664,9298244509316563935374),(1665,87421510402063),(1666,11585118260682304167978),(1667,1040445877024710791),(1668,100949475365900790123339790),(1669,76171182140359338062487722),(1670,9335092956520846581959),(1671,1049465171377447046),(1672,8670956116774760267930),(1673,1035947225669755014),(1674,15717511525130361974661126),(1675,129207784546474),(1676,711647911263723535),(1677,927828394320977935),(1678,1139542662825058485),(1679,70125999567891541779857544),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,1085496717980688557),(1683,594267439737468380210417491995),(1684,15235178663),(1685,846779546095444138),(1686,11879653422),(1687,1139543762470928564),(1688,8486434611399444652175),(1689,986399381686542483),(1690,102816753819818),(1691,101716571013289),(1692,76473487157030168680571050),(1693,995415378779332754),(1694,9335142475773030801579),(1695,1139539913509134509),(1696,1139539913509036205),(1697,788217356300238983),(1698,842269349196808334),(1699,1135026963334570077),(1700,842273197688987800),(1701,1085495068646342832),(1702,72846082598962516693803181),(1703,1139543212648366256),(1704,1035929631335964806),(1705,118209983070266),(1706,968370137823658119),(1707,73146948904731627220058258),(1708,8486321992267675230262),(1709,9335151511563211866284),(1710,626471413208682846405227020459),(1711,71032730812578761746538634),(1712,1058470170803527855),(1713,73753441168072177142382770),(1714,1135028616763613340),(1715,8633787863964255625246),(1716,12765583798204147130397),(1717,623994626140594960057253593254),(1718,1040445325188653191),(1719,96217066512527),(1720,96768768532615),(1721,132503232192687),(1722,1139540462124204220),(1723,1085496717980590253),(1724,1053944579802652841),(1725,139100771778736),(1726,132506990485677),(1727,96768768688143),(1728,7490215850328657715346),(1729,1085491220020134100),(1730,1139544862318485692),(1731,2810159),(1732,8043492043707663343646),(1733,12765628834750780792858),(1734,70729798237272470224715911),(1735,139104060121269),(1736,990912328639144093),(1737,131957033476281),(1738,13355929156955920621615),(1739,1058466322915647630),(1740,131957033410728),(1741,986402128519151755),(1742,96768768434215),(1743,123159664853081),(1744,9298212923638247186507),(1745,7896134288640320413774),(1746,139100570378413),(1747,96768768655499),(1748,1013430876934668495),(1749,132503232192680),(1750,16174710961),(1751,8892344068353730928655),(1752,128104850071694),(1753,968361341395034254),(1754,8634058125027780444298),(1755,1040430481714544807),(1756,8634098642579275219111),(1757,9298167934925336166493),(1758,1103511113872875695),(1759,918845935957803149),(1760,7600878300365559554063),(1761,14832836703),(1762,128657693171867),(1763,837756402579759239),(1764,120406858768467),(1765,13208386729564038815782),(1766,1058466322848104590),(1767,846776797316358296),(1768,9335038903425552285835),(1769,139100503318704),(1770,1139511322851246248),(1771,8855401009271242760281),(1772,7600761199081552486428),(1773,8744810635517526139046),(1774,130305752514731),(1775,8929291605748087439565),(1776,990912328974688403),(1778,12416639148),(1780,343044673616602386927390417769985681703068),(1781,108202698242195238399959087),(1782,96768767614991),(1783,139104395657389),(1785,4746653365566915461945481910894726),(1786,69521130766643865874161798),(1787,792729752087707787),(1790,1085481323139948679),(1791,8265069165717538734161),(1793,599219200853962210131911557266),(1794,932341339932188806),(1795,113811198722191),(1796,936862533691826311),(1797,1058466322848489614),(1799,9298240006267967209642),(1800,824246153319178382),(1801,846824135148410040490903928854),(1802,13355924648408021327914),(1805,76171219020333936411238600),(1806,8265136727411349717136),(1807,8892272009660182266008),(1808,72846488553454369823391887),(1809,8633923006042299809964),(1810,43524687079286834876203039),(1812,69520023853914703256576147),(1813,1139540463198101691),(1814,1139543212648267963),(1815,1139543211641372845),(1817,1139540463198101692),(1818,8855450562615200546984),(1819,846779545692487814),(1820,1062978719843836079),(1821,842273747646120104),(1823,842273747780362407),(1824,103366442475689),(1825,65893947393870761792094364),(1826,103367400738063698075312153),(1827,1058449279075877039),(1828,5760432126539666074735619711574022),(1829,1841989291971141638),(1830,85837127731351193309552651),(1832,1058466323049701515),(1833,1085463728873414798),(1834,940906973449409311594649436220),(1835,9335142488417951441051),(1836,121510599245976),(1837,14020088509750865256508),(1838,98967791943846),(1839,76473487395749536770457777),(1840,9298240006267967250602),(1841,8855148803289835233310),(1842,129206173753514),(1843,120410617364555),(1844,114363102224523),(1845,127005338452137),(1846,8080516174183870578843),(1848,71032878391039350506381512),(1849,1058472918575866025),(1850,11437499272096421175318),(1851,1139513522210095258),(1852,1085463728873611399),(1853,8486430115490425069607),(1854,289703964160411537646645993478),(1855,981870484633411611),(1856,86446239585475346231975950),(1857,8265123242997524987979),(1858,8633913996085943459883),(1859,70729023428980979902242951),(1860,711654509138894875),(1861,6862891406993494630427),(1862,4746653355894328173782950527434919),(1863,7896044219949998620695),(1865,232756908816962640674497576974),(1866,1630433370859986986),(1867,126456051392551),(1868,32342123247851515010080785),(1869,1085495067438088337),(1870,11437373169657520111647),(1871,86441664356074460052430873),(1872,8265069139324829949967),(1873,10551960991960700018710),(1874,10588994098295986184221),(1875,1062225701984066208323351543830),(1876,74055635761024430757281999),(1877,747786514375139103323181146126),(1878,109412398870107956040917039),(1879,1085463728873529489),(1880,792729753027199111),(1881,5801348568476083368658189708673071),(1882,7895918079570966880271),(1883,1824026575072108616),(1884,8744598960837414461610),(1885,1837537373954220104),(1887,1914089222441812010),(1888,12987070839973862924305),(1889,932341891634380939),(1890,1058466873409659027),(1891,70729798237268071574225031),(1892,1058466322915647623),(1894,1751932692720738310),(1895,1085497267669303441),(1896,45195374578215704483748420151943479302),(1897,8486515704233438339277),(1898,792729753094307879),(1899,1751930493697449994),(1901,112443752373284640605503538),(1902,1396207697464320050),(1904,38689869402176441069002778),(1905,1139531664621772981),(1906,9335137971074227364009),(1907,1139531664621740208),(1908,4722803383716654219293),(1909,108816532138533191453835302),(1910,1085489020795486384),(1911,132506722099345),(1912,6288294709540321106910483858055195),(1914,38689574254271261716135983),(1915,7504798597241389314228625806295080),(1916,1823983689688825871),(1917,1139544311153205436),(1918,1139543212648169648),(1919,7896026205551489368087),(1920,1085495068646301872),(1921,1292559484488859662),(1922,8670987648569691422859),(1924,38689869460746878073782314),(1925,123323641973908741550309414),(1926,10551947481162623344671),(1927,15385071005063971299375),(1928,1085495617529675945),(1929,9298140897930449190966),(1930,623994626214584604382704558251),(1931,106393072833234457305268316),(1932,1094478076094881946),(1934,932341891634348167),(1935,96768164479022),(1937,932341341543014539),(1938,932341341542989959),(1939,1288108114348269599),(1940,5756032695184325312527),(1941,138548934877277),(1943,104576695600647841765384221),(1945,287236849089221406437960556558),(1946,1080987064529297504),(1950,79167991570447),(1951,139104396091498),(1952,139104126632042),(1953,4908922536848503224489126426689708),(1955,9298140877039728304144),(1956,1360178899841269774),(1958,287236849089221411937397956634),(1959,4178636939805184104236678524428310),(1960,32038674240282247750041606),(1961,8043744286519219970071),(1962,1360181098864492558),(1963,1932094270001618958),(1964,981871590655615111),(1965,134702188298408),(1966,6863008500583537827867),(1968,12175328513094859710491),(1969,9298240005716868702286),(1970,9298244509318241558704),(1971,93698687838172068329078806),(1973,128105185681579),(1974,108203104088588605979025455),(1975,132503232192684),(1977,139104463233197),(1978,126454105686044),(1979,34156102417216046910119953),(1980,16980091048),(1981,1139544862251368629),(1982,8782877617357913236536398184661006),(1984,138554572284001),(1985,1080963428250927248),(1986,7600896314764337471503),(1987,10551893426970099425297),(1988,6862891436128740794384),(1990,1058466322579603590),(1991,8264830448544579313679),(1992,1135039612953878697),(1993,1139540462862172328),(1994,1139543212648358057),(1995,8855504605810728960144),(1996,119859249930267),(1997,119857304256528),(1998,8043618171433854951451),(2001,9298086840441269624910),(2002,9298239962829606887517),(2003,1035937327380496551),(2004,9298122867041077305433),(2005,72846488427326089177825432),(2006,8486186877131357364311),(2007,8043708236831480209423),(2008,264947581558443103175456276494),(2009,927828395193393167),(2010,71032730817082911062605962),(2012,126454374121488),(2014,76473450479738993033724076),(2015,76473487400253688972263598),(2016,76473487400253686019449006),(2017,8671005666816961405067),(2018,581901340037671297676882690222),(2019,1286168),(2020,8855328947281171587153),(2021,139104395649197),(2022,7895909108658951888924),(2023,113259361722383),(2024,86446239585475346231975958),(2025,84115793895439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d209bc42d1551 0x3bfa07aca450d8a 0x32fc1d9414388ba 0x18440f680bb1442) (w 0x7062c6858b16b6 0x2a8a1d9cdc301e9 0x1c8c0e08a690772 0xf1c07a80a90b16)) (q (w 0x2a407a85870b12 0x25c430886c903d6 0x11ec012858b15fe 0xecc1ed85570a42) (w 0x16241e38c550866 0x290c05480f50b0e 0xe4c1c289008383 0x175431c86fb0716))) (q (q (w 0x22ac4a38955129e 0x94669895912ba 0x155c2ad84330a42 0xf6c23a847b0826) (w 0x1b240e08bcf078e 0x15a452183b31686 0x16342c385890b16 0x173436280f50152)) (q (w 0x3d652280f50152 0x29020e0ce430c69 0x2a605481dd01ea 0x3d61e284db168d) (w 0x7e21d9c5191241 0xe1473b845d8746 0x127e4db891f0c22 0xfa256c18f17e1)))) (q (q (q (w 0x8fe33e8411047e 0x263228accd303a5 0x41e0aa8157020e 0x239c44b8a6711b5) (w 0x146631c862082ab 0x3d237dc2671941 0x2d40e940f593be 0x2bf2403c13f0e47)) (q (w 0x2e824c6c2691cc2 0x116431649a58c86 0x290672a892a947b 0x2552521cddb0cf5) (w 0x2344344a458dfe 0x1fac0548b711302 0x5dc2a847eb8152 0x2d543eb8a678152))) (q (q (w 0x2a4102876a97b3 0x20f622b883c8ed7 0x23021a4c0f70691 0x2a45064bf19ace) (w 0x137626e8938941b 0x24b25eacbd5117d 0x2cb262ac9070912 0x10745a84b2d8152)) (q (w 0x370e2b48b2c9acf 0x2f524c1c0a91305 0xada5eac0a914ce 0x27ac0e24de385b2) (w 0xb6425b4de78152 0x37e63218bdc9be3 0x2302628c3c118a1 0xde26fdc8b50912))))) (q (q (q (q (w 0x27341bc4e0184a6 0x385e1b68aa09c1b 0x317270cc2dd0cfd 0x2f560548bd502ee) (w 0x3862246c48d10e9 0x2a42e14c5d8c9e 0x2916522895c8b87 0x23144768163184d)) (q (w 0x386605488911156 0x22644598ea50af5 0x22d22bdc8f51206 0x2182481c89b17a2) (w 0x4ba713c86d040a 0x4be1c383850606 0x60e0c1817f0011 0x2ac2718c0a91f61))) (q (q (w 0xb4c7584e3d9356 0x137626e893e9c9f 0x355272ac1df06d5 0x8144744e6f82f6) (w 0x3cd449f4e919286 0x2a44274ea59f02 0x2a44f58ea2909f 0x2a442449eb8232)) (q (w 0x222c10289ea9093 0x35224a0c8bf1282 0x35261ce8d5b18fe 0x21161ce88451605) (w 0x22fa599c0a91665 0x35d454e4d899b12 0x2a40e24ebd8c86 0x72605481c8838b)))) (q (q (q (w 0x171a286c0a90a19 0x2a40e345c78152 0x70e05481c2838f 0x154a4d1c0a91345) (w 0x2a42a845538152 0x153e054854e8aa3 0x17022e2c0a90b89 0x2a428845c18152)) (q (w 0x144e05485128a23 0x1552287c0a90a1d 0x2a423345558152 0x11a6054846888cf) (w 0x2602235c0a908d5 0x2a44dc49818152 0x27ce05489f29373 0x2e025afc0a916bd))) (q (q (w 0x2a437e4b818152 0x2dce0548b728dfb 0x21424bdc0a912f5 0x2a45bf48518152) (w 0x2dae0548b6a96ff 0x1f925f1c0a917c5 0x2a423247e58152 0x311e0548c4688cb)) (q (w 0x3132406c0a91019 0x2a44c24c4d8152 0x32160548c84930b 0x30724c7c0a9131d) (w 0x2a46134c1d8152 0x3a4e0548e92984f 0x1e22740c0a91d01 0x2a44e447898152)))))) (q (q (q (q (q (w 0x3a7e0548e9e9393 0x207a765c0a91de9 0x2a41c8481f8152 0x72e05481ca8723) (w 0x3c2276cc0a91dd1 0x2a46754edf8152 0x27e605489f899d7 0x2e2a36fc0a90dbd)) (q (w 0x2a45b64b8b8152 0x3ba60548f1696db 0x3df20a8c0a902a1 0x2a42a54ef38152) (w 0x31c60548c708a97 0x3aca770c0a91dc1 0x2a44d84eb38152 0x16a605485a89363))) (q (q (w 0x325239ec0a90e79 0x2a42d94c958152 0x3bd60548fd08b67 0x2fda198c0a90661) (w 0x2a40bc4bf78152 0x3bfe0548f4e82f3 0x34a5bac0a916e9 0x2a45f440d38152)) (q (w 0x27c605489f097d3 0x3a8a5b8c0a916e1 0x2a43f34ea38152 0x1f9e7ab897a8153) (w 0x2eda783c7db12f5 0x12ac33d8b8f08a6 0x27c608d89f09e13 0x23c78bc2b511b1)))) (q (q (q (w 0x1f3c2884f1b80fe 0x9dc0a188b09e43 0x2da65b4850e8287 0x3cb6323874f0cf5) (w 0x144a798c16d1391 0xf3c2894f3593de 0xa400e84109e6f 0x21ec2dc887c9e73)) (q (w 0x1f42441c88310f7 0x22c4289820518f2 0x23e263cc8bd10e6 0x226279dc8a30726) (w 0x23d447888fb0b42 0x39ec4e084668b43 0x3d160e4873d0e92 0x3d2e15a80270449))) (q (q (w 0x228a7a7c0bd056d 0x222447c88bd168a 0x1d1451585509eaf 0xacc4c382b49ebf) (w 0x241c2658902930f 0x330a481c905122a 0x22dc4798839139a 0x24164928917113a)) (q (w 0x15ee47a84cb0af5 0x24560e28b551d15 0x39ec20e894111cd 0x219a48bc73d1e8a) (w 0x22c45c49259d6a 0x2340e4494190d2 0x1b543698e489d17 0x1b5625481c88da7))))) (q (q (q (q (w 0x392629785310f45 0x19aa75ac09f08f5 0x1f8c40e85c5089a 0x28cc234444d891e) (w 0x3da607981ba9e8b 0x1c527b8c161038d 0x3c0c0e44f7d8226 0x171a7bfc08b1e07)) (q (w 0x1e627c0c7430fc6 0x17127c5c4ef01d2 0x56c0e147b38f66 0x3e8625486fc9f3f) (w 0x2e5c1514fb18386 0x6346454fb788ce 0x3eee5008b729917 0x1f426fbc0071bed))) (q (q (w 0x94c5bf46d58daa 0x30262278c089fa3 0x38124b4c2c512d1 0x1fc42334e059e4a) (w 0x32be657847c8fe3 0x1b623c807d00d9 0x2e4a03ec2691941 0x35140fc4fd58a86)) (q (w 0x153a7ebc2671662 0x1e627ecc7c91456 0x33c27edc52d07aa 0x2cca7eec62f0c8e) (w 0x3cd40e14fdf8996 0x305c3078c629fc3 0x305e1e083c50962 0x15527f1cf111841)))) (q (q (q (w 0xcac37a4fe58996 0x3f9e2ea894e8657 0x144a7f4c4510871 0x32e42084d879b0e) (w 0x71a208c2250042 0x3a2a65cc7bd0952 0x1ea7a2c08d1e8a 0x17e23c80d900be)) (q (w 0x251a6b4ca2b1ad1 0x2f5e4a7895917ae 0x9d400180b11be9 0x343458c4df584e2) (w 0x3fae69a8a6e9a1b 0x3f927a5cf4b0565 0x15d47ed4fe58826 0x31a4289816702d6))) (q (q (w 0x28ac4f685550a9e 0x59e26587450e8e 0x5ae0c08f690ac1 0x20c04381150e0d) (w 0x30fc1518c691062 0x202c27b876f13da 0x1a2c311880d1022 0x5b465840838996)) (q (w 0x100c58c40878996 0x9cc0358cf4822b 0x81417a88288303 0x20a64e182a6901b) (w 0x270e3538ae51ac5 0x302a61fc58b181d 0xbd45b44cb18b36 0x286e67b8a1a99eb))))))) (q (q (q (q (q (q (w 0x3d126b1c2f50689 0x15a46c54f698236 0x19343218b469fb7 0x234e1e488d29fdb) (w 0x174437488cb13a9 0x27542e68bc09fdf 0x28cc5d54ff18b16 0x32e42334a3388ce)) (q (w 0x6060c082709973 0x74a7b4c3cf1ed1 0x35e446c4ff381f6 0x3fd61aa836d0ef2) (w 0x236a7fbc08b038d 0x3aae75588f913f2 0x15427fccf591aad 0x16c447a4ffb8996))) (q (q (w 0x27f43ea45b191fe 0x4a44c047d5878e 0x3ffe0ad8b6a9ffb 0x245677a891511e9) (w 0x10f277ac6431ae9 0x400600487090faa 0x2e86316844f1741 0x2f2801c5690b89)) (q (w 0x1a47f45005804e 0x184e1208612a00f 0x1d8e213876304b5 0x2daa804c7cf0a25) (w 0x3eec370500b8252 0x25ec38f81c68dc3 0x2dca806c0991f77 0x7b44314ce999d2)))) (q (q (q (w 0x40460b18c26a01f 0x2142809c4af0cf5 0x183c33e4a899512 0x405e1cd8386a02b) (w 0x97c1cc82cb1a55 0x406e01483eaa033 0x1b8280ecb2510a1 0xc3a370c6390dfe)) (q (w 0x126c2e246ff81fe 0x34f669e8feaa03f 0x3c92810c5710aa5 0x28bc3355023843a) (w 0x3192517c49b203e 0x97c812cd5b0652 0x19f42388602a04f 0x2d743795029856e))) (q (q (w 0x9a4553502b8742 0x40be6c78d2ea05b 0x27542cc860d1a95 0x180c1ff901aa063) (w 0x183c1099015056e 0x19e475c8a76a037 0x180c156847a9d73 0x40d635c8b26a067)) (q (w 0x377e32b8b4b1bbd 0x34d45528643107d 0x1b0c526483f9b1e 0x2a2620e8a88a06f) (w 0x71c0e481251c95 0x40e616b88d89c97 0x40ee0f581dd0285 0x3ae281ec41308cd))))) (q (q (q (q (w 0x62405e4eb99e2a 0x37de15a8df71786 0x127a78ac3671441 0x7744b585e11eb2) (w 0x4561e08114893f 0x225a1d9c6c90765 0x79c45888611f0e 0x2eda7c3c1dd03da)) (q (w 0x1e625dbcb8f08a2 0x2e6c07284ed00a6 0x3c3ed86df190a 0x2dac4bd871f038e) (w 0x283459683f902c2 0x40fe21f84248dbf 0x177c54e8625171d 0x14a43d146259686))) (q (q (w 0x2345194a9d8a4a 0x33de0ec8cf69467 0x71a820c62914c1 0x410e1dd838b083e) (w 0x180a7ddc07f1f75 0x2e0a822c6c30bc6 0x28325c1c0050006 0x4082823c7010b02)) (q (w 0x347c4ea502182da 0x3c844bd4d1f8b9a 0xaca825c3cf2093 0x138c53d504d9a52) (w 0x3c1e7838d8aa09f 0x287a828c4b513bd 0x125c3ba4a1f8c86 0x108c26144978922)))) (q (q (q (w 0x6e01a801a8987 0xe12829c38b0395 0xe7450385610f3a 0x36042b0479d8b16) (w 0x18cc6204d818abe 0x13bc0d746338c96 0x175460e41098212 0x310614681f8983b)) (q (w 0x3f6282acd1d18c9 0x188a7ecc4950996 0x2e6c44c501da03a 0x23f282bc895113e) (w 0x2fea82cc92d02ee 0x22ea5fdcc8b04da 0x1b042b04c8b8f42 0x1a5634b8695070a))) (q (q (w 0x1b0614886ef1695 0x294c32782dd1499 0x416e36181f3146e 0x41760f9864f1499) (w 0x180a82fc2f516fd 0x72473143e387c6 0x41863b784a90546 0x3a7c4e6c9cd0f55)) (q (w 0xb4c65e506385ea 0x14444f48e74a0cb 0x2c9c3138b0293d3 0x1b0c34986a10bbe) (w 0x144c27684d4a0cf 0x3e844d350698a22 0x27f46218b08934f 0x3c12621c4a715f6)))))) (q (q (q (q (q (w 0x211c53d4f058862 0x26da835c0070326 0x3a4a836cefd0482 0x22c4d8506f8496) (w 0xad411a8994a0e3 0x5ec1c3507384d2 0x1946045075874a 0x41de04589b89813)) (q (w 0x41e60948f3516f5 0x24d2776c9631dd9 0x14ac42d4a47948e 0x2cb46e4850ea0f7) (w 0x3cca6e4c84f13da 0x11546df4f338116 0x11ec2e78a5888ab 0x36fe6eb893894b3))) (q (q (w 0x1af635e8dff1271 0x375e45e8f7f10d9 0x231483ec1d51155 0x42060f48888a0ff) (w 0x36fe6df84891b45 0x3892841c11b0391 0x236448089311542 0x374c15d82e5118a)) (q (w 0x8dc55281f89c4b 0x180c3139044a10b 0x3164109860f197a 0x1ca43b882c6997b) (w 0x2df42fe8624858f 0xf1460a842d0942 0xbc657442d8782 0x1ca60018be68c4b)))) (q (q (q (w 0x86e033821b17cd 0x11f43cf8dc5175d 0x241c2802d1c12 0xadc7bd82670652) (w 0xe744b789950572 0x24423b8c2b71406 0x2c0c4ee8b1b036e 0x1e7c6ba4be7873a)) (q (w 0x421e4b284791c13 0x37145d7845318d5 0x280c1948385210e 0x40641348d5b056e) (w 0x113c23d5089873a 0x27345af444f88fa 0x422e0458980939b 0x21e444e808b2105))) (q (q (w 0x294a44ec89510ba 0x4236069908383da 0x423e46c8aa112d1 0x3ed461c8fe51261) (w 0x414a61cd08f1f86 0xacc1dd807f0496 0x30e410782cf149e 0x1d143a48a2b13b2)) (q (w 0x25fc4ac811b162a 0x1b3436386cb15ca 0x77445588c502c2 0x21d40f5889103ce) (w 0x30e652983611202 0x25527f2c1dd1189 0x423406989131872 0x231408d8bd89873))))) (q (q (q (q (w 0x162c49884cb03ba 0x294c0f588910ad2 0x27648475053948a 0xd3461882b30e92) (w 0xa2c0ee83bb118a 0x14f482986f71976 0x22444ac897f1202 0x1b1c0f388ab03d6)) (q (w 0x2f5a829ca53148a 0x104c200893115fe 0x148c61a854318d2 0x1ae431b819d0ba2) (w 0x291452986f50dee 0x132c5ec4bd792b2 0x2f5c2b4858b1262 0x1d143a388d713da))) (q (q (w 0x774462811b1862 0x7ac448905303f2 0x21d44bf89591156 0x1b2c36689011ef2) (w 0x294c52286c703ce 0x4234069891312aa 0x3dc444e4bd79872 0x88c7d38b94913b)) (q (w 0x2214043888e8447 0x24144bb887f10f2 0x216c73f89f0810f 0x21c045892510c6) (w 0x415c1c98932810f 0x272c51583750aa6 0x3cf443fce810e8a 0x24043d68e7f0ad2)))) (q (q (q (w 0xd4c17480870a46 0x10c40f581e70772 0x206c4628eef0cfa 0xb41ef81dd0c2a) (w 0x11e4209847b0792 0x1692043ca370956 0xf0c68081e70862 0x344c1f787ad0782)) (q (w 0x12ac23d8479010e 0x35943d64087946e 0xa60148d1307de 0x23fa2d2ce7f10fd) (w 0x24142d2857b8af6 0x19f41dc835305d2 0x21fe2b48d650c2a 0x224c4998e4512b5))) (q (q (w 0x272c4f683750dae 0x3a042d287450e8e 0x15ee482857b1cfe 0xd741dc8c6f03f1) (w 0x148c2bd82e906a6 0x104c012887f0f5a 0xa423a892112d6 0x1fc255822311b2)) (q (w 0x23140f381eb03da 0x3a3a014ca3703ba 0xc1a2bdc1c9113a 0x15ec3a289cb1f8a) (w 0x79c0ee88c50052 0x1fc46c81ed03d6 0x12ac1118087146e 0x1b2c57280d3146e)))))))) (q (q (q (q (q (q (q (w 0x2f5c46c86cd0d8e 0x21e51b80d28053 0x2f5c014822103ce 0x88e71281f88053) (w 0x15840ad8f3d1361 0x274c03c816b1532 0x30dc37a86f70ce6 0xeec15d82230b2e)) (q (w 0x3dcc48f8de51542 0x75446286cd15ca 0x2bdc36388d903c6 0x2b945534079875e) (w 0x41c20b5c24b1542 0x1b1c7e0422382c2 0x421c6988bb28b4b 0x251c2ea86230826))) (q (q (w 0x2ada36bc3bb0d96 0x5a40658035006e 0xde41c781a502ca 0x1cc436b82e90fa6) (w 0x1d9c3b689cb11ae 0x764448894f0546 0xb9443a8223118a 0x32e7bc83bb0576)) (q (w 0x2c3c00487191c21 0x20c4988acf1152 0x367c311880b14e2 0x1b344bf84130baa) (w 0x1b443659087128e 0x21d415d894f0d8e 0x1fc0ec889105ca 0x21d411188c50196)))) (q (q (q (w 0xeec18a82bb05ca 0x1b1c4ac8f7903f2 0xaf41778bee8107 0x1fec15083731dd6) (w 0x2044405876f0e42 0x8ec33c86371b2a 0x1754113865b03f6 0x1400f8e028197)) (q (w 0x19f412484a70082 0x205a00fc2e103ea 0x1f543c789310fb6 0x240417483110fa6) (w 0x24c42b88f30834b 0x40043848dd10826 0x6941a981d1027a 0x32c00f861112be))) (q (q (w 0x25640ed81d910ea 0x7d4365894f1202 0x1b3457b838b05c2 0x224200fc6c712fe) (w 0x5845a290431fa6 0xe2c4bf801f118a 0x1b2c57b82e1128e 0x2404455816b0106)) (q (w 0x379403c85a511b2 0x410c7c78886803f 0x380a041c161168a 0x7d40028215027a) (w 0x4e456780088197 0x56c0b681d3124e 0x188c408872106ee 0x4e636687090826))))) (q (q (q (q (w 0x248432686110fa9 0x11bc239867b0cfa 0x6963a08ca482d7 0xba44ec8f4906a5) (w 0x132c1bb8a730f1a 0x5ac0d2892702da 0x4e44ed807f03a2 0x20c46281d90196)) (q (w 0xe2c52386cd1232 0x23dc57b82e10d96 0x24dc5eb86c71276 0x74417f89da8107) (w 0x74c36687288197 0x188c31f8e128273 0x1b46cf84130866 0x4e408881cd0282))) (q (q (w 0x2aec0658b6f0012 0x4f4454819e80db 0xea436380b51bfa 0x24ec523806c8197) (w 0x76406586cb126e 0xb944358223118a 0x20c0fc8dd30576 0x9c400f88f71142)) (q (w 0x1e436388d91bca 0x2f5c01485a51542 0x2f5c01486c71ee6 0x19ec32781f8803f) (w 0xee41b0835d0956 0x1b3428186f480db 0x23544b54079876e 0x3c24654823b1b8e)))) (q (q (q (w 0x1b2c55483c70c2a 0x1e4780867b0c9a 0x7ac0f389d50f5a 0x7b42d2806d0956) (w 0x2a646c0407983ba 0xedc4b586f5000a 0x101c52b85390802 0x7740f684ab0b96)) (q (w 0x219c74c891c8107 0x3a0442640cb916e 0x154209cc76f0952 0x132c09c8e890fba) (w 0x253446c89010196 0x32e46c807f1262 0x1f7445f8b9b1255 0x3aca09cc13919b6))) (q (q (w 0x1f7425487211c02 0x4e44a08e890aa6 0x3a3c2d888f28273 0x32c23c84130272) (w 0x23640a2835305d2 0x2ec6da40cb8956 0x2aec15d80cb000e 0xf7c1ed867d0c6e)) (q (w 0xf242018bdb07ba 0x1eb43e085691632 0x77403c83c10106 0x79c0f5806d03da) (w 0x1b1c2d2801f0956 0x30ba00fcbd70052 0x7c48940298d8e 0x7e41a68a3e803f)))))) (q (q (q (q (q (w 0x28da036c35d06c2 0x34c0fc806d1f96 0x3752036c35d06c2 0x1b404380799b4a) (w 0x190c710408385ae 0x1b1c2f080d3146e 0x7d40f98a4f115e 0x20e16b86cb0106)) (q (w 0x7d41108643115d 0x295c2018de88197 0x12ac78086150786 0xa4406580791546) (w 0x20c25581e70cf6 0x244c0368a210d96 0x7e5eb801f05ae 0xd4a036ca5301a5))) (q (q (w 0x2c0c71f82ab0ee2 0x35ec1678e3b03f2 0x37940698a452032 0x1e600f89132032) (w 0x248a041c39d01ad 0x21d445589591e66 0xd8404181f881af 0x34c522908305fa)) (q (w 0x281c2e689a08107 0xba418280d70d52 0x1b347e188c511b2 0x12f40e086291262) (w 0x397c0f381dd0bc2 0x1b2c6bd86c71a5e 0x420c17e89130106 0x34c522839d00f2)))) (q (q (q (w 0xe1206bc01f00da 0x3e5c11a80d714aa 0x178436684bd1f86 0x7743638e5f1a5e) (w 0x1b2c0418d7b03ce 0x2914841839d05fa 0x1b400f80d31226 0x156c2d1407980f2)) (q (w 0x190c31681b70a0a 0x2b547168c151b0a 0x7e4033835d1442 0x178471d8b03070a) (w 0xe743658f7315ee 0x1e400f8913010e 0x36bc6cb8d1a8107 0x92c4d8819900fe))) (q (q (w 0xaec0ad80671c52 0x2bdc1dd83850706 0x104c0b340d791b2 0x2e3c0e484eb1262) (w 0x184404583c71ce2 0x224445589470236 0x12ac60a8f0110ea 0x1b3436589131246)) (q (w 0x7b41db8cbf00f2 0x231400f81e703d6 0x38ec06b413983ba 0x23144ac813915ee) (w 0x20c0ee81e703da 0x178446c801f19de 0x3c2209cc0790d96 0x3eac36686111bbe))))) (q (q (q (q (w 0x79c0f589131e02 0xb84365808303ba 0x275c09ec1f900f2 0x7c67781391836) (w 0x20ac09e413980f2 0x28846bd8397197e 0x7c677813905ae 0x35340fc413980f2)) (q (w 0x4e4489836106ba 0x1b1c03c801f0106 0x1e62c98c36803f 0x34e2041c37d1cd9) (w 0x3c446a5413983ee 0x5062c98c0a827b 0x51663581390ca9 0x19f20b3c96f03a5))) (q (q (w 0x3ad44b5416b95f6 0x6963808bf6833f 0x4520e8c703203d 0x1c0c22641158812) (w 0x886003904e842b 0x20fa138cb67085d 0x18410d42ef83ee 0x32e0f980ca8437)) (q (w 0x67a0a2c1450ca5 0x1c045ba419f8006 0xbfe0c68fd685fb 0x2fea188c2d32035) (w 0xe8c69e4407800e 0x11361349026885f 0x86a29cc1bd122d 0x1c0c5f4421b8006)))) (q (q (q (w 0xbfe05682fe8b27 0x3f722d8c1bd17a9 0x7dc217463f84d2 0x194e34a86a6885f) (w 0x1a561e7808d20f1 0x350a36bc0b71d61 0x114c21e41338266 0x2cc10882b08e03)) (q (w 0x281c83385588563 0x3cda2acc39d070a 0x29a450447198252 0x259463084788ee3) (w 0x205e0f688ba8f83 0xa9a415c0991a32 0x41fa41fc6211332 0x12a45158f0d2042))) (q (q (w 0x38c2426c7bd0f6a 0x76c0f188c51d12 0x16cc23388750b7e 0x76c46245bf883a) (w 0x21342df80991f9e 0x3342426c41d08be 0x41b46fc862d01aa 0x35ec1d782750196)) (q (w 0x2bdc5278351138e 0x2b946e981f906c2 0x7c22f82d71996 0x1ed2065c0870d96) (w 0x298465586371e1e 0x25640a0897f0baa 0x1b2c4a3845f0d8e 0x16944a7884d1262))))))) (q (q (q (q (q (q (w 0x24f448080cb11b2 0x21d400f80d3010e 0x1eec655897e86a3 0xd4415d82a30eda) (w 0x7c22f8fcf10ea 0x385c46c8947127a 0x21c06585a51202 0x1dcc16443518d96)) (q (w 0xc641c781ff0e6a 0x27641bb8379054e 0x26c43a287491396 0x22ac0b080991ee2) (w 0x31c0ed81e3118a 0x24042d28e1706a2 0x1b2c4a3865b003e 0x7fe06588d9010e))) (q (q (w 0x3142014c39d0051 0x3af431681b70ab6 0x39dc2f083330c86 0x7e471d86c71836) (w 0x7fc1ce8af70052 0x1b404386cb0196 0x3dc40b0841e8053 0x774462882b00db)) (q (w 0xa2c52640878b7a 0x184433f40cb8696 0x7fe65f86c105c2 0x7e467782dd0195) (w 0x414460d81ff15ee 0x16242c383c7180e 0xa4069858b148a 0x2a841c980868197)))) (q (q (q (w 0x257445580cb1202 0x162c2c6801f11b2 0xd3451040878052 0x2a8c14586c10566) (w 0x277c09e8c0717ba 0x21c16b85890b0e 0xa4069858b148a 0x7e41ae80d6810f)) (q (w 0x240457b82691c76 0x18d472687ab0716 0x104c21486891e5a 0x1ebc289846b173a) (w 0x27b43fd89c11006 0x1e6c3ae873f1396 0x149c3a287470e92 0x3da44bb81c90906))) (q (q (w 0x231443a808d0236 0x7ac0ee81ed1122 0x277c37683cf07e2 0x2574455894712fe) (w 0x1b1c4ac86cb0bc2 0x291432d80870c32 0x15a42c3858b0b1a 0xa40698549003e)) (q (w 0x3da45ac8976810f 0x251c4bf808d079e 0x2244043801f0d96 0x21d40ee88c503d6) (w 0x2552043c02903da 0x58448040cb891a 0x3f9401440d79156 0xb2666d88b283ff))))) (q (q (q (q (w 0xd2e2ba85730f35 0x1d144ac8a2b1e5d 0x22ac4918cc30d8e 0x1b34043893103ce) (w 0xa40f68875011a 0x25621a6c1ff003e 0xd344ae43518d8e 0x32c457289a4869b)) (q (w 0x26b42098e6486bb 0x7c4aa8f77129e 0xddc12581ed10ea 0xe2c1a6839d1202) (w 0x58c66187451396 0x7fc01481e71156 0x1c3a1b0c0871262 0x10540f8811305e2))) (q (q (w 0x13e42b981ab0696 0xe401b8071176a 0xaec06880cf001a 0x256429e8de50776) (w 0x28d44a783610d8e 0x25540658f77135a 0x7ac448834d003e 0x28ac0b181ed10ea)) (q (w 0x330c3a4872f0e8a 0x24c401481e71156 0xd72006c1ff010e 0xa41a6801f08be) (w 0x121c1a54037810e 0x58c20e8e311466 0x253c363803680e3 0x3432d870500e2)))) (q (q (q (w 0x7c45588751262 0x7b40f380870b7a 0xd3436881ff0052 0xea4639400d81a6) (w 0x340468874806f 0xa400f81ed03fe 0x7e3f88552801b 0x3f32014c6390fc9)) (q (w 0x1c64c28fa9208e 0x21e1e787b70b6d 0x34e4c28c451659 0x41ca0d5c5a11165) (w 0x2c6c0fc41ff951e 0x7fe0ff8d5e8697 0xd362a887d7038d 0x19da1aece610569))) (q (q (w 0x19145d0867b1ed6 0x46447043619a2e 0x7a40214415910a 0x464751442982b2) (w 0x241c0bb88f0891b 0x107c7404573916a 0x9847a5441f9cfe 0x3a047ce81c68aeb)) (q (w 0x169608c873c8b1b 0x2f2344c1191bcd 0x24ca382c005000e 0x4645b5470f9b42) (w 0x2a223b9c8e3110e 0x249c484893709ba 0xc5c17d47ab9d4a 0xeea3dac3450686)))))) (q (q (q (q (q (w 0x1b7a3dbc6f711a2 0xd844d246df8ae2 0x24c420e8f408faf 0x1fc632d89131972) (w 0x193425983ff0975 0x2552401c6790cfa 0x26f4720484d8b26 0x2d246ff487f83e6)) (q (w 0x31dc233488f88ce 0x22be7c081c6913b 0x1bd245bcea11175 0x2572468c95d1ef2) (w 0xf3c28648d58d6a 0x23ce70282b88a1b 0x159a47fc3e7195d 0x3c82482c56319f2))) (q (q (w 0xf247ec49178792 0x247623c847b0826 0x26540c4802f0011 0x14044b18c7a923f) (w 0x239408f8888924b 0x72249dc50d0a1e 0x121475d4941812e 0x36424a6c5c30b8e)) (q (w 0x3dc189469d8d3a 0x256e2658ac681ef 0x225c4308f7711cd 0xc657495f91d2) (w 0x26860f6886c92c7 0x26b636286bf0de5 0x1664146828f03ee 0x107423349c79976)))) (q (q (q (w 0x275e0328fe893a7 0x23d40b18e891131 0x32c00f49db9cfe 0x3d7c0e2401f883a) (w 0x282632788ca93e3 0x1c7c46e8bab10c1 0x28ce5b5897b0252 0x50a51ac2531715)) (q (w 0x32c2db4a3f83d6 0x293e4a38875011a 0x2c7a52ac2e12029 0x1d144e58e75174a) (w 0x3392539c747138a 0x2af44e58b1f160e 0x190c5d18fe29577 0x2b567ae88e0959f))) (q (q (w 0x2b960028f5917f9 0x17b257bc2370775 0xcbc195440b8816 0x244c426893c8657) (w 0xf5410485f2909b 0x31a45168c84960f 0x15c45e44a2d8996 0x2d1659689851bb2)) (q (w 0x18725acca110ba1 0x17ba5b3c43f0892 0x19b2119c2330452 0xfee1fd83fd0e9a) (w 0xd821fec59f1df5 0x175447c436197d6 0x3564473459f91f6 0x328401789628e9b))))) (q (q (q (q (w 0x265a4b1c0b90572 0x2d0c31a4b6f84a6 0x2e563dd846a96eb 0x26925cdc9ab190d) (w 0x1e625cec64317a6 0x131c70a805507a6 0x11ac5b383f309a2 0x274c41d85d51b16)) (q (w 0x214459289c1083a 0x3c621e9c97b0fb6 0xe5c65944d1872e 0x18b425286348f33) (w 0x26de77a89b6894b 0x1ac25b3c48b1309 0x16444c84837906e 0xf0c6e684db1b8e))) (q (q (w 0x259e30289668b23 0x24e449b8a47199d 0x21c404588c09323 0x25ec4c28ea690e3) (w 0x216c2a5886a9743 0x152e433886910be 0x24c44488e451189 0x18b2433c92312b2)) (q (w 0x2b8a149cc830526 0xb2445f4ae3804a 0x2e8e0018d8c8593 0x1bee00180b10df5) (w 0x115e22b845b0cfd 0x18ba22dc7db0aa5 0x3be43f94ba59a16 0x1fce12989a9132e)))) (q (q (q (w 0x1d4c77c876b0bb1 0xafc161872503e2 0x17661298ead0fe6 0x3f61ce80fd1089) (w 0x2d523a9c4cb19e9 0x3eb449a47f38232 0x26a61e78922908b 0x2e0e09f8b8303a5)) (q (w 0x280c1ae87990bc1 0xd761348afd05ae 0x2422044c0350111 0x1a225d9c9371e0e) (w 0x52c4914bb582ee 0x104c53d8a930982 0x22442df85b31262 0x1bf40ee81d9127a))) (q (q (w 0x1dfc3c089c10f9e 0x56c4a789010efa 0x16fe056891311da 0x22441ab83590239) (w 0x16fc19f834503b2 0xdc44a7825104ae 0x28144898f1b11da 0x2406d81fb1202)) (q (w 0xacc15a8027015a 0x4760068aa10496 0x257452d85690f6d 0x126c0148851141a) (w 0xee41db895514a6 0x24f4455811d05ae 0x253c48081dd03aa 0x76c43a40299542))))))))) (q (q (q (q (q (q (q (q (w 0xa64628029023b 0x9a45d28e611c8d 0x2a4e08c8f7e8b7f 0x41da5e4c2c51efd) (w 0x1c2c3934bd38232 0x25b43c38cd48e4f 0x12ac5c388cf1b2e 0x3c147da47878862)) (q (w 0x26045928c5297ab 0xe8c7174bd790a2 0x2dac072855497d3 0x2fde4bd87db02e2) (w 0x104c2b487b308cd 0x157a3d9c5670ac2 0x1d0c20987e32006 0x1ecc0ad81c71972))) (q (q (w 0x2fee2098b608f67 0x9a46b08be714dd 0xb5c15b4c07801a 0x84c16990289837) (w 0x944ca4c2f8c1e 0x17fc6bb4c318056 0x13403987628bff 0x6cc1bb855304fa)) (q (w 0x6ce39f89cb1456 0x2c223b1c489208d 0x37e477a4c358e82 0x30e635c86f4986f) (w 0x2f74622cd750cf5 0x7cc11d8ca698a7 0x11f40358cae98c3 0x31ce7be8e4898d7)))) (q (q (q (w 0x31de15b85fb08f5 0x19f261bcc371df9 0x17fc1594c7b98ee 0x301a130c261059a) (w 0x321a2ffc1dd073a 0x19c44c34c8385d2 0x21661e088589957 0x1a4248bc91712f5)) (q (w 0x1c1c3ae82f10992 0x190440c8813102a 0x4c14182310cbe 0xa9c67583f700a6) (w 0x1ff437e876f1b96 0x110c5b98abd10a2 0x1aea029c5d5203a 0x12ac3d68fef0a0a))) (q (q (w 0xbc636289588507 0xb5c7b28dcf14ed 0x104c5ba44c9801a 0x17546b346418496) (w 0x2ffc57c85428d77 0x18dc59448138c86 0x33b45e28372902b 0x206617a87810e42)) (q (w 0x1bca57cc6c312b1 0x1f641c58b25102a 0x94c20e8d8b1392 0x15ac2b687748fb3) (w 0xe4612983908adb 0xbd417582f30bb1 0x21441c8876f164a 0x2ec467445d98dfa))))) (q (q (q (q (w 0x28ba40ac2f520be 0x260c4e4c81d0fc6 0x30bc3648310945f 0x178c217836b18ca) (w 0x2cc4d58a0a8623 0x1fc44394bb1839e 0x200c0c38cbd0e36 0x35457d81ef1b3e)) (q (w 0x19e433e8d4b08fe 0xcbc359836b048a 0x1b1449181430ab2 0x56c03f83bb001a) (w 0x1c6e1ce8d2b06fe 0x21d44aa849b0b8d 0x1f8c5298d9f127a 0xf047ea45c78e86))) (q (q (w 0x106c26147438caa 0x24c44a385530412 0xfc428988ed1bce 0x15a468f89d50792) (w 0x253c3a18baf1c56 0x185c1aa85c70d86 0xdac12186b31a56 0x391c38d8d5b065e)) (q (w 0x28ac1dd90191246 0x70c3a389ed0e8a 0x50c03f815b073a 0x294c7d841c3801a) (w 0x56c03f81c303da 0x231400681430e36 0x31c447641c38d8a 0x248c174887b0987)))) (q (q (q (w 0xe741dd83550d8a 0x70c50588c5001a 0x1ad42ac41c380fe 0x421411b837f03f2) (w 0xadc5d881c28b8f 0x406469582670b8e 0x23720e1c39d0776 0x244a2e3c861011a)) (q (w 0x70a30bc875011a 0xe741dd9019137a 0x1e6435a8d5c8e37 0xb5c16782cb03f2) (w 0x11ea38dc39d0e36 0x73c6708a63123e 0x3584603855b1fd2 0x326c0db81b90bfe))) (q (q (w 0x23ca3f8ca07073a 0x2b9a439c2691a52 0xe0c64d80611a52 0x22ba43dc39d04d2) (w 0x2e443d048af8a46 0x22be45788e31272 0x217c4608c471175 0x5645298523115e)) (q (w 0x2b942c581ef0d7a 0x265403f81cf003a 0x21ec0048c31043a 0xc9c3f885e110e6) (w 0x56c0db83831982 0x356c31b8c9b04d2 0x344918b27140e 0xb5415d871b073a)))))) (q (q (q (q (q (w 0xb5c16781f90772 0x21ce51988c4803b 0x367c476811f1741 0x1c6c0ec81911122) (w 0x21cc529800d1246 0x3449186bd14a6 0xca41c2815b05aa 0x7e400e82d7073a)) (q (w 0x185c00f4873859e 0x253c48988c51262 0x1d0c5d78e2b0ad2 0xb5443981dd03d6) (w 0x56c35c8dbd05ae 0x7e400e8329070a 0xaa4844839d059e 0x7e400e8b5d0556))) (q (q (w 0x281a00ec2d7059e 0x27bc433401fa062 0x22a46cf88c5162a 0x12de49181ef096e) (w 0x73c0c48a4b056d 0x281c0db801f096e 0xc44552832f02b6 0x41544de889104ce)) (q (w 0xeec0068feb04d2 0x1b3c1ce871b003a 0x4e200ec71b001a 0x3438d801d04be) (w 0x342a38138803b 0x2f24434401f873a 0x373a25bc8b9125a 0x151e1ce800d050e)))) (q (q (q (w 0xa9438dc6c31d2d 0x1d2443a89d90116 0xa5415d88c5038a 0x7b46a481430dd2) (w 0x740ad800d11b2 0x33040f3819900ba 0x7c2a38af5073a 0x2ebc7cb8dce80bb)) (q (w 0x6660f9839d001a 0x17600e81ed00ba 0x6dc02e89110c65 0xe0c0f681990b16) (w 0x741ce854715ea 0x29a4677405d803e 0x77400681eb00ba 0xa5646481c680bb))) (q (q (w 0x1d1c4e2871b1d39 0x21d4094808b0392 0x248c1aa88ed118a 0x7400688d9003e) (w 0x3e8200fc1e903b2 0x1e8414a454794a6 0x28322a3c00d0a8e 0x294c2a388bb1316)) (q (w 0x2bd45d7815b0ad2 0x35ec6f78287051e 0x248c0ec81e9003e 0x24f200fc05d003a) (w 0x367c529828f965a 0x37bc16d81990ad2 0x7c02e801d1af6 0x7dc0f9801f06d6))))) (q (q (q (q (w 0x3e0c6bd401f801a 0xe740068a6f1fd6 0x66600688ec80bb 0x1d1c12589c51ecd) (w 0x151e10281c90e7a 0xe740cc89471e7a 0x7740a1801d11b2 0x7b40ee88c5001a)) (q (w 0x1c6e7ff83848c67 0x1562147c569051d 0x281a433c6b50606 0x367c3678697051e) (w 0xa3e006863314a6 0x1c6a439c6970d9d 0xe740a188c5051e 0xa3e006863314a6))) (q (q (w 0x12fc3148c51175d 0x73c23d847d089e 0x7541c28e230706 0x281a38dc1db073a) (w 0x1c6c6e1800d10e6 0x24f45298d9f003e 0x1c6e1478633003a 0x170a43dc1db1559)) (q (w 0x1f1c3f1887b133a 0x1c6c1e48b530a22 0x18cc49e8a531b3e 0x1c6e14781d51246) (w 0x2a4218843304e5 0xe7438d8191185a 0x24f45298d9f003e 0xa3c4918633003a)))) (q (q (q (w 0x2407f88088153 0x30b46cd872304e6 0x23b238dc191169a 0x2a43e3c891023e) (w 0x2612054c00d1246 0xa3c0ed80a90d7a 0x18cc5298d9f127a 0x343e389228153)) (q (w 0x1f1e319893c851f 0xb840fc88670d9d 0x7c00683551af6 0x281c2b485c090f7) (w 0x388c33e869708fe 0xb841dd8c37048a 0x34367886703f2 0x26fc00f801d073a))) (q (q (w 0x81443d83430efe 0x18cc6cf80a911b2 0x251c3e3828f003a 0x388a054c00d11da) (w 0x34cc482428fa04a 0xf2482245c18322 0xd043bf87cf0a22 0x112e2258e2305d2)) (q (w 0x388c6ad869720a9 0x189c48b86028c67 0x18cc3618feb205e 0x8dc122844b14a6) (w 0xe7416f83bb06aa 0x18a45f34633801a 0x282c6e1834a8f8f 0x21ee5b5815b1492))))))) (q (q (q (q (q (q (w 0x219c50583011209 0x21ec7ff801f03f2 0x21ee00f8a531b3e 0x11441948bf30b45) (w 0x1f1c5d786f3206a 0xa3c43d87c7873a 0x18cc0fc839d10ce 0x2a40cc8d9f0286)) (q (w 0x7c0068923003a 0x23140f681e303b6 0xbbc1dd487b83b6 0x18cc0fc887b05ca) (w 0x7b40ed8d9f0286 0x7c00e839d1246 0x18ce0cc80a9001a 0x16d643a85b51261))) (q (q (w 0x216c634808b0da9 0x1f2c46285b5110a 0x7449181ef11b2 0x16d64ac8d9f0c66) (w 0x282c05783010011 0x1544683815b123a 0x11fc2458a2b1226 0x132c63489ff0f92)) (q (w 0x22ac43a89310ae2 0x248c49e889103aa 0x367c31981990152 0x154643385b512b2) (w 0xca40c08629164d 0x15445a68c2d0b82 0x741ce88670b6a 0x8dc2254551803e)))) (q (q (q (w 0xb8430783bb06aa 0xe74491855103f2 0x2a40cc801f003a 0x47c448444b9b3e) (w 0x112e0cc89230896 0x38b46c282831fe1 0x112c361839d1026 0x162c68642838152)) (q (w 0x12a45bd88c48aa3 0x144c26589308b6b 0x347c010823e8dab 0xf2482285cd13aa) (w 0x346c2da87d10daa 0x173459386710aa2 0xd2c1948e590b16 0x248c0fa82ef1af6))) (q (q (w 0x50c46c81990c66 0x32c44ac800d03ba 0x388c22580a90d86 0xe7400e801f0506) (w 0x1b0c1418e231e86 0x7c00e839d001a 0x27cc46240218152 0xa3c36180a8847f)) (q (w 0x7c010839d003a 0x1b5483087d08507 0x34bc31386030792 0x3e0c17382350482) (w 0x8fa177c24b12b2 0xe7417783bb06aa 0x3cf4462423f80ba 0x1741bf879d047e))))) (q (q (q (q (w 0x248c17482830d86 0x8431980a9003e 0x50c00e88d90332 0x27c211fc00d03ba) (w 0x174426582838ad2 0x364c1228d99096e 0xd0c31381fb0c06 0xbbc1dd8355205e)) (q (w 0x18cc36a83c91e7a 0x7740a188d90042 0x1b0c4ac83830496 0x2a400e801f1c46) (w 0x1e843a389ed138a 0xe7411f838502b6 0xbbe0cc800d1246 0x12f435c86291801))) (q (q (w 0xe742c58b131c56 0x112c17788c48897 0x8fc71183830d86 0x7c00e839d03ba) (w 0x8fe01086330152 0xbbe4d187ef0b85 0x112e443811f1c25 0x112c2e182ef1339)) (q (w 0x7544bd87cf137e 0x18cc0cc8923118a 0x8411f8a531b3e 0x18a459a86f2896f) (w 0x6445a685c11772 0x17425b87cb03de 0x7c00e839d051e 0x1b0c11f80210c66)))) (q (q (q (w 0x422c2a540a98152 0x236413b81bd14a6 0x2a400e800d0042 0x1a72010c633047e) (w 0x843e581870b2e 0x8fc05481bd03de 0x2312010c39d0c66 0x1db438f80a9838e)) (q (w 0x1f1c316423f854a 0x346c11f44b78c86 0x219c7ac88a9161e 0x8d40fc82e7043e) (w 0x23640ef81fb055a 0x7a46bd82bb001a 0xe7400f89bd03b2 0x8fe0ad8021003a))) (q (q (w 0xab67ac83e31151 0x27dc20289250851 0x40ac3388603055a 0x388c1bf8b1b064e) (w 0x7e443386cf096e 0x35ec0ef800d05c2 0x26f411f81d903d6 0x8400e839d003e)) (q (w 0xfac25f8478855b 0x180c324862912da 0xfae367828f14de 0x18a44d884a51181) (w 0x3e340e044a58496 0x346c2528cc10c6a 0x2ec25f847b0d7a 0x56c46c81b90c92)))))) (q (q (q (q (q (w 0x388c4398d5a896f 0xfac36183ef096e 0x346c25243eb94a6 0x18a4202847d0d7a) (w 0x2ec0048cc101de 0xfac1e086550372 0x27dc0ad88d914a6 0xb9c1208f830576)) (q (w 0x27f45328b0c81df 0x1400686cf07c6 0x3314374855e87c7 0xdfc31483e30ab2) (w 0x3d6417382411f06 0x7a40ec823f01de 0x340ef8d7b03d6 0xe7400f89bd055a))) (q (q (w 0x281a077c021003a 0x29bc31a86971222 0x77c00680ef0706 0x741568f8303b2) (w 0x7c4de81e91af6 0xa3a077c021073a 0x3bc7118d5b0d2e 0xab400e839d003e)) (q (w 0x3ec34b8b3c81df 0x114462883c6847f 0x8fc711862d0ab6 0x3bc5d786f30a0a) (w 0x7c0f581df001a 0x3be010801d073a 0x92c68d89b11189 0x2d747c187c716fa)))) (q (q (q (w 0x2ebc3798d2f0a0a 0x35ec15d88d903be 0x26f40ec81e903d6 0x8400e839d003e) (w 0x190c313805c8483 0x178c2f085fd0482 0x740f480ef20ce 0x272202ec15b0042)) (q (w 0x3be381896912ea 0x230445d8703145d 0x3bc43a424190be 0x3be4ee824b11b2) (w 0x23a443881291e05 0x92c46c800d01de 0x4a47bf40ef93ba 0x90407788e310d6))) (q (q (w 0x92c15d88d9001a 0x140421440ef93ba 0xc2d18c51029a 0x36143268ad30302) (w 0xca41808327164e 0xb846d6834b10ce 0x1744ee8a0b01de 0x35ec0f581e903b2)) (q (w 0x7c01081df137a 0x34491839d003a 0x236c1298222803f 0x236444b886111ce) (w 0x26040b08be08043 0x1764c08f2916d6 0x2a84077cf7f10e9 0x84094824191b2))))) (q (q (q (q (w 0x1d4a010c2bb001a 0xa5c550428f823e 0x162c2ce81aa855b 0x46444841ab8ad2) (w 0x2c0c11f89dc85cf 0x294c0f58a451a92 0x94c480824b001a 0x3e4474b43e3929e)) (q (w 0xba45818383197e 0x92c0068c710686 0x1d1c4e282ad07c6 0x1e6a1f5c08b0392) (w 0x3f840398583079a 0x3ac56681ad0362 0xe2c38880df02ba 0x3a5c4a383bb068a))) (q (q (w 0x1e640fc8f9105c2 0x94c125800d0d02 0x1d1c4e287450e7e 0xab4677808b0392) (w 0x253c12781f107c6 0x28dc0f388ab12ba 0x251c2ea8eea81bf 0x2b0a075c00d1d2e)) (q (w 0x4140ae80ed099e 0x26e410183391572 0x3e4465f83bb0576 0x37c4ac80eb0bca) (w 0x196c51b81e71156 0x22c0e487470ff6 0x20141f182ad06aa 0x253c12783570e2e)))) (q (q (q (w 0xd2a06fc3eb06b2 0x1d4417085bd1c3a 0x1b4458189dd1af6 0x6f432d824b01be) (w 0xd54677814f018e 0xd5c39b83e3055a 0xfac1ac894f049e 0x3ae0f5889081bf)) (q (w 0x151c56040ed946e 0x37c076839d003e 0x21d206fc2ad0116 0xd546bd810585ca) (w 0x7143a389c50682 0x2c0c4ee82e902b6 0xf8c15680df146e 0x7b443a415d8496))) (q (q (w 0x37e06f815d035b 0x56420280230085 0x19340f785370a42 0x395c8158327036e) (w 0xb9436281f90696 0x2c0c6778d7b05c2 0x3faa011c39d13ba 0xe7401180438d8a)) (q (w 0x4440de80eb146e 0x37c09489230232 0x3412583e30332 0x37e7f28023855a) (w 0x1f6c1528d8b1f5d 0x17cc40087ff0ede 0x8142ea85210792 0x421c4a385011226)))))))) (q (q (q (q (q (q (w 0x256472b86c919c2 0x1b1419485691b8a 0xb8416e81f90696 0x253c1f181990576) (w 0x30b458181db20ea 0x73c0ad801f073a 0x92c51b89dd039a 0x37c01188c5055a)) (q (w 0x8c0218d7a8047 0x3451b839d003e 0x8e06f82ad0496 0xd12021c41308f9) (w 0x76444840df919a 0x25642ea894682bb 0x18dc36286c90c3e 0xa843b388d70de6))) (q (q (w 0x81456041b18576 0x253c51b88ed0362 0x736194800d0046 0x4a408f815d1189) (w 0x248c156c00d11da 0xb8416e81f9039a 0xc4c07b8ff2839b 0x3de006807f0d86)) (q (w 0xe3c0b48165156d 0x1d9c4e587d306f2 0x80c74b80f70546 0x2404174800d03fa) (w 0x90446281d51156 0x2abc18a894f052e 0x8c174800d11da 0x7e417282bb003e)))) (q (q (q (w 0x73417082dd146e 0x2abc10289470d92 0x8c00688ed039a 0x23b207bc2bb05d2) (w 0xaec0068f0305ce 0x11ec68d416583d6 0x3cf40b2416980fe 0x8c0ee88c505ca)) (q (w 0x46447640f781ee 0x3b446288751efe 0xd020b2c00d03ba 0xa8c3b489c505ce) (w 0x7b47c141cd8116 0x22ac11188748483 0x3ba111c1e703da 0x6640f581ed05ce))) (q (q (w 0x77401182bb118a 0x3112077c0f714a6 0x3d0a07bc3c10c9a 0xc8c006830d085e) (w 0x251c681877a8627 0x14442e983c90c06 0x18dc59287cf0c3e 0xd0433c877d0efe)) (q (w 0x367c08f8245046e 0x23b40ec889106d6 0xc9e006892306aa 0x19f470f83fd15f5) (w 0x1da19cc24506d2 0xdac32783b103d2 0x264489833903f2 0x3dc19388c50b72))))) (q (q (q (q (w 0xd244d9800701f6 0xc4c3628923003e 0x8c14b800d11da 0xeec191835505d2) (w 0x1de529894f01de 0x22c1628c711119 0x23140cc8875039a 0x7740f583550046)) (q (w 0x1b1444141cd83da 0x31c42e488bc864f 0x23840ad879c8673 0x3e1c6618bab11b6) (w 0x79c44b81ed10c2 0xd2600681dd1162 0x346c193833911d9 0x1b0c1b582451e02))) (q (q (w 0x7740f68313039a 0xd54191807703d6 0x8c14b800d0776 0x130a03bc0ef05d2) (w 0x231443a80ed0116 0x7360f681dd001a 0x3bc1dd8355146e 0x188203bc2e900ee)) (q (w 0x2402077c5f10ff2 0x2892189c8c5083e 0x248c4a38129040a 0x23140cc890101ae) (w 0xc3436286c303ba 0xba4006839d075e 0x1dc52283250716 0xce60f5857a864f)))) (q (q (q (w 0xe6414890370619 0x1dc192800d03f2 0x3a5c39e434b864e 0x66443a81190116) (w 0x3f9400681ed01da 0xc9c1a58f910046 0xd2c1468f6e8697 0xd2e1938077064a)) (q (w 0x274a1acc1ed10b9 0x23ec47a88f11382 0x2aa42bd841f0e92 0x275435985070a7e) (w 0x12c423f80230dda 0xe3e25c84b50956 0x248c0a1877b1ead 0x3436288ed03d6))) (q (q (w 0xe2c174838f202a 0x7e47f28a2901e2 0xebc07d81dd1b5a 0xc3418580ff0046) (w 0xeb4193800d073a 0xc9e03b83250696 0xc9c1a5c08b0359 0x344c0b443279fca)) (q (w 0x318c06c85070d8a 0x91c36086eb00f6 0x405433e867b0c22 0x1c07f80f11b5a) (w 0xc2c18681f9000a 0x341ce83af075a 0xe3e03f8077064a 0x244c1ccc4af10e9)))))) (q (q (q (q (q (w 0xe3c46280990116 0x248a1c7c327146e 0x1c7c1d8c6c516f6 0xe2c01183730f1e) (w 0x231448082e900ee 0x341ce830d11da 0x28dc1c78077064a 0x37c575438f864e)) (q (w 0x27143618947040a 0x240407d83730f16 0xe74185830d11da 0xc941c582e9001a) (w 0x253c529838f146e 0x1de0118077064e 0x1e043908ef106f1 0x22c2d240df8ede))) (q (q (w 0x66443a88c5040a 0x8c185c0ed03ba 0x3e444a3430d946e 0x4640e54325997e) (w 0x22ac462808b02c2 0x8c0f380ed03ba 0x240443a81990716 0xc3651b830d064a)) (q (w 0xc32036c08b00d9 0xc1a186ca3703da 0x7243a289cb1c46 0x664462808b0232) (w 0x3b40ee8a6910ea 0xeec0f581e703da 0x28dc03b8297001a 0x12ac23c40ed861a)))) (q (q (q (w 0xaec1728164860f 0x3b60118a3701da 0x32b44cb84c11b0d 0x26bc15d8dd711da) (w 0x100c0a189230dd2 0xf241ed8bdb07be 0x2c640f681dd0aa2 0x162c03b8023001a)) (q (w 0x166c0f589d50b32 0x40c473d430d81da 0x464781873d0576 0x7b40ee8d1b116a) (w 0x7ac440800d11ba 0x3b45188023061a 0x104c78182c8861b 0x50c20088cf02d2))) (q (q (w 0x388c37a8aa90a06 0xaec1db86370c9a 0x3c040ee867718ba 0x7ac25581ed0f5a) (w 0x1dc0118297001a 0xb26186891301da 0xc963d686c90a69 0xea4367860f03f1)) (q (w 0x13ec4e186f5184a 0x103419285430a06 0xb2448981eb0f5a 0x3b403b800d061a) (w 0xf1c1d48c388593 0xc36327864d03f2 0x1bdc33d8b2b1881 0x19f42f19032864b))))) (q (q (q (q (w 0x7e430683dd006e 0x2954192864f061a 0x24bc30f4327801a 0xc940fc8637006e) (w 0x20fa192c2e105ba 0x181431b85f10fda 0x1fec192867d0cf6 0xa9c3b3876911ae)) (q (w 0x8c1938947040a 0x3407688ed129e 0x2d3c7c943259226 0x187c30286371ee6) (w 0xec44ac85d51eda 0x1db446b87fb0e3e 0x81415387670ed2 0x23b44a78023128e))) (q (q (w 0x231443a808b001a 0x31647c9438f81da 0x77c2b1889e8763 0x1040ad817702c2) (w 0x924821846d07d2 0x16e40fd83550c06 0x4a448082f50e72 0xc343648923003e)) (q (w 0x3dcc1d8879f0cde 0x23b401189590bc6 0xc941c784a7001a 0x3b446288750116) (w 0x1061c786c31226 0x7dc0f98e551bdd 0xc341d8438f801a 0xea41728ee68763)))) (q (q (q (w 0x29cc0e243cd81da 0xf361e6804087bf 0x46439e807f00bd 0x8140f481e31122) (w 0x7e41718247128e 0x404c257864f079a 0x231402082e51dde 0x3407688ed0046)) (q (w 0xf2407740419226 0x1fc23c847b0826 0x18dc4a38205064a 0x19f433d8a550c0a) (w 0x34476894f0046 0x22077c2e11226 0x1f546e89045042e 0x1d4c4f489310792))) (q (q (w 0x24c210bc5e51586 0x31a4341841319c6 0x1f3c30f86210a1e 0xdcc3c6878f164a) (w 0x85c1aa83bb0716 0x367c08f890105ea 0x25643648ac3003e 0x183c62c86c30c6e)) (w 0x34476894f0bca 0x85e17081d91122 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1188999232510689289),(6,183),(13,1042366670682198599163999010823),(14,139102583742639),(15,16980295867),(16,579412159967101163109329068063),(17,128651517878315),(20,1053944570272006171),(27,139104530170037),(29,1008923428546789520),(32,72846414698886691943989295),(33,113812742193227),(34,2564878375396853967686837950728964239877324935),(36,4612122900030191558685),(41,21270163236108662985882585866734747686),(45,126033247002113479417102347),(46,56220806644819972243841046),(47,586846450401634976841080094856),(54,18136064221712409658892305),(56,76170222544830299038818384),(59,128654873993263),(60,9335142492817743012045),(61,130302598029450),(62,71032878246906568029356166),(65,8080525187430506422427),(67,31435871731116696058249230),(68,82209907568657337927475207),(78,842269899086766219),(81,788223404620783751),(84,157240766185486),(96,927837191354318991),(97,963870386419859607),(101,131951059673167),(105,76169927396920721639481432),(107,102265050619931),(110,132503299317935),(111,1072073907706345687773729832991),(117,1843224),(118,1135039612953042991),(119,596757829213504982380184191023),(122,73450877631245545411035336),(123,1139543210634739888),(126,76472601821403770323714204),(130,16174686224),(131,46524764912514075155380629188968103953),(132,85836869512945915763302412),(138,1053970420540760265),(139,15089576277628300705802),(142,1302544),(149,118477903405421912725274630),(150,842260551761551502),(151,8965964399368870363290),(152,7933045819780329840787),(153,788217356300263559),(154,3187019),(155,8670983143871089336523),(156,9335142475223409205418),(158,8892344070006086434985),(160,1139543762806726861),(161,963870386419859479),(162,73148867591322213893497014),(163,13577312604388663763017),(165,12618009843415447429145),(168,1072082975572320985181528924174),(170,6369256027706776000641441565368346),(174,1302552),(178,76170628319144075367669802),(179,6936818032266620067982),(180,7674737334260475486223),(181,1085495067773886640),(188,106394770266998495117312097),(190,3187027),(192,73148646149317538956542123),(193,102814874558598),(204,54),(205,981886983952629915),(206,123709286916303),(207,7674777888649368551563),(209,9298140900131283918875),(210,1585335794821431325),(213,5132029053672489917274566487916558),(214,1843216),(216,5132053809449743460086799350972454),(217,567608602161276519391595796364699631829009),(218,626468692572326017162544390299),(220,129207784136843),(224,581900130816564151434016440476),(225,9335146978822633939096),(226,157232243359766),(227,157232243359758),(228,157232243326990),(229,18136064199188363872485390),(230,9298172393988030873647),(232,1585329197751697425),(248,222104838832168),(255,71032730812578761746538665),(266,1855545175393804336),(267,2821372338700440280073916030715928844969435178),(269,7896138809287613046923),(272,8966171582545995710611),(273,8301300571938746613791),(281,1612345298024603689),(286,6899915548466227757198),(287,134702389682331),(288,1080987617775198382),(300,17531121683048928624328710),(304,1085496718316134573),(311,8707921672960638042284),(312,8929282601847367581901),(315,963870386016215063),(321,8153870753227769856022),(322,63140926257732844179407098236942032968),(324,76473450479738993235148974),(327,284753715345052498620337020953),(329,76171182131347187381174413),(330,86444911500994319892078618),(342,712727),(344,6494042137350383067271),(355,4132304886632685076520),(356,8892384609544524382255),(371,83566574952471),(375,871575679870109450539054669912),(376,1761394),(381,34456525915544701768908806),(382,68725987016733),(383,842272098110136459),(387,1085491219147604110),(389,76170628319144079058657322),(390,9335137999114122887336),(392,344405969217518051109144605212320392929432),(393,65893320069447217033068558),(403,76473450475238144467402959),(405,139102986379445),(408,708171223601909578370112487526),(409,1139543212648267957),(412,47524464921366121776785096452090355726),(419,126454374121496),(420,10552677144567948427278),(421,123698212495375),(422,3394610782210705539086),(423,130304208887976),(424,1499250),(428,123705527336976),(430,9298217485518434066574),(432,8892389113699075989684),(433,119853277749277),(448,6899879516919020281999),(455,139104395567261),(456,316950432936789281927669866527),(458,57495520299320238845096499909224529946),(460,132505178595344),(467,34156102444244244965580829),(469,1824019977129828369),(472,76473450461721296928866472),(473,72846414689911934054695119),(474,8855446057364291846193),(478,21269980672137193424543189720009203790),(479,220457719136328),(489,316947410622438424082054242318),(495,53196979079923253549154326),(502,1035945026109628550),(509,316946805495342236874246856718),(515,73148682898672905106964619),(517,7261360160768925175141195976376392),(520,574473699432974587808892387495),(522,8043600154838469697559),(527,65892212823396703455666190),(534,132506923425997),(538,8671005660219421343883),(549,56829405717592269223790770980137918519),(550,626470808745773039090908127403),(551,113813212414094),(554,111611974221965),(555,1085495068377850032),(557,1932094823784333338),(558,1139514622124392616),(562,6774587278111916776881606179225670),(563,1504246261309063182),(564,1504246261309030414),(565,1504245711217672206),(582,10551893424772149927961),(585,86447051188181290870628378),(586,12618090910408166268998),(587,1747449987371507729),(588,8855473062466562695215),(591,1551066595271640435808543381228935378804057617301465432208),(593,116562259992721),(596,3547423),(598,1058466873409265803),(601,132505379938449),(606,5132048865247106901334425022660752),(612,9298244509318241443992),(616,133603213615258),(622,9298240005718076661856),(623,1094495120404332698),(628,133055739748507),(634,7707632599820830025495640416026696),(636,856689267197407851383156326406),(646,12618036865563303231567),(647,1540279456911474710),(649,1540278906820018198),(650,6604650535400697315462),(652,13356005721448724906026),(655,62569364469401543649673358),(665,3283907800872843280408),(667,119311441690777),(668,21377026312085199563299157038792714829566696407054),(670,139104463184045),(672,123159866687640),(674,1094478076094660755),(679,1558296054712647754),(681,1558296054712582170),(682,1558295504352788506),(694,1747449987975569480),(697,8043708259925788049435),(698,71032878224385271357874344),(701,47524241745527376853886844540404621326),(710,10552519497145680912398),(712,4929207431702367910972120286478471),(713,62128917250127),(714,9298240006267967611082),(719,8634112156672665083962),(720,4746623651378161906564458566901774),(724,264946674421302464850604245006),(725,871585957584304634250622935127),(726,1585329197751697487),(727,932356183070220359),(728,4746311655727807407251948566659086),(729,12322861933837510909966),(730,1950145505908940814),(731,12322888959833724805134),(732,3209985700644520189966),(733,576504186167091222),(735,9298240006267967332527),(737,1585337444088905816),(738,1585337444088905808),(739,7600878292668978028559),(748,316950433158366385793657069599),(750,1094503917571096749),(765,128106460790951),(767,76473487373227143070179503),(777,131957033582769),(779,113259361591311),(786,70730204160208885702017159),(799,76170997623352613364146330),(800,129207045283883),(808,623995230898868868974619549850),(809,73450582456313818746601626),(812,1819518574713471015),(826,8892380109248801398926),(835,940873120095320660024565923891),(836,2066283055127776673817),(842,31133049957884130555584529),(844,74055672631994579234283722),(850,76171181775491893016797263),(855,1094495119531794579),(861,896306371617738378730550288463),(862,1080987069696835665),(864,130307833176253),(873,47190210590723756931008781044796235782),(874,12618554794363857715222),(875,932341891634372743),(879,4722803382065238892573),(880,563013732679901244),(886,132506252378321),(893,8486434621845811880075),(894,3539072),(895,1089987120515678387),(896,1067481769178652810),(898,927828394523099279),(899,213856219643910),(900,8486466158039661658246),(901,216055242899462),(902,218254266155014),(903,9298212975317508284491),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,103366957998188231465033759),(909,542280306054979657979772788886),(910,287236849716500806075570118703),(911,3514655),(912,3547451),(913,932332544376094855),(914,213308745809960),(915,145686498721798),(916,1035945575932190859),(917,3350797),(919,3481873),(920,3514641),(921,3547409),(922,218256548134952),(925,3449113),(926,1734183115005848895502),(927,3416349),(928,9335137990317962666160),(929,594282856345884352804382146712),(933,932341340804694166),(934,8634112154473641828406),(935,129206173704365),(937,284753715345052498620337020950),(938,3187015),(939,32038674276311596202786826),(940,990912328437547147),(942,218258695880776),(944,164378196393990),(945,563012082338488349),(946,1013431426891784399),(949,4722830383870988599310),(951,3547439),(952,842273197823205528),(953,67706561197879582607532058),(954,213310893555784),(956,284760062906653807818505117743),(957,31131869222130632009891854),(960,3547447),(963,4908939882215333719482499027157136),(964,576493741612089370),(968,129207314767950),(970,15052930516600733884422),(971,3318087),(972,133603213615274),(973,222656742391880),(975,130307833077937),(976,1288077325875011610),(977,224306009833544),(978,3394610777814538117142),(980,68725987041368),(981,623994323983093688972834766890),(982,1085491220020134095),(985,542281210535329704456755601422),(986,6287829244992428595538186706436102),(987,911200341589544677946864574544),(988,4722848418062922276878),(989,3514703),(992,1067469673812541582),(998,990912328102273183),(999,3514711),(1003,76473450479738995181469876),(1004,5132053776805204168304699088691226),(1005,3514715),(1008,4722762847470307696671),(1010,4612172460518827057181),(1011,576510782163099662),(1012,76171182131347190535807123),(1013,539804123670973337397513936918),(1016,5132053817611911465143420799279248),(1017,10551947470167238500377),(1019,1058466322848465038),(1021,3449191),(1022,3481959),(1025,626470506219332373586554446000),(1027,968387730009702535),(1028,1058466323049865370),(1030,2353044271366085089298874074783786),(1034,544759810697080185555228483626),(1035,86871150166046),(1036,1072109273214080734491128037431),(1037,76171219020333936612565192),(1039,563012083009585200),(1040,76171219020333936612573384),(1041,132503769120814),(1043,1860050425496748082),(1044,1508731716511252494),(1045,711621522984656911),(1050,1058459725644046478),(1051,1837536825540509748),(1052,11585118278274758623261),(1053,4722848418613416312911),(1054,132505983885488),(1057,1058470171944280203),(1058,8486511163792654278743),(1059,1053958323832209555),(1060,1080977168857309276),(1061,1040445877024571527),(1062,131956429406296),(1063,3440768),(1064,3473536),(1065,138553095626845),(1066,8486488679886492393677),(1067,10551947485560401289245),(1068,1139543212312625357),(1083,708177872841365309530366246959),(1087,103365838446745),(1095,827011653689239581708784320526),(1102,1634850650502807566),(1106,1302624),(1108,76473487400244890865991861),(1110,1139531116342124698),(1115,8265069173412978876431),(1121,842260551895761030),(1124,6715398548333900587023),(1125,1085497268072218825),(1127,1085491219147604166),(1128,134155183915132),(1129,1044962122310148135),(1130,134706483339388),(1131,3416427),(1135,69518842685763405895426071),(1141,14020088508102268911676),(1145,932341341542989970),(1151,70730204196259672953536647),(1153,7018337710537631101633530939990094),(1154,8929210537655118545042),(1162,10552519497145680912406),(1168,72846414743955678869184710),(1175,133048088453219),(1181,846820506821127387566534443087),(1184,1288072926217814023),(1186,9298217479472999424154),(1190,123323420685049545634807887),(1193,138548733550685),(1197,127001311273043),(1199,4868357715826667284900997350473759),(1200,12322934001327489499206),(1201,579425459663898571157869510815),(1202,113813011112078),(1203,1612416773058781282),(1204,11142342353119804121105),(1205,62871780463815627174445190),(1206,6420237140058287759494),(1207,103366643605651),(1208,9298244509318241714379),(1209,8264979067335235330075),(1211,3247018808625449869326),(1212,8486484160886587252763),(1213,3506304),(1214,932332544376094859),(1215,1499222),(1216,70370824732686),(1217,3383424),(1218,70375254458448),(1219,8597218666330316988586),(1220,8855473062466563088465),(1222,76171182131347188388061326),(1223,4722884455657577693222),(1224,7342856270845887814182767992504394),(1225,284758853980834193189330411567),(1226,1058448728514674830),(1227,11142297321521979711530),(1228,2973999),(1229,38689205305894383349358621),(1230,8855419025868775497821),(1231,6493907013966452818001),(1232,126458937524240),(1233,1585329197751664657),(1234,76473450479738995181469900),(1235,576510784042164238),(1236,117654657032263),(1237,1094477525801844870),(1238,9335115469020821160116),(1239,72846340956976084891861126),(1240,1771099123350428139534),(1242,139104596893867),(1243,9335137998015416565948),(1244,1771099121151404851214),(1245,1139543212648317130),(1246,12416549017),(1247,3514721),(1248,3481935),(1249,9003105611336935686322),(1250,3449143),(1251,1139534415212716205),(1253,3416379),(1254,4611951758295274070038),(1255,1040449725315760270),(1256,1040449725382910154),(1257,12322906976431257542670),(1258,139103322218696),(1259,995415378242396303),(1260,3481903),(1261,8043618172539943247899),(1262,139100771664026),(1263,123709890977992),(1264,968387732895359118),(1265,2914918868503522131982),(1266,120407194820742),(1267,7181459542),(1269,23878351220449002249248793),(1270,3449175),(1272,3394610782210705539094),(1274,1292563332980850710),(1276,4722830383871055749134),(1277,8633787858466026315806),(1278,139103053766856),(1280,3416445),(1281,12081045679),(1282,932341891634380959),(1283,139104597278907),(1284,9335137995814782705837),(1285,139100771729562),(1286,70375254491216),(1287,986391133402873998),(1288,1058469622188810455),(1289,842269349062525062),(1290,7969961829222340280455),(1291,102815008776326),(1292,1058448728581857446),(1293,64684246752442847423824011),(1294,842269348257251467),(1295,9335137998013403193519),(1296,132503769120943),(1297,18136064262251954405949466),(1298,18136064257745605194104854),(1299,936862535503962271),(1300,1139534415481421978),(1301,3416411),(1302,284754017687192385712879280150),(1306,4722848401019082498074),(1307,16913268865),(1308,15033442417),(1309,15090724729618677481482),(1310,1058470171273437386),(1311,1013427576117641239),(1312,940906974040123966614305194044),(1313,72846414644858892733243558),(1314,16913399937),(1315,8634112177563386011744),(1318,1085497268004847784),(1319,100954161410884001644273695),(1320,8486340030308973068315),(1321,16107962497),(1322,132506654998697),(1323,132505715417264),(1324,8855414550312466382990),(1325,3481969),(1326,1135030266030686301),(1327,8892371093803075444872),(1328,72846488503903778604712080),(1331,12765561280206010277919),(1332,101717040799896),(1333,968388282987135177),(1334,972895727079022663),(1335,8929070911221921120426),(1336,3449203),(1337,86746921329209985479163926),(1338,132502963200105),(1339,9298244509318241452204),(1340,76171219020309195453202601),(1341,8634062630277010899082),(1342,8080642281020750913695),(1343,113810124955694),(1344,9298244482926741102748),(1345,932332543839166602),(1346,8486484158686758821927),(1347,66196621656182437952249999),(1348,4722852930459380867114),(1349,968387732895285383),(1350,120410617782426),(1351,129207784038539),(1352,1067476821309317323),(1353,16624501118824501580341265),(1354,968361341193633926),(1355,118208171532426),(1356,1103514963975757970),(1357,113812742193233),(1358,1837521980254511180),(1359,15637995688),(1361,76171219020333934464827560),(1362,102816753819802),(1363,1139543212648317098),(1364,123709622509772),(1365,16926990841658739207225358),(1368,8633918497494601515146),(1369,1085497267669557417),(1370,17833685210871661313736710),(1371,1918659564040838266886),(1373,8458391268877788209022059355234330),(1374,3416435),(1375,70730241089747271422206090),(1376,1761382),(1377,835670),(1378,11142315338119445266446),(1379,1892438),(1380,1630414672786972770),(1381,1990742),(1382,933974),(1383,76473524293741836055969961),(1384,1085493965846020205),(1386,8043618185727237677083),(1387,986391134678106271),(1388,2332742055024220779640721947050022),(1389,1139534415481233517),(1390,1049465169229701254),(1391,8633913992245169733770),(1392,8633913992243559088167),(1393,114363102060679),(1396,1094477526070542490),(1397,32340979549720044529565710),(1398,9298167940976408625341),(1399,76170591763467142023053466),(1400,13208332681418425950255),(1401,990912328639144095),(1403,103365905555623),(1404,1892466),(1405,132505379938511),(1406,1058448728581857422),(1407,1058466322915647686),(1408,986402131404865678),(1409,139100771729578),(1410,139104597278781),(1411,13208332681419566800903),(1412,1139544862318485724),(1413,594278926635913260167079264398),(1414,1139531116342493384),(1415,1085481323139809415),(1416,986406529451647123),(1417,1139544861244612796),(1419,134706416525492),(1421,139102986346675),(1422,990912328639144083),(1423,11585073225236054728730),(1424,9335038907826819940491),(1425,1139543762471190740),(1426,3481963),(1427,139104597409979),(1428,109411771653779054783848495),(1430,70375254491224),(1431,103915594293390),(1432,96218677321870),(1433,576511335945879578),(1435,9335038907826820432014),(1436,788221204657979531),(1437,9298244509318241714380),(1438,1103514961828012178),(1439,9335151511563212128460),(1440,563003285842837578),(1441,1859799),(1442,65894057930196373654478936),(1443,8634067138824709456076),(1444,12322934001327489499150),(1445,1135037413930541228),(1446,986391685037965471),(1447,132506990739625),(1448,13356005721448725102666),(1450,1288079525166702614),(1451,132502963167313),(1452,8670983145520625279184),(1453,9298244509318241820880),(1454,134702725243050),(1455,1288061931101593622),(1456,12765709902292852490266),(1457,82215848109282772222312456),(1458,32039412254177976394006534),(1459,576514084523597841),(1460,26599578134316626766872598),(1461,70370824765462),(1462,576504185093275665),(1463,91277847448039477437923375),(1464,576510784042164246),(1465,3408000),(1466,129207046324394),(1467,104576695564619044209549341),(1468,11437373169657520209951),(1469,1288077325875011598),(1470,1085484072322023622),(1471,576493191252230170),(1472,576491542320398358),(1473,8043748792322502017159),(1474,114363102478471),(1475,8892389113150192607367),(1476,12617908281),(1477,576493741612023834),(1478,8929066404873044705419),(1479,8486466158589753508040),(1481,130307229155533),(1482,1932087675817869326),(1483,129758143275051),(1484,94904624852840169098043423),(1485,73450914353572713774268550),(1486,76473450479738995382894798),(1487,986403780672577675),(1488,599230686903766729117231874070),(1489,8634008573885799587975),(1490,9298240006267967348906),(1491,8670983144970466771151),(1492,102816283861146),(1493,1288072926217846801),(1494,186368428949510),(1495,139104060407995),(1497,579423645832091459789945266202),(1498,27505239364265329704558617),(1499,579425459774628592790428836040),(1501,32038452888361113923944458),(1502,9298240006267967471818),(1503,12616933425),(1504,626470808782878213465190285513),(1505,792729753094414482),(1507,1058466873409667279),(1509,30830486416546749686562822),(1510,120960976511003),(1511,76171182131347190535807180),(1512,12765709898993713274909),(1513,16624501118822302557085713),(1514,8670987648569691291822),(1515,515045622976736181873918861334),(1516,3394610782212584628246),(1517,132506990485703),(1518,132506990485680),(1519,132506722107537),(1521,1504253408134668358),(1522,130305953980587),(1524,1139543211641364653),(1525,1085496717980950733),(1526,1630361895557636173),(1527,198465338834984),(1528,8855491084563197567006),(1530,1103515515208163498),(1531,576510785048797203),(1532,1089975025887764626),(1533,12766061198457352970266),(1534,8929066404872709161106),(1536,8929215044004330766538),(1537,73753441181594520896553131),(1538,129205167038618),(1540,119860794843279),(1541,1139543762806735053),(1542,599233709255209296722970951818),(1543,599233709292125307270466224332),(1544,70730204160225930347012234),(1545,856725236946700783730016108570),(1546,1085496717980852429),(1547,9335137998014946844841),(1548,139104060407965),(1549,132502896558222),(1550,4722888963655520280658),(1551,1612416766616059942),(1552,9335137998015416770772),(1553,120409073991837),(1555,1288059732078313497),(1556,130306826453197),(1557,986403230916870298),(1561,109412029908202684592807978),(1562,76473561187229983072297136),(1563,1139543212648005808),(1565,113809252556943),(1566,32039633624114613744893962),(1567,5132048863433349210006662137102540),(1569,9335137998014544224463),(1570,9335137998563024797872),(1572,986399382491603098),(1573,13651153627726985224245),(1574,846849518089030855946956030024),(1575,25995004526041467670028294),(1576,1008927827197239452),(1577,1139543212715114672),(1578,8855419053355559501905),(1579,10551947485560669921311),(1580,132506990731433),(1581,1094477525197996179),(1582,1139543212446843053),(1583,132502896591014),(1584,8634125667475641458857),(1586,76473487395749536770457772),(1587,936862535436583047),(1588,12618090910408166268950),(1589,8634058125027579355278),(1590,117659959222417),(1591,1085496718249033901),(1592,2066283061724846432270),(1593,240187269024894923367306575878),(1594,1139544312226742453),(1595,70427603770432002836521102),(1596,38219483505852613669947778816893239318),(1597,72845455409661261185933454),(1598,1058470170803527819),(1599,9335151511563211866289),(1600,12617973809),(1601,1058448728514576435),(1602,12765561280206010277917),(1603,1058448728716075162),(1604,114852675792881974466011165),(1605,86446460955412531392208922),(1606,1842004685268148230),(1607,986403780672577695),(1608,102816485294234),(1609,1139540463198052540),(1610,8043483048051938156558),(1611,1049465718582927530),(1612,792729753027223687),(1613,1058449279075868826),(1614,932356186829086859),(1615,981904030141407378),(1616,8486322025257252274310),(1617,896312544523829383),(1618,120960977551507),(1619,8633913992795529773222),(1620,120411087610010),(1621,72846525437937515333279914),(1622,73753109108664451860971698),(1623,8634058125027579117706),(1624,1139543762806776013),(1626,8670987648019868237962),(1627,34759827421229969580310534),(1631,12685107368),(1632,103366643761299),(1633,1288079523287638030),(1634,16443400372),(1635,1139531116342476954),(1636,1630433364417462314),(1638,1950085030084952078),(1640,8265082710607321956496),(1641,98416425255046),(1642,1058470171944542378),(1643,23575750664013640577925126),(1644,1135039063399309484),(1646,32644945066119525420056590),(1647,31131758528153741401669642),(1648,76473561110659443088392348),(1651,1085487920612253835),(1652,576524531696025650),(1653,576487143736950822),(1654,11437499272096421175334),(1655,132503702012077),(1656,76171182131347188388020378),(1657,986404327542382734),(1659,963870386486960267),(1661,8486511180284925698087),(1662,9335146996416699236506),(1663,1049453076279795854),(1664,9298244509316563935374),(1666,11585118260682304167978),(1667,1040445877024710791),(1668,100949475365900790123339790),(1671,1049465171377447046),(1672,8670956116774760267930),(1674,15717511525130361974661126),(1675,129207784546474),(1676,711647911263723535),(1677,927828394320977935),(1678,1139542662825058485),(1679,9335097460120473878664),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,1085496717980688557),(1683,594267439737468380210417491995),(1685,846779546095444138),(1686,11879653422),(1687,1139543762470928564),(1689,986399381686542483),(1690,102816753819818),(1691,101716571013289),(1693,995415378779332754),(1695,1139539913509134509),(1696,1139539913509036205),(1698,842269349196808334),(1699,1135026963334570077),(1700,76473561182725831541571736),(1701,1085495068646342832),(1703,1139543212648366256),(1704,1035929631335964806),(1705,118209983070266),(1706,968370137823658119),(1707,73146948904731627220058258),(1709,9335151511563211866284),(1711,71032730812578761746538634),(1712,1058470170803527855),(1713,11437499272096353927190),(1716,15385021456670903459869),(1717,623994626140594960057253593254),(1718,1040445325188653191),(1719,96217066512527),(1720,96768768532615),(1721,132503232192687),(1722,1139540462124204220),(1724,1053944579802652841),(1725,139100771778736),(1726,132506990485677),(1727,96768768688143),(1728,66499000698567076326113426),(1729,1085491220020134100),(1730,1139544862318485692),(1732,8634058098081557733406),(1735,139104060121269),(1736,990912328639144093),(1738,13355929156955920621615),(1739,1058466322915647630),(1740,131957033410728),(1742,96768768434215),(1743,123159664853081),(1745,7896134288640320413774),(1746,139100570378413),(1747,96768768655499),(1748,1013430876934668495),(1749,132503232192680),(1750,16174710961),(1752,128104850071694),(1753,968361341395034254),(1754,8634058125027780444298),(1755,1040430481714544807),(1756,8634098642579275219111),(1757,9298167934925336166493),(1759,594278926599015239825683587153),(1760,7600878300365559554063),(1762,128657693171867),(1764,66194370797589734380724246),(1765,13208386729564038815782),(1766,1058466322848104590),(1773,8744810635517526139046),(1774,130305752514731),(1776,990912328974688403),(1777,1085463728604979342),(1779,2066283055127776673814),(1781,108202698242195238399959087),(1782,96768767614991),(1783,139104395657389),(1784,1085494517279613073),(1785,4746653365566915461945481910894726),(1786,70730646913613845308473515),(1787,510087819961685794521800114310),(1788,1139543212648112304),(1789,8855364983771751915550),(1795,113811198722191),(1796,9335106458522226229425),(1797,1058466322848489614),(1798,1292565532004139034),(1799,9298240006267967209642),(1802,13355924648408021327914),(1804,10552357352165933776987),(1805,76171219020333936411238600),(1808,72846488553454369823391887),(1809,8633923006042299809964),(1811,8486322008206566809616),(1817,1139540463198101692),(1818,8855450562615200546984),(1819,846779545692487814),(1820,1062978719843836079),(1822,73450877460084016599351430),(1825,65893947393870761792094364),(1828,1837521980254421017),(1829,15090724712026491559950),(1831,1085463728806281351),(1832,1058466323049701515),(1833,1085463728873414798),(1834,833265998702641309),(1835,9335142488417951441051),(1837,14020088509750865256508),(1838,98967791943846),(1841,8855148803289835233310),(1843,120410617364555),(1844,114363102224523),(1845,127005338452137),(1846,8080516174183870578843),(1847,7932942221043364503687),(1849,1058472918575866025),(1850,11437499272096421175318),(1851,1139513522210095258),(1852,1085463728873611399),(1853,8486430115490425069607),(1854,289703964160411537646645993478),(1857,8265123242997524987979),(1858,8633913996085943459883),(1859,70729023428980979902242951),(1860,711654509138894875),(1861,1288072926217814033),(1862,4746653355894328173782950527434919),(1864,8855473083357954695207),(1865,24181431311148993462222862),(1866,1630433370859986986),(1867,126456051392551),(1869,1085495067438088337),(1870,11437373169657520111647),(1871,10551803352778528759833),(1873,1288072927291629590),(1876,74055635761024430757281999),(1877,6125867125761287662362824324538382),(1879,1085463728873529489),(1880,792729753027199111),(1883,1824026575072108616),(1884,76171219020335034714685615),(1885,1837537373954220104),(1887,1914089222441812010),(1888,12987070839973862924305),(1889,932341891634380939),(1890,1058466873409659027),(1891,70729798237268071574225031),(1892,1058466322915647623),(1893,4722848401019082522671),(1894,1751932692720738310),(1895,1085497267669303441),(1896,45195374578215704483748420151943479302),(1897,8486515704233438339277),(1898,792729753094307879),(1899,1751930493697449994),(1900,576514084724932637),(1901,112443752373284640605503538),(1902,1396207697464320050),(1903,4722884455657577725994),(1904,4722884429816101527578),(1905,1139531664621772981),(1906,9335137971074227364009),(1907,1139531664621740208),(1908,12987435648588190589020),(1909,108816532138533191453835302),(1910,132505983983792),(1911,132506722099345),(1912,6288294709540321106910483858055195),(1913,1072128615400135867292757213198),(1915,7504798597241389314228625806295080),(1916,1823983689688825871),(1918,1139543212648169648),(1919,510087517066062512721049673750),(1920,1085495068646301872),(1921,1771099123350428106766),(1922,1058470171944542347),(1925,123323641973908741550309414),(1929,9298140897930449190966),(1930,1085470876437438617),(1931,96768432914478),(1934,932341891634348167),(1935,96768164479022),(1937,932341341543014539),(1938,932341341542989959),(1939,1288108114348269599),(1941,138548934877277),(1946,1292580927314640918),(1948,8560262142083443318919),(1949,8486340029207381065789),(1950,79167991570447),(1951,139104396091498),(1952,139104126632042),(1954,2951834874649078054929),(1955,9298140877039728304144),(1957,8486322025807343861928),(1958,287236849089221411937397956634),(1959,510084495378747827149696221318),(1960,32038674240282247750041606),(1961,8043744286519219970071),(1962,1360181098864492558),(1964,981871590655615111),(1965,134702188298408),(1968,12175328513094859710491),(1969,9298240005716868702286),(1970,9298244509318241558704),(1974,108203104088588605979025455),(1976,1288061931101593614),(1977,139104463233197),(1978,126454105686044),(1980,16980091048),(1981,1139544862251368629),(1985,1080963428250927248),(1986,7600896314764337471503),(1987,10552551020138882097206),(1988,6862891436128740794384),(1989,28110587807869520008265734),(1990,1058466322579603590),(1992,1135039612953878697),(1994,1139543212648358057),(1996,119859249930267),(1997,119857304256528),(1999,1288114707659669518),(2000,2351232),(2001,9298086840441269624910),(2002,9298239962829606887517),(2004,9298122867041077305433),(2005,72846488427326089177825432),(2009,927828395193393167),(2011,6775072594738679978593589918031886),(2012,126454374121488),(2013,78623671574554),(2014,76473450479738993033724076),(2015,76473487400253688972263598),(2019,1286168),(2020,8855328947281171587153),(2023,113259361722383),(2024,4722848400468722704410),(2029,12766142253354638237722),(2031,4722884447410435317786),(2034,1843230),(2035,128650578813027),(2036,995415378242396298),(2037,8929070911222122463402),(2038,76473450488742895968469198),(2042,4746541936150385604222394355376183),(2043,1288055334031802385),(2044,40213568903309280098977600626853298311),(2045,12765664863547799822362),(2046,576508584750473230),(2050,7600810746377189580938),(2051,995415378242396315),(2052,1932092074401251350),(2053,576508584750473242),(2054,576504186167091226),(2055,123707540848656),(2056,10551947467966604615705),(2057,1085497266461343889),(2058,1085494517749383337),(2059,102815746990234),(2060,12550791341),(2062,576519582752784426),(2064,12765583798203610259485),(2065,1040445325121503367),(2069,1139540460647653546),(2070,9335137998015013806255),(2072,9335137995815923720368),(2073,574474002033364376239985836209),(2076,16174686254),(2077,123709420912663),(2078,1504313881341321230),(2079,12175256457150223441930),(2080,4888642614005963576724028493488272),(2082,1053969871657287846),(2083,68725986951197),(2084,576509136654090262),(2085,4722830402015615115286),(2086,1022415533516382378),(2090,76473487395749536770498732),(2092,8855419042361449373723),(2093,133605696577665),(2094,1139543212312363181),(2095,4722884429266077171738),(2097,37783174879836731571675161),(2098,1085494515534741673),(2100,846853145309220564801958363154),(2101,8634062628076712738963),(2102,1139543212648169641),(2103,51684530623402246461054990),(2105,1058448728514699406),(2108,3210102802481504575502),(2109,5608458770086332391440),(2110,1302556),(2112,126453568815128),(2116,626470203065373612714256285838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3433c8b251991 0xe2c56c83730c0a 0x175417a8ff50776 0x1f22171c2e10cb6) (w 0x143c49888ab1ad2 0x130426d811f075e 0x270c4918d9f0dea 0xb8c4ac86c50d66)) (q (w 0x224400688ed129e 0xe7471142e3927a 0x3a5c1718901064b 0x129c1e38217128e) (w 0x7cc0ec80ef0942 0x1dc0118297001a 0x10407682c91226 0x3be5f48e228083))) (q (q (w 0x1c740fc88d512b1 0x1bdc35486370c9e 0x3447686d111a2 0x24044a789471ef2) (w 0x1dc0208f7901de 0xc32077c0ed052e 0x3bc19386f7094e 0x10448980ed1ef2)) (q (w 0x203435481b08083 0x1de41aa83bb0576 0x1b244a382050baa 0x3de44a7865b0046) (w 0x3be00680ed11da 0x3bc0d8c6810d9d 0x28b483e4217801a 0x2244491811f1b3e)))) (q (q (q (w 0x180a171c00d11da 0x341c30683dd043e 0x163c03c8afb078e 0x3bc10b82e31262) (w 0xa5c00686810bc6 0x76402085691226 0xd0a077c0ed0592 0x1dbc3c08997177e)) (q (w 0x32b4260850f0fa2 0x81408f81f90d6a 0x251c4918d9f20b6 0x1dc01186c30d8a) (w 0x22447bc800d11da 0x85e16480ed03b2 0x240410fc7711c45 0x76410b895901de))) (q (q (w 0x3de403b8297001a 0x181477740ef81da 0x200443a8f6d042f 0x8143bd80df0116) (w 0xb8e00688ed05ea 0x1e3c26587db14cd 0x40cc33e43279732 0x27f457d860d07ba)) (q (w 0x2b1a1e6c00d0b1e 0x15a41e68931064e 0xc9e00688ed05ea 0x1a441fb84431cf9) (w 0x17cc30f86230d1a 0x2004408882f1eda 0xb8c06f8129024a 0xc9c4a382050baa))))) (q (q (q (q (w 0x244c00688ed05ea 0xb8e7b98e2281bf 0x1a042f180df1202 0x253c03b8023052e) (w 0x3bc4628f790082 0x1b1400f40df81da 0xeec0f48020864f 0x248c0fc836703be)) (q (w 0xc9c7bc86c520b6 0x265c5df8e9c8043 0x143c3e8876f0f02 0x1ad41028cad0982) (w 0x251c49181431b3e 0x1b0c362802103f2 0x1dc011829720b6 0x23147bc800d11da))) (q (q (w 0x256416480ed01de 0x13f40b5402181be 0x1ba41dd8cad048a 0x37e170800d0d82) (w 0x2bec28284fd1959 0x1b1436180df0cf6 0x240206fc2e1001a 0x35ec102838b15b2)) (q (w 0x181412289471aea 0x2d3c62c867b17ba 0x3be170800d11da 0x248c6cf828f1261) (w 0x22444a386c9079a 0xd541b489011326 0x18dc36083bb1c46 0x34476894f01de)))) (q (q (q (w 0x178c4ac82e103e6 0x244c020802101be 0x8c03b80ed0592 0x1a046974021852e) (w 0x37e1708c528083 0x248c20984df1261 0x16dc23389d302b6 0x1db44e587bb06ee)) (q (w 0x21d404782a70ece 0x23b4102847f0966 0x47446240ef801a 0x2bac08ec099011e) (w 0x34476820505ea 0xa3e04c88c482d7 0x248c01d808703b6 0x1b14302847f01de))) (q (q (w 0x5ac4ac8b4f0cf6 0x251c10282e108be 0xe2c00688ed18b2 0x253c06f839d1202) (w 0x21e07680230042 0x248c6f58b570b6d 0x1db43fd87bb0d8a 0x8c08e82a70ed2)) (q (w 0x23b410282e10042 0x227431040df801a 0x5ae361894681df 0x234c23440df81be) (w 0x405423f811d15d6 0x187c2ea89470c1e 0xdcc3c689c1164a 0xe2c1ce890105ea)))))) (q (q (q (q (q (w 0xb26170800d11da 0x15921e6caf72089 0x231427f81191f3e 0x76c37a84a91122) (w 0xec2c787bd03d2 0x117c1e4880308d2 0xf8e170800d11da 0x175415389990c3d)) (q (w 0xf8c49843eb840a 0x11fc0778413083a 0x251c3079015079a 0x178c164811d07d6) (w 0x21c31b80df12b2 0x253c010802305c2 0x21e00680ed11da 0x3de46ba89fd0619))) (q (q (w 0xd5417a8aaa81bf 0x7ec00f83bb1202 0xfac4a390450d92 0xffc7bc800d11da) (w 0x3bc20e893101be 0x253c010802308fe 0x16da164c0ed010e 0x1b0c4a382051052)) (q (w 0xb244ac86c51246 0x11fc00688ed0f3e 0x2402164c0210046 0x7c0fd82ad1ac6) (w 0x251c36486031246 0x27144ac85e307d6 0xa8c0fc87690d6a 0x1bcc62982bb05ba)))) (q (q (q (w 0x3de400688ed0592 0x107449880df07fe 0x84011847f01de 0x10240768087129e) (w 0x3bc20e893101be 0x253c010802308fe 0x144a06fc0ed010e 0x1ad435384c1055a)) (q (w 0x37ac3028c5d03f2 0x1fec3628923079e 0xa9c4ac876913da 0x177c4a3820507d6) (w 0x253c01080770046 0x3b4043800d11da 0x15ec46242ad81be 0x2fc19a81d306ce))) (q (q (w 0x1400380f301f2 0xde40ad8567120a 0x256417a86e90b2e 0x7c3618901181e) (w 0x104c20e86c91262 0x272c46b871f0c42 0xaec15187670eda 0x183433e8bdf03f2)) (q (w 0xf041e18a091196 0x117c03b8023052e 0x34476894f0042 0x37c07680871ef2) (w 0x132c2a742c9855a 0xc344918569079b 0xa8c15d867b0d92 0x2044407876f0fb6))))) (q (q (q (q (w 0xec2186c41d0c42 0xc3449889fd1ee6 0x253c01080230d02 0xab4164808701da) (w 0x37e1568af901be 0x1bdc2b4895b0a9d 0x22a4498841d12b2 0x7e44a788cb18ea)) (q (w 0x2402156cf7905ba 0x1bcc3548e23101a 0xa5c15689470baa 0x34476894f00ee) (w 0xaec15187671456 0x7e463a89590046 0x47406f863705ba 0x3b40438f790042))) (q (q (w 0xbd47118900855b 0x186c37986a90d1a 0x2564156847f1d26 0x7e43b38abd18ea) (w 0xa5c15d82dd0546 0x23b44a780770046 0x47406f8637001a 0x3b401080871ef2)) (q (w 0x47406f863718a6 0x8407680871ef2 0xeec0f5836a810f 0x36ac63a80df801a) (w 0x1b0c63c42ad98ea 0x346c0a183551e06 0x7ac07981dd066a 0x248c4e184c109ca)))) (q (q (q (w 0xdc58985990d8a 0xaec17281f90d6a 0xab43278077001a 0x8c010845f010e) (w 0x16c454242ad81da 0x31e404c873d0b42 0xcd40ee83550286 0x139481881eb01e6)) (q (w 0x248c00f89c30982 0x15a42cc859d0d8a 0x3435a80371626 0x8422f80770046) (w 0xab406f80ed010e 0x37c0434037810e 0xab677380ec81e7 0x196c74487d91e81))) (q (q (w 0xb26498802101da 0x236c47c8f8507d5 0x40c41648e2311f6 0x15a42c5859d0dd2) (w 0x8c14b800d055a 0x18dc010845f00ee 0x21c0ee80ed0c9e 0x3ce01b895901e6)) (q (w 0x22e2156cf3f01d9 0x2ca44708885091a 0x235c38f81eb055a 0x346c15187670eda) (w 0x8422f8023001a 0xaec0ee8637010e 0xab604380f305ca 0x174455486b9187d))))))) (q (q (q (q (q (q (w 0x3372164c58b1626 0x23d4431841d011e 0x7e416482ad11f6 0xaec172879f1c46) (w 0x18dc327864d01e6 0x3b403b8023052e 0xdc043802108be 0x23c0ee81aa81e7)) (q (w 0x3dcc71186f710c6 0x8422f8077052e 0x3cc01b80ed010e 0x304a0d5c08703da) (w 0x1c7c2c688b91d12 0xa8c3b3876d1456 0xeec0ee82bb1a36 0x15a42c586bf1b1e))) (q (q (w 0x1bdc64986f303ce 0x7b4010845f0046 0x1dc07682e3010e 0xdc07981ab052e) (w 0x20aa01bc0ed1ef2 0x3f9404340f38b7a 0x224424683488357 0x7ac153876d0e3e)) (q (w 0xb262468890855b 0x2944186c2f515f1 0x354c1a4c1cb06e6 0x24021d8c8910232) (w 0x272c1d881430692 0x3410282c90e8a 0x3cc0d582ad0332 0xe741d781eb03ba)))) (q (q (q (w 0x21c01080230716 0x237c29c41ab81da 0x13fc5869045150a 0x11a437a84130792) (w 0x11fc25a85cd08ce 0x117c006867d1a96 0xd5401182ad03f6 0x91416487491382)) (q (w 0x7ac17080990776 0x3b401b81ab0332 0x3622156c021010e 0x1bd407784ff168e) (w 0x352c31b864d08fe 0x183c62c90152062 0xb840ee88bf08be 0x22e407a895881df))) (q (q (w 0x4f459483eb0786 0x314c07b88b30c6e 0x117c03b82971c46 0x1d9c46b88bf03e6) (w 0x3bc45e8205054e 0xab445880ed0042 0xdc17081ab03ba 0x3cc011800d010e)) (q (w 0x8604381dd0042 0x231201bc1dd1161 0x7b40ee887500da 0x24040108a530046) (w 0xcbc71a83ba80db 0x3a7a043ca5303f2 0xde43c788910e3e 0x38347b840ed82c2))))) (q (q (q (q (w 0x3ce0f3889681df 0x79c455832700d9 0x379a036c02114a6 0xd544628d270286) (w 0xeec0ee81eb03da 0x664529800d0576 0x294c011822281eb 0xe2c07a8fe50042)) (q (w 0x79c4a3820500da 0x294c0cc86c30d8a 0x256401083271202 0x3d635a8f7a80db) (w 0x240406b82f501dd 0x6b2077c8ab0332 0xde43c7871f1fee 0xbd4529802301ae))) (q (q (w 0x840cc806d1202 0xc945298fe50047 0x8414b807703e6 0x1b60108a5303ce) (w 0x774462821f0045 0x1b47bc81eb03ce 0x1dc14b800d14a6 0x860108a450042)) (q (w 0x22aa011c3230775 0x1b6265895d17a2 0xaec1728bd310e9 0x2b2a03bc199148a) (w 0xbd455a895907a2 0x3d14233805904ba 0x186423f84ab1226 0x7b443a8199148a)))) (q (q (q (w 0x23140e487491382 0xe5c1dd40f783ba 0x176c2f7816a8357 0x6ac48082f512b2) (w 0x1fd407b867d0c0a 0xd5439a87170ebe 0x27143fd83450686 0xb0415e873d0e8e)) (q (w 0x22c08c80770392 0x77443a88c517a6 0x29140cc889103da 0x1de18a80210c32) (w 0x2c4c0cc8bb51261 0xea41dd8355065e 0x56c344819882d7 0x24046bd8aa506aa))) (q (q (w 0x5ae7f2889102d6 0x2f043068bdb093d 0x27547ad86ed1842 0x324c10fc58b0b3a) (w 0xccc6c282e518ea 0x840fb82970c86 0x90403b816b0752 0x1de03b816b052e)) (q (w 0x31d464981ed043d 0xea432183331b0a 0x5ae01081f7052e 0x59210fc2e51d9d) (w 0x88e14f829d03da 0xbd448083970705 0x278a120c19905d2 0x18d430184130792)))))) (q (q (q (q (q (w 0x244c369868d0ba6 0x56c03689310f0e 0x2af464882411586 0x1d14480873f1456) (w 0x231408c81c920c6 0x79c0ee88751156 0x840fd829703da 0x251c10181fd1122)) (q (w 0x257403b8199040a 0x1dc111868102d6 0x3fac0d5422382d6 0x23148318901072e) (w 0x19c40f381dd1156 0x22440cc800d0446 0x88e340816b12ba 0x13143d1852d020d))) (q (q (w 0x1a2c489805b0832 0x1b4c3c38d150e26 0x7340ad893105ee 0x2b0c1aa8aa500da) (w 0x2af439d81ab0bae 0x24043fa873f1456 0x1c5c0f887450e8e 0xaf408c81c920c6)) (q (w 0x22ac46282bb053a 0x79c0ee816510ea 0x8430c829703da 0x80c0fe8891062a) (w 0x1a044ae8199040a 0x1dc111805b8496 0x8144a38af902d6 0x18ba083c0770332)))) (q (q (q (w 0x251c361895900b6 0x5960108199040a 0x22ac462833b1399 0x6640f381dd039a) (w 0x17d40b241cd92ba 0x5960cc8205128e 0x18b4317841320dd 0x16e02d895883fb)) (q (w 0x119c0ee85b50f79 0x2b0c02d86310826 0x11fc25589131f9e 0x1b0c10f81650cee) (w 0x6641028947020e 0x16e03b802102d6 0x3862083c6c9003d 0x32143ee84a903ba))) (q (q (w 0x15a42ce84cb1156 0x1bd44ac89231262 0x21c36186c91626 0x3de40fb8297001a) (w 0x8144a381071202 0x16c52280770332 0x22c0a189b880b7 0x81443a88c5138e)) (q (w 0x251c15d82db03ba 0x7e429e86c30776 0x16c1b581991ef2 0xa9a03bc021001a) (w 0x256412582f5039a 0x119c20985dd0c62 0x12343a489d91382 0x22440cc81dd118a))))) (q (q (q (q (w 0xdac677890118de 0x244c047847f001a 0x21d416e867b0956 0x16c0fc8647043e) (w 0x16e03b8a450042 0x92c4e0903d0c61 0x814745873d0e92 0x346c4a3887508fe)) (q (w 0x316410f867b1226 0x291417080211566 0x664462811900b6 0x15a45ac40779122) (w 0x1a0437384390d9e 0x176c34281b90c6a 0x3dc77583890ba6 0x1d7c3fa88051502))) (q (q (w 0xba439a871703ce 0xd5c4ae82bd0496 0x2f4c39e834506aa 0x344a3820513d6) (w 0x16c32d82270c32 0x291403b86450c6e 0x27143a28a010042 0x4640e487470ff6)) (q (w 0x117c4488199118a 0x16417a8756810f 0x1cf41a28357057a 0x8430c89eb17a6) (w 0x4640e48747138a 0x39d417b8f5081ef 0x9f4124835518e2 0x16406880cf0066)))) (q (q (q (w 0x80c0fd81190532 0x22ac68a8b6282cb 0x329400480310066 0x1b4498819513be) (w 0xbdc480839b0712 0x89c17482ed05ea 0x1cbc3a28a2b148a 0x66408c81c90e92)) (q (w 0x1c4a019c9231122 0x1964267879b0832 0x5ae34685b90d22 0xaf40b586270065) (w 0x30c1e581651526 0x180c36485d31246 0xf2407b81fb0406 0x256423384690826))) (q (q (w 0x405430786c308fe 0x3443a80c1010e 0xe2c1138619052e 0x191409e84eb0786) (w 0x2914170802100ee 0x27143a28abd00b6 0x1d244e0872f0e8e 0x66446281190392)) (q (w 0x3d62019c45f1122 0xf241c4896b15fe 0x92c1a285f105d2 0x79c18582051502) (w 0x29543028245128e 0x27143fd84ab1e02 0x72401987471226 0xa5c46281190116)))))))) (q (q (q (q (q (q (q (w 0x7b443a88910332 0x84522805b05c2 0x29cc480403383ba 0x30ac313815b14de) (w 0x1b40fd89310c06 0x25641e4841301ee 0x244c3618f4508ce 0x4054307847f0956)) (q (w 0x4f41e1822703ea 0x1d1451580770c8a 0x4640e487491382 0x3449181e70332) (w 0x21d40ee88c50116 0x2914170803303da 0x1b6010889100b6 0x1de1028b890685))) (q (q (w 0x1d1c4e2806d128e 0x22c0cc81190392 0x224401981dd118a 0x16c17081ed10ea) (w 0x271403b406d948a 0x66408c81c90e8e 0x23140368ac10116 0x7b443a803303ba)) (q (w 0x16c522889105c2 0xd342b48aba8067 0x12f449881770996 0x1b2449186c312b2) (w 0x7d408c81c90e8a 0x31c0838f951202 0x16c0198fe50116 0x66444881ad0042)))) (q (q (q (w 0x29ca03bc3b700db 0x2314045833901ae 0x248c4ac811f03ba 0x41c48086c90d86) (w 0x1b41d781991122 0x7b4019887500ee 0x2f4c162895480db 0x7b40ee8875118a)) (q (w 0x1b40cc8947040a 0x2b3c1ce8fbe80ef 0x21e1708c17186e 0x1b404380771121) (w 0x8414b805b0066 0xb94809403383d6 0x132c1418aba80b7 0x315c3a281770252))) (q (q (w 0x11442fa89ba80db 0x361428289b7078e 0x3e547bc86430dee 0xcc51b802114a6) (w 0x1dbc4e08fb680ef 0x11fc15d882f105a 0x3aa4489811d1196 0x1bdc28280770c1a)) (q (w 0x30dc16e81f918ea 0x3e547bc8d850c86 0xcc5298a370042 0xbd40838900810f) (w 0x1aa400688ed0d1a 0x7e463a89591b0a 0x3e547bc8c3705ba 0x294c0108a370c86))))) (q (q (q (q (w 0x7f2043c0870066 0x244c08e80870ba6 0x18344658ea908fe 0x14140fc8c7500ee) (w 0x30dc6c282bb05ba 0x190c7ca8f790dee 0xcc5298021146e 0x156c2a9893080ef)) (q (w 0x1d9c5058a2b02b6 0xb844cb8f5b04de 0x36142b482bb05ba 0x23b414b86f7186e) (w 0x1dc4a38643001a 0x26ec2098aa70496 0x840198a3714a6 0x21c1ce8288810f))) (q (q (w 0x28dc5298021052e 0x2e5c2a940878066 0x1d04498816d06ee 0x178419389010ad2) (w 0x200439082e10716 0x18142f787ff0fb6 0x843218f79169e 0x34476820514a6)) (q (w 0x1dc4a380870ba6 0xcc51b83af1156 0x23c7aa86308183 0x2bec43a891319a2) (w 0x30458486b30966 0x18142f788010ede 0xb848368b4f1bf2 0x8451b86431ef2)))) (q (q (q (w 0x23b44a3820514a6 0x17842e9800d0066 0x36b2060c077010e 0x17840608c3718ea) (w 0x28dc3218077010e 0x86010803314a6 0x236452982d718a5 0x1d4c4ac40338042)) (q (w 0x367c4e1811f1202 0x344768923003e 0x13f449886c91122 0xd5461b83c713fa) (w 0xcbc06e864d05ae 0x193c0fc8f151442 0xcc529802111b2 0x4643d2890080ef))) (q (q (w 0x7540db88c51cee 0x23b44988c51083a 0xb5c61b894f001a 0x236478a889101ba) (w 0x21e2b48a530042 0x2da42608a1b14f5 0x47c17a8e8713ca 0x367c4ac89011bb6)) (q (w 0x1b243618b4d1246 0x244c043859703de 0x37c4306867d094e 0x30dc00688ed00ee) (w 0x374510835505ae 0x193c0fc8f151122 0x294c01088d90066 0x7e4510832f0dea)))))) (q (q (q (q (q (w 0x8446c80330c9e 0x3a346ed407794a6 0x21e01088d9001a 0x341128d711429) (w 0x30601088d905ae 0x306c03f81cf0151 0x187c40884a90182 0x56c2748eed0baa)) (q (w 0xc9c5058a0712b2 0x3d2c1258087003a 0x3741978077128e 0x253c510800d03f2) (w 0x8446c82d7186e 0x294c019864f0c6e 0x6dc0e781ee80ef 0x26bc238803a81ef))) (q (q (w 0x144b786ff0a42 0x3bb407b8d571416 0xc9c00e8a21001a 0x236416b867d01aa) (w 0x60c0f740f78042 0xba405c8f1d1416 0x1aa435f868d0076 0x202c53880f70dea)) (q (w 0x3544a385d50c3e 0x92c11e89590622 0x34dc11b83270cfa 0x7d4772887f048a) (w 0x253c019863700ee 0x294c16b8a21186e 0xce01088d9001a 0x2d1c05e87051ff1)))) (q (q (q (w 0xf142e881450956 0x1afc58b8a19198a 0x34193823d1b4e 0x2ebc0f381ed03ba) (w 0x281c19780df046e 0x8446c83bb0066 0x3c74527891280ef 0x30c08781010012)) (q (w 0x1b14359819b1246 0xba44e0855f0d86 0x1d243148cc512b2 0x1bd403f80ef01da) (w 0x92c08c8b5f0dee 0x231445582b71b4e 0x34dc0cc88911202 0x37c7728d79046e))) (q (q (w 0x7ac1dd81dd001a 0x8446c81e703da 0xeec77180770066 0x3d6408a8f4e80ef) (w 0x34d430a80c100ce 0x7436480fd154a 0xc8c01088d9048a 0x290c2fc80868183)) (q (w 0x19ec12281f90182 0x7b40ee8c370cfa 0x340f58a6903ce 0x23642e685cb0776) (w 0xcc03b858b0042 0xcbc6018c74810f 0x40479c80088183 0x30406f810f048a))))) (q (q (q (q (w 0x1b1413a80c313aa 0x29a415b8da70566 0x17342cc85cb001a 0x7ec2b489f10982) (w 0x66c17481631bce 0xd0448082f512b2 0x24c48088747138a 0x79c45580770b16)) (q (w 0x224408c83bb06aa 0x231401088d903d6 0x3060cc803303ba 0x9a468e86551359) (w 0xba4060801d1606 0x40443a389c50682 0x231445589310232 0x162c04381991122))) (q (q (w 0x29a403b85990b36 0x7741aa81eb03ce 0x8446c800d0776 0x2b6c30f40778066) (w 0x1d142d488d71262 0x244c61380cb011a 0xaa4505908902b6 0x3d6c2ea824b0556)) (q (w 0x17fc63f894f16ba 0x21d436289590bc2 0x74364894705aa 0x231408c81e71156) (w 0x7ac448819903ba 0xcc16582cf03f2 0x8446c807705ae 0x1d0c7198930803b)))) (q (q (q (w 0x1a344f3850900da 0x4645af8745157a 0x256417a81dd118a 0x3d445586a90d72) (w 0x6640f38c7f129e 0xb3c0fc81eb1122 0xb5c00e89010596 0xcc01088d900ee)) (q (w 0x19a408483aa810f 0x2eec31b85e9009a 0x8a40f8862f1dee 0xd04125827b0ba6) (w 0x2c7c346868f068a 0x2af44e28a5b06f2 0x1d244aa873f1396 0x35c5af87450e8e))) (q (q (w 0xbd445588c50232 0x1ad44ac81e703ba 0x66415d86d10d52 0x224418a82d510ea) (w 0xb2c16781f903d6 0xb5c00e89010066 0x186401088d900ee 0x92c5ba404d810e)) (q (w 0xbd403683791246 0x1641008bba80db 0xde41ba834504f6 0x27143a289cb0042) (w 0x16608c8b5f0e8e 0x1bc05e845f16c9 0x1c58382b9088a 0x174c31381af000a))))))) (q (q (q (q (q (q (w 0xcd43538103021a 0x1044266805905d2 0x1b1430989471246 0x1fec03689590d86) (w 0x1304209873f1396 0x2f643d287450e8e 0x1734462811916be 0x340ee83b90b96)) (q (w 0x1bcc30c83150332 0x21c4ea85990ad2 0xb3c0fc81eb1122 0x5b416a88750596) (w 0x240437a859d1156 0x1345898931003a 0x236403b82d70066 0x20f4529401d8042))) (q (q (w 0x2e446240338b36 0x2404529841f14c2 0xebc1c5802111b2 0x13603f801d073a) (w 0xe2c02681dd0625 0xcc03f839d075e 0x294a019c01d0dde 0xcc026c7410b16)) (q (w 0x13400e4033803a 0xce1258032809b 0x7e45298db11a9d 0x236400e83a9075a) (w 0x6cc3a240598042 0x23140b687f3011a 0x240443a89311122 0x77447683131156)))) (q (q (q (w 0xcc026805903d6 0xebc1c5800d0496 0x742b48619073a 0x11cc68f40338042) (w 0x13433c89d714a6 0x18c40fc823b0472 0xea41d682b3056a 0x7401088d90dde)) (q (w 0x231403f841e80db 0xe2c02680591202 0x7b4125839d075e 0x74036803303b6) (w 0x13634989588067 0x30240b68f4d0c5a 0xe74480838b1262 0x190c00688ed003a))) (q (q (w 0x502036c6a914a6 0x310c25d8cd10d32 0x294c3218b0900da 0x388425d406d81aa) (w 0x190c77e8c0b0bc2 0x1b4455406f9bf2 0x35403786c51246 0x294c77e8df91f2a)) (q (w 0xcc0fc83af00b2 0x16600e83a9075a 0x7744d287051b01 0x87c6628db10bc2) (w 0x353c7ca8ab3159e 0xebc60b8b090c86 0xeb401981f9073a 0x236402c801d0752))))) (q (q (q (q (w 0x2fd4378406d8042 0x198c3308ed080df 0x24c203bc5ef160e 0x335420984c10aaa) (w 0x1dc2e986350d4e 0x3424489806f0dd6 0xad40fd807f12aa 0x92c4a389230566)) (q (w 0x1b1417482f305d6 0x25641ba83770d86 0x28ac3fd872f1382 0x1d1c3a48a731396) (w 0x46474f81610e8a 0x7740f688c510ea 0x3447682270716 0xe7448083af1156))) (q (q (w 0x1640f5806d1122 0xea41d6803303f2 0xedc01088d9003a 0xedc00e4033803a) (w 0x1b67bc801c80b3 0x1fc55a83d50035 0xacc15a892303f6 0x92c12b82510d8a)) (q (w 0x1d1c4e5837706ea 0xb9c0b081c50e8a 0x251c4488875118a 0xebc1c588ab129e) (w 0xcc3618227003a 0x1b40f581dd03da 0x6e02c802111b2 0x2314173816107bd)))) (q (q (q (w 0x741d781dd1156 0x6c4ac805903d6 0x39418f8ab68037 0x1a3400b825704a2) (w 0x29c42f9861f0d22 0x1e343c587fd164a 0xe2c58f8a23144a 0xbd40fd8637044e)) (q (w 0x84c4a3894f0baa 0x294c63086791bb6 0x236402c8033073a 0x6c00e8f790042) (w 0x1de0b088aa80db 0xebc592861f0052 0x1754019801d073a 0xc7c38b8836810f))) (q (q (w 0x1a44346825109e2 0x21c3c6882d06e6 0x175400e838b0da2 0x13042b28930810f) (w 0x187434884130a9a 0x21c40c8811105e 0xbd42ea806d02b6 0x18dc113894f0716)) (q (w 0x376c10989470d82 0xe745298c610cf2 0x8446c80590066 0x1b600d801d1ef2) (w 0x2f9421d80ad0569 0x231467e8563094e 0x56c0b681611262 0x256433e84590d82)))))) (q (q (q (q (q (w 0x3de4630867900da 0x8446c805914a6 0x6c455839d0066 0x244a043c01d075e) (w 0x28141638ab50112 0xddc125825704a2 0x143c3e887330e42 0xba417586a70982)) (q (w 0x367c43a811f144a 0xe2c0ec81db1122 0x11fc1138a39129e 0x36e40fd86eb0cfa) (w 0x3de463086791bb6 0xeb402c83a9073a 0x1b144918033003a 0x6c529806d12b2))) (q (q (w 0x226043802111b2 0x94428983d51569 0x1a9c1bb84c104ae 0x1d1c17489cb13da) (w 0x4a43d08a250e8a 0x248c0438089118a 0x251c03689590d8a 0x376c0fd8db90426)) (q (w 0x89c63086790dd6 0x8446c8a531ef2 0xe741d483ad0716 0x6c4a78059003a) (w 0xe7448081990066 0x26a44a3401b803a 0x11fc36186c51e8a 0x91473a867d12b2)))) (q (q (q (w 0x24040f38a8106aa 0x28dc0f5819905ce 0x8446c8a4505ae 0x3c04489401d8036) (w 0x21d4540801d048a 0xb5c51b81ed03ce 0x8446c801b148a 0x28dc7f28747138a)) (q (w 0x77451b401d8036 0x320c1a240338036 0x9a40fd80271bee 0x13246b58f0115fa) (w 0xb9c3a389c503e6 0xb5c0f58033118a 0x66401088d9148a 0x6c51b801d03da))) (q (q (w 0x17c41e789e680b3 0x18143a387fb0bde 0x261c134894f128e 0x8446c800d05ae) (w 0x291402c860f003a 0x277c2b1406d8036 0x188c70a84131262 0x158a043c01b146e)) (q (w 0x107433d89311696 0x3d14235847f0826 0x7cc03680870bd6 0x1d244e0874511ae) (w 0x7ac01988c505ce 0x28dc0f688750332 0x36c403f89470c22 0x914510837d0496))))) (q (q (q (q (w 0x183c4c38269129e 0x1640068a4505ae 0x6c00e802111b2 0x1b61d98b928067) (w 0x20845a58ca5171e 0x12ac55980091036 0x9a401989130dae 0x183c11d89871b4e)) (q (w 0x3400e80590c22 0x6c52282d7146e 0x760f9802111b2 0x231403f82e70391) (w 0x12ac78081dd18ee 0x28dc0f58199001a 0x236400d8a4505ae 0x3a2a019c01d0042))) (q (q (w 0x77443a88c505ce 0x28dc0f5819903da 0x6c0198913003a 0x244c2558c7a803b) (w 0x28dc006807f011a 0x236400d8a4505ae 0x2a444e840338042 0x1e5c1ec89771246)) (q (w 0xd42f2820d0eb6 0x55c30a822b0072 0x224400e852314ae 0x3eac78084ab0e76) (w 0xb5c0de81e71226 0xd0c01088d9148a 0xcc0e48747138a 0x28dc17381ed10ea)))) (q (q (q (w 0x11d201ac01b0332 0x17445a58629153e 0xd0c0fd82b3006a 0x7243a389c5003a) (w 0xb9c0f688750066 0x6f40f38fab0332 0xb5c51b8f010956 0x244c01088d9148a)) (q (w 0x1b0c7a540358036 0x418c1bb89590496 0x24044ae838b02c2 0xd5451081ab1156) (w 0x7400681f7006a 0x7243a289cb1122 0xb9c0f688750066 0x291416b81e70332))) (q (q (w 0x6c51b802111b2 0x7e414880de806b 0x244c7d580350073 0x8446c8a4505ae) (w 0x28dc0f381bd003a 0xe451b40358036 0x236400d8a4505ae 0x3d2a01cc01d0042)) (q (w 0x291416b800d192e 0x6c00e802111b2 0x79c03b81ca80b3 0xb9c0f688750066) (w 0x1de00d8199146e 0xacc0fd830d0689 0x240403b824b1e96 0xb5c006838b072e))))))))) (q (q (q (q (q (q (q (q (w 0x7401088d9148a 0xcc0e48747138a 0x28dc17381ed10ea 0x248a043c01b0332) (w 0x130436289470d2a 0x189c4ac86a70d86 0x3744808ddb1cea 0x7ec01a82b3065e)) (q (w 0x21c51083550686 0x7243a389c50072 0xb9c0f688750066 0x291416b8199146e) (w 0x22601088d90036 0x1b0c3648c011261 0x2d2c31083c5083a 0x9a4551894f0cae))) (q (q (w 0xacc1258be50112 0x28841aa834303f6 0x18dc01c81f7010e 0x8446c8a4505ae) (w 0x27143a288d7003a 0x21d401981c90e8e 0x66451b82e703da 0xe601a845f0036)) (q (w 0x1c1c49183cb0ee9 0x24c417b801909ae 0x105c63883430a0e 0xcbc19689d30842) (w 0x28844a7895906aa 0x32fc13486c303f2 0x1d1c4e2889104be 0x17342e7801d149a)))) (q (q (q (w 0x7243a489c108ce 0x3d1437684eb0066 0xb5c01c867b08fe 0x21d401088d9148a) (w 0x66451b82e703da 0x2be200cc0350036 0xe2c51083551cea 0x92c00c890100ee)) (q (w 0xcc0e48747138a 0xb5c01c801d149a 0x21d401088d9148a 0x66451b82e703da) (w 0xe433c80590036 0x236400d8a4505ae 0x6c51b81eb0042 0x6600d8a371fca))) (q (q (w 0x24bc80e401b9f42 0x92c134894f0d8a 0x2dc23e8413128e 0x32ba00ec01907ce) (w 0x148472b855d06ba 0x32fc3cc838314b2 0xc16b82d51406 0x2dc5988bc308fa)) (q (w 0x141f38f250056 0x2e0c0d0401d803a 0x2dc00280030fee 0x1be44ae402187ce) (w 0x1a3431b86db0d52 0x21445388b250c3a 0x3b8400c838b109e 0x23b44ac82f50baa))))) (q (q (q (q (w 0x253c6e28ba30d8a 0x11f4209815b128e 0x6448083e7016e 0x255200ec01d0042) (w 0x1dd416b85ed0c0e 0x32bc15b84f10792 0xcf403f868d0d22 0x17544988b6b0fce)) (q (w 0x253c4278a710ff6 0xf244c781fb0032 0x1f9c76b807f195e 0x407420d842316d6) (w 0x253c36289590baa 0x251c0ad824b04d2 0x22ac4768a17118a 0x240c9893102fe))) (q (q (w 0x8600c86c90df6 0x71c006807f1941 0x1794002897b0e3e 0x6240ad8019118a) (w 0xd680588ec8067 0x251c36486cb1246 0x56c0c488c50066 0x6c3d040338032)) (q (w 0x248c01cc8ed0037 0x2436488c50436 0x1660ad9023142e 0x640ad800d0069) (w 0x263c6b0894e806b 0x7ec1e489590bc2 0x1bec15c8c9d0d8e 0x644a380b100d2)))) (q (q (q (w 0x7401a892280ef 0xd602c80770012 0x1fc05c81c91189 0x1de4c088c480b3) (w 0x1bf2043ccbf070d 0x3063c080898032 0x32fc1c182e9068a 0x23cc0fd800d11da)) (q (w 0xaca043c0870066 0x2dc00480330702 0x22aa065cb311e46 0x2cb43f38853074a) (w 0x14ec546893d1262 0x22440ac85230a6e 0x3fc09481191246 0x16206bc01901e2))) (q (q (w 0x35c1a2877f0e3e 0x33041c482e919a6 0x2e4462807f1a6e 0x24019823903f6) (w 0x23b47918b31016e 0x21a02cc0cb041e 0x3d2c36489230252 0x23b43a5828d118a)) (q (w 0x32441828cd303f2 0x1c0198cc10712 0x22019c059000a 0x2cbc76180cb816e) (w 0x32441c381f9051a 0xd206bc03300b2 0xb5443a40358066 0xd601a80d681bf)))))) (q (q (q (q (q (w 0x23b4043811f02b9 0x408c00e82191246 0x23147038a170572 0xcc02c80d7006a) (w 0xce6488e5c803b 0x2b3201ac9f51d15 0x21d401a80598252 0x7ec1128235013a)) (q (w 0x244c17f88c50066 0x23b46488681003a 0xc1c482e915d2 0x253c3dc89308067) (w 0x79445540358032 0x28c30b8980810f 0x46400c801d197e 0x27647688c51122))) (q (q (w 0x28c49e86bd208d 0x7ac455895d1cf2 0x2741cd839d197e 0x2765748387003a) (w 0x27450182b1197d 0x32441c380331356 0x345fc40338712 0x2761c380050066)) (q (w 0x35cc6bf40a39c6e 0x1aec36c895507a6 0xba44278a710d1a 0x2c942ea841d0c3a) (w 0x257206bc01910a2 0xc0448980d713ba 0x25644a3809d0012 0x24c206bc01d0066)))) (q (q (q (w 0x3fc4a780d714f6 0x35e00e809d0012 0x15a437786e512b9 0x11ac1e789231bc2) (w 0xa440fc907300fe 0x357c71c84130c6e 0x1eec42080d71ac2 0x251c489897b1306)) (q (w 0xc0401985e1003a 0x28c1c5809d0012 0x345c6409d8032 0xce1c48033013a) (w 0x276648845d070d 0xe1c0fc828d2099 0x39cc1348c910712 0x7e431f82690066))) (q (q (w 0x2761348c91013a 0x9a404e8e730065 0x28e0598a16813b 0x28c462815b1f75) (w 0x2b5a04ec019013a 0x229206bca7b01fe 0x7c03840ed8916 0x7740ec84e1127a)) (q (w 0x3b401a8a7b03aa 0x28c489800910ea 0x2e405980ad014e 0x28e00c809d00fe) (w 0x23b42708ffd1245 0x1c53d8019001a 0x28c462807f0326 0x46407540a7813a))))) (q (q (q (q (w 0x344768b6d01d7 0x244c0538d6f10ea 0x3b600c80a3118a 0x1c7c2d98bcd1755) (w 0x21444bd85691382 0x3b449e848b141a 0x21d448988c500fe 0x6405180a71ade)) (q (w 0x3b60f082e6814f 0x20ec4a384f71839 0x1b1c4ac84c70d96 0x1c1c3ba80ed11da) (w 0x2eac00b88ab02ea 0x1c7c49e846b1986 0x121c24584831382 0x21444bd8b6d17ee))) (q (q (w 0x253c498841d006a 0x28c462807f0032 0x3b6053809d1226 0x2cb2077cc5b12b1) (w 0x15b43ba883b09da 0x71c00b81750e0e 0x12044e0871f08d6 0x21444bd8981090a)) (q (w 0x28c462807f006a 0x253c0538931083a 0x35bc06d8913013a 0x5e00c80ed10ea) (w 0x25ec38f8cc3010d 0x6449e88751262 0x1fc05380ed002e 0x1da00bc0a3118a)))) (q (q (q (w 0x248c09480358032 0x1b1436388ed118a 0x260203bc0a300fe 0x29e09480878032) (w 0xd4c1b2835f03f1 0x46c4768891060a 0x22aa06dc1110252 0x181c08587a31c96)) (q (w 0x130427889550202 0x1814348868d0cfe 0x11c42f985ed067a 0x2dc004807f0792) (w 0x46444881110162 0x18e4505895c81db 0x128426c813081eb 0x11d407a895516fa))) (q (q (w 0x224401082ab01da 0x1fec36688ed0232 0x25ec38f884f14e2 0x187c22186370826) (w 0x175480e8851164a 0x248c364894712b2 0x2c405b800901b6 0xabc05188c504be)) (q (w 0x92c04e894f00ee 0x3b600c8017003a 0x159c498854d038d 0x3b417480ff0d22) (w 0x4074538871f0826 0x251c2ea884f12f6 0x248c36680210d92 0x23144a7807f01b6))))))) (q (q (q (q (q (q (w 0xabc12f824b0146 0x2c405b8009003a 0x27403b8959002e 0x28c46289810032) (w 0x1a1a010c01900fe 0x260c3c48b331082 0x6480640778032 0x389c0478e7a813b)) (q (w 0x76c14789128147 0xc0c4ac40db9f9e 0x3d635b895881db 0x256207bc6b512b1) (w 0x1a0435f40fd8d4e 0x40e4d589588203 0x2562084c69b12b1 0x1a844ac410b8d3e))) (q (q (w 0x43e340830e821b 0x256208ac0190b85 0x1a04273411d89b6 0x51627189588263) (w 0x19aa0abc6a312b1 0x6433341598032 0x59600c86e482bb 0x1b8a0b5c0190b89)) (q (w 0xc244ac417f8032 0x66e00c866c8307 0x2a620d0c4df12b1 0x1a042f041ab8d02) (w 0x6ce00c8b2c835f 0x1f820dbc0191701 0x1a0459141cb8032 0x78600c8982839b)))) (q (q (q (w 0x2dca0fec019109d 0x644bd42018032 0x83e00c88508407 0x2daa10cc01916fd) (w 0x6427a421b8032 0x88e3578958843f 0x2612113c0190779 0x1a045fe422b8032)) (q (w 0x8de3408b8c846b 0x263a11cc68109d1 0x15144ac423d8032 0x9263408d568483) (w 0x319212ec0191419 0x64765426f8d02 0xa0e00c8ed884fb 0x33aa147c0191dbd))) (q (q (w 0x644fc42918032 0xa1600c82848533 0x2e2a14ec0190b75 0x642d542ad8032) (w 0xb1e00c8ee88563 0x3b82164c68114dd 0x6464a42db8032 0xbde34088a885db)) (q (w 0x266a181c65112b1 0x1a047b943058032 0x5e600c81788613 0x3bfa185c0191911) (w 0x1a04138430d8032 0xc3e00c8b7084e3 0x1daa0a0c6810281 0x4bc4ac43118032))))) (q (q (q (q (w 0xc4e3408bf8825f 0x256218ac0190fd5 0x1a0465843239c7a 0xcb600c8fde864f) (w 0x30320c0c6810301 0x1a047f543358d02 0xcee00c8eaa8673 0x417a19ec6811679)) (q (w 0x8844ac43418032 0xd2600c904a8443 0x40721a6c0190fcd 0x6454443538032) (w 0xd9600c86de86bf 0x101a1bbc6810899 0x646e443818d02 0xeae00c9048874b))) (q (q (w 0x1e2038c01900e1 0x6406940798d02 0xec600c8ce881a7 0x4e21d9c65312b1) (w 0x1a0448241398d02 0xef600c8b448773 0x3f421e5c0191091 0x644d343d18032)) (q (w 0xf6600c894c87a7 0xfea1f1c0190ee5 0x643db43eb8032 0xff6268895887f7) (w 0x28d21ffc79912b1 0x645d944018032 0x101e5cd8958880b 0x2d9a206c6810dfd)))) (q (q (q (w 0x16444ac44118032 0x643408ba0882f 0x106e00c8bd68833 0x2fda20fc0190f65) (w 0x6402944218032 0xe4600c839080a7 0x2052214c0190bb1 0x1a0482a442f8032)) (q (w 0x70e0e189588873 0xbba222c6810fe1 0x1a0422542ef8032 0x6600c805c8897) (w 0x256202ec68105c5 0x974202406f80de 0xd8c49e42e39262 0xc1f38c10889b))) (q (q (w 0x8e4776852088a3 0x7e46bd832f140e 0x355416b8aa30386 0x4064108821d03b2) (w 0xb8a0e1c13f005e 0xeec21c832f94ba 0xdf4178819102b6 0x1480c8e6f1786)) (q (w 0x11440ed81c30d7a 0x11760ee8d550322 0xe0c11f8d49065d 0x1af422e83b70552) (w 0x76c366815b0386 0x7646aa819108a2 0xcba0e1ce6f03ba 0x1af4171432f8d7a)))))) (q (q (q (q (q (w 0x5640f0881c85c7 0x1bdc31b893d133a 0x1af419782e30ad2 0xadc60d837d0576) (w 0x39bc22881c30572 0x7746aa819102b6 0x11120e1c0b303b6 0xbc45a1898d047e)) (q (w 0x2bf41db82d70706 0x1b340ed81c304d2 0x101a0e1cd550166 0x7e417f8e73035e) (w 0x9a450b8c912032 0x378401d85a6847f 0x2456e8d5f0cfa 0xbfc50286c903ba))) (q (q (w 0x16fc16b8eaf18be 0x2774648823f1a2e 0x70c13481d5142e 0x7843f1423f801a) (w 0x29f449e817905c7 0x3e446d889870172 0xb5c0068cbf1eca 0xbfe11f81db03ba)) (q (w 0x12ea222c1f314f1 0x2a941b544518172 0x76417f8a21088a 0xbfe16b823f001a) (w 0x19f401d810119c1 0x4ec0ee82450e96 0x9240ed8a7d03f2 0xe746bd905d154a)))) (q (q (q (w 0xbc436481d513ba 0xee00682d705fe 0xe74505837705e1 0xe1a080c03b13ba) (w 0x2642120c2411426 0x2c941e589371d06 0x1bec54a42ff841e 0x35a22ec1c30e96)) (q (w 0x3453e8235046e 0x297417f40d7847e 0x8fc006845d01ae 0xbc40ea81010076) (w 0x230a01dc1dd0d92 0xee01d81890386 0xc056826b1941 0x3060608342815b))) (q (q (w 0x35e10785d51d7d 0x23e2080c90b121a 0x2a6a0e1c8fb047a 0x3db446d423f80fe) (w 0xf42135c8fb11f2 0x8e417842ff85ea 0x164c47442398a42 0x11a64f681fc88bb)) (q (w 0x15bc12e446b98d2 0x195c229847688db 0x12bc74d90130bf6 0x83a238c0ab056e) (w 0x193c6be44838ffa 0x2be482e448793fa 0x193c24386f7051a 0x22c14c428d8612))))) (q (q (q (q (w 0x7ac6288c44890f 0x7dc37b8def06d6 0xeb416e864f03e6 0xa361c7828d066e) (w 0xb7612e844d1155 0xcde0f9825f1e95 0x97452d856907f5 0xb5c61b436b841e)) (q (w 0xeb601d801e871f 0x236c47083d31161 0x12362658c4c889b 0xc1224fcdb103f1) (w 0x36fc0d943058996 0x117447144a184ba 0x11ac498445d91ba 0x15a416344a5823e))) (q (q (w 0x12c653881fc894f 0xae6059821d0571 0x21aa259cda31211 0x12843d544b5a0f6) (w 0x45422544a194ba 0x24f225bc7cf137e 0xabc0b344b990a6 0x80a25dc1891982)) (q (w 0x33dc50e44bda012 0x13166cc90448987 0x87416782d704d2 0x35b4683902307d2) (w 0xedc6db82b6859f 0x62405c8167072e 0x1b2c26182cf0012 0x12ec15c8008859f)))) (q (q (q (w 0xcba263c269132a 0x1282197c15b0322 0x130c263832f066a 0xae41258005001a) (w 0x133650b81d28943 0xcbc0e981670291 0x7540ec84c70942 0xb5416b83b703ba)) (q (w 0x34261801f059e 0x133425d8148865f 0x76400682b7043a 0xcbc15b8213197e) (w 0x52416780168293 0x52601d88d8802f 0x2d02167c63901ad 0xb14243432f8826))) (q (q (w 0x1286234850e890f 0x30a0cdc6050335 0x43a25dc00d03d6 0x8d4558827303ee) (w 0x22c76388d88987 0x254a263c003010e 0x24f40b584c7003e 0x44417188c510ea)) (q (w 0x12ec3fb802b0186 0x940168ae308fe 0x131e00680f9029a 0x1a4417a82351201) (w 0x251c14785d50496 0x7f453888ed129e 0x130426384a3023a 0x15742098ae30fee)))))))) (w 0x534012802d08fa 0x251c00d01f2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(5,1188999232510689289),(6,183),(11,69823362131477731657113715),(12,6862891436129814568982),(13,47832447049754),(14,113812004266154),(15,16980295867),(16,12550791311),(17,103366241181872),(20,1053944570272006171),(25,1035930730377855130),(26,10603380750),(27,123707272380446),(28,100061396852762),(29,118210050777247),(32,1139540460714754163),(33,113812742193227),(34,2564878375396853967686837950728964239877324935),(36,4612122900030191558685),(38,16443531378),(41,2515303550009019421672902249234470),(44,62675854024727),(45,132506990534801),(46,626470506292957206549032714355),(47,586846450401634976841080094856),(54,4888647568789136306613495990444237),(55,9335115480016474161266),(56,9298122869241979609168),(59,37783175028475312430604314),(60,9335038907277064642675),(61,130302598029450),(62,71032878246906568029356166),(65,8080525187430506422427),(67,2080555022),(68,432),(78,43433863667738),(81,69520835506133846053937167),(83,47832447049742),(84,157240766185486),(86,8671005642625087955083),(96,30790016876566),(97,963870386419859607),(101,932341339932188810),(105,9298086840444423774296),(107,517973337956999210),(109,13824811023),(110,132503299317935),(111,11879702544),(117,123698749366295),(118,102816485367922),(119,842266599142613106),(121,123707272380444),(122,134704470073458),(123,139104664068210),(126,1099002567986659442),(128,70730646877534465519370282),(129,842271545871089778),(130,16174686224),(131,16980435131),(132,134705409581170),(133,15235440754),(134,15235178610),(135,819754100241612915),(138,193520556802136),(139,15089576277628300705802),(142,120410819158130),(149,118477903405421912725274630),(150,842260551761551502),(151,6936818041063652671602),(152,963886882650996851),(153,788217356300263559),(154,3187019),(155,8670983143871089336523),(156,9334894774494520754291),(158,8892344070006086434985),(160,1139543211574403187),(161,963870386419859479),(162,120410684416114),(163,13577312604388663763017),(164,118210050646062),(165,12618009843415447429145),(168,1072082975572320985181528924174),(170,6369256027706776000641441565368346),(171,14161436786),(172,1657386792527724592),(174,1657386792527921232),(178,1711436585126035516),(179,6936818032266620067982),(180,7674737334260475486223),(181,193520556802128),(188,12987642854858214735969),(190,3187027),(191,1711436585662906428),(192,70730241085226080816947315),(193,102816350888050),(204,54),(205,1657452763560935472),(206,123709286916303),(207,7674777888649368551563),(208,986406529451376754),(209,9298140900131283918875),(210,1585335794821431325),(213,1103499570611110003),(214,1843216),(215,15436898419),(216,126458199982195),(217,6510313560),(218,626468692572326017162544390299),(219,30790016974870),(220,129207784136843),(224,581900130816564151434016440476),(225,70730646787462470421659686),(226,157232243359766),(227,157232243359758),(228,157232243326990),(229,396364600662482975),(230,1139540462862499955),(232,1585329197751697425),(240,413),(248,222104838832168),(254,420),(255,71032730812578761746538665),(256,416),(257,428),(263,424),(266,1855545175393804336),(267,132505043869801),(268,32438948806682),(269,2080587798),(271,940872212995096054234085949512),(272,8634062628074497925234),(273,986399381619105906),(275,2332739578539458082276755523690574),(277,6510280784),(281,1612345298024603689),(282,6899902032168378056819),(283,6899902034917157068915),(284,8154433776309922652310),(286,517972787932479526),(287,113812741693455),(288,6936818041062712983666),(292,56826413437437135541125235),(300,17531121683048928624328710),(302,6510313552),(304,1085496718316134573),(309,7261682063565781206096727329161263),(311,76473413581726354863652979),(312,8670987648570161209459),(315,963870386016215063),(318,481918149437308975),(321,53332421509149),(322,7707625169460437423097580949741640),(324,76473450479738993235148974),(326,139104395567159),(327,517972787932512298),(328,26391433527334),(329,76171182131347187381174413),(330,86444911500994319892078618),(332,463901001410535438),(334,43433863667734),(342,32989308600346),(344,106394770212927811797917783),(348,1040427732599824519),(355,1585380328196546652),(356,6936818044912748806259),(359,4612203994514123972650),(365,517946946456313882),(366,1008926173768196176),(369,353),(371,83566574952471),(374,981870484633411598),(375,106393515609144219029741656),(376,1761394),(379,76473450407667105478910067),(381,34456525915544701768908806),(382,68725987016733),(383,4243233054552609906714),(385,623994324019964650324212531314),(386,34760196392146838867107869),(387,1085491219147604110),(388,139104395567219),(389,14020088505352482938909),(390,62266542610603328636444694),(391,50031738740758),(392,463901001343385614),(393,851280397144834163),(394,65894058065304357844541462),(401,70729060313450380912541810),(402,9335106446426121814188),(403,1139543211977056371),(405,139102986379445),(406,517964540790104090),(407,914299450343252050),(408,708171223601909578370112487526),(409,1139543212648267957),(410,579422134970316159343226077299),(411,8486344547104082747565),(412,6936818046562150465651),(413,747786514375157185341655736334),(414,1103481976277581939),(416,517946396431958042),(419,126454374121496),(420,463919145969901590),(421,123698212495375),(422,50029859676174),(423,130304208887976),(424,1499250),(425,58830449360938),(428,123705527336976),(430,9298217485518434066574),(431,486447589735653418),(432,8892389113699075989684),(433,119853277749277),(434,436899195593678877),(437,9334899279189632622672),(443,626470202364397340112585056371),(448,71031291804385585078034547),(455,1139543212648005807),(456,37782879731931553494065183),(458,57495520299320238845096499909224529946),(460,132505178595344),(466,8080367511959618904086),(467,34156102444244244965580829),(469,48384350666774),(470,139100771704991),(472,63779392602162),(473,68312389427989571186147442),(474,8855446057364291846193),(476,8080637785666051260531),(478,8043708243432174264408),(479,220457719136328),(485,131955220553820),(486,12765664863547799822410),(488,481917599077490714),(489,50031738740750),(492,15054128499941815550031),(495,53196979079923253549154326),(497,8264961083723386970138),(501,34155438284886500071055374),(502,1035945026109628550),(509,111230510447942465569562704),(510,102816485163122),(511,102816485294194),(512,481918149437284378),(514,70730425516595134570651674),(515,71031291772857637833588850),(517,7261360160768925175141195976376392),(518,950359589014364275),(520,53332220174353),(522,8043600154838469697559),(523,4766908538978287230469930816168050),(524,67707889642668919230169110),(525,62871780058454819286016022),(527,66196436693305054948745230),(528,50032745373715),(532,37783101309035419481268255),(534,132506923425997),(535,66499000275189672045895722),(538,8671005660219421343883),(540,76473413581726355199197299),(546,9298244509315087335593),(549,56829040619362911808916063675453464631),(550,8043618185734217187342),(551,113813212414094),(552,554660311501097625746096128143),(554,111611974221965),(555,1085495068377850032),(557,1932094823784333338),(558,8855446074959027961910),(562,6774587278111916776881606179225670),(563,1504246261309063182),(564,343),(565,517963990832963606),(566,68725987041360),(568,5111763977948954719381432126767249),(577,359),(579,4169428061659701960721),(582,6937391256114866212516770131591240),(585,86447051188181290870628378),(586,12618090910408166268998),(587,1747449987371507729),(588,8855473062466562695215),(591,1049437680969285774),(592,48384350765078),(593,69521315265631794956058775),(594,8043298378478862655513),(595,1585388578694889569),(596,3547423),(598,1058466873409265803),(600,371),(601,8265105228602035347534),(602,8264825971336050040848),(603,71284395073523871926744963256978956343),(604,138553499271261),(605,123709420716183),(606,47834259308566),(609,579412462383023506404341268595),(610,72544183293550672729145510),(612,9298244509318241443992),(622,9298240005718076661856),(636,856689267197407851383156326406),(646,12618036865563303231567),(647,1540279456911474710),(650,6604650535400697315462),(652,13356005721448724906026),(655,62569364469401543649673358),(665,3283907800872843280408),(672,123159866687640),(679,1558296054712647754),(681,1558296054712582170),(694,1747449987975569480),(697,8043708259925788049435),(698,71032878224385271357874344),(714,9298240006267967611082),(719,8634112156672665083962),(726,1585329197751697487),(727,932356183070220359),(735,9298240006267967332527),(739,7600878292668978028559),(779,113259361591311),(786,70730204160208885702017159),(799,76170997623352613364146330),(800,129207045283883),(812,1819518574713471015),(826,8892380109248801398926),(850,76171181775491893016797263),(861,896306371617738378730550288463),(862,1080987069696835665),(874,12618554794363857715222),(875,932341891634372743),(880,563013732679901244),(886,132506252378321),(893,8486434621845811880075),(896,1067481769178652810),(898,927828394523099279),(899,213856219643910),(900,8486466158039661658246),(901,216055242899462),(902,218254266155014),(903,9298212975317508284491),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,103366957998188231465033759),(909,542280306054979657979772788886),(911,3514655),(912,3547451),(913,932332544376094855),(914,213308745809960),(915,145686498721798),(916,1035945575932190859),(917,3350797),(920,3514641),(921,3547409),(928,9335137990317962666160),(933,932341340804694166),(934,8634112154473641828406),(935,129206173704365),(938,3187015),(940,990912328437547147),(942,218258695880776),(944,164378196393990),(945,563012082338488349),(946,1013431426891784399),(951,3547439),(960,3547447),(968,129207314767950),(970,15052930516600733884422),(975,130307833077937),(976,1288077325875011610),(977,224306009833544),(980,68725987041368),(982,1085491220020134095),(986,6287829244992428595538186706436102),(989,3514703),(992,1067469673812541582),(998,990912328102273183),(999,3514711),(1003,76473450479738995181469876),(1005,3514715),(1010,4612172460518827057181),(1012,76171182131347190535807123),(1019,1058466322848465038),(1021,3449191),(1022,3481959),(1027,968387730009702535),(1028,1058466323049865370),(1035,86871150166046),(1037,76171219020333936612565192),(1039,563012083009585200),(1040,76171219020333936612573384),(1041,132503769120814),(1043,1860050425496748082),(1050,1058459725644046478),(1052,11585118278274758623261),(1057,1058470171944280203),(1058,8486511163792654278743),(1059,1053958323832209555),(1061,1040445877024571527),(1062,131956429406296),(1065,138553095626845),(1066,8486488679886492393677),(1067,10551947485560401289245),(1068,1139543212312625357),(1083,708177872841365309530366246959),(1095,827011653689239581708784320526),(1110,1139531116342124698),(1115,8265069173412978876431),(1124,6715398548333900587023),(1127,1085491219147604166),(1131,3416427),(1141,14020088508102268911676),(1151,70730204196259672953536647),(1153,7018337710537631101633530939990094),(1162,10552519497145680912406),(1168,72846414743955678869184710),(1181,846820506821127387566534443087),(1184,1288072926217814023),(1186,9298217479472999424154),(1199,4868357715826667284900997350473759),(1200,12322934001327489499206),(1201,579425459663898571157869510815),(1202,113813011112078),(1203,1612416773058781282),(1204,11142342353119804121105),(1206,6420237140058287759494),(1208,9298244509318241714379),(1209,8264979067335235330075),(1212,8486484160886587252763),(1214,932332544376094859),(1215,1499222),(1219,8597218666330316988586),(1220,8855473062466563088465),(1224,7342856270845887814182767992504394),(1227,11142297321521979711530),(1230,8855419025868775497821),(1231,6493907013966452818001),(1232,126458937524240),(1233,1585329197751664657),(1240,1771099123350428139534),(1242,139104596893867),(1243,9335137998015416565948),(1246,12416549017),(1247,3514721),(1248,3481935),(1250,3449143),(1255,1040449725315760270),(1260,3481903),(1261,8043618172539943247899),(1262,139100771664026),(1263,123709890977992),(1264,968387732895359118),(1267,7181459542),(1270,3449175),(1277,8633787858466026315806),(1278,139103053766856),(1281,12081045679),(1282,932341891634380959),(1285,139100771729562),(1287,986391133402873998),(1288,1058469622188810455),(1289,842269349062525062),(1291,102815008776326),(1294,842269348257251467),(1295,9335137998013403193519),(1296,132503769120943),(1299,936862535503962271),(1300,1139534415481421978),(1309,15090724729618677481482),(1310,1058470171273437386),(1311,1013427576117641239),(1312,940906974040123966614305194044),(1313,72846414644858892733243558),(1315,8634112177563386011744),(1320,8486340030308973068315),(1322,132506654998697),(1323,132505715417264),(1326,1135030266030686301),(1327,8892371093803075444872),(1328,72846488503903778604712080),(1332,101717040799896),(1333,968388282987135177),(1334,972895727079022663),(1336,3449203),(1338,132502963200105),(1339,9298244509318241452204),(1341,8634062630277010899082),(1343,113810124955694),(1344,9298244482926741102748),(1345,932332543839166602),(1346,8486484158686758821927),(1347,66196621656182437952249999),(1349,968387732895285383),(1350,120410617782426),(1351,129207784038539),(1355,118208171532426),(1358,1837521980254511180),(1361,76171219020333934464827560),(1362,102816753819802),(1363,1139543212648317098),(1364,123709622509772),(1368,8633918497494601515146),(1370,17833685210871661313736710),(1371,1918659564040838266886),(1375,70730241089747271422206090),(1376,1761382),(1377,835670),(1378,11142315338119445266446),(1379,1892438),(1380,1630414672786972770),(1382,933974),(1384,1085493965846020205),(1386,8043618185727237677083),(1391,8633913992245169733770),(1392,8633913992243559088167),(1393,114363102060679),(1398,9298167940976408625341),(1399,76170591763467142023053466),(1400,13208332681418425950255),(1401,990912328639144095),(1404,1892466),(1405,132505379938511),(1407,1058466322915647686),(1408,986402131404865678),(1409,139100771729578),(1410,139104597278781),(1412,1139544862318485724),(1413,594278926635913260167079264398),(1414,1139531116342493384),(1415,1085481323139809415),(1416,986406529451647123),(1421,139102986346675),(1422,990912328639144083),(1423,11585073225236054728730),(1424,9335038907826819940491),(1426,3481963),(1427,139104597409979),(1431,103915594293390),(1432,96218677321870),(1435,9335038907826820432014),(1436,788221204657979531),(1437,9298244509318241714380),(1439,9335151511563212128460),(1440,563003285842837578),(1443,8634067138824709456076),(1444,12322934001327489499150),(1445,1135037413930541228),(1448,13356005721448725102666),(1450,1288079525166702614),(1453,9298244509318241820880),(1455,1288061931101593622),(1456,12765709902292852490266),(1463,91277847448039477437923375),(1466,129207046324394),(1467,104576695564619044209549341),(1468,11437373169657520209951),(1469,1288077325875011598),(1470,1085484072322023622),(1474,114363102478471),(1475,8892389113150192607367),(1481,130307229155533),(1482,1932087675817869326),(1486,76473450479738995382894798),(1487,986403780672577675),(1490,9298240006267967348906),(1491,8670983144970466771151),(1492,102816283861146),(1493,1288072926217846801),(1494,186368428949510),(1499,579425459774628592790428836040),(1502,9298240006267967471818),(1503,12616933425),(1505,792729753094414482),(1507,1058466873409667279),(1509,30830486416546749686562822),(1511,76171182131347190535807180),(1514,8670987648569691291822),(1517,132506990485703),(1518,132506990485680),(1519,132506722107537),(1521,1504253408134668358),(1522,130305953980587),(1525,1085496717980950733),(1526,1630361895557636173),(1527,198465338834984),(1528,8855491084563197567006),(1533,12766061198457352970266),(1538,129205167038618),(1540,119860794843279),(1544,70730204160225930347012234),(1546,1085496717980852429),(1548,139104060407965),(1551,1612416766616059942),(1553,120409073991837),(1556,130306826453197),(1561,109412029908202684592807978),(1562,76473561187229983072297136),(1563,1139543212648005808),(1565,113809252556943),(1566,32039633624114613744893962),(1569,9335137998014544224463),(1572,986399382491603098),(1573,13651153627726985224245),(1575,25995004526041467670028294),(1576,1008927827197239452),(1577,1139543212715114672),(1578,8855419053355559501905),(1587,936862535436583047),(1589,8634058125027579355278),(1590,117659959222417),(1593,240187269024894923367306575878),(1597,72845455409661261185933454),(1598,1058470170803527819),(1600,12617973809),(1603,1058448728716075162),(1605,86446460955412531392208922),(1606,1842004685268148230),(1607,986403780672577695),(1608,102816485294234),(1611,1049465718582927530),(1612,792729753027223687),(1613,1058449279075868826),(1614,932356186829086859),(1615,981904030141407378),(1616,8486322025257252274310),(1617,896312544523829383),(1618,120960977551507),(1619,8633913992795529773222),(1620,120411087610010),(1621,72846525437937515333279914),(1623,8634058125027579117706),(1626,8670987648019868237962),(1627,34759827421229969580310534),(1631,12685107368),(1632,103366643761299),(1635,1139531116342476954),(1638,1950085030084952078),(1641,98416425255046),(1642,1058470171944542378),(1643,23575750664013640577925126),(1644,1135039063399309484),(1647,31131758528153741401669642),(1651,1085487920612253835),(1654,11437499272096421175334),(1656,76171182131347188388020378),(1657,986404327542382734),(1659,963870386486960267),(1661,8486511180284925698087),(1663,1049453076279795854),(1664,9298244509316563935374),(1666,11585118260682304167978),(1667,1040445877024710791),(1671,1049465171377447046),(1672,8670956116774760267930),(1675,129207784546474),(1676,711647911263723535),(1677,927828394320977935),(1680,7600896314770914394139),(1681,8855274911783164182555),(1682,1085496717980688557),(1685,846779546095444138),(1686,11879653422),(1689,986399381686542483),(1690,102816753819818),(1693,995415378779332754),(1695,1139539913509134509),(1696,1139539913509036205),(1698,842269349196808334),(1699,1135026963334570077),(1703,1139543212648366256),(1704,1035929631335964806),(1709,9335151511563211866284),(1711,71032730812578761746538634),(1712,1058470170803527855),(1717,623994626140594960057253593254),(1720,96768768532615),(1721,132503232192687),(1725,139100771778736),(1729,1085491220020134100),(1730,1139544862318485692),(1736,990912328639144093),(1738,13355929156955920621615),(1739,1058466322915647630),(1742,96768768434215),(1743,123159664853081),(1746,139100570378413),(1748,1013430876934668495),(1750,16174710961),(1752,128104850071694),(1753,968361341395034254),(1754,8634058125027780444298),(1757,9298167934925336166493),(1760,7600878300365559554063),(1762,128657693171867),(1765,13208386729564038815782),(1766,1058466322848104590),(1774,130305752514731),(1776,990912328974688403),(1777,1085463728604979342),(1782,96768767614991),(1785,4746653365566915461945481910894726),(1786,70730646913613845308473515),(1787,510087819961685794521800114310),(1788,1139543212648112304),(1789,8855364983771751915550),(1796,9335106458522226229425),(1797,1058466322848489614),(1799,9298240006267967209642),(1802,13355924648408021327914),(1804,10552357352165933776987),(1805,76171219020333936411238600),(1811,8486322008206566809616),(1820,1062978719843836079),(1825,65893947393870761792094364),(1828,1837521980254421017),(1831,1085463728806281351),(1832,1058466323049701515),(1833,1085463728873414798),(1834,833265998702641309),(1837,14020088509750865256508),(1841,8855148803289835233310),(1843,120410617364555),(1844,114363102224523),(1845,127005338452137),(1846,8080516174183870578843),(1850,11437499272096421175318),(1853,8486430115490425069607),(1858,8633913996085943459883),(1859,70729023428980979902242951),(1861,1288072926217814033),(1864,8855473083357954695207),(1866,1630433370859986986),(1867,126456051392551),(1869,1085495067438088337),(1873,1288072927291629590),(1880,792729753027199111),(1883,1824026575072108616),(1884,76171219020335034714685615),(1885,1837537373954220104),(1888,12987070839973862924305),(1890,1058466873409659027),(1892,1058466322915647623),(1894,1751932692720738310),(1897,8486515704233438339277),(1898,792729753094307879),(1899,1751930493697449994),(1901,112443752373284640605503538),(1902,1396207697464320050),(1906,9335137971074227364009),(1911,132506722099345),(1912,6288294709540321106910483858055195),(1913,1072128615400135867292757213198),(1916,1823983689688825871),(1918,1139543212648169648),(1920,1085495068646301872),(1922,1058470171944542347),(1925,123323641973908741550309414),(1929,9298140897930449190966),(1931,96768432914478),(1934,932341891634348167),(1935,96768164479022),(1939,1288108114348269599),(1941,138548934877277),(1946,1292580927314640918),(1949,8486340029207381065789),(1950,79167991570447),(1955,9298140877039728304144),(1957,8486322025807343861928),(1960,32038674240282247750041606),(1961,8043744286519219970071),(1968,12175328513094859710491),(1969,9298240005716868702286),(1970,9298244509318241558704),(1974,108203104088588605979025455),(1976,1288061931101593614),(1978,126454105686044),(1980,16980091048),(1981,1139544862251368629),(1985,1080963428250927248),(1987,10552551020138882097206),(1988,6862891436128740794384),(1989,28110587807869520008265734),(1990,1058466322579603590),(1992,1135039612953878697),(1994,1139543212648358057),(1996,119859249930267),(1997,119857304256528),(2001,9298086840441269624910),(2002,9298239962829606887517),(2004,9298122867041077305433),(2009,927828395193393167),(2012,126454374121488),(2014,76473450479738993033724076),(2019,1286168),(2020,8855328947281171587153),(2029,12766142253354638237722),(2035,128650578813027),(2036,995415378242396298),(2038,76473450488742895968469198),(2043,1288055334031802385),(2045,12765664863547799822362),(2050,7600810746377189580938),(2051,995415378242396315),(2055,123707540848656),(2056,10551947467966604615705),(2057,1085497266461343889),(2059,102815746990234),(2060,12550791341),(2064,12765583798203610259485),(2069,1139540460647653546),(2070,9335137998015013806255),(2076,16174686254),(2077,123709420912663),(2079,12175256457150223441930),(2080,4888642614005963576724028493488272),(2082,1053969871657287846),(2083,68725986951197),(2092,8855419042361449373723),(2098,1085494515534741673),(2100,846853145309220564801958363154),(2101,8634062628076712738963),(2105,1058448728514699406),(2108,3210102802481504575502),(2112,126453568815128),(2116,626470203065373612714256285838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188421786db06e5 0x2574480825305ea 0x80439088d711da 0x236426186f10112) (w 0x7a425f86750cde 0x6ac57c8409129e 0x155c251904515f2 0x11f422784130aba)) (q (w 0xac00180c315c6 0x534012802d0fee 0xae25d800d01f2 0x53425d84bf15c5) (w 0x13941e283c3001a 0x35c2061c0f90056 0x3d1c0b543c385ae 0x78404587e310d6))) (q (q (w 0x2364571847f010e 0x327c3d681110786 0x139427f80c31612 0x3e40a6802b1a76) (w 0x10f423e43c3801a 0x1026012802d0006 0x22e4463832f08f9 0x102458483c31176)) (q (w 0xb426080c30f5a 0x327c006814d004a 0x139427f83c51a76 0x3463680f90056) (w 0x398c14c40258a3a 0x1fc0588c3b11b2 0x135c0ce847a8057 0x3e60ee80248187)))) (q (q (q (w 0x13040888d9f0941 0x74207cc92301f2 0x218447088970ae2 0x3e20a6c8e311d2) (w 0x9601281d90a3a 0x23dc49c82c516dd 0x238c49b886b126a 0x3e6044825d0ede)) (q (w 0x3332197cc1506c1 0x28e14880890146 0x22442528f1311c5 0xf0e26e80d686c3) (w 0x2424435808d111d 0x22840b083e28813 0xf8e00681e303d2 0x13b40748bad09a9))) (q (q (w 0x25c1e78349097a 0x3a6043821b009e 0x1d2250d047118d 0x1c7c06781c7034e) (w 0x1e8c39582030e62 0x13cc0ac863d0c76 0x2a03ac2c507d6 0x34400a80e10e4e)) (q (w 0x54415281c9038e 0x20943b784a90e66 0xb144d1816b00ea 0x1cc4067400b85c6) (w 0x26c44b4804b0eda 0x1fc00582c504aa 0x5609484bc8017 0x24fa025c22d0415))))) (q (q (q (q (w 0x5d40e34075803e 0x44c08b40cf8126 0x17b4536869081a3 0x10c451e8ec881c3) (w 0x2840e94117979e 0x10c459b40a1827e 0x158c652819682a3 0x65e58d810e82eb)) (q (w 0x69e43281e91101 0x41cc6a28c9103f1 0x7cc2ba420b84d2 0xb8e7c5850e845b) (w 0xf241f281cb1245 0xf96178801e8397 0x7321f5cb9d0665 0x211448d41cd97ca))) (q (q (w 0x34c24584b48947 0xfac3eb407180e2 0x1296125821887d7 0x45225dc2d30cf9) (w 0x82438944bd933a 0x4a45bc83450cb2 0x130e2ea894a897f 0x1efc06780810939)) (q (w 0x15ac2b6875d1dae 0x236474880c0893b 0x6f44ed40c191d2 0x1336006903a898f) (w 0x3e1a267c00d0469 0x3a1c65344d1801a 0x13666a0863e89ab 0xdda02ec39d00b9)))) (q (q (q (w 0x112c48c4377873a 0x5e01d80168897 0xc5201dc1bd0619 0x142425b430d86da) (w 0x67e1ee819e862b 0x1c28487290771 0x1b2c4bf83510866 0x12de23f881e87bb)) (q (w 0x89226dc4331601 0x19c65044dd83e6 0xc21989cf07ba 0x2c42198b010162) (w 0x180459c8b0089bf 0x2c426f8709193a 0x1e82058c4330006 0x218226fc1291e6a))) (q (q (w 0x138e47488e303a2 0x67a272c47f04b9 0x67e05889df0eca 0x22f2273c4cd010d) (w 0x233c27388b10056 0x1fc1ee8433000e 0x136c0578759033e 0x398c14c88bc8057)) (q (w 0x67c04f84e71162 0x236426d807f015e 0x67e3ac83dd0162 0x2cec273c10b1e09) (w 0x4c40158403033e 0x16242c3876513be 0x159c00387590b16 0x277c3b28a6b0866)))))) (q (q (q (q (q (w 0x3e2015c4330eb2 0x2df423a847f046a 0x135c031809f000e 0x15a436481af1e0a) (w 0xac21981a10ac6 0xf7405888d909b6 0x18e21985670a36 0x2a07cc4451501)) (q (w 0x218447488e70936 0x2c03f80a68017 0xf2483c88ec8017 0x27c03f800b16fa) (w 0x1304031892309b6 0x10cc2b3856309fa 0x2e05888d907ba 0x1fc00580a711c5))) (q (q (w 0x18c491802b09b6 0x136c05788c507ba 0x18c2b383b909ce 0x10d2005c433000e) (w 0x184033843316ea 0x128444a402b8016 0x8f443640639176 0x18c7fb886f1c4e)) (q (w 0x135c58682030e3e 0xf2423f8afb05e2 0xc1c4b284790e12 0x10cc0018ce708fa) (w 0x1840c2815b07ba 0x2364015800b031e 0xbfc431409f8162 0x71c7fb88c910de)))) (q (q (q (w 0x29e46c82030e3e 0x6438f81290529 0x29c17889230406 0x6540c2815b07ba) (w 0x2c446c802b0016 0x2c17887288263 0x1ec431d8424833f 0x236c38a8d9506a6)) (q (w 0x1d3447388e91d0a 0x80446b81290246 0x55459088ee8247 0x1c84030818502b6) (w 0xf7400581950112 0x55605888d90056 0x1c5430387950479 0x23f447c826b040a))) (q (q (w 0x7a444541a185fe 0x55409081190342 0x71c00781231246 0x7f410d871f0ff6) (w 0x117c098819f0406 0x23640ad80470a92 0x654015809f0162 0x41a2091c3dd0016)) (q (w 0x2ad40be83d5001e 0x1f3c16189230e4a 0xbc418c82f30502 0x100410183110522) (w 0x94c10282ff0432 0x22fc45e88b31182 0x27c09185491162 0x23641ee80470056))))) (q (q (q (q (w 0x63c0ca815b0162 0x1f9445d402b8016 0x13045868ba7118e 0x18dc3e084b10d22) (w 0x22fc78286310ba6 0x2c446c82ff05ea 0x11fc4b2806702b6 0x10cc1ee88b108f2)) (q (w 0x22cc0c2889500c2 0x2be40058195031e 0x2be401540478056 0x236c58282ac80cf) (w 0x13040d584df1d0a 0x23640038b0d13fa 0xf244b2815b0162 0x273c491804708fa))) (q (q (w 0xf7403084330056 0x19e005819500ce 0x236c47783930559 0x6c46c8e85112e) (w 0x6140ad80b100ce 0x273c4918047032a 0x2c03084330056 0x17f4782401b87ba)) (q (w 0x184015847d0036 0x22005c4330016 0x96200dc00b1d8a 0x107470a861d04fe) (w 0x11e2418dca8057 0xd02030c1e51a35 0x15a4272406782b6 0x2c6244841e813f)))) (q (q (q (w 0x2b7a029c05301ad 0x80a091c27509ba 0x3b72098c3cf172a 0x92c1dd82b306aa) (w 0x1e3c58f83790716 0x9720aac2f50efe 0x1eec24084670882 0x25c27c417d8406)) (q (w 0x86c0e3849d038e 0x4ae385812a830b 0x120424284890309 0x61610187db0e3e) (w 0x12620c7ca5d0365 0x1c2c3d3419f840a 0x6ae16c88d88343 0x796034855d0879))) (q (q (w 0xe9210cc4c10761 0x2b841a2425982b6 0x224043878100fe 0x5c60b8821a84d7) (w 0x9fe11782290541 0x2362140d01911b1 0x351446c425f84be 0xa8683988d8852b)) (q (w 0x24a2156c08d1205 0x165c45042d981d2 0x82e10588d885e7 0x4c027844705c5) (w 0x21c0d987cf07e6 0x249c10183ab0436 0x15b2009c46b0832 0x12541f9848d0eaa))))))) (q (q (q (q (q (q (w 0x80c0d9822b0f9e 0xde62318b5085c7 0x8b600682cb0459 0x24c0e380570261) (w 0x2f8c242850d196e 0x49c25489ed1382 0x7f410781b30456 0x24e1e783490112)) (q (w 0x1d6a165cd6111b1 0x249a106c20d0e26 0x654019434992e6 0xcda0cac00904ce) (w 0x29d402342cd859a 0x11e12581fb01ae 0x18a19bc47f05b9 0x185c04343ab9bf6))) (q (q (w 0xf5609488ec879f 0x244a1eec5ad1225 0x1fd21f9c94701d2 0x1dda20cc5db0e2a) (w 0x2b1a17cc2f91df2 0x13fc663441d8252 0x30dc6fc83c7186a 0x1d8412d441f8282)) (q (w 0x310c4fe8bc684b7 0x158c0da8174886b 0x2c218858b1b52 0x6d61ee895482eb) (w 0x86a1eec1250391 0x18401d425984b2 0x80c38f81bd0392 0x1016202892680c3)))) (q (q (q (w 0x71a220ced511b1 0xfe414240818102 0x11ea142c16b022a 0x22b4450444595f6) (w 0x162c17944639452 0x11ae38086f685e7 0x24f223ac0590435 0x2f1a058c9550162)) (q (w 0x206c183448188fe 0x32a183c4ab1a02 0x2c4048dcd028a 0x18ec223815c8197) (w 0x111e5d5886a82bb 0x315482c8185121d 0x32340688940830b 0x25c1ee448382e6))) (q (q (w 0x5cc0b78cde87bb 0x12361788f52890b 0x30da24ac5950ac5 0xa245538fbd050e) (w 0x24e54e8092850f 0x130459f8c290de1 0xa2634686910d52 0x1c7c0f380eb1229)) (q (w 0x79c48a449d8406 0x237426888da8943 0x836114820c8963 0x23c4043808d201d) (w 0x1c7c268422985ce 0x3a2c80744db8406 0x2d547cd891489bb 0x1c7c18680c709bf))))) (q (q (q (q (w 0x37c15b40c78406 0x23446c834503f6 0x21c14e89c500fe 0x107448082f503fa) (w 0x21e206fcaf91226 0xd12024c8930092 0xbd473a816f041a 0xee7d9803a841b)) (q (w 0x86a06fc0df0331 0x139620e830d9f32 0x8fe043823f0455 0x373413582f51201) (w 0x21c10d807f02b6 0x72c11f44e78016 0x139427380de8397 0xd2c49e423f883a))) (q (q (w 0x8fc46c841d010e 0xc743c2835a8697 0x94c13e827f1df2 0x14ac17a8e7502de) (w 0x253c0e589231202 0x1dbc03f815b1b9a 0x224043821b138a 0x139436480df03fa)) (q (w 0xd2c11f88d9083a 0x131a06fcaf90332 0x1aa41d841cb83be 0xd2e2cb8c18847f) (w 0x81445189691f71 0xbfc77881611d22 0x253c129819905ea 0x2243b781fd138a)))) (q (q (q (w 0x2522272c0df001a 0x2ad41a244298852 0x2dbc10282c3057e 0xd6a214c1730852) (w 0x34143c2835b8a56 0x255c77c83a504fe 0x3421489390182 0x7f44e2894f04a6)) (q (w 0x4a404487210ede 0x2543d0816f02b6 0x2364101871f16f6 0xd2c74a85628183) (w 0xafc55a427f8b2e 0xd1469182bf8586 0x9fc4518b6f040a 0x56c0b980950182))) (q (q (w 0x4a43d08b7b16be 0x253c12981bd0332 0x236427282f11246 0x7f44e282030e3e) (w 0x80446b80890ede 0x1e8456640c181be 0x3bc404a82be8587 0x41645b782050622)) (q (w 0x2714129897902e6 0xb0c044876f03fa 0x37c0cc82030e3e 0x30446c84e5129e) (w 0x11f46518ca08183 0xc843048ab68853 0x1a4434680e101ca 0x7f453887fb06ea)))))) (q (q (q (q (q (w 0x38608880890e42 0x37c0de834714a1 0x1a3427884d286eb 0xdd42ea84e58d22) (w 0x49408c8c8d0f8a 0x7f453884e78252 0x13a617a816f02ee 0x196431e825101ad)) (q (w 0x1c4c10685d50d1a 0x21c73a83450022 0x29c44e2829709d2 0xbd40b7817303fa) (w 0x123c10f401192aa 0x104c2b1856904ba 0x235c0f088410c42 0x1b82106c6390402))) (q (q (w 0xdc41b78251097e 0x5cc0fe89c5041a 0x4a41d2852902de 0x24f44a7895d02b6) (w 0xe94295837512aa 0x4417889230252 0x664060893d129e 0x40fc310401182b6)) (q (w 0x290412e85ad06de 0x21043f187b11d76 0x18e410088d703c2 0x21c04284de841b) (w 0x51c1068c8d024a 0x25e482c81a30c72 0x253c0bb81730022 0x1c7c0f0881d127a)))) (q (q (q (w 0x4606f81990406 0x17544a483471e75 0x95c00087c309ca 0xbc416d82f50682) (w 0x248c0fe8a710a92 0x148c25c81b2828f 0x175413d825701c2 0x49416d82f50682)) (q (w 0x74404d40e18436 0x1c543968ebb0b5a 0x384178409b8e1a 0x612070c93d129e) (w 0x104c178847f08f2 0x255c4968b6108da 0x1fc0a38ac301c2 0x248c09081250232))) (q (q (w 0x443d0821b038e 0x1f6c38f893d129e 0x4606f81990406 0x19541fd81df14d1) (w 0x78c2b184531312 0x29441d785970696 0x20740de800d1286 0x3860ad80df03c2)) (q (w 0x112432e84bf0815 0x187412e85ad04a2 0xfc420985690c46 0x13c466385670ac2) (w 0x1754348868d0982 0x27140f087e305ea 0x235c0fe8a710ff6 0x179c0ae41478402))))) (q (q (q (q (w 0x744834858517da 0x323466b87c50fbe 0x1f3c0f0881d0fc6 0x58410088d70406) (w 0x5dc074816f02e6 0xdc413f88aa82bb 0x7f44e28209068a 0x6160ad820111ae)) (q (w 0xe940c2852502b9 0xbc4491812916f6 0x1b44101871f028e 0x56c0b0816f02e6) (w 0x7cc72a8da4828f 0x158c229865503ee 0x51c69185970696 0xa5c0de800d01c2))) (q (q (w 0x3860bb893102b6 0x1f0c27285d51585 0xbd41a082570002 0x7f4538854905e2) (w 0xd947ba40019246 0x3b6a0a3c9291112 0x1a3476b83211062 0xbd41a085d504ae)) (q (w 0x86c0fe8a7105b6 0x464000814705e2 0x86c4918121024a 0x4436880e10f42) (w 0x37c0cc82030e3e 0x6060893d129e 0x251a008c4430849 0x130411f40c181be)))) (q (q (q (w 0x1b744ae40e18dea 0xdcc1e58569085e 0x22439082f50496 0x1254218822d1c1e) (w 0x406f81af02b6 0x26a0a3c1771262 0x2d2404b896107ea 0x104c21888dd08ba)) (q (w 0x23a456a88ef092a 0x80c3f187bb028e 0x37c00681af03c2 0x5cc0ad8001052e) (w 0x32c1f9409782de 0x37c17889230252 0x5dc0ad809b9f32 0x344768001012e))) (q (q (w 0x4647e388aa812f 0xea41b540cb82c2 0xadc16a8a030d7a 0x1fc1aa81fb1b9a) (w 0x32c0438e75068a 0xbd40ad81fd138a 0x32e000809712aa 0x126c46e85c708cd)) (q (w 0x158c43084130862 0x23a444b859703c6 0x5840ad800d0196 0x404b82030f76) (w 0x7e41b484148197 0x15a41aa832b1cea 0x21a424d81d106d6 0x416426383af03c6)))))))) (q (q (q (q (q (q (q (w 0x8b400680cb11c2 0x7843f1817701be 0x404b81fd138a 0x25c04d88ec812f) (w 0x5dc0ad8001001a 0x10c40f18408812f 0x24e40ad84950826 0x38204dc1611142)) (q (w 0x26c1798463075e 0x238c0ad81af05ea 0x80c3dd81611142 0x3734484409b801a) (w 0x4a45bd80e900fe 0x1c7c04d82f11246 0x25c47183490406 0x56c00080df001a))) (q (q (w 0x96a04bc0c102ee 0xd04090805104f6 0x664028c00f05b6 0x86c101871f038e) (w 0x430c8297012e 0xbc41ea89228137 0x25c006809b0436 0xa7473d8344812f)) (q (w 0x244c10c80b08137 0x9341178ab7063e 0x814188829919da 0x1fd43e284e50bae) (w 0x5cc0b781bf191a 0x4942a48a710c32 0x6bc5ea809b0252 0x7f44e282f50002)))) (q (q (q (w 0x3406f809711b2 0x2747fb81a68163 0x2f5404d81190162 0x1c7c46c8001001a) (w 0x25c0fe89c50406 0x2c617a80df035e 0xd1443481e90829 0x25e482c8a85090e)) (q (w 0x271446c800d02ee 0x30617a80df03fa 0x8541b284270729 0x1ebc18e89551262) (w 0x1c1c3868ced0f26 0x244126829f0536 0xb6c1a08121024a 0x30404e821b038e))) (q (q (w 0x236400086190162 0x80c3ed871f03c2 0x2c604b81fd138a 0x3061b882bf132d) (w 0x373404d890b121e 0x21c14e807f012a 0x27140ad817300b2 0xb0c044876f03fa)) (q (w 0x1232065c2030e3e 0x302070c177001a 0x3840438345012a 0x5cc4bc9059150a) (w 0x7f44e2800d02ee 0xb0c06f80890ede 0x400680b10196 0x25c101871f11b2))))) (q (q (q (q (w 0xf8c435400181be 0x236449a8939090e 0x66404b800101be 0xf1c20b83ee8003) (w 0x139a04bce0b0fee 0x2c60b7817705ea 0x2c41358d9d0689 0xb5c0fe89c514e2)) (q (w 0x44a780b185ea 0x1fc25282b48183 0x3040aa871f038e 0x30600082d705ea) (w 0x5f420884831c91 0x1c7c43088dd0b8e 0x441a940cb8406 0x1f14272837101ae))) (q (q (w 0x29c408d80d10f62 0x5bc0b9817703fa 0xbc02183528023 0xad415b81230496) (w 0x2c008808700fe 0x77c43e80cb08be 0xb5c0b08ad5112e 0x37c006874d11ca)) (q (w 0xfdc2858c4e8023 0x372c11584eb0886 0x2bec06b8353047a 0x31ec12581fb08fe) (w 0x3c2e382b5056e 0x86c0e38bab00fe 0x7f438f87fb0022 0x23943a688610406)))) (q (q (q (w 0x253c06f800d0182 0xf3a008c00105ae 0x1052017c01100b2 0xbc46fa40438396) (w 0xd0c1aa8a21165e 0x1fc15a82b703f6 0x7f44e2802f010e 0x4402c80df05ae)) (q (w 0x394a008c1990002 0x1c7c0e3807f094a 0xb5c17a80b102aa 0x378c0238e52805f) (w 0x78c44b8f7100fe 0xbc47282030e3e 0xbe16b80df001a 0x31ea023c1e31155))) (q (q (w 0x11a055c4af0156 0xbc0cc847502c2 0x464a780010022 0x29441c8827f1291) (w 0x5dc7788a85040a 0x3417f82f502b6 0x7f44e28253037a 0x80446b80890ede)) (q (w 0x3cf4043402f81be 0x2c646c802f00b2 0x248c12c878306b5 0xbac1a18ecd045e) (w 0x26c73d8b6f05e2 0x6f4006890b0ae6 0x2243b781fd138a 0x254101871f1d46)))))) (q (q (q (q (q (w 0x37c0178059010e 0x404c31b841a8183 0x94c02c80c1095e 0x2c416182e5005e) (w 0x2364101871f005e 0x370410b88c8805f 0x6f40068ac51b96 0x31cc09540b191b2)) (q (w 0x23bc14e83d90126 0x225c3d8827f084a 0x5cc0b78ad5191a 0x1f8c0ad816102ee) (w 0x239406b844303c2 0x3410088d704a6 0x16c46e409381be 0x81c049809d014e))) (q (q (w 0x18dc3fd876f0162 0x35c0fe808906a6 0x239446c82530e9a 0x16e00680df005e) (w 0x15f424b8a9d0455 0x9f418d817f0af2 0x49c2428ecd071a 0x21c5628a3b057a)) (q (w 0x236443088c90676 0x784420817311ca 0x2243b782030e3e 0x235c13f88ef03c6) (w 0x225c17889230402 0x340ad816115aa 0xbc46c825301be 0xbe40e3409380b6)))) (q (q (q (w 0x86c38f80e30632 0x24c10183d10802 0x4446c802f00b6 0x158a008c001129e) (w 0x7ec1598ddd094e 0xaca017c35519da 0xdcc12582b5200a 0x29840178a210716)) (q (w 0x2fac421841f128a 0x248c02182f505ae 0x40de800d0252 0x1f8c0bb815b0022) (w 0x1c840fe89c503c2 0xbe06f81af0112 0x27140438ded0689 0x7a4024404383fa))) (q (q (w 0xfaa024c2f503c6 0xbc0558049083e 0x6bc17a80430232 0x416b8011001a) (w 0x24c2017c0df02b6 0x248c03f83f31b9a 0xbc02c82f1010e 0x5dc0ad80df0022)) (q (w 0x1c7c02881c6805f 0x4430c83df02aa 0xbc00082d7052e 0xbe0cc802f08ea) (w 0x134c27684ef0365 0x8bc0f8831f0762 0xc4414c8ced049a 0x1f1427285d7040a))))) (q (q (q (q (w 0x6fc64687130fea 0x5cc0bb82f5024a 0x7f453889c502de 0xd145ea8a848093) (w 0x122028c8d90136 0x7f44e280510252 0x6bc46c861902ee 0x4141dd404985ea)) (q (w 0x71c14f8ced06aa 0x1c7c4e2838b1fee 0x80c0fe834105b6 0xbc024800111b2) (w 0x12600680df0022 0x2a1443482170bdd 0xea028c9790ae6 0x21c03f81bd1b9a))) (q (q (w 0x254045841900a2 0x340fe80870ff6 0xa7430c80df037a 0x5dc0b9816f02b6) (w 0xbc024805911b2 0x16410d80010022 0x24f400688ed0092 0x6841eb40019202)) (q (w 0x4609481250242 0x13c10280950f69 0x15413c8f50805f 0x4940df83110532) (w 0x57c040403b8242 0x71401781c88093 0x2017c4a90f02 0x3446d804f81d6)))) (q (q (q (w 0x1fc6e684a080a3 0x14410d808702b6 0x156101871f0002 0x154478805109b9) (w 0x15600082030e3e 0x18b40ba8b93179d 0x28440d840598862 0x40de800d00b2)) (q (w 0x386202cc0df035e 0x80c38f805b83d6 0x6f402781e711c2 0x20602c800d0002) (w 0xc32049c1eb0001 0x232202cc0590102 0x340f382ed03da 0x26e027821a8103))) (q (q (w 0x29e0a1807f010d 0x3476981eb012e 0x16417880df037a 0x3451f40978002) (w 0x25c1868001037a 0x237202cc05905e2 0x80c38f804f09a2 0x16402a8001001a)) (q (w 0x2ae24e8000812f 0x79c44d8e8b10b9 0x1c7c17a804305aa 0x3cc10d81610406) (w 0x18410d88d902c2 0x226a021c001001a 0x24c0f3833101d2 0x1c7c0b082f11246))))))) (q (q (q (q (q (q (w 0x152406f82030436 0x10e02181bd0002 0x15402c8097018e 0x1860f3800080b3) (w 0x3c02046c08d06b1 0x7b420180bb05ae 0x365c57f8bc713be 0x24e255800b170e)) (q (w 0x24c0f5822911b5 0x16400681bd0002 0xb9c26d88dc812f 0x25c02181eb001a) (w 0x6f400080590126 0xb5c03f8c7a8087 0x12ac006808107a6 0x3402182e7082a))) (q (q (w 0x402c81eb00aa 0x2060218f990436 0x1da049c0430155 0x225c47783930aee) (w 0x24c0f388e115aa 0xfac006800100aa 0x20402180df035e 0xbc4266405580b2)) (q (w 0x2384187800100aa 0x10c006809311b6 0x11f431e8ac88087 0x70c11983c903e2) (w 0x21438982fb0b3e 0xd0c18b81ed10c6 0x57c03f8adf03f6 0x9ac10d808701ce)))) (q (q (q (w 0x2243c0800b009e 0x80446b81fd0ff6 0x236c06f88f90002 0x15602188fb001a) (w 0x154478804f09b9 0x236c47e80611132 0x400682030e3e 0x13c5af88aa80ab)) (q (w 0x3447682030e3e 0x218202ac06100aa 0x13c4748e8512d2 0x1dbc03081ed0032) (w 0x3402180010112 0x6202ac05511b2 0x66030800103da 0x261a02cc04f0961))) (q (q (w 0x290c7808c7b055e 0x10c06f800d05ae 0x3dc203bc0010956 0x14402788971192) (w 0x23640f681e70032 0x15403b82030e3e 0x3e2200cc001001a 0x6f410d8d211d16)) (q (w 0x7b402c82030e3e 0x3400c82030e3e 0x328200cc0610002 0x346578c6b0006) (w 0x8f402585ec809f 0xbc41e4875b0e9a 0x2324089804f0e26 0x3fdc024807f001e))))) (q (q (q (q (w 0x113444b886110fa 0x1fec26688e511ce 0x7f410d809b0e3e 0x3402180df0406) (w 0x7b40f581bd098e 0x10e00c80610002 0x236c47085c707a5 0x131c0f680430136)) (q (w 0x4006801900c2 0xc4200cc8c50003 0x10e1298b6f0192 0x389c7488ec11291) (w 0x2f6c57f4049840a 0x12e62184350c86 0x6d2027c24b00cd 0xaec05140518972))) (q (q (w 0x2f5405c815080ab 0x21d202cc1af0362 0x1b246cf80619346 0x7843f1895500b2) (w 0x640ed81d9001a 0x25140278b7480b3 0xbf44ae404f8862 0x116451340679b3e)) (q (w 0x10c45ea862d179e 0x1b2403388aa80ef 0x16403b81af00cf 0x16600c81d503b2) (w 0x5b481086410681 0x1f6c6cf88ab1262 0xbbc25e40778406 0x20403b89008103)))) (q (q (q (w 0x76c0ec8203137e 0x20e4498407783aa 0x89c44f408192ba 0x6402c8076810b) (w 0x16041854059927a 0x24e4da827480ef 0x2dba04bca031409 0x23646ca8f6d0cbe)) (q (w 0x1aa47bd8093012e 0x2243b785d50d1a 0x235c0fe8a710ff6 0x255417a800b0402) (w 0x164480894f1582 0x212c00440938032 0x15844c4818b039e 0xec434684c10baa))) (q (q (w 0x11fc2b48b3f0d52 0x1e46cf822b0366 0x253c48082f50126 0x29c400c81db03b2) (w 0x1e6005805903fa 0x104c049ca2711b1 0x5b4810847f05fe 0x240449888ab0506)) (q (w 0x1e404bc2030fb6 0x640ea8059129e 0x257431c807680f3 0x2104455890112aa) (w 0x1644a7807903c2 0x16649e801903aa 0x1ac42f5835719d9 0x148426083b10d22)))))) (q (q (q (q (q (w 0x11941df83c91066 0x12b44488a970a62 0x15fc3648931128e 0x22ac6cf82f50506) (w 0x1b4430c89131202 0x2243c082030f76 0x13cc2b481fd14e2 0x1af4115852304ba)) (q (w 0xb1410282a480ef 0x229c42e88a3011e 0x76403b40799136 0x16400c81db03aa) (w 0x22ac3b1895c80ef 0x97404dcfa31f4a 0x76c35e81d500ee 0x1de49e80590032))) (q (q (w 0x24c414485d51581 0x244c4aa82f5074e 0x76448088ab1b3e 0x7f4538894f03aa) (w 0x1dc12e85690456 0x16400c81db0d7a 0x1af40ea825d0136 0x24f402c801903b6)) (q (w 0x1de1788d9e80b3 0x18204dd04712b9 0x76410189bf00ee 0x255402c801903b6) (w 0xcbc2284059927a 0x3bf46fc8d4f093e 0xa1c1c782d70752 0x3bf461a833680c3)))) (q (q (q (w 0x6bc0268d85076e 0x76c02c828d00c2 0x202026c01903aa 0x1c8417a88ab009e) (w 0x120452e404f8112 0x26fc08a822b0ad2 0x13c6cf40818406 0x3cac163404f8102)) (q (w 0x80c4df804f0157 0x204069404f9202 0x76402782f11b3e 0x13400c81d503b6) (w 0x34c03884b2809b 0x1bdc62889b680e3 0x1847bc85f50096 0x12e14686431f2a))) (q (q (w 0x73c3fb83e90011 0x2c2168aef0316 0xc1449840b18862 0x1b244918d9f010a) (w 0x17940ec86191202 0x2c46a3845f15f2 0x76c0ea804d0096 0x209a025c0590032)) (q (w 0xb1c48087e305ea 0xccc6c285690d52 0x1840fc8f790ba6 0x2be40ed828d1f2a) (w 0x12c00c8059009a 0x76c0ec804e8097 0x13457c804b03aa 0xb5c502404b8032))))) (q (q (q (q (w 0x13047338352809b 0x13e0fe8a710d22 0x94c17f815b13ce 0x9d4284804d11b2) (w 0xa34006800b0362 0x2e463d406185ea 0x25a042c00d05ae 0x7544a7890100c2)) (q (w 0x18602580590032 0x1dbc115804310e9 0x236448089470112 0xbc46fa8d9f009a) (w 0x12c4a7828d00c2 0x640ed81d900b2 0x3e468086148087 0x13616b80b90992))) (q (q (w 0x3db406b82bb14e9 0xc2a030c25316de 0x22ac07c858115a2 0x1dbc5b782bb12ba) (w 0x24040f088410112 0x253c02688d9128e 0x640ea81d900b2 0xdca021c04b0086)) (q (w 0x28841c582db0052 0x329c26a82251dca 0xa34000800d05ae 0x240417a80890e42) (w 0x228a014c04b00b2 0xbfc13e80610352 0x7544a7802911b2 0x7f43fd80890ede)))) (q (q (q (w 0xbd410189bf058e 0x640ed80591202 0x2202014c0430096 0x2d1a026c14b1276) (w 0x248c02684c110b2 0x8ac1de847f05e2 0xb1c2b4802900ee 0x3410187cf137e)) (q (w 0x76c0ec804b0086 0xa602c801903aa 0x80c026c9bf0155 0x76c0ea802900c3) (w 0x367a014c0430032 0xbdc44f40439582 0x6a41718a5f03f2 0x9f449185410716))) (q (q (w 0xfc46c86c905fe 0x11fc6838a55010a 0x117c02181b30456 0x76c14685e5129e) (w 0x75448082f50096 0xa400c8af903b2 0x1b246cf403f80b2 0x2204245885a80ef)) (q (w 0x1b2426089230296 0xef41158141168e 0xfc163856900ee 0x12c10187cf137e) (w 0x2be40ea81db03b2 0x19c02c80290032 0x640ea81d90052 0x77400c4029927a))))))))) (q (q (q (q (q (q (q (q (w 0xb5446c40198052 0x12e13488d8807f 0x236202cc0b711b1 0x84446c4067843a) (w 0x21605988d880ef 0x25b204bc297017d 0xacc46c40b1852e 0x2de16988d88167)) (q (w 0x236205cc29704e5 0xabc46c40bb84ce 0x30614b80c4817f 0x2362062c2ab11b1) (w 0xb4446c40c78426 0x32e15488d88193 0x2362022c2970089 0xa5c42340d19662))) (q (q (w 0x37e64b88d881a7 0x2362070cc1111b1 0x280c46c40e7846e 0x3e669588d881d3) (w 0x2362082cd6b11b1 0x2f0c46c41139ae6 0x46e6af88d8822b 0x2362091c74b11b1)) (q (w 0x36c446c41279ae2 0x51e75888d88257 0x23620a5ce6d11b1 0xa5c7c140dd81ba) (w 0x57642188d882ab 0x23620afca1d11b1 0xa5c558412f825e 0x5b614b832282c3)))) (q (q (q (w 0x6020b7c98711b1 0x326c46c4173852e 0x5de64388d882eb 0x23620bec4d911b1) (w 0x38e446c417f9bee 0x61681688d88303 0x23620c5cf4b11b1 0x287c46c41a19d72)) (q (w 0x6a614b906a8347 0x23620dac37711b1 0x419446c41bd9c9e 0x20e04188d88387) (w 0x23620e5d08911b1 0x1b5c46c41338266 0x7ce0ff88d8839f 0x23620ffcc9911b1))) (q (q (w 0x258c46c420784c2 0x83620388d88413 0x2362108c6fb11b1 0xd7446c42138b7e) (w 0x85e78e88d8842b 0x236202ec29700b9 0xcc46c42199956 0x8601088d88067)) (q (w 0x1c6a00ec01d11b1 0xa5c192421d852e 0x89650988d8843f 0x2362113c2cd11b1) (w 0x90446c422988e2 0x2b605688d88457 0x2362116c2b911b1 0xeb446c4017802e))))) (q (q (q (q (w 0x1f603e88d8845f 0xed2119c4bb11b1 0x39ac46c4237852e 0x6560ca88d8847f) (w 0x662120c42911b1 0x40e405940298052 0xa400c8036849b 0x6a000c00d0002)) (q (w 0x6621881170b2a 0x250a00dc4310771 0x2fbc30540298986 0xf2460f8970806f) (w 0x45e57d844508f2 0x24f2128cdf3195d 0x11e2129ca5d04ba 0x3a2c437425792e2))) (q (q (w 0xdb4000425b917e 0x12c3c8863484c3 0x1bbc6f042678002 0x4c449180091982) (w 0x5740c0807d00fe 0x12c0d786350826 0x65c581407d8002 0x1f400282350ab6)) (q (w 0x99c02586350426 0xdaa03ec001035e 0x24d41ce84890672 0x84c133807d1286) (w 0x1f6000804b035e 0xc0a098c3e50001 0x1dc1068177086e 0x7e469680b30296)))) (q (q (q (w 0x4025828107fe 0x1f6006807d0262 0x90411180590011 0x402582110862) (w 0x10c416581af06a2 0x124c48742418002 0x72c46286bd06d6 0x56c062803f0196)) (q (w 0x6d421c8a0b1af6 0x41ce893d04be 0x99e19e8d5a8397 0x72c09c8b031982) (w 0x253a0e5c001073a 0x46998413051e 0x22425481ca84d3 0x2572139c07d04d7))) (q (q (w 0x92c13ac947059e 0x255213dc94f12aa 0x24d213ac94f04ea 0x74000427d8786) (w 0x9fe6118000803b 0x244c4aa8f2b0b59 0x1f8c49e801d04fe 0x1f4139827b03c2)) (q (w 0x39c2068a7a84e7 0x9fe0008c910712 0x24da143c2cf118d 0xc04000427d84fa) (w 0x3b607680008513 0x2146c3970001 0xe7c000428f8742 0x9961328000852f)))))) (q (q (q (q (q (w 0x2136c26d0001 0x40c000404b8096 0x64e0c980008207 0x20c3c1870001) (w 0x63400041918322 0xa761bf8000831b 0x20bdc17b0001 0xe6c00041898312)) (q (w 0xaae1c180008553 0x2157c3870001 0xe2400042b3870a 0x97e12f8000856b) (w 0x205dc0bb0001 0x60c00042b7873a 0xae61bd80008307 0x2131c2630001))) (q (q (w 0xdf400042bd8746 0xb2e50b8000857f 0x2166caa50001 0x88c00040d381a6) (w 0xb4660280008447 0x2169ca0f0001 0x3bc00042d5963a 0xb5e660800081df)) (q (w 0x216dccf10001 0x133c00042e3973e 0x39e073800085d7 0x2176c9dd0001) (w 0x3e400042ef9af6 0x416082800081f3 0x2096c12d0001 0x46c00042498492)))) (q (q (q (w 0xa5614a80008237 0x2179cd910001 0x394400042f59a6a 0xbee721800085f3) (w 0x217eccbf0001 0x2c9c00042ff9a66 0xc0e58180008603 0x20a5c14b0001)) (q (w 0x4bc000415f82be 0x5860b08000825f 0x20b6c16d0001 0xce4000430598fa) (w 0xb2616480008617 0x20bac1750001 0x2bcc000417782ee 0x5f60be8000861b))) (q (q (w 0x2187c7cd0001 0x405c0004317a056 0xc6e5d480008633 0x20bfc17f0001) (w 0x61400041818302 0x6860d08000830b 0x20d1c1a30001 0x6a400042a18542)) (q (w 0x6d60da80008353 0x2140c2810001 0x3784000431d8702 0xc866478000863f) (w 0x2191cd3f0001 0x59c00040838106 0x7060e0800082cf 0x211ac2350001))))) (q (q (q (q (w 0xecc00043259a4a 0x4e609c8000865f 0x20f9c1f30001 0x282c000433187fa) (w 0x83610680008667 0x2108c2110001 0x85400042138426 0x7e00f8000842b)) (q (w 0x202ec05d0001 0x324400040338066 0x860108000866f 0x210ec21d0001) (w 0x894000421f843e 0x89e1138000844b 0x2115c22b0001 0x5c00041498292))) (q (q (w 0x8be1178000802f 0x2083c1070001 0x2c44000407580ea 0x82e10580008673) (w 0x2015c2610055 0x98401d4001832a 0xbe130802e8077 0x1a42068c0d103f1)) (q (w 0x48407180e50e9a 0x39614a80d081c7 0xeac45d4195866e 0xa56139813084c3) (w 0x8940818145065d 0x7e469681cf0677 0xd0605d825f0662 0x248c47687a11189)))) (q (q (q (w 0xd1e1a0815b05e2 0xd264a7851912b9 0x177c04484a9068d 0x7fa03ec27300fa) (w 0x4a41f941ff8192 0x248c47688c50a92 0x1f6139807d05e2 0x1fc2204347803a)) (q (w 0x9ce13982f08697 0x56c0c387a104c1 0x22447684a90066 0xd2c1a242619246) (w 0x1e04254812916f6 0xa5413982608697 0x1f6006807d068e 0x6c40f78a870255))) (q (q (w 0xc6c17e822914ee 0xacc1139039056e 0x7be025807d044a 0x135c23d809f0ac1) (w 0x2dc0e7409f87ce 0xf1c04f81b0839f 0x1645878b010856 0x244a04fc07d03de)) (q (w 0x23b446289470e32 0x1d042b141ef9246 0x5040fc843b016e 0x50605d804b051e) (w 0x18446248e1b078d 0xa5c0fc80b70342 0x2ec0258a7b09ae 0x8a611382b30282))))))) (q (q (q (q (q (q (w 0x2aa130c28d03f1 0x504114826103fe 0x1f3c0f784e10012 0x13040f082030fc6) (w 0xacc49e809f14f6 0x12c05d807d044e 0x50681c8aa2813f 0x49c52b82390655)) (q (w 0xbdc1f090391046 0xafc05d81930012 0x22fa093c07d0362 0x1fc0e388bd01ae) (w 0x7e402081bd0c6e 0x92c03e8227024e 0x64c00480890952 0x12c0ad82bf0176))) (q (q (w 0x51c03f80a8824f 0x50404484a9016e 0x2403e8227024e 0x12c0ad80bb0326) (w 0x21541e3409f813e 0x2a602c8afb161e 0x2a4093c46903dd 0x13040a2811d0012)) (q (w 0xbc405d807d065e 0x51602585df013e 0x7e408e80f501f9 0x2a617881cf0152) (w 0x2dc62986e91fd9 0x2a8a05bc0f703f2 0x2dc15881ab03fe 0x248c0f784c101fa)))) (q (q (q (w 0x1f8c0c382bf05e2 0x2a410187cf03c2 0x2ec0a281930012 0x1f411385df013e) (w 0x322c47140a98096 0x56c04484a90152 0x27c1788923028a 0x8941348946813f)) (q (w 0x12c04f82b90496 0x2de06e810e8153 0x1f404f80a9000a 0x3d67f389468153) (w 0x29ec17884c1024d 0x2a4081812f039e 0x2ec04f829d0572 0x20a04fc07d0096))) (q (q (w 0x20e15582b52072 0x8d438280d517bd 0x111c48440a98416 0x22403084a91176) (w 0x56c0c3814b0356 0x6040c282190152 0x90404f807d035e 0xbe4085830480c3)) (q (w 0x45403b820d1f1a 0x60c08981f90166 0x89c030808301da 0x8ca030c09f00fa) (w 0x3442b3816f08de 0xad407f811303f2 0x89c11a827f066e 0x2a481c814a8153))))) (q (q (q (q (w 0x186030809f00fa 0x4743a0845715d9 0x2403282e30ac6 0x3e478b816f00ee) (w 0x44c0fc80b3022a 0x18404180ed0306 0x3403e8227013e 0x1de02582ec80c3)) (q (w 0x1f615c828904dd 0x85a03bc07704d5 0x9ea041c0590c4a 0x1dc04fc1af0426) (w 0x239416788ee80ef 0x1de03b80328153 0x4c2068c12119ad 0x3c9c47640f780ee))) (q (q (w 0x2314178892304a2 0xcc40fc8d2d0106 0x12c12f821100c2 0x3f604484a900ee) (w 0xcdc004805901c9 0x84407e80e581de 0x1f8c028407780ee 0x1dc03080f703c2)) (q (w 0x12c1354077927a 0xb0c474409f813e 0x3f604f813081ef 0x34207bc0f71181) (w 0x86c2118ec1001e 0xd244ae8931038e 0x117c4a788c511da 0x2c940f087e30496)))) (q (q (q (w 0x27c07b80fd041e 0x56c02580890952 0x3e00e806100ee 0x250c4968c33121d) (w 0x3460dc811a813f 0x255448988530b59 0x1f8c04484a90396 0x3c0d780d103c2)) (q (w 0xaaa03bc06100ee 0x14207bc2d704ce 0x1840f087e30262 0x3e49e8077001e) (w 0x1de06880e70235 0x402015c4210055 0xb6448340fd9ec6 0x76025801c8203))) (q (q (w 0x434037900702ed 0x2a9c32181a3035e 0x6bc03b406f8096 0x4340bf817680ef) (w 0x19f401381f301aa 0x93410a816f0316 0x1dc037804b2072 0x760078061003a)) (q (w 0x18dc12580d7128d 0x4c44a78c5301f2 0x3c00e9039056e 0x29dc010812a80c3) (w 0x3c11390390282 0xaa007c01d00c2 0x25244a8870f0baa 0x12a4067820f164a)))))) (q (q (q (q (q (w 0x34007401d8112 0x95c4b3847a801f 0x1860ed81788057 0x1be00781490361) (w 0x2b410680850415 0x2c1a080e4819f 0x1bc0c880cf0bbe 0x4cc00040d5801e)) (q (w 0x60c881491b3e 0xb4c0af80850011 0x88400083a50222 0x52449180d50322) (w 0x1bc0078191019e 0x8bc10a4001927a 0x1be206ac00f14fe 0x7e4325874f1fd2))) (q (q (w 0x3de415580ed0212 0x2404282a1042a 0x62408a80d501a2 0x3c02580ad019e) (w 0x11aa037c00100de 0x36d40a48093176e 0x20c6da8e0914fe 0x2160a48a7f04a2)) (q (w 0x24c44ae8bfb0125 0xb74101847f0fb6 0xafc042817b02b6 0x29fc128802d0246) (w 0x84410480e10292 0x24f4007800100de 0x216117800e80df 0x2140f087e300c1)))) (q (q (q (w 0x24f4007800100de 0x8423d4001801a 0xc7c3b289df07b6 0xcc11281b10002) (w 0x30c3b28560801f 0x1640d883e708f6 0x892007c001001e 0x4f2030c04b157e)) (q (w 0x28a42c38cd90192 0x138418f81f9017a 0x82c68b818102fa 0x18413f8235066e) (w 0x6bc00081b101ce 0x7342b14061801e 0x3a40a3406f8b16 0x3a2c43a408583f2))) (q (q (w 0x80c38f81eb05ce 0x3f400088c503da 0x135c03788ed0496 0x12c19a8a7b0002) (w 0x1400780e7046a 0x32c018409380c2 0x2d6c5ee840f018a 0x1bb46c189df1696)) (q (w 0x147428b851b0126 0x29ec26b806f04be 0x8d4073804b066a 0x40078061000a) (w 0xb9c74581ac801f 0x319c1e3403183d6 0x4742b04061833a 0x164030406f8b0e))))) (q (q (q (q (w 0x177c178833b1da6 0x1bc005824101ca 0x42c0ae40618002 0x3a4059406f85f2) (w 0xcdc037820d004e 0xcea013c04b0416 0x55c15a406f8176 0x9c2ef806f0127)) (q (w 0x1940ca40ad801e 0x3bc00480ad0ace 0x3c01385df00de 0x1be198808480cb) (w 0x216007806504be 0x1fc0f581430069 0x400782f1010a 0x1940018a7b0126))) (q (q (w 0x3e0078061004e 0x1bbc2e881370361 0x44c0b78f00804f 0xcdc60480270426) (w 0x82c0ba86350302 0x9e0d7804b00ee 0x12ac41182450465 0xccc14481b503f2)) (q (w 0xd6000825f056e 0x89402c83e718d5 0x3c01381b1006a 0x1f419940358002) (w 0x14841f6813c80c3 0x3fc66981f90226 0x6c455483330512 0x9c1128061064e)))) (q (q (q (w 0x18605d825f0002 0x196199831304cd 0x1403280b70665 0x3c013803500c2) (w 0x24c201ac25f0002 0x18647688c52022 0x1c7c0e4834d0829 0xa1c45f40658406)) (q (w 0x1844484077917a 0xaa4030c8ab03d6 0x1f615982030e3e 0x2161dd8d511e3d) (w 0x24a449982cf1255 0x21403f834c8127 0x40f38d2d1156 0x1f414482b903f2))) (q (q (w 0x8944aa80770126 0x9c01a825f0496 0x1b5203ec00f0002 0xf9c0f589230286) (w 0x1f402c8c6b0792 0x3c01382030f9e 0x1b432b407d8002 0x314082867b1a1e)) (q (w 0xc1c4908059017e 0x3c013807d0956 0x1b601a825f0002 0x80c38f831b00b5) (w 0x16e013824b0126 0x3a2c00e86bb10d9 0x1c7c07583dd04b6 0x761078b250406)))))))) (q (q (q (q (q (q (w 0x7403ec1e712bd 0x1dc03680fd03da 0x92c01a89550126 0x2160078001004e) (w 0x4aa056c2e7112d 0x5040f68a77017a 0x8ec78f40b3a072 0x21205bca771546)) (q (w 0xd405d825f0166 0x3c000802700da 0x24e049892c810b 0x8e1898023021d) (w 0x8c02d803111d1 0xc600282030e3e 0xb9c12d801d013d 0xc401f81eb00fa))) (q (q (w 0x83c59282030e3e 0x2314125809301fa 0x194056401d804e 0xc6101871f0392) (w 0x22fc45a8c331171 0x1fc018405b917a 0x40e40f581e7016e 0x2c94042801d00b6)) (q (w 0x97c01a806d041e 0x400780270496 0x84128401d8066 0x2ec02582f10106) (w 0x58c04689128043 0x50c08080870436 0x8ac15482f11246 0x34b40f58021118a)))) (q (q (q (w 0x7412f833103f2 0x29a010c001001e 0x2314010806f05e2 0x97c00e800103d6) (w 0x22e45f8835e8043 0x9e45f88c7116a 0x2dec7a9816301e5 0x1c7c4918087038e)) (q (w 0x2a3c07240318406 0xaf40fc810d03e6 0x82c15782b5066e 0xcc08682128067) (w 0x7401082b5001e 0xd610880e48067 0x225c4778b7711b9 0x16e47081e711ce))) (q (q (w 0x16c044834b1599 0xad417482030fb6 0xd419b800101d2 0x3c01982ed118a) (w 0x682019c01d0042 0x4340b781f3003e 0xcc089818b05e2 0x8419b82b5006a)) (q (w 0x23a2007c00f003a 0x230200ec8e70152 0x3ac476402180ee 0x3c0ad80010436) (w 0x774000400f918a 0x3c7a000c00d001e 0x2dec0638d2d00fe 0xa3446288ed03f2))))) (q (q (q (q (w 0x248c101871f04be 0x3e15980010d92 0x24c447684cb0029 0x3c15a40159246) (w 0x41147e4819a801f 0xfa402c82bb007e 0x4112802300ce 0x2de446240338096)) (q (w 0xd669683bb06aa 0x7e4144803312a9 0xae412f82e9006a 0x43648923001e) (w 0x78440e80890f02 0x13144254033927a 0x3a4144822507d2 0x7ec1dd80c51a5a))) (q (q (w 0x13340db834506aa 0xba404487810066 0x4364800f0572 0x24f2019c8ed0096) (w 0xd610189bf00a2 0xd401881e70559 0x8c013803f10ea 0x2ec12586c9066a)) (q (w 0x1f6c0008107001e 0xc602580330406 0x2f40f48065008d 0x31c6968f1f00fe) (w 0xa2453d81f9004e 0xcc018800501fe 0x2ec12f804b0496 0x2be40008107001e)))) (q (q (q (w 0xa040fc400f8002 0x9e000823f066e 0xcdc0fc400f801e 0x37415940318272) (w 0x41c7c881f905fa 0x12c12f800f0002 0xd62fb847a8067 0x70c19b820703f1)) (q (w 0xfe0198001001e 0xcdc08980df1ec9 0x3c0e18031055e 0x2be401f80330002) (w 0xe4462400f8002 0x56c00086c91246 0x3e00086cb001e 0x97c00bc01715f1))) (q (q (w 0x9e013800f0002 0x412f822d0011 0x5c0078189031a 0x60078001004e) (w 0x3e12e83631155 0x11e403f8e97054d 0x78c49e800f08fe 0x5e000820f13b2)) (q (w 0x400b80b11615 0x21d200bc01f0496 0x11e423f8159058a 0x5c4aa81ed0162) (w 0xbfc0f0881d000a 0x267a00bc001056e 0x1ec177800f0486 0x9e0f182df127a)))))) (q (q (q (q (w 0x398c74889691c4d 0x276468d80a3054e 0x7b40134031841e 0xbfc00b80c10062) (w 0xa2c05c86290c92 0x40208637069e 0x1c00282b70496 0x36200bc333021e)) (q (w 0x9e01e80a505be 0x21dc498816316c1 0x2e142098455004e 0x24f452e825d08fe) (w 0x1f6c38f88ab118a 0x386449840278406 0x1c7c03080268067 0xc6c00481f90406))) (q (q (w 0x6bc13682650032 0x9e08780170002 0x2c23f806104a5 0x1c7c15481611cd2) (w 0x43c01382b30406 0xca013c0170002 0x7a4101871f03c6 0x14ca01cc1af0fd2)) (q (w 0x53c42b86ab0892 0x396c271816507f2 0x94c04080331262 0x26fc462893d14ba) (w 0x1c7c15488771156 0xe2c0f088410406 0x80c38f82a900c2 0x12477885528067)))) (q (q (q (w 0x24f427189310826 0x6ec2b48595118a 0x276410189bf0fb6 0xba40fe89c5041e) (w 0x12467d403d8566 0x2efc19f403f950a 0x2974271803f0522 0x80c4df81af007a)) (q (w 0xacc17481fd138a 0xf40f38060807b 0xa4c01982b301e2 0x1fa4101871f0072) (w 0x9d412581af04ca 0x5c1258001004e 0x26c3528fa2804f 0x22dc18840338796))) (w 0x22ac019893511c6 0x19c00103da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(5,14698537099),(6,183),(7,119857237205072),(8,23576710133417695275835402),(9,554663031952743786334015184918),(10,8043744286520898011167),(11,5132043910462679653216565752709235),(12,9298240006267967594703),(13,71032472540147878844317811),(14,623994323983120690773282439210),(15,2072790),(16,623994323983120677579142807582),(17,819753550284472435),(18,14161666199),(19,4868347819863098767315635748946035),(20,8855491124144945102947),(21,7261726632733512488302100442046562),(23,130870426294833415283007510),(24,594280739692488673500724584490),(25,5111761500859913435508208854769706),(26,1049465720730673294),(27,4132543590057722085416),(29,32040334496790677406572567),(31,479159448174896406408789592429794236424231),(32,1139540460714754163),(33,123155503693913),(34,2564878375396853967685023971694721439485714479),(38,15828441435609060474977),(39,66194370739048437453832234),(41,307043890308155370335036063782),(42,69520835506151994505420842),(46,9335137997462036176943),(47,586846450401634976841080094856),(49,9298167906338033238046),(56,5111721881942952907784005731754071),(58,123159664623712),(60,6125881981042496839604277747245084),(64,76170997614356407949992024),(67,2080555022),(68,432),(75,7600707155339020124207),(78,43433863667738),(80,968361341395017863),(85,12987642848257789526113),(92,1053936882281431087),(105,128657021624367),(109,13824811023),(113,916146359717950851494646571027),(122,128658296430691),(123,626470204061502300142557282419),(131,2072807),(135,819754100241612915),(139,7261726632733512506316498951528486),(150,87421443268750),(152,2072690),(154,3187019),(156,1139510772894089331),(161,963870386419859479),(166,871582331471207821086140006454),(168,9335110967620418527374),(170,1080963428250681391),(172,1657386792527724592),(176,1053940179675463727),(179,846764151456030862),(180,7674737334260475486223),(181,193520556802128),(182,8633769856713981050927),(184,50029859618835),(185,70730241085224981237751855),(189,10671595675),(196,10671579283),(198,10671579275),(199,9298167939323382210648),(200,14698143899),(203,9335043393282626437235),(204,54),(207,72544035327700243075948583),(210,1585335794821431325),(211,113254932348944),(212,1053962723153567791),(214,1843216),(215,15436898419),(216,126458199982195),(217,6510313560),(220,129207784136843),(224,71032730812568865000898716),(226,157232243359766),(227,157232243359758),(232,1585329197751697425),(240,413),(242,1053958324973297819),(248,222104838832168),(254,420),(256,416),(257,428),(263,424),(269,2080587798),(270,66196326422718761686712367),(271,1139539360531972143),(273,120410080436338),(282,819748601005752435),(283,8855446040868395819055),(286,517972787932479526),(292,6936809037711749038195),(300,8080110801832988893206),(302,6510313552),(305,11611234443),(306,15772000427),(311,76473413581726354863652979),(312,8670987648570161209459),(315,963870386016215063),(318,623994323983120713863026966570),(321,53332421509149),(322,7708187196958503680857185689763924),(324,12148170899),(326,1548469),(328,26391433527334),(332,463901001410535438),(334,12013887643),(341,12617924778),(343,12617859226),(345,12617924762),(346,11946770586),(347,2072765),(351,12684976283),(355,1585380328196546652),(356,846776797584769139),(357,10671579270),(358,12416622746),(360,15772000410),(362,120960977617043),(363,12617859219),(365,9298240006267967193242),(371,83566574952471),(373,93468824322163),(374,16979935386),(375,16980050096),(376,1761394),(377,120960977617053),(378,12416622762),(381,8043694750227223527580),(384,16980541676),(385,16980000938),(388,139104395567219),(389,846778446986428531),(390,120960977617055),(391,120960977551519),(392,463901001343385614),(394,8701708382996231959396763923308599),(395,139104060088490),(396,11409793178),(398,8670789457197181001843),(399,120960977658003),(400,120410617757855),(401,139103993348269),(402,132506923581613),(406,517964540790104090),(409,16980000922),(411,12148097178),(412,120410953302163),(414,1103481976277581939),(432,623989487689330232623090040919),(444,896306371543924375888534757391),(460,132505178595344),(476,8080637785666051260531),(486,12765664863547799822410),(501,9335137998015014060238),(514,70730425570698803507068954),(526,126997284249623),(549,6937138747480824195424324179132471),(551,113813212414094),(557,1932094823784333338),(579,4169428061659701960721),(587,1747449987371507729),(588,8855473062466562695215),(593,8486511197880870289497),(596,3547423),(602,8264825971336050040848),(603,941321049181347888),(650,6604650535400697315462),(655,62569364469401543649673358),(679,1558296054712647754),(727,932356183070220359),(862,1080987069696835665),(900,8486466158039661658246),(906,224851335921670),(907,224853617901608),(911,3514655),(913,932332544376094855),(920,3514641),(934,8634112154473641828406),(951,3547439),(960,3547447),(975,130307833077937),(976,1288077325875011610),(980,68725987041368),(999,3514711),(1005,3514715),(1021,3449191),(1022,3481959),(1027,968387730009702535),(1035,86871150166046),(1040,76171219020333936612573384),(1050,1058459725644046478),(1062,131956429406296),(1131,3416427),(1141,14020088508102268911676),(1151,70730204196259672953536647),(1168,72846414743955678869184710),(1214,932332544376094859),(1224,7342856270845887814182767992504394),(1227,11142297321521979711530),(1232,126458937524240),(1246,12416549017),(1247,3514721),(1250,3449143),(1260,3481903),(1264,968387732895359118),(1277,8633787858466026315806),(1315,8634112177563386011744),(1326,1135030266030686301),(1336,3449203),(1345,932332543839166602),(1346,8486484158686758821927),(1349,968387732895285383),(1350,120410617782426),(1376,1761382),(1377,835670),(1379,1892438),(1393,114363102060679),(1399,76170591763467142023053466),(1400,13208332681418425950255),(1404,1892466),(1408,986402131404865678),(1426,3481963),(1440,563003285842837578),(1448,13356005721448725102666),(1456,12765709902292852490266),(1490,9298240006267967348906),(1502,9298240006267967471818),(1509,30830486416546749686562822),(1525,1085496717980950733),(1563,1139543212648005808),(1566,32039633624114613744893962),(1573,13651153627726985224245),(1600,12617973809),(1620,120411087610010),(1626,8670987648019868237962),(1641,98416425255046),(1642,1058470171944542378),(1657,986404327542382734),(1659,963870386486960267),(1661,8486511180284925698087),(1663,1049453076279795854),(1664,9298244509316563935374),(1672,8670956116774760267930),(1676,711647911263723535),(1743,123159664853081),(1750,16174710961),(1753,968361341395034254),(1757,9298167934925336166493),(1762,128657693171867),(1766,1058466322848104590),(1799,9298240006267967209642),(1828,1837521980254421017),(1853,8486430115490425069607),(1869,1085495067438088337),(1883,1824026575072108616),(1911,132506722099345),(1913,1072128615400135867292757213198),(1925,123323641973908741550309414),(1968,12175328513094859710491),(1974,108203104088588605979025455),(1981,1139544862251368629),(2004,9298122867041077305433),(2029,12766142253354638237722),(2043,1288055334031802385),(2045,12765664863547799822362),(2057,1085497266461343889),(2080,4888642614005963576724028493488272),(2083,68725986951197),(2112,126453568815128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe612581e30061 0xe412580330061 0x5e0008017004e 0x5c17681af05b5) (w 0x253c475895c804f 0x15a4018c1e11082 0x25541c580d305aa 0x297401840338002)) (q (w 0xb24019838b03da 0x9c17689550632 0x21d200bc017046a 0x5c4628947090e) (w 0x5e00088ed12aa 0x9ba013c29f0689 0x71a018c0410516 0x2e2019c0870076))) (q (q (w 0x36b40878c37000e 0xbb419982b70612 0x7e4123805e8073 0x78c74d84af2026) (w 0xf604c89128077 0x7e4170803b10e9 0x1fc045803b807a 0xc9430c80010066)) (q (w 0x6bc4a382030e3e 0xce462801711da 0x8c412a87151e15 0xa6418880e3024a) (w 0x17bc0fe8a71010e 0x11e10787fd040a 0x22c4898eef10e9 0x17bc30280470132)))) (q (q (q (w 0x196c10280f5129e 0x251c000820f0ffa 0x5c01988ed118a 0x8c41278036802f) (w 0x265a019c2990622 0xde10789d91902 0xb34125828d128e 0x23b40008017066e)) (q (w 0x87c1948f7a802f 0xfdc008404783ee 0x12e10282908093 0x14610789d90545) (w 0x404c257862908f1 0x16e28481b080b3 0x46402fd08110d9 0x2b0a030c1c51fee))) (q (q (w 0x77c0a1405b80b6 0x33540b481c107ce 0xd1406d82e50ce6 0xb5c17480090776) (w 0x92c31782ab05ea 0x5c0dc804b0532 0x2714102828d035e 0x216a032c00103fa)) (q (w 0x22c08c888100b2 0xc44462807f013a 0xc2c1b383430496 0x19415d83bb06aa) (w 0x16c10281fd138a 0xa3400b815b0002 0x12bc67f861480b3 0x71c430807f1dde))))) (q (q (q (q (w 0x80c46e871f1fee 0x402c88b1013a 0x1660fa801702b6 0x6bc02c83250075) (w 0x1c7c0e3807f1fee 0x5c0ad80010406 0xd9c448403b918a 0x383c125803680b3)) (q (w 0x17c02c828d03ee 0x86c7fb81af0232 0x56c01d82030e3e 0x23144768001002e) (w 0xeec1b48890806f 0x9940fc804b0576 0x2e9202cc2c90496 0x17c0d78059057e))) (q (q (w 0x3fdc10d80370232 0x56c01d82030e3e 0x238a01bc001002e 0x2ef42098b6103da) (w 0x218400c883511c2 0x1fc01b88ef11ba 0x1c7c3ed8ff7038e 0x56c0d78203013a)) (q (w 0x2314000803b002e 0xde03f80508033 0xadc31a81e305f5 0xbbc4de88908077) (w 0xec125804b0576 0x248c0a8805f10ea 0x6bc19181c700fe 0x464101871f1fee)))) (q (q (q (w 0x5c0ad821b0252 0x3fdc0d380010032 0x80c10d871f0232 0x5c0ad8001013a) (w 0x92c01183028033 0xee15282a70576 0xc4401d824b05ad 0x2312025c2b7040a)) (q (w 0x18200cc8ed0032 0x56c00082030e3e 0x34041cc882080b3 0x83c3fe8117078a) (w 0x4202dc001040a 0x21bc7b6823d0c0e 0x1242f74011840a 0x83c3fe802915e2))) (q (q (w 0x7a44484029840a 0x1ff402d80290022 0x4647fb809d041e 0x71c048807f0436) (w 0x1640ad82030e3e 0x16e00080170032 0x24347b680490479 0x1ff402c820500b6)) (q (w 0x24410d809d041e 0x64101871f038e 0x126000801702b6 0x7f45388c4b0065) (w 0x3db4102823d07ee 0x196c019c20f0ffa 0x10f4179806280b3 0x12ac0348dc503ca)))))) (q (q (q (q (q (w 0x5a423e844f08fe 0x27ec777805900fe 0x1ff47b68605118e 0x22fc11e83c9041e) (w 0x3adc0b5405b840a 0xa647798665102e 0x26fc044801702b6 0x81411e83f70406)) (q (w 0x312c010824f03e2 0x7f453888c713f6 0x22fc7b688c10c12 0x22f400c820f0ffa) (w 0x11da030c0010092 0x18403f829b096e 0x23040108b510826 0x83c592801700b6))) (q (q (w 0x8f41e488c713f6 0x22f41028019117e 0x2252010c0010092 0x118440b81e3208e) (w 0x8f432d80331a32 0x18202dc001040a 0x22d402d88c106f2 0x27ec1078b250042)) (q (w 0x6445f823d118e 0x402488bd040a 0x1e7c23c80da8043 0x65c01183171b8a) (w 0x17407d829d021e 0x14c11e404980fe 0x7a4125888b00a7 0xa402380110592)))) (q (q (q (w 0x83c3fe82b70092 0x81404881190da2 0x2740e3811900be 0x12a40ad821b1fee) (w 0x3da008c0010112 0x12c02482b70272 0x22fc10280530496 0x843688011117a)) (q (w 0x4044876f002e 0xc416440118032 0x12415b8021808e 0x22c404484a9038e) (w 0x5c0ad80010022 0x16bc2f940298032 0xa7c14d81590826 0x23a400e863916a2))) (q (q (w 0x7f43fd81e1103a 0x23943a6820111ae 0x76477807f11ce 0xa400e84af0055) (w 0x71c43088dd00fe 0x22c44728ff7013a 0x12a43fd80110e9a 0x640ad808903fa)) (q (w 0x2b1a008c001002e 0x5e04484a90f42 0x21a00cc1070021 0x2314008801d883a) (w 0xa401e80008053 0x5c45e54029918a 0x4c00a893107ea 0x1b24009c1ad1246))))) (q (q (q (q (w 0x5c0ad81bf1b9a 0x24403f845f0bca 0xa400e808b012a 0x188200ac0110002) (w 0x58420982e9004e 0x1fc000800b1602 0x80446b80890f02 0x117c2f286390026)) (q (w 0x253c0ad80950122 0x1b2400b81bf0116 0xa44ae801d002a 0x255400080110032) (w 0x12bc01a8eee8027 0x21c03f808b10ea 0xa436489230252 0x231400980010022))) (q (q (w 0x5ca008c00d11da 0x25c28a401384c6 0x92c01b40158002 0x2e200bc2af02ce) (w 0x58411a810f03ee 0x2200ec0050033 0xc7400080971b66 0x25c09640278022)) (q (w 0x22014c00703ae 0xd82015c011063a 0x2782018c9231b3e 0x334c0b0403580d6) (w 0x9a01bc0010016 0x9e006801103b6 0x9c01ecd9f1099 0x44006802b0052)))) (q (q (q (w 0x410419040538002 0xad467983b7151a 0x76c00a80970566 0xc74083803100a6) (w 0x44006802b0052 0x9c0d880270002 0x43c1994015801a 0x42013c00d008e)) (q (w 0x2ac13e404783b6 0x4417581d50496 0x40138203137e 0x9e3648015008e) (w 0x8c12581db00a9 0x44000805d05da 0x2ac49e4023801a 0x80c4df801103aa))) (q (q (w 0x1b24013802303b6 0x25a011c011002a 0x1c09d81d303b6 0x1e00880010046) (w 0x417580130011 0x8e0ec80308027 0x4c00f800d0022 0xc2009c015000e)) (q (w 0x7c00980290352 0x440008015000e 0x5540874007801a 0xadc19982490776) (w 0x13411b4013801a 0x28400980510406 0x1fc11a824b03aa 0x4002813f03a6))))))) (q (q (q (q (q (q (w 0x4e0068011000e 0x190c199833d0601 0x41045774015801a 0x33ec153402797d6) (w 0x2244df876f0156 0x1b2400980150406 0x640e9824b00fe 0x4fc05081d5046a)) (q (w 0xc00680110002 0x142009c007000a 0x18ac01382bb01b6 0x3400f80310772) (w 0xa9a00ac03d0496 0x5411a4027811e 0x34009800503aa 0x400381db03b2))) (q (q (w 0xc00280190022 0xe0068001000e 0xea003c2831261 0x24244358cfb011e) (w 0x1af40a68079000e 0x6bc0c4817b07d6 0x2243b78203137e 0xc36481910002)) (q (w 0x1e00881db001a 0x24244358cfb004d 0x297465a824b058e 0x6bc0bd818d000e) (w 0x2243b78203137e 0xc36481910002 0x1e00881db001a 0x4e15b800d0041)))) (q (q (q (w 0x65c5428fdb1cf5 0x4c024805d0076 0x1dbc10187db02b6 0x1012009c00d0112) (w 0x253c0098a5d058e 0x80c4df81db000e 0x5ec0ad80010d92 0x4400181910312)) (q (w 0x1c00f8022800f 0x3400880030322 0x1264025814c8007 0x22402889bf0ede) (w 0x92c14480390406 0xadc1768333043a 0x1fc0ed800d020e 0x10c419c400783a6))) (q (q (w 0x53418884988027 0x80c12589bf00a2 0x1ab438b401585b6 0x9e41608e49050a) (w 0xc4414c84910a5e 0x257447688751122 0x1864040800f1582 0x210410189bf14ba)) (q (w 0x196c006893d03c2 0x1b240d78013002a 0x74c0ed807f000e 0xac16881d50276) (w 0x201c0ec800d0002 0x1262003c0110006 0x13c00b83090baa 0x2c01b8009043a))))) (q (q (q (q (w 0xba4176824b0002 0x4415b81db0666 0x2bc035851e801f 0xbb4006800912fa) (w 0xa9c0cf814c8027 0x5c144807f0072 0x76c007801302ce 0xadc17683330496)) (q (w 0x26fc001801103aa 0x253c044876f0406 0x1482007c00d0002 0x2a342d384731952) (w 0x74c069831f0672 0x2c01b81d50012 0xd2005c8070002 0x2411a897d015e))) (q (q (w 0xc0088807001a 0x9743328f6c8013 0xfc15282370932 0x80c4df8955029a) (w 0x7f43fd80890ede 0x2bc4476401394ba 0x2b0449085d50792 0x7f43fd825d08fe)) (q (w 0x16200ac00d129e 0x238c49f8935148e 0x74c03f8013002a 0x240ea813b14ba) (w 0x1b24007800b03b6 0x7644038007129e 0xc00680110002 0x261658010800f)))) (q (q (q (w 0xadc18186290081 0x80c22d89308017 0x7d4087800b14ba 0x2a2c23d8413008a) (w 0x4fc1f381db03b2 0x400480b50d92 0x5ec0ad8003001a 0x4400381910312)) (q (w 0xb2c05a88fe8013 0x1c0c681910012 0x6ba003c0030022 0xf041388d110bfa) (w 0x2600f843115de 0x80c040831511c5 0x1794021800b94ba 0xc004800d1246))) (q (q (w 0x764003801f03aa 0x3d845a0400f8022 0x125c2658ffb026a 0x14ac2928491110a) (w 0x80c3ed825d1f52 0x10fc03f80cc8027 0x30f40a9870900e6 0x153c02b83430826)) (q (w 0x3fec08f852d0a4e 0x33ec49388870996 0x12d400988e31142 0x2c39887db0f02) (w 0x248c22f82030112 0x7640078a5d0c32 0x1c00f80010012 0x75400181db001a)))))) (q (q (q (q (q (w 0xf3449340098022 0x104c101825d0fb6 0x2b8c52e847d08fe 0x2d4391801b005a) (w 0x440ea8009000a 0x1c491801f0006 0x3467b897c800b 0x1400c80008013)) (q (w 0xc0038009001a 0x6cc49e400b8022 0xca007c5e50086 0x128c43e81d10baa) (w 0x6cc7d4852b096a 0x253c0f087e3003e 0x2642009c00d1246 0x238c49a8a4700b2))) (q (q (w 0x104c007801300ea 0x74c1908dbb00fe 0x7c01b81d501a6 0x253c10088d703b6) (w 0x1c00680050002 0x4400581d90006 0x3e6cf81b28017 0x3c4718d9f0895)) (q (w 0x1f3c00f81d514ba 0x764003800d0406 0x2400e800b0022 0x340088001000a) (w 0x692001c0070006 0x24cc44f88850a56 0x78419687e3124e 0x6440bd8a5d03b2)))) (q (q (q (w 0x7c491800302b6 0x440ee8011000e 0x2be2002c2f10007 0xbc04440078006) (w 0x3e17882768017 0x10c46e682231505 0x4c2008c0030322 0x22c4d040138006)) (q (w 0x24d43d48928802b 0x24d200bc9490086 0x50c6cf802f04b2 0x22400182f11246) (w 0x6600680070002 0x6400b800f005d 0x4c00180010112 0x2007c00d000e))) (q (q (w 0x21a005c0030016 0x3c173800b002a 0x23b446280070002 0x240084007801a) (w 0x7540ed80708013 0x360038923003e 0x63c00381910012 0x1400f8d9f127a)) (q (w 0x5b2004c00703aa 0x3401284330e46 0x2974186830f0322 0x367c49e81b30ad2) (w 0x40048005003e 0x774001800703aa 0x2c4a34001800e 0xbc44918af90252))))) (w 0x76446281990006 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h80 h95 h96 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z926,(R u98 Z1827 98),(R u123 Z2640 123)⟩,⟨⟨Z302,Z3928,Z302,Z302⟩,(R u18 Z1087 18),Z2013,Z2912⟩,⟨⟨Z455,(R (R Z4063 u60 60) u124 124),Z455,Z455⟩,Z1267,(R u98 Z2154 98),(R u63 Z3267 63)⟩,⟨Z651,(R Z1494 u95 95),Z2345,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z965 u81 81),Z1868,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z331,Z3952,Z331,Z331⟩,(R (R Z1151 u31 31) u55 55),Z2040,(R u123 Z2953 123)⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,(R u18 Z1306 18),(R Z2218 u111 111),Z3339⟩,⟨Z670,Z1533,Z2375,Z3639⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3873,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1009 82),(R u34 Z1910 34),(R Z2779 u50 50)⟩,⟨⟨Z350,Z3977,Z350,Z350⟩,Z1188,Z2064,(R (R Z3017 u114 114) u124 124)⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,(R (R Z1364 u31 31) u59 59),(R Z2272 u124 124),Z3456⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1735 98),(R Z2457 u16 16),Z3697⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1053,Z1965,Z2876⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1226 96),Z2103,(R Z3199 u61 61)⟩,⟨Z621,(R u96 Z1425 96),(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨(R u80 Z816 80),Z1781,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3803,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z937,(R u98 Z1837 98),Z2654⟩,⟨⟨Z307,Z3934,Z307,Z307⟩,(R u82 Z1107 82),Z2019,Z2932⟩,⟨⟨Z472,Z4105,Z472,Z472⟩,Z1280,Z2170,Z3318⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),Z2357,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R Z1877 u33 33),Z2736⟩,⟨⟨Z335,Z3958,Z335,Z335⟩,Z1156,Z2044,Z2965⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R u82 Z1323 82),Z2228,Z3363⟩,⟨Z681,(R u96 Z1539 96),(R u63 Z2385 63),Z3649⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1021,(R u34 Z1917 34),Z2787⟩,⟨⟨Z363,Z4017,Z363,Z363⟩,(R Z1208 u32 32),Z2074,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z562,Z4157,Z562,Z562⟩,Z1370,Z2276,Z3464⟩,⟨(R (R Z749 u16 16) u31 31),Z1746,(R Z2461 u16 16),Z3718⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3908,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,(R Z1983 u55 55),(R Z2882 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,(R Z2115 u97 97),Z3220⟩,⟨Z626,(R u96 Z1437 96),Z2329,Z3539⟩,⟨(R u96 (R u80 Z820 80) 96),Z1791,Z2598,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3809,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,Z1850,Z2692⟩,⟨⟨Z314,(R (R Z3938 u60 60) u124 124),Z314,Z314⟩,(R u82 Z1120 82),Z2026,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R Z1286 u81 81),(R Z2195 u59 59),Z3324⟩,⟨Z660,Z1509,Z2362,Z3596⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,(R u18 Z983 18),Z1892,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z342,Z3964,Z342,Z342⟩,(R Z1176 u95 95),Z2051,(R (R Z2991 u50 50) u60 60)⟩,⟨⟨Z542,(R (R Z4131 u60 60) u124 124),Z542,Z542⟩,(R u82 Z1331 82),Z2241,Z3397⟩,⟨(R Z694 u16 16),Z1546,(R u63 Z2394 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,(R u98 Z1936 98),Z2799⟩,⟨⟨(R Z378 u16 16),Z4024,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1214,Z2083,Z3177⟩,⟨⟨Z574,Z4161,Z574,Z574⟩,(R u123 Z1387 123),(R Z2299 u61 61),Z3489⟩,⟨(R u80 Z755 80),Z1764,(R (R Z2482 u111 111) u128 128),Z3724⟩⟩,⟨⟨⟨Z261,Z3914,Z261,Z261⟩,(R Z1071 u81 81),Z1991,Z2898⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1245,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z631,Z1464,Z2333,Z3546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R (R Z2619 u55 55) u59 59),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,Z1856,Z2700⟩,⟨⟨Z320,Z3945,Z320,Z320⟩,Z1130,Z2030,Z2946⟩,⟨⟨Z518,Z4115,Z518,Z518⟩,(R u18 Z1293 18),(R u123 Z2204 123),Z3331⟩,⟨Z666,(R u96 Z1528 96),Z2367,Z3632⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R u82 Z999 82),(R Z1900 u97 97),Z2755⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,(R (R Z1181 u95 95) u119 119),Z2057,Z3010⟩,⟨⟨Z550,Z4137,Z550,Z550⟩,Z1343,Z2254,Z3424⟩,⟨(R u80 Z713 80),(R u96 (R u80 Z1649 80) 96),(R u63 Z2401 63),Z3684⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3891,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1044 u17 17),(R u98 Z1943 98),(R Z2805 u114 114)⟩,⟨⟨Z402,(R (R Z4032 u60 60) u124 124),Z402,Z402⟩,Z1218,Z2094,Z3194⟩,⟨⟨Z615,(R (R Z4165 u60 60) u124 124),Z615,Z615⟩,Z1402,Z2309,Z3496⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1769 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3918,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1259 u17 17),(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),Z2341,Z3574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R u123 Z2629 123),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,(R u98 Z1828 98),(R Z2643 u119 119)⟩,⟨⟨Z303,Z3929,Z303,Z303⟩,(R u18 Z1089 18),Z2015,Z2920⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,Z1268,(R u98 Z2157 98),(R u63 Z3272 63)⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),Z2348,Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z966 u81 81),Z1872,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z3955,Z332,Z332⟩,(R (R Z1153 u31 31) u55 55),Z2041,(R u123 Z2954 123)⟩,⟨⟨Z525,(R (R Z4122 u60 60) u124 124),Z525,Z525⟩,(R u82 Z1316 82),Z2223,Z3341⟩,⟨Z671,Z1535,Z2377,Z3641⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),(R u34 Z1911 34),Z2781⟩,⟨⟨Z351,Z3978,Z351,Z351⟩,Z1189,Z2065,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,(R (R Z1366 u31 31) u59 59),(R Z2273 u124 124),Z3460⟩,⟨(R Z746 u16 16),(R u98 Z1736 98),(R Z2458 u16 16),Z3703⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1057,Z1971,Z2877⟩,⟨⟨(R u1 Z420 1),Z4041,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,Z2109,(R Z3200 u61 61)⟩,⟨Z622,(R u96 Z1426 96),(R (R Z2326 u111 111) u125 125),Z3525⟩,⟨(R u96 (R u80 Z817 80) 96),Z1782,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3805,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z938 u17 17),(R u98 Z1838 98),(R (R Z2673 u50 50) u60 60)⟩,⟨⟨Z308,Z3935,Z308,Z308⟩,(R u82 Z1109 82),Z2020,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,(R Z1282 u81 81),Z2179,Z3319⟩,⟨Z657,Z1500,Z2358,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z973 18),Z1880,Z2745⟩,⟨⟨Z336,(R (R Z3959 u60 60) u124 124),Z336,Z336⟩,Z1158,Z2045,Z2971⟩,⟨⟨Z536,Z4128,Z536,Z536⟩,(R u82 Z1325 82),Z2230,Z3380⟩,⟨Z689,(R u96 Z1540 96),(R u63 Z2388 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1023,(R u34 Z1918 34),Z2788⟩,⟨⟨(R Z374 u16 16),Z4018,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1210 96),Z2076,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z563,Z4158,Z563,Z563⟩,(R u123 Z1371 123),Z2283,Z3465⟩,⟨(R Z750 u31 31),Z1751,(R u80 Z2474 80),Z3719⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3909,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,(R Z1984 u55 55),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z426 1),Z4047,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2117,Z3221⟩,⟨Z627,(R Z1444 u124 124),Z2330,Z3540⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1794 u97 97),Z2610,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,Z1852,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z315,Z3939,Z315,Z315⟩,(R u82 Z1121 82),Z2027,(R u123 Z2940 123)⟩,⟨⟨Z513,(R (R Z4112 u60 60) u124 124),Z513,Z513⟩,(R Z1287 u81 81),(R Z2196 u59 59),Z3325⟩,⟨Z663,Z1510,Z2363,Z3598⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,(R u18 Z985 18),Z1893,(R Z2751 u125 125)⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z2997⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,(R u82 Z1332 82),(R Z2247 u60 60),Z3399⟩,⟨(R Z695 u16 16),Z1551,(R u63 Z2396 63),Z3680⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R u98 Z1937 98),(R Z2800 u114 114)⟩,⟨⟨(R u80 Z387 80),Z4025,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1215,(R Z2086 u33 33),Z3189⟩,⟨⟨Z585,Z4162,Z585,Z585⟩,(R Z1388 u95 95),(R Z2300 u61 61),Z3491⟩,⟨(R (R Z776 u95 95) u111 111),Z1765,Z2488,Z3726⟩⟩,⟨⟨⟨Z262,Z3915,Z262,Z262⟩,(R Z1072 u81 81),Z1997,Z2901⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2336,Z3547⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2620 u55 55) u59 59),Z3773⟩⟩⟩,⟨⟨⟨⟨Z113,Z3823,Z113,Z113⟩,Z961,Z1860,Z2706⟩,⟨⟨Z323,Z3949,Z323,Z323⟩,Z1132,Z2031,Z2947⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u18 Z1297 18),(R u123 Z2210 123),Z3333⟩,⟨Z667,(R u96 Z1529 96),Z2369,Z3633⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3861,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),(R Z1901 u97 97),Z2756⟩,⟨⟨Z347,Z3972,Z347,Z347⟩,Z1182,Z2059,(R (R Z3012 u114 114) u124 124)⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,Z1349,Z2256,Z3434⟩,⟨Z722,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2402 63),Z3686⟩⟩,⟨⟨⟨Z218,Z3895,Z218,Z218⟩,(R Z1046 u17 17),(R u98 Z1948 98),Z2859⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,(R u96 Z1222 96),Z2096,Z3195⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R (R Z1420 u32 32) u60 60),Z2311,Z3505⟩,⟨(R u96 (R u80 Z811 80) 96),Z1777,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3919,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1260 u17 17),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨Z647,Z1478,Z2342,Z3575⟩,⟨Z917,(R u34 Z1813 34),Z2630,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u98 Z1829 98),Z2647⟩,⟨⟨Z305,Z3930,Z305,Z305⟩,(R u18 Z1094 18),Z2016,Z2921⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,Z1273,(R u98 Z2160 98),(R (R Z3290 u32 32) u60 60)⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),Z2354,Z3586⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z967 u81 81),(R Z1874 u33 33),Z2732⟩,⟨⟨Z333,Z3956,Z333,Z333⟩,(R (R Z1154 u31 31) u55 55),Z2042,Z2958⟩,⟨⟨Z529,Z4123,Z529,Z529⟩,(R u82 Z1319 82),Z2224,Z3343⟩,⟨Z679,Z1536,Z2380,Z3642⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1011 82),(R u34 Z1912 34),Z2782⟩,⟨⟨Z352,(R (R Z3979 u60 60) u124 124),Z352,Z352⟩,Z1192,Z2067,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,(R (R Z1367 u31 31) u59 59),(R Z2274 u124 124),Z3462⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1739 98),(R Z2459 u16 16),Z3706⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3906,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1058,(R Z1979 u55 55),Z2878⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1228 96),(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨Z624,Z1428,(R Z2327 u125 125),Z3536⟩,⟨(R u80 Z818 80),Z1789,Z2594,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3806,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z940 u17 17),(R u98 Z1839 98),Z2679⟩,⟨⟨Z309,Z3936,Z309,Z309⟩,(R u82 Z1113 82),Z2021,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z507 u66 66),Z4109,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1283 u81 81),(R Z2191 u59 59),Z3321⟩,⟨Z658,Z1507,Z2359,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),Z1881,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z340,Z3960,Z340,Z340⟩,Z1161,Z2046,Z2972⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,(R u82 Z1328 82),Z2232,Z3385⟩,⟨(R Z692 u16 16),(R u96 Z1541 96),(R u63 Z2390 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1025,(R u34 Z1922 34),Z2793⟩,⟨⟨(R Z375 u16 16),Z4022,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1212,Z2077,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R u123 Z1376 123),Z2294,Z3467⟩,⟨(R u80 Z751 80),Z1754,(R u80 Z2476 80),Z3721⟩⟩,⟨⟨⟨Z244,Z3912,Z244,Z244⟩,Z1069,Z1985,(R Z2884 u55 55)⟩,⟨⟨Z429,(R (R Z4048 u60 60) u124 124),Z429,Z429⟩,Z1239,(R u34 Z2119 34),Z3222⟩,⟨Z628,Z1447,Z2331,Z3542⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z1795 u97 97),(R (R Z2615 u55 55) u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,Z1854,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z317,Z3940,Z317,Z317⟩,Z1126,Z2028,(R u123 Z2941 123)⟩,⟨⟨Z516,Z4113,Z516,Z516⟩,Z1288,Z2198,Z3327⟩,⟨Z664,(R Z1526 u32 32),Z2364,Z3613⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,(R u82 Z997 82),Z1894,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,(R (R Z1179 u95 95) u119 119),Z2054,Z2998⟩,⟨⟨Z544,Z4135,Z544,Z544⟩,Z1337,Z2250,Z3403⟩,⟨(R u80 Z700 80),(R u96 (R u80 Z1644 80) 96),(R u63 Z2398 63),Z3682⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1039,(R u98 Z1938 98),(R Z2802 u114 114)⟩,⟨⟨(R u80 Z388 80),Z4028,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u96 Z1216 96),(R Z2089 u33 33),Z3190⟩,⟨⟨(R Z588 u16 16),(R (R Z4163 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1394,(R Z2302 u61 61),Z3493⟩,⟨(R u96 (R u80 Z806 80) 96),Z1766,Z2499,Z3733⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z3916 u60 60) u124 124),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1074 u81 81),(R (R Z2005 u111 111) u119 119),Z2904⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),Z2338,Z3559⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R u123 Z2622 123),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,Z1866,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z329,Z3950,Z329,Z329⟩,Z1135,Z2034,Z2948⟩,⟨⟨Z520,Z4119,Z520,Z520⟩,(R u18 Z1299 18),(R u123 Z2212 123),Z3335⟩,⟨Z668,(R u96 Z1530 96),Z2371,Z3635⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,(R u82 Z1007 82),(R Z1903 u97 97),Z2757⟩,⟨⟨Z348,Z3975,Z348,Z348⟩,Z1185,Z2060,(R (R Z3013 u114 114) u124 124)⟩,⟨⟨Z555,(R (R Z4139 u60 60) u124 124),Z555,Z555⟩,Z1355,Z2258,Z3445⟩,⟨Z724,(R u34 Z1719 34),Z2435,Z3688⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3896,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1048 u17 17),(R u98 Z1950 98),Z2871⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1223 96),Z2097,Z3196⟩,⟨⟨Z619,(R (R Z4167 u60 60) u124 124),Z619,Z619⟩,(R u96 Z1421 96),Z2320,Z3517⟩,⟨(R u96 (R u80 Z813 80) 96),Z1778,Z2525,Z3741⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3923,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z648,Z1481,Z2343,Z3577⟩,⟨Z922,(R u34 Z1814 34),(R u123 Z2634 123),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,Z936,(R u98 Z1836 98),Z2653⟩,⟨⟨Z306,Z3931,Z306,Z306⟩,(R u82 Z1103 82),Z2018,Z2922⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,Z1274,Z2166,Z3317⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2356,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R Z1875 u33 33),Z2733⟩,⟨⟨Z334,Z3957,Z334,Z334⟩,(R (R Z1155 u31 31) u55 55),Z2043,(R Z2963 u125 125)⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,(R u82 Z1322 82),Z2227,Z3352⟩,⟨Z680,(R u96 Z1538 96),Z2381,Z3644⟩⟩,⟨⟨⟨Z194,Z3878,Z194,Z194⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2783⟩,⟨⟨Z353,Z3980,Z353,Z353⟩,(R Z1204 u32 32),Z2070,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z561,(R (R Z4156 u60 60) u124 124),Z561,Z561⟩,Z1369,(R Z2275 u124 124),Z3463⟩,⟨(R (R Z748 u16 16) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2460 u16 16),Z3716⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3907,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,(R Z1982 u55 55),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z423 1),Z4045,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1231,(R Z2114 u97 97),(R Z3202 u61 61)⟩,⟨Z625,(R u96 Z1432 96),(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨(R u96 (R u80 Z819 80) 96),Z1790,Z2597,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3808,(R u1 Z99 1),(R u1 Z99 1)⟩,Z948,(R u98 Z1841 98),Z2680⟩,⟨⟨Z310,Z3937,Z310,Z310⟩,(R u82 Z1115 82),Z2025,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z511 u66 66),Z4110,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1285 u81 81),(R Z2193 u59 59),Z3323⟩,⟨Z659,Z1508,Z2361,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),Z1886,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z341,Z3963,Z341,Z341⟩,Z1167,Z2047,(R (R Z2989 u50 50) u60 60)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R u82 Z1329 82),Z2236,Z3395⟩,⟨(R Z693 u16 16),(R u96 Z1542 96),(R u63 Z2392 63),Z3665⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,(R u98 Z1932 98),Z2794⟩,⟨⟨(R Z377 u16 16),Z4023,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1213 96),Z2080,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z565,(R (R Z4160 u60 60) u124 124),Z565,Z565⟩,(R u123 Z1383 123),(R Z2297 u61 61),Z3488⟩,⟨(R u80 Z752 80),Z1763,(R u80 Z2479 80),Z3722⟩⟩,⟨⟨⟨Z249,Z3913,Z249,Z249⟩,(R Z1070 u81 81),Z1988,Z2897⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,(R u34 Z2122 34),Z3223⟩,⟨Z630,Z1455,Z2332,Z3543⟩,⟨(R u80 Z825 80),(R Z1796 u97 97),(R (R Z2616 u55 55) u59 59),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,Z1855,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z318,Z3944,Z318,Z318⟩,Z1129,Z2029,(R u123 Z2942 123)⟩,⟨⟨Z517,Z4114,Z517,Z517⟩,(R u18 Z1290 18),(R u123 Z2199 123),Z3328⟩,⟨Z665,(R u96 Z1527 96),Z2365,Z3620⟩⟩,⟨⟨⟨Z158,Z3849,Z158,Z158⟩,(R u82 Z998 82),Z1898,Z2753⟩,⟨⟨Z345,Z3970,Z345,Z345⟩,(R (R Z1180 u95 95) u119 119),Z2056,Z3001⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1341,Z2253,Z3405⟩,⟨(R u80 Z701 80),(R u96 (R u80 Z1646 80) 96),(R u63 Z2399 63),Z3683⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3890,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,(R u98 Z1942 98),(R Z2804 u114 114)⟩,⟨⟨(R u80 Z399 80),Z4031,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u96 Z1217 96),Z2091,Z3193⟩,⟨⟨(R Z590 u16 16),Z4164,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1397,Z2307,Z3495⟩,⟨(R u80 Z808 80),(R Z1768 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3917,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1075 u81 81),(R Z2006 u111 111),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2339,Z3560⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u123 Z2628 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z964 u81 81),Z1867,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z330,Z3951,Z330,Z330⟩,Z1141,Z2039,(R u123 Z2952 123)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,(R u18 Z1303 18),(R u123 Z2216 123),Z3337⟩,⟨Z669,Z1532,Z2374,Z3637⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3868,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1008 82),(R u34 Z1906 34),(R Z2776 u50 50)⟩,⟨⟨Z349,Z3976,Z349,Z349⟩,Z1186,Z2063,(R (R Z3015 u114 114) u124 124)⟩,⟨⟨Z556,Z4140,Z556,Z556⟩,(R (R Z1363 u31 31) u59 59),Z2262,Z3452⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2449,Z3691⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3897,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,Z1958,Z2872⟩,⟨⟨(R u1 Z414 1),Z4039,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1225 96),Z2102,(R Z3198 u61 61)⟩,⟨Z620,Z1423,(R (R Z2323 u111 111) u125 125),Z3521⟩,⟨(R u96 (R u80 Z815 80) 96),Z1779,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3749⟩⟩,⟨⟨⟨Z300,Z3924,Z300,Z300⟩,(R u18 Z1083 18),Z2011,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4062,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨Z650,Z1490,Z2344,Z3578⟩,⟨Z924,(R u98 Z1826 98),(R u123 Z2635 123),Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
